;;; nael-commands.el --- Hash commands for Nael  -*- lexical-binding: t; -*-

;; Copyright © 2026 Mekeor Melire

;; SPDX-License-Identifier: GPL-3.0-only

;; This is licensed under GNU General Public License (version 3 only),
;; see LICENSE.GPL3.

;;; Commentary:

;; Support for Lean's hash commands, such as #eval, #check, #print,
;; #reduce and #synth:
;;
;; - Their output is displayed inline, at the end of the line, as soon
;;   as the server has elaborated them.  See `nael-inline-messages'.
;;
;; - `nael-eval', `nael-check', `nael-print-axioms' and
;;   `nael-run-command' run a hash command without editing your file.
;;   They copy the file up to the end of the current declaration into a
;;   hidden scratch file in the same project, append the command, and
;;   show its output.  Hence the command sees everything that is in
;;   scope at point: imports, `open's, namespaces and the declarations
;;   above, including the current one.  Lean re-elaborates only the
;;   changed end of the scratch file, so repeated commands are fast.

;;; Code:

(require 'cl-lib)
(require 'nael)
(require 'nael-eglot)

(declare-function eglot--signal-textDocument/didChange "eglot" ())
(declare-function eglot--TextDocumentIdentifier "eglot" ())
(declare-function nael-loogle--request "nael-loogle" (query callback))
(declare-function nael-loogle--retrieve "nael-loogle" (url parse callback))
(defvar nael-loogle-docs-url)
(defvar eglot--docver)

;;;; Inline messages:

(defgroup nael-commands nil
  "Hash commands such as #eval and #check in `nael-mode'."
  :group 'nael
  :prefix "nael-")

(defcustom nael-inline-messages t
  "Whether to display messages such as #eval results at the end of lines."
  :type 'boolean
  :group 'nael-commands)

(defcustom nael-inline-severities '(3)
  "LSP severities of the messages displayed inline.
1 is error, 2 warning, 3 information (the output of #eval, #check and
friends), and 4 hint."
  :type '(set (const :tag "Error" 1) (const :tag "Warning" 2)
              (const :tag "Information" 3) (const :tag "Hint" 4))
  :group 'nael-commands)

(defcustom nael-inline-max-width 80
  "Maximal width of an inline message, before it is truncated."
  :type 'natnum
  :group 'nael-commands)

(defface nael-inline-message
  '((t :inherit shadow :slant italic))
  "Face for messages displayed at the end of lines."
  :group 'nael-commands)

(defvar-local nael-inline--overlays nil
  "Overlays displaying inline messages.")

(defun nael-inline--summary (message)
  "Return MESSAGE on one line, its lines joined by spaces."
  (replace-regexp-in-string "[ \t\n]+" " " (string-trim message)))

(defconst nael-inline--prefix " ⇒ "
  "What precedes the inline messages of a line.")

(defun nael-inline--width (eol)
  "Return the width available to the inline messages of the line ending at EOL.
That is what is left of the line in a window showing the buffer, but at
most `nael-inline-max-width' and at least 20."
  (let ((window (get-buffer-window (current-buffer) 0)))
    (max 20
         (min nael-inline-max-width
              (if window
                  (- (window-max-chars-per-line window)
                     (save-excursion (goto-char eol) (current-column))
                     (string-width nael-inline--prefix)
                     2)
                nael-inline-max-width)))))

(defun nael-inline--resize (window)
  "Fit the inline messages of WINDOW's buffer to its new width.
For `window-size-change-functions'."
  (let ((buffer (window-buffer window)))
    (when (buffer-local-value 'nael-inline--overlays buffer)
      (nael-inline-update buffer))))

(defun nael-inline-eldoc (&rest _)
  "Return the inline messages of the current line, if they were shortened.
Not when point is on a diagnostic, which Flymake shows already.  For
`eldoc-documentation-functions'."
  (unless (and (fboundp 'flymake-diagnostics) (flymake-diagnostics (point)))
    (let ((eol (line-end-position)))
      (seq-some (lambda (ov) (and (= (overlay-start ov) eol)
                                  (overlay-get ov 'nael-inline-full)))
                nael-inline--overlays))))

(defun nael-inline-update (&optional buffer)
  "Redisplay the inline messages of BUFFER (default: current buffer)."
  (with-current-buffer (or buffer (current-buffer))
    (mapc #'delete-overlay nael-inline--overlays)
    (setq nael-inline--overlays nil)
    (when (and nael-inline-messages (derived-mode-p 'nael-mode))
      (add-hook 'window-size-change-functions #'nael-inline--resize nil t)
      (add-hook 'eldoc-documentation-functions #'nael-inline-eldoc nil t)
      (let ((lines (make-hash-table)))
        (save-restriction
          (widen)
          (dolist (d nael-eglot-diagnostics)
            (when (and (memq (plist-get d :severity) nael-inline-severities)
                       (not (nael-eglot-diagnostic-silent-p d)))
              (let ((eol (save-excursion
                           (goto-char (car (nael-eglot-diagnostic-region d)))
                           (line-end-position))))
                (push (plist-get d :message) (gethash eol lines)))))
          (maphash
           (lambda (eol messages)
             (let* ((messages (nreverse messages))
                    (summary (string-join (mapcar #'nael-inline--summary messages)
                                          " │ "))
                    (shown (truncate-string-to-width
                            summary (nael-inline--width eol) nil nil "…"))
                    (full (string-join (mapcar #'string-trim messages) "\n"))
                    (ov (make-overlay eol eol nil t nil)))
               (overlay-put ov 'nael-inline t)
               (unless (equal shown summary)
                 (overlay-put ov 'nael-inline-full full))
               (overlay-put ov 'after-string
                            (concat (propertize " " 'cursor t)
                                    (propertize
                                     (concat nael-inline--prefix shown)
                                     'face 'nael-inline-message
                                     'help-echo full)))
               (push ov nael-inline--overlays)))
           lines))))))

(defun nael-toggle-inline-messages ()
  "Toggle the display of inline messages in the current buffer."
  (interactive)
  (setq-local nael-inline-messages (not nael-inline-messages))
  (nael-inline-update)
  (message "Inline messages %s" (if nael-inline-messages "on" "off")))

(add-hook 'nael-eglot-diagnostics-functions #'nael-inline-update)

;;;; Scratch file:

(defcustom nael-command-timeout 120
  "Seconds to wait for the output of a hash command."
  :type 'number
  :group 'nael-commands)

(defvar nael-command-history nil
  "History of expressions given to hash commands.")

(defun nael--scratch-file ()
  "Return the scratch file for the current Lean project."
  (if-let* ((root (nael-project-root)))
      (expand-file-name ".lake/nael/Scratch.lean" root)
    (expand-file-name ".nael-scratch.lean" default-directory)))

(defun nael--scratch-buffer ()
  "Return the hidden scratch buffer for the current project.
It visits `nael--scratch-file' so that the Lean server elaborates it in
the context of the project, but it is never saved."
  (let ((file (nael--scratch-file)))
    (or (get-file-buffer file)
        (progn
          (make-directory (file-name-directory file) t)
          (unless (file-exists-p file)
            (write-region "" nil file nil 'silent))
          (let ((buffer (let ((nael-input-method nil))
                          (find-file-noselect file))))
            (with-current-buffer buffer
              (rename-buffer (generate-new-buffer-name
                              (format " *nael-scratch %s*"
                                      (file-name-nondirectory
                                       (directory-file-name
                                        (or (nael-project-root)
                                            default-directory))))))
              (buffer-disable-undo)
              (setq-local create-lockfiles nil)
              (setq-local nael-inline-messages nil)
              (auto-save-mode -1))
            buffer)))))

(defun nael--context-end ()
  "Return the end of the context for a hash command at point.
That is the beginning of the first top-level command after the current
line, or the end of the buffer."
  (save-excursion
    (end-of-line)
    (let (found)
      (while (and (not found)
                  (re-search-forward nael--command-start-rx nil t))
        (unless (nth 8 (save-excursion (syntax-ppss (match-beginning 0))))
          (setq found (line-beginning-position))))
      (if found
          (save-excursion
            (goto-char found)
            (nael--skip-doc-comment-backward)
            (point))
        (point-max)))))

(defun nael--scratch-set-text (text)
  "Make the current buffer's text TEXT, changing as little as possible.
Keeping the unchanged beginning lets Lean reuse its elaboration."
  (let* ((old (buffer-substring-no-properties (point-min) (point-max)))
         (cmp (compare-strings old nil nil text nil nil))
         (common (if (eq cmp t) (length text) (1- (abs cmp)))))
    (unless (eq cmp t)
      (let ((inhibit-read-only t))
        (delete-region (+ (point-min) common) (point-max))
        (goto-char (point-max))
        (insert (substring text common))))
    (set-buffer-modified-p nil)))

(defun nael--format-output (command diagnostics)
  "Return the output of COMMAND from DIAGNOSTICS as a string."
  (if (null diagnostics)
      (format "%s: no output" command)
    (mapconcat
     (lambda (d)
       (let ((message (string-trim-right (plist-get d :message))))
         (pcase (plist-get d :severity)
           (1 (concat (propertize "error: " 'face 'error) message))
           (2 (concat (propertize "warning: " 'face 'warning) message))
           (_ (nael-fontify-string message t)))))
     diagnostics "\n")))

(defun nael--display-output (command output)
  "Display OUTPUT of COMMAND in the echo area or in a buffer."
  (let ((buffer (get-buffer-create "*Lean Output*")))
    (with-current-buffer buffer
      (let ((inhibit-read-only t))
        (erase-buffer)
        (insert (propertize command 'face 'nael-command-face) "\n\n" output "\n")
        (special-mode)))
    (if (and (not (string-search "\n" output))
             (< (+ (length command) (length output) 4) (frame-width)))
        (message "%s ⇒ %s" command output)
      (display-buffer buffer))))

(defvar-local nael--command-queue nil
  "Jobs waiting for the scratch buffer, as (COMMAND TEXT LINE CALLBACK GOALS).
If GOALS is non-nil, CALLBACK gets the goals at the end of TEXT instead
of the diagnostics from LINE on.")

(defvar-local nael--command-running nil
  "Non-nil while a hash command runs in this scratch buffer.
The scratch buffer holds one command at a time, so further commands
wait in `nael--command-queue'.")

(defun nael-run-command (command &optional callback)
  "Run the hash COMMAND, e.g. \"#eval 1 + 1\", in the context of point.
Display the output, or call CALLBACK with the output's diagnostics.
See the Commentary of `nael-commands' for how this works."
  (interactive
   (list (read-string "Command: " "#" 'nael-command-history)))
  (unless (and (derived-mode-p 'nael-mode) (eglot-managed-p))
    (user-error "Hash commands need Eglot; start it with M-x eglot"))
  (let* ((prefix (save-restriction
                   (widen)
                   (string-trim-right
                    (buffer-substring-no-properties (point-min)
                                                    (nael--context-end)))))
         (text (concat prefix "\n\n" command "\n"))
         (line (with-temp-buffer
                 (insert prefix "\n\n")
                 (1- (line-number-at-pos (point-max)))))
         (buffer (nael--scratch-buffer)))
    (nael--queue-job buffer (list command text line callback))))

(defun nael--queue-job (buffer job)
  "Queue JOB in the scratch BUFFER, see `nael--command-queue'."
  (with-current-buffer buffer
    (unless (eglot-managed-p)
      (error "Eglot does not manage the scratch file %s" buffer-file-name))
    (setq nael--command-queue (append nael--command-queue (list job)))
    (if nael--command-running
        (message "Queued %s" (car job))
      (nael--run-next-command buffer))))

(defun nael--run-next-command (buffer)
  "Run the next queued hash command in the scratch BUFFER, if any."
  (when (buffer-live-p buffer)
    (with-current-buffer buffer
      (setq nael--command-running nil)
      (when-let* ((job (pop nael--command-queue)))
        (pcase-let ((`(,command ,text ,line ,callback ,goals) job))
          (setq nael--command-running t)
          (nael--scratch-set-text text)
          (eglot--signal-textDocument/didChange)
          (let ((server (eglot-current-server))
                (uri (eglot-path-to-uri buffer-file-name))
                (version eglot--docver))
            (message "Running %s…" command)
            (jsonrpc-async-request
             server :textDocument/waitForDiagnostics
             (list :uri uri :version version)
             :timeout nael-command-timeout
             :success-fn
             (lambda (_)
               (cond
                ((not (buffer-live-p buffer)))
                (goals
                 (jsonrpc-async-request
                  server :$/lean/plainGoal
                  (with-current-buffer buffer
                    (save-excursion
                      (if (integerp goals)
                          (goto-char goals)
                        (goto-char (point-max))
                        (skip-chars-backward "\n"))
                      (eglot--TextDocumentPositionParams)))
                  :timeout nael-command-timeout
                  :success-fn
                  (lambda (response)
                    (unwind-protect
                        (funcall callback (plist-get response :goals))
                      (nael--run-next-command buffer)))
                  :error-fn (lambda (_)
                              (unwind-protect (funcall callback nil)
                                (nael--run-next-command buffer)))
                  :timeout-fn (lambda ()
                                (unwind-protect (funcall callback nil)
                                  (nael--run-next-command buffer)))))
                (t
                 (let ((diagnostics
                        (with-current-buffer buffer
                          (seq-filter
                           (lambda (d)
                             (and (not (nael-eglot-diagnostic-silent-p d))
                                  (>= (plist-get (plist-get (plist-get d :range)
                                                            :start)
                                                 :line)
                                      line)))
                           nael-eglot-diagnostics))))
                   (unwind-protect
                       (if callback
                           (funcall callback diagnostics)
                         (nael--display-output
                          command (nael--format-output command diagnostics)))
                     (nael--run-next-command buffer))))))
             :error-fn (lambda (err)
                         (message "%s failed: %s" command
                                  (or (plist-get err :message) err))
                         (nael--run-next-command buffer))
             :timeout-fn (lambda ()
                           (message "%s timed out" command)
                           (nael--run-next-command buffer)))))))))

(defun nael--read-expression (prompt &optional default)
  "Read an expression with PROMPT, defaulting to the region or DEFAULT."
  (let ((default (if (use-region-p)
                     (buffer-substring-no-properties (region-beginning)
                                                     (region-end))
                   default)))
    (read-string (if default
                     (format "%s (default %s): " prompt default)
                   (concat prompt ": "))
                 nil 'nael-command-history default)))

;;;###autoload
(defun nael-eval (expression)
  "Evaluate EXPRESSION with #eval in the context of point."
  (interactive (list (nael--read-expression "#eval")))
  (nael-run-command (concat "#eval " expression)))

;;;###autoload
(defun nael-check (expression)
  "Show the type of EXPRESSION with #check in the context of point.
Default to the symbol at point.  With an active region, show the type of
the region's term instead, with the local variables in scope: see
`nael-type-of-region'.  So does the symbol at point if #check does not
know it, e.g. a variable bound by a match arm or a hypothesis."
  (interactive (list (unless (use-region-p)
                       (nael--read-expression "#check"
                                              (thing-at-point 'symbol t)))))
  (let ((bounds (bounds-of-thing-at-point 'symbol)))
    (cond
     ((not expression)
      (nael-type-of-region (region-beginning) (region-end)))
     ((and bounds (eglot-managed-p)
           (equal expression (buffer-substring-no-properties
                              (car bounds) (cdr bounds))))
      (let ((source (current-buffer))
            (command (concat "#check " expression)))
        (nael-run-command
         command
         (lambda (diagnostics)
           (let ((show (lambda ()
                         (nael--display-output
                          command (nael--format-output command diagnostics)))))
             (if (and (buffer-live-p source)
                      (seq-some (lambda (d)
                                  (string-match-p "\\`[Uu]nknown identifier"
                                                  (plist-get d :message)))
                                diagnostics))
                 (with-current-buffer source
                   (nael-type-of-region (car bounds) (cdr bounds) show))
               (funcall show)))))))
     (t (nael-run-command (concat "#check " expression))))))

(defun nael--tactic-start (pos)
  "Return the start of the tactic on the line of POS.
That is after its indentation, a focusing dot, `case … =>' and a match
arm's `| … =>'."
  (save-excursion
    (goto-char pos)
    (back-to-indentation)
    (while (looking-at (rx (or (seq (any "·.") (+ blank))
                               (seq (or (seq symbol-start (or "case" "next")
                                             symbol-end)
                                        "|")
                                    (*? not-newline) "=>" (* blank)))))
      (goto-char (match-end 0)))
    (min (point) pos)))

(defconst nael--probe-name "nael_check"
  "Name of the hypothesis by which `nael-type-of-region' learns a type.")

(defun nael--probe-type (goals &optional expected)
  "Return the type of the probe hypothesis in GOALS, plain goal strings.
Placeholders for implicit arguments that the term leaves open are
shown as ?_1, ?_2 and so on.  If EXPECTED and the type is only a
placeholder, e.g. for `.cons a b', whose type comes from where it
stands, return the goal's target, the type expected there."
  (seq-some
   (lambda (goal)
     (when (string-match (concat "^\\(?:[^ \t\n:]+ \\)*" nael--probe-name
                                 " : \\(.*\\(?:\n[ \t].*\\)*\\)")
                         goal)
       (let ((type (replace-regexp-in-string
                    "[ \t\n]+" " " (match-string 1 goal))))
         (when (and expected
                    (string-match-p "\\`\\?[^ ]*\\'" type)
                    (string-match "^⊢ \\(\\(?:.\\|\n\\)*\\)" goal))
           (setq type (replace-regexp-in-string
                       "[ \t\n]+" " " (match-string 1 goal))))
         (replace-regexp-in-string "?refine'_\\([0-9]+\\)" "?_\\1" type t))))
   goals))

;;;###autoload
(defun nael-type-of-region (beg end &optional fallback)
  "Show the type of the term between BEG and END, with its local variables.
Unlike the hover, which shows the type of the innermost name, this is
the type of the whole selection, e.g. of `Eq.trans h' applied to the
hypothesis `h'.  It works by elaborating the term where it stands in a
copy of the file, in the hidden scratch file, so the variables bound by
match arms, `fun' and the proof's hypotheses are in scope.  If that
fails, try it as a tactic at the start of the line, and then call
FALLBACK, by default #check."
  (interactive "r")
  (unless (and (derived-mode-p 'nael-mode) (eglot-managed-p))
    (user-error "Types of terms need Eglot; start it with M-x eglot"))
  (let* ((term (string-trim (replace-regexp-in-string
                             "[ \t\n]+" " "
                             (buffer-substring-no-properties beg end))))
         (source (current-buffer))
         (context (point))
         (scratch (nael--scratch-buffer))
         (show (lambda (type)
                 (message "%s" (nael-fontify-string
                                (format "%s : %s" term type)))))
         (fallback
          (or fallback
              (lambda ()
                (when (buffer-live-p source)
                  (with-current-buffer source
                    (save-excursion
                      (goto-char context)
                      (nael-run-command (concat "#check " term))))))))
         (tactic-job (nael--tactic-probe-job term beg show fallback)))
    (when (string-empty-p term)
      (user-error "The region is empty"))
    (deactivate-mark)
    (message "Typing %s…" term)
    (pcase-let ((`(,text . ,goal-pos) (nael--term-probe beg end term)))
      (nael--queue-job
       scratch
       (list term text 0
             (lambda (goals)
               (if-let* ((type (nael--probe-type goals t)))
                   (funcall show type)
                 (nael--queue-job scratch tactic-job)))
             goal-pos)))))

(defun nael--term-probe (beg end term)
  "Return (TEXT . POS) to type TERM, which is between BEG and END.
TEXT is the current declaration, and what precedes it, with the term
replaced by a tactic block that names its type, and POS where the
block's goals show it."
  (save-restriction
    (widen)
    (let* ((prefix (buffer-substring-no-properties (point-min) beg))
           (suffix (buffer-substring-no-properties
                    end (max end (save-excursion (goto-char end)
                                                 (nael--context-end)))))
           (head (format "(by refine' (have %s := (%s); ?_);"
                         nael--probe-name term)))
      (cons (concat prefix head " exact sorry)" suffix)
            (+ 1 (length prefix) (length head) 1)))))

(defun nael--tactic-probe-job (term pos show fallback)
  "Return the scratch job that types TERM as a tactic at the line of POS.
Call SHOW with the type, or FALLBACK if there is none."
  (let* ((start (nael--tactic-start pos))
         (prefix (save-restriction
                   (widen)
                   (buffer-substring-no-properties (point-min) start))))
    (list term
          (format "%srefine' (have %s := (%s); ?_)\n"
                  prefix nael--probe-name term)
          0
          (lambda (goals)
            (if-let* ((type (nael--probe-type goals)))
                (funcall show type)
              (funcall fallback)))
          t)))

;;;###autoload
(defun nael-reduce (expression)
  "Reduce EXPRESSION with #reduce in the context of point."
  (interactive (list (nael--read-expression "#reduce")))
  (nael-run-command (concat "#reduce " expression)))

;;;###autoload
(defun nael-print-axioms (name)
  "Show the axioms that the declaration NAME depends on.
Default to the declaration at point.  A proof that depends on
`sorryAx' is unfinished."
  (interactive (list (nael--read-expression "#print axioms"
                                            (nael-current-defun-name))))
  (nael-run-command (concat "#print axioms " name)))


;;;; Match arms:

(defconst nael--constructors-command
  "#eval show Lean.Elab.Command.CommandElabM Unit from do
  let n ← Lean.Elab.Command.liftCoreM <|
    Lean.realizeGlobalConstNoOverload (Lean.mkIdent (String.toName %S))
  let env ← Lean.getEnv
  let some (.inductInfo i) := env.find? n | Lean.logInfo m!\"nael_ctor_none\"
  for c in i.ctors do
    let some (.ctorInfo ci) := env.find? c | pure ()
    let names ← Lean.Elab.Command.liftTermElabM <|
      Lean.Meta.forallTelescope ci.type fun xs _ => do
        let mut out := #[]
        for x in xs.extract ci.numParams xs.size do
          let d ← x.fvarId!.getDecl
          if d.binderInfo.isExplicit then
            out := out.push d.userName.eraseMacroScopes.toString
        return out
    Lean.logInfo m!\"nael_ctor {c.getString!} {String.intercalate \" \" names.toList}\""
  "Command that lists the constructors of the inductive type named %S.
It logs \"nael_ctor NAME FIELD...\" for each, with the names of its
explicit fields, those that a pattern names.")

(defun nael--arm-line-p (column)
  "Return non-nil if this line is a match arm, `|' at COLUMN."
  (save-excursion
    (back-to-indentation)
    (and (= (current-column) column) (looking-at-p "|"))))

(defun nael--continuation-line-p (column)
  "Return non-nil if this line is blank or indented past COLUMN."
  (save-excursion
    (back-to-indentation)
    (or (eolp) (> (current-column) column))))

(defun nael--match-arms ()
  "Return the match arms at point as (COLUMN . ARMS), or nil.
Point is on an arm, starting with `|', or on the line before the arms,
such as `match x with' or a definition's signature.  ARMS are the
arms' (BEG END PATTERN), from the `|' to the end of the arm's last line."
  (save-excursion
    (back-to-indentation)
    (unless (looking-at-p "|")
      (forward-line 1)
      (while (and (not (eobp)) (looking-at-p "[ \t]*$"))
        (forward-line 1))
      (back-to-indentation))
    (when (and (looking-at-p "|") (not (nth 8 (syntax-ppss))))
      (let ((column (current-column))
            arms)
        ;; Up to the first arm.
        (beginning-of-line)
        (let ((first (point)))
          (while (and (zerop (forward-line -1))
                      (or (nael--arm-line-p column)
                          (nael--continuation-line-p column)))
            (when (nael--arm-line-p column)
              (setq first (point))))
          (goto-char first))
        ;; Each arm runs to its last line indented past COLUMN.
        (while (and (not (eobp)) (nael--arm-line-p column))
          (back-to-indentation)
          (let ((beg (point))
                (pattern (and (looking-at "|[ \t]*\\(.*?\\)[ \t]*=>")
                              (match-string-no-properties 1)))
                (end (line-end-position)))
            (forward-line 1)
            (while (and (not (eobp)) (not (nael--arm-line-p column))
                        (nael--continuation-line-p column))
              (unless (looking-at-p "[ \t]*$")
                (setq end (line-end-position)))
              (forward-line 1))
            (goto-char end)
            (forward-line 1)
            (while (and (not (eobp)) (looking-at-p "[ \t]*$"))
              (forward-line 1))
            (push (list beg end pattern) arms)))
        (cons column (nreverse arms))))))

(defun nael--split-patterns (pattern)
  "Split PATTERN, the patterns of an arm, at its top-level commas."
  (let ((depth 0) (start 0) parts)
    (dotimes (i (length pattern))
      (pcase (aref pattern i)
        ((or ?\( ?\[ ?\{ ?⟨) (cl-incf depth))
        ((or ?\) ?\] ?\} ?⟩) (cl-decf depth))
        (?, (when (zerop depth)
              (push (string-trim (substring pattern start i)) parts)
              (setq start (1+ i))))))
    (nreverse (cons (string-trim (substring pattern start)) parts))))

(defun nael--pattern-head (pattern)
  "Return the constructor's last name component that PATTERN starts with.
For example \"cons\" for \"(.cons a b)\" or \"List.cons a b\"."
  (when (string-match "\\`[(@ ]*\\.?\\([^ \t(),]+\\)" pattern)
    (car (last (split-string (match-string 1 pattern) "\\.")))))

(defun nael--match-arm-text (indent constructor fields extra)
  "Return the arm for CONSTRUCTOR with FIELDS, at column INDENT.
EXTRA is the number of further patterns, written as `_'."
  (let (names)
    (dolist (field fields)
      (let ((name field))
        (while (member name names)
          (setq name (concat name "'")))
        (push name names)))
    (concat (make-string indent ?\s) "| ."
            (string-join (cons constructor (nreverse names)) " ")
            (apply #'concat (make-list extra ", _"))
            " => sorry")))

(defun nael--constructors (type callback)
  "Call CALLBACK with the constructors of TYPE, in the context of point.
TYPE is the name of an inductive type.  The constructors are a list of
\(NAME FIELD...), or nil if TYPE is not an inductive type."
  (let* ((header (save-restriction
                   (widen)
                   (buffer-substring-no-properties
                    (point-min) (nael--context-end))))
         ;; The command needs Lean's API; a module's header comes first.
         (split (if (string-match "\\`\\(module[ \t]*\n\\)" header)
                    (match-end 0)
                  0))
         (prefix (concat (substring header 0 split) "import Lean\n"
                         (string-trim-right (substring header split))))
         (text (concat prefix "\n\n"
                       (format nael--constructors-command type) "\n"))
         (line (with-temp-buffer
                 (insert prefix "\n\n")
                 (1- (line-number-at-pos (point-max))))))
    (nael--queue-job
     (nael--scratch-buffer)
     (list (format "constructors of %s" type) text line
           (lambda (diagnostics)
             (funcall callback
                      (delq nil
                            (mapcar (lambda (d)
                                      (let ((m (plist-get d :message)))
                                        (when (string-prefix-p "nael_ctor " m)
                                          (cdr (split-string m)))))
                                    diagnostics))))))))

;;;###autoload
(defun nael-insert-match-arms ()
  "Insert an arm for each constructor that the match at point misses.
Point is on an arm of a `match' or a definition by pattern matching, or
on the line before the arms.  The type matched on is that of the first
arm's first pattern; each missing constructor gets an arm such as
\"| .cons head tail => sorry\", named after its fields, before an arm
that matches anything, or after the last arm.  Return nil if point is
not at match arms."
  (interactive)
  (when-let* ((found (nael--match-arms)))
    (unless (and (derived-mode-p 'nael-mode) (eglot-managed-p))
      (user-error "Match arms need Eglot; start it with M-x eglot"))
    (pcase-let* ((`(,column . ,arms) found)
                 (`(,first-beg ,_ ,first-pattern) (car arms))
                 (buffer (current-buffer))
                 (tick (buffer-chars-modified-tick))
                 (extra (1- (length (nael--split-patterns
                                     (or first-pattern ""))))))
      (message "Finding the type matched on…")
      (nael--request
       :$/lean/plainTermGoal
       (save-excursion
         (goto-char first-beg)
         (forward-char 1)
         (skip-chars-forward " \t(")
         (eglot--TextDocumentPositionParams))
       (lambda (result)
         (let* ((goal (plist-get result :goal))
                (target (and goal (car (last (split-string goal "⊢ ")))))
                (type (and target
                           (string-match "\\`[@(]*\\([^ \t\n()]+\\)" target)
                           (match-string 1 target))))
           (if (not type)
               (message "No type to match on here")
             (message "Finding the constructors of %s…" type)
             (nael--constructors
              type
              (lambda (constructors)
                (nael--insert-missing-arms buffer tick type constructors
                                           column arms extra))))))))
    t))

(defun nael--insert-missing-arms (buffer tick type constructors column arms extra)
  "Insert arms for the CONSTRUCTORS of TYPE that ARMS miss, in BUFFER.
Unless BUFFER changed since its modification TICK.  The arms start at
COLUMN and have EXTRA further patterns."
  (when (buffer-live-p buffer)
    (with-current-buffer buffer
      (let* ((names (mapcar #'car constructors))
             (heads (mapcar (lambda (arm)
                              (nael--pattern-head
                               (car (nael--split-patterns (or (nth 2 arm) "")))))
                            arms))
             (catch-all (seq-position heads nil
                                      (lambda (head _) (not (member head names)))))
             (missing (seq-remove (lambda (c) (member (car c) heads))
                                  constructors)))
        (cond
         ((/= tick (buffer-chars-modified-tick))
          (message "The buffer changed; no arms inserted"))
         ((null constructors)
          (message "%s is not an inductive type" type))
         ((null missing)
          (message "The arms cover every constructor of %s" type))
         (t
          (let ((text (mapconcat (lambda (c)
                                   (nael--match-arm-text column (car c) (cdr c) extra))
                                 missing "\n")))
            (save-excursion
              (if catch-all
                  (progn (goto-char (nth 0 (nth catch-all arms)))
                         (beginning-of-line)
                         (insert text "\n"))
                (goto-char (nth 1 (car (last arms))))
                (insert "\n" text))))
          (message "Inserted %d arm%s for %s" (length missing)
                   (if (= (length missing) 1) "" "s") type)))))))

;;;; Asynchronous requests:

;; Commands that ask the server or Loogle return at once and finish
;; when the answers arrive, so that Emacs never waits for a server that
;; is busy elaborating.  The rest of such a command runs from a timer,
;; where quitting works, so that you can quit its prompts with C-g.

(defcustom nael-request-timeout 60
  "Seconds to wait for the server's answer to a request of a command."
  :type 'number
  :group 'nael-commands)

(defun nael--continue (buffer function &rest args)
  "Call FUNCTION with ARGS in BUFFER soon, outside any process filter.
Report a `user-error' in the echo area, and do nothing if BUFFER is gone."
  (run-at-time 0 nil
               (lambda ()
                 (when (buffer-live-p buffer)
                   (with-current-buffer buffer
                     (condition-case err
                         (with-local-quit (apply function args))
                       (user-error (message "%s" (error-message-string err)))))))))

(defun nael--request (method params callback)
  "Send METHOD with PARAMS to the current buffer's server, asynchronously.
Call CALLBACK in the current buffer with the result, or with nil if the
request fails, which is reported, see `nael--continue'."
  (let ((buffer (current-buffer)))
    (jsonrpc-async-request
     (eglot-current-server) method params
     :timeout nael-request-timeout
     :success-fn (lambda (result) (nael--continue buffer callback result))
     :error-fn (lambda (err)
                 (message "Lean: %s failed: %s" method
                          (or (plist-get err :message) err))
                 (nael--continue buffer callback nil))
     :timeout-fn (lambda ()
                   (message "Lean: %s timed out" method)
                   (nael--continue buffer callback nil)))))

(defun nael--all (starters callback)
  "Run the asynchronous STARTERS and call CALLBACK with all their values.
Each starter is a function of one argument, a continuation, which it
calls with its value.  CALLBACK gets the values in the order of STARTERS."
  (if (null starters)
      (funcall callback nil)
    (let* ((values (make-vector (length starters) nil))
           (left (length starters)))
      (seq-do-indexed
       (lambda (start i)
         (funcall start (lambda (value)
                          (aset values i value)
                          (when (zerop (cl-decf left))
                            (funcall callback (append values nil))))))
       starters))))

(defun nael--unchanged-p (tick)
  "Signal a `user-error' unless the buffer's modification TICK is current."
  (unless (eql tick (buffer-chars-modified-tick))
    (user-error "The buffer changed meanwhile; try again")))

;;;; Suggestions:

;; Tactics such as exact?, apply?, simp? and rw? suggest what to write
;; instead ("Try this: exact Nat.add_comm a b").  The server offers each
;; suggestion as a code action, which these commands apply.

(defun nael--quickfixes (beg end callback)
  "Call CALLBACK with the quick fixes the server offers between BEG and END."
  (eglot--signal-textDocument/didChange)
  (nael--request :textDocument/codeAction
                 (list :textDocument (eglot--TextDocumentIdentifier)
                       :range (eglot-region-range beg end)
                       :context (list :diagnostics []))
                 (lambda (actions)
                   (funcall callback
                            (seq-filter (lambda (a)
                                          (equal (plist-get a :kind) "quickfix"))
                                        (append actions nil))))))

(defun nael--suggestion-title (action)
  "Return the title of ACTION without a \"Try this: \" prefix."
  (string-remove-prefix "Try this: " (plist-get action :title)))

;;;###autoload
(defun nael-apply-suggestion (&optional all)
  "Apply a suggestion of the server, such as one of \"Try this\".
Offer the quick fixes on the current line, or else in the current
declaration.  If there are several, choose one with completion.
With a prefix argument ALL, apply all suggestions of the buffer, see
`nael-apply-all-suggestions'."
  (interactive "P")
  (unless (and (derived-mode-p 'nael-mode) (eglot-managed-p))
    (user-error "Suggestions need Eglot; start it with M-x eglot"))
  (if all
      (nael-apply-all-suggestions)
    (nael--apply-suggestion-here)))

(defun nael--apply-suggestion-here ()
  "Apply a quick fix of the current line or else declaration."
  (let ((line-beg (line-beginning-position))
        (line-end (line-end-position))
        (defun-region (save-excursion
                        (let ((end (progn (nael-end-of-defun) (point)))
                              (beg (progn (nael-beginning-of-defun) (point))))
                          (cons beg end)))))
    (nael--quickfixes
     line-beg line-end
     (lambda (actions)
       (if actions
           (nael--apply-suggestion-among actions)
         (nael--quickfixes (car defun-region) (cdr defun-region)
                           #'nael--apply-suggestion-among))))))

(defun nael--apply-suggestion-among (actions)
  "Apply one of the code ACTIONS, chosen with completion if several."
  (let ((action
         (cond
          ((null actions) (user-error "No suggestions here"))
          ((null (cdr actions)) (car actions))
          (t (nael--choose "Apply suggestion: "
                           (mapcar (lambda (a) (cons (nael--suggestion-title a) a))
                                   actions))))))
    (eglot-execute (eglot-current-server) action)
    (message "Applied %s" (nael--suggestion-title action))))

(defun nael--edits-of (action)
  "Return the text edits of ACTION for the current buffer.
Each is a cons (RANGE . NEW-TEXT)."
  (let* ((edit (plist-get action :edit))
         (uri (eglot-path-to-uri buffer-file-name))
         edits)
    (seq-doseq (change (plist-get edit :documentChanges))
      (when (equal (plist-get (plist-get change :textDocument) :uri) uri)
        (seq-doseq (e (plist-get change :edits))
          (push (cons (plist-get e :range) (plist-get e :newText)) edits))))
    (nreverse edits)))

(defun nael-apply-edits (edits)
  "Apply EDITS, conses (RANGE . NEW-TEXT), to the current buffer.
RANGE is an LSP range.  Edits are applied from the end of the buffer, so
that the ranges of the others stay valid.  Return their number."
  (let ((regions (mapcar (lambda (e)
                           (cons (save-restriction
                                   (widen)
                                   (eglot-range-region (car e)))
                                 (cdr e)))
                         edits)))
    (with-undo-amalgamate
      (save-excursion
        (save-restriction
          (widen)
          (dolist (r (sort regions (lambda (a b) (> (caar a) (caar b)))))
            (goto-char (caar r))
            (delete-region (caar r) (cdar r))
            (insert (cdr r))))))
    (length regions)))

;;;###autoload
(defun nael-apply-all-suggestions ()
  "Apply every \"Try this\" suggestion in the buffer that has one choice.
For example, replace each `simp?' by the `simp only' it suggests.
Suggestions with several choices (\"Try these\") are left alone."
  (interactive)
  (unless (and (derived-mode-p 'nael-mode) (eglot-managed-p))
    (user-error "Suggestions need Eglot; start it with M-x eglot"))
  (let ((tick (buffer-chars-modified-tick))
        (regions (seq-keep (lambda (d)
                             (and (string-prefix-p "Try this:" (plist-get d :message))
                                  (nael-eglot-diagnostic-region d)))
                           nael-eglot-diagnostics)))
    (if (null regions)
        (message "No suggestions to apply")
      (message "Asking Lean for %d suggestion%s…" (length regions)
               (if (cdr regions) "s" ""))
      (nael--all
       (mapcar (lambda (r)
                 (lambda (k)
                   (nael--quickfixes
                    (car r) (cdr r)
                    (lambda (actions)
                      (let ((tries (seq-filter
                                    (lambda (a)
                                      (string-prefix-p "Try this" (plist-get a :title)))
                                    actions)))
                        (funcall k (and (= (length tries) 1)
                                        (nael--edits-of (car tries)))))))))
               regions)
       (lambda (edit-lists)
         (nael--unchanged-p tick)
         (let ((edits (apply #'append edit-lists)))
           (cond
            ((null edits) (message "No suggestions to apply"))
            ((yes-or-no-p (format "Apply %d suggestion%s? " (length edits)
                                  (if (cdr edits) "s" "")))
             (nael--unchanged-p tick)
             (message "Applied %d suggestion%s" (nael-apply-edits edits)
                      (if (cdr edits) "s" ""))))))))))

;;;; #guard_msgs:

;; `#guard_msgs' checks that the messages of a command match the doc
;; comment above it, which makes it the usual way to test Lean code.
;; When the output changes, the server offers a quick fix that rewrites
;; the doc comment; C-c C-s applies it for one command, and
;; `nael-update-all-guard-msgs' for all of them.

(defconst nael--guard-msgs-failure-rx
  (rx string-start (* (not (any "\n"))) "Docstring on `#guard_msgs` does not match")
  "Regexp for the error of a failing `#guard_msgs'.")

(defun nael-guard-msgs-failure-p (diagnostic)
  "Return non-nil if DIAGNOSTIC reports a failing `#guard_msgs'."
  (and (eql (plist-get diagnostic :severity) 1)
       (string-match-p nael--guard-msgs-failure-rx
                       (plist-get diagnostic :message))))

(defun nael--resolve-action (action callback)
  "Call CALLBACK with ACTION and its edit, resolving it if needed."
  (if (or (plist-get action :edit) (not (plist-get action :data)))
      (funcall callback action)
    (nael--request :codeAction/resolve action callback)))

;;;###autoload
(defun nael-update-all-guard-msgs ()
  "Update the doc comments of all failing `#guard_msgs' in the buffer.
Each doc comment is replaced by the messages that its command now
produces, as one undoable change.  Check the result: this accepts the
current output as correct."
  (interactive)
  (unless (and (derived-mode-p 'nael-mode) (eglot-managed-p))
    (user-error "Updating #guard_msgs needs Eglot; start it with M-x eglot"))
  (let ((tick (buffer-chars-modified-tick))
        (failures (seq-filter #'nael-guard-msgs-failure-p
                              nael-eglot-diagnostics)))
    (if (null failures)
        (message "All #guard_msgs pass")
      (nael--all
       (mapcar
        (lambda (d)
          (lambda (k)
            (pcase-let ((`(,beg . ,end) (nael-eglot-diagnostic-region d)))
              (nael--quickfixes
               beg end
               (lambda (actions)
                 (if-let* ((action (seq-find
                                    (lambda (a)
                                      (string-prefix-p "Update #guard_msgs"
                                                       (plist-get a :title)))
                                    actions)))
                     (nael--resolve-action
                      action (lambda (resolved)
                               (funcall k (and resolved (nael--edits-of resolved)))))
                   (funcall k nil)))))))
        failures)
       (lambda (edit-lists)
         (nael--unchanged-p tick)
         (let ((edits (apply #'append edit-lists)))
           (cond
            ((null edits) (message "The server offered no updates"))
            ((yes-or-no-p (format "Replace the expected output of %d #guard_msgs? "
                                  (length edits)))
             (nael--unchanged-p tick)
             (message "Updated %d #guard_msgs" (nael-apply-edits edits))))))))))

;;;; Imports:

(defconst nael--unknown-identifier-rx
  (rx (or (seq (any "Uu") "nknown " (or "identifier" "constant") " ")
          "The identifier "
          "The environment does not contain ")
      (any "`'‘") (group (+ (not (any "`'’\n")))) (any "`'’"))
  "Regexp for an error about an unknown identifier, which is group 1.
This includes field notation such as `e.fold' when no imported module
declares the field, as Lean then names the missing declaration.")

(defconst nael--import-rx
  (rx line-start
      (group (* (or "public" "private" "meta") (+ (any " \t"))) "import")
      (+ (any " \t")) (? "all" (+ (any " \t")))
      (group (+ (not (any " \t\n")))))
  "Regexp for an import command.  Group 1 is the keyword with modifiers,
group 2 the module.")

(defun nael-unknown-identifiers (&optional beg end)
  "Return the unknown identifiers diagnosed between BEG and END.
Each is a list (NAME BEG END), sorted by position.  BEG and END default
to the whole buffer."
  (let (result)
    (dolist (d (flymake-diagnostics (or beg (point-min)) (or end (point-max))))
      (let ((text (flymake-diagnostic-text d)))
        (when (string-match nael--unknown-identifier-rx text)
          (push (list (match-string 1 text)
                      (flymake-diagnostic-beg d) (flymake-diagnostic-end d))
                result))))
    (sort result (lambda (a b) (< (nth 1 a) (nth 1 b))))))

(defun nael--import-title-parts (action)
  "Return (NAME . MODULE) of an \"Import NAME from MODULE\" ACTION, or nil."
  (let ((title (plist-get action :title))
        (case-fold-search nil))
    (when (string-match "\\`Import \\([^ ]+\\) from \\([^ ]+\\)\\'" title)
      (cons (match-string 1 title) (match-string 2 title)))))

(defun nael-name-matches-p (name candidate)
  "Return non-nil if CANDIDATE may be what the identifier NAME refers to.
That is, if one of them equals the other or ends with it after a dot,
as when namespaces are open."
  (or (equal name candidate)
      (string-suffix-p (concat "." candidate) name)
      (string-suffix-p (concat "." name) candidate)))

(defun nael--choose (prompt table)
  "Choose with PROMPT among TABLE, an alist of (LABEL . VALUE), in order."
  (cdr (assoc (completing-read
               prompt
               (lambda (string pred action)
                 (if (eq action 'metadata)
                     '(metadata (display-sort-function . identity))
                   (complete-with-action action table string pred)))
               nil t)
              table)))

(defun nael-module-of-file (file)
  "Return the name of the Lean module in FILE, or nil.
FILE is in the current project, in a Lake package or in Lean's sources."
  (let ((file (file-truename file))
        (root (nael-project-root))
        (case-fold-search nil))
    (when (string-suffix-p ".lean" file)
      (when-let* ((relative
                   (cond
                    ((string-match "/\\.lake/packages/[^/]+/\\(.+\\)\\.lean\\'" file)
                     (match-string 1 file))
                    ((string-match "/src/lean/\\(.+\\)\\.lean\\'" file)
                     (match-string 1 file))
                    ((and root
                          (string-prefix-p
                           (file-name-as-directory (file-truename root)) file))
                     (file-name-sans-extension
                      (file-relative-name file (file-truename root)))))))
        (string-replace "/" "." relative)))))

(defun nael-imports ()
  "Return the modules that the current buffer imports."
  (save-excursion
    (save-restriction
      (widen)
      (goto-char (point-min))
      (let ((case-fold-search nil) modules)
        (while (re-search-forward nael--import-rx nil t)
          (push (match-string-no-properties 2) modules))
        (nreverse modules)))))

(defun nael-insert-import (module)
  "Insert an import of MODULE after the imports of the current buffer.
Return non-nil if it was not imported yet."
  (unless (member module (nael-imports))
    (save-excursion
      (save-restriction
        (widen)
        (goto-char (point-min))
        (let ((case-fold-search nil)
              (keyword "import")
              (after nil))
          ;; The header: comments, `module', `prelude' and imports.
          (while (progn
                   (skip-chars-forward " \t\n")
                   (cond
                    ((looking-at-p "/-[-!]") nil)
                    ((looking-at nael--import-rx)
                     (setq keyword (match-string-no-properties 1))
                     (forward-line 1)
                     (setq after (point)))
                    ((looking-at-p "\\(?:module\\|prelude\\)\\_>")
                     (forward-line 1)
                     (setq after (point)))
                    ((looking-at-p "--\\|/-") (forward-comment 1)))))
          (if after
              (progn (goto-char after)
                     (insert keyword " " module "\n"))
            (beginning-of-line)
            (insert keyword " " module "\n\n")))))
    t))

(defun nael--symbol-modules (name callback)
  "Call CALLBACK with the declarations matching NAME in the server's index.
They are an alist of (FULL-NAME . MODULE), see `nael-name-matches-p'."
  (nael--request
   :workspace/symbol (list :query name)
   (lambda (symbols)
     (let (result)
       (seq-doseq (symbol symbols)
         (let* ((full (plist-get symbol :name))
                (uri (plist-get (plist-get symbol :location) :uri))
                (module (and uri (nael-module-of-file (eglot-uri-to-path uri)))))
           (when (and module (nael-name-matches-p name full)
                      (not (string-prefix-p "Init." module))
                      (not (equal module "Init")))
             (cl-pushnew (cons full module) result :test #'equal))))
       (funcall callback (nreverse result))))))

(defun nael--loogle-modules (name callback)
  "Call CALLBACK with the alist of (FULL-NAME . MODULE) that Loogle finds.
Search for the declaration NAME, and else for its last component."
  (require 'nael-loogle)
  (let ((buffer (current-buffer))
        (queries (list name (format "%S" (car (last (split-string name "\\.")))))))
    (cl-labels
        ((next ()
           (if (null queries)
               (nael--continue buffer callback nil)
             (nael-loogle--request
              (pop queries)
              (lambda (response)
                (let (result)
                  (seq-doseq (hit (plist-get response :hits))
                    (let ((full (plist-get hit :name)))
                      (when (nael-name-matches-p name full)
                        (cl-pushnew (cons full (plist-get hit :module)) result
                                    :test #'equal))))
                  (if result
                      (nael--continue buffer callback (nreverse result))
                    (next))))))))
      (next))))

(defun nael--import-for-name (name)
  "Insert an import for the declaration NAME, found by the server or Loogle."
  (nael--symbol-modules
   name
   (lambda (local)
     (if local
         (nael--import-chosen name local t)
       (message "Asking Loogle for %s…" name)
       (nael--loogle-modules
        name (lambda (found) (nael--import-chosen name found nil)))))))

(defun nael--import-chosen (name found local)
  "Import one of the modules in FOUND that declare NAME.
FOUND is an alist of (FULL-NAME . MODULE).  LOCAL is non-nil if the
server's index found them, nil if Loogle did."
  (let ((choice (cond
                 ((null found)
                  (user-error "No declaration named %s found" name))
                 ((null (cdr found)) (car found))
                 (t (nael--choose
                     (format "Import %s from: " name)
                     (mapcar (lambda (c)
                               (cons (format "%s  (%s)" (cdr c) (car c)) c))
                             found))))))
    (if (nael-insert-import (cdr choice))
        (message "Imported %s for %s%s" (cdr choice) (car choice)
                 (if local "" " (found by Loogle)"))
      (message "%s is already imported; %s may need its namespace or `open'"
               (cdr choice) (car choice)))))

;;;###autoload
(defun nael-add-import (&optional name)
  "Import the module that declares the unknown identifier at point.
Use the identifier that the server reports as unknown on the current
line.  Apply Lean's own quick fix if exactly one of its suggestions
matches the identifier; otherwise choose among them.  If Lean suggests
nothing, look the identifier up in the server's index and then with
Loogle.  With a prefix argument, read NAME, the declaration to import."
  (interactive
   (list (and current-prefix-arg
              (read-string "Import declaration: " (thing-at-point 'symbol t)))))
  (unless (and (derived-mode-p 'nael-mode) (eglot-managed-p))
    (user-error "Adding imports needs Eglot; start it with M-x eglot"))
  (if name
      (nael--import-for-name name)
    (let* ((unknown (nael-unknown-identifiers (line-beginning-position)
                                              (line-end-position)))
           (here (or (seq-find (lambda (u) (<= (nth 1 u) (point) (nth 2 u)))
                               unknown)
                     (car unknown))))
      (if (not here)
          (if-let* ((symbol (thing-at-point 'symbol t)))
              (nael--import-for-name symbol)
            (user-error "No unknown identifier here"))
        (pcase-let ((`(,ident ,beg ,end) here))
          (nael--quickfixes
           beg end
           (lambda (quickfixes)
             (let* ((actions (seq-filter #'nael--import-title-parts quickfixes))
                    (exact (seq-filter
                            (lambda (a)
                              (nael-name-matches-p
                               ident (car (nael--import-title-parts a))))
                            actions)))
               (if (null actions)
                   (nael--import-for-name ident)
                 (let ((action
                        (if (and exact (null (cdr exact)))
                            (car exact)
                          (nael--choose
                           (format "Import for %s: " ident)
                           (mapcar (lambda (a)
                                     (pcase-let ((`(,n . ,m) (nael--import-title-parts a)))
                                       (cons (format "%s  (%s)" m n) a)))
                                   (append exact (seq-difference actions exact)))))))
                   (eglot-execute (eglot-current-server) action)
                   (message "%s" (plist-get action :title))))))))))))

;;;###autoload
(defun nael-add-all-imports ()
  "Import the modules of all unambiguous unknown identifiers in the buffer.
This applies Lean's quick fix \"Import all unambiguous unknown
identifiers\", and imports the module of each missing field, such as
`e.fold', that a single module of the project or its dependencies
declares."
  (interactive)
  (unless (and (derived-mode-p 'nael-mode) (eglot-managed-p))
    (user-error "Adding imports needs Eglot; start it with M-x eglot"))
  (let* ((unknown (or (nael-unknown-identifiers)
                      (user-error "No unknown identifiers")))
         ;; Lean has no quick fix for fields, e.g. `e.fold'.
         (fields (seq-filter (lambda (u)
                               (string-match-p "does not contain"
                                               (or (nael--diagnostic-text-at (nth 1 u))
                                                   "")))
                             unknown)))
    (nael--all
     (list
      (lambda (k)
        (nael--all (mapcar (lambda (u)
                             (lambda (k2) (nael--quickfixes (nth 1 u) (nth 2 u) k2)))
                           unknown)
                   (lambda (lists)
                     (funcall k (seq-find (lambda (a)
                                            (string-prefix-p "Import all "
                                                             (plist-get a :title)))
                                          (apply #'append lists))))))
      (lambda (k)
        (nael--all (mapcar (lambda (u)
                             (lambda (k2)
                               (nael--symbol-modules
                                (car u)
                                (lambda (found)
                                  (let ((exact (seq-filter
                                                (lambda (c) (equal (car c) (car u)))
                                                found)))
                                    (funcall k2 (and exact (null (cdr exact))
                                                     (cdar exact))))))))
                           fields)
                   (lambda (modules) (funcall k (delete-dups (delq nil modules)))))))
     (lambda (results)
       (pcase-let* ((`(,action ,modules) results)
                    (added (seq-filter #'nael-insert-import modules)))
         (when action
           (eglot-execute (eglot-current-server) action))
         (if (or action added)
             (message "Imported the modules of all unambiguous unknown identifiers%s"
                      (if added (format " (%s)" (string-join added ", ")) ""))
           (user-error "Lean has no imports for the %d unknown identifier(s)"
                       (length unknown))))))))

(defun nael--diagnostic-text-at (pos)
  "Return the text of the first diagnostic starting at POS, or nil."
  (seq-some (lambda (d) (and (= (flymake-diagnostic-beg d) pos)
                             (flymake-diagnostic-text d)))
            (flymake-diagnostics pos)))

;;;; Documentation:

(defun nael--hover-string (hover)
  "Return the markup of the HOVER response as one string."
  (let ((contents (plist-get hover :contents)))
    (cond ((stringp contents) contents)
          ((vectorp contents)
           (mapconcat (lambda (c) (if (stringp c) c (or (plist-get c :value) "")))
                      contents "\n"))
          (t (or (plist-get contents :value) "")))))

(defun nael-hover-declaration (hover)
  "Return (NAME . MODULE) of the declaration described by HOVER.
NAME is the full name from the signature, MODULE the module from the
\"import\" line that the server adds, or nil."
  (let ((text (nael--hover-string hover))
        (case-fold-search nil))
    ;; The name ends before its universe parameters `.{u, v}'.
    (when (string-match "```lean\n\\([^ \n{]+\\)" text)
      (let ((name (string-remove-suffix "." (match-string 1 text))))
        (cons name
              (and (string-match "^\\*import \\([^* \n]+\\)\\*" text)
                   (match-string 1 text)))))))

(defun nael-docs-url (module &optional name)
  "Return the URL of the documentation of MODULE, at NAME if non-nil."
  (require 'nael-loogle)
  (concat nael-loogle-docs-url
          (string-replace "." "/" module) ".html"
          (if name (concat "#" name) "")))

(defun nael--library-file-p (file)
  "Return non-nil if FILE belongs to a dependency or to Lean itself."
  (let ((case-fold-search nil))
    (string-match-p "/\\.lake/packages/\\|/src/lean/" (file-truename file))))

(defun nael--browse (url)
  "Open URL and tell so."
  (browse-url url)
  (message "Opened %s" url))

(defvar url-http-response-status)
(declare-function xml-substitute-special "xml" (string))

(defvar nael--tactic-names nil
  "Cache of the documented tactics, (URL . NAMES).
URL is that of the page of tactics, NAMES a hash table of the names you
type, such as \"simp\" or \"exact?\".")

(defun nael-tactic-docs-url (&optional name)
  "Return the URL of the documentation of tactics, at the tactic NAME."
  (require 'nael-loogle)
  (concat nael-loogle-docs-url "tactics.html"
          (if name (concat "#" (url-hexify-string (concat "userName-" name))) "")))

(defun nael--parse-tactic-names ()
  "Return a hash table of the tactic names on the page in this buffer."
  (require 'xml)
  (let ((names (make-hash-table :test #'equal)))
    (goto-char (point-min))
    (while (re-search-forward "id=\"userName-\\([^\"]+\\)\"" nil t)
      (puthash (xml-substitute-special
                (decode-coding-string (match-string-no-properties 1) 'utf-8))
               t names))
    names))

(defun nael--tactic-names (callback)
  "Call CALLBACK with a hash table of the documented tactics, or nil.
Fetch the page of tactics of the documentation once per session."
  (require 'nael-loogle)
  (let ((url (nael-tactic-docs-url)))
    (if (equal (car nael--tactic-names) url)
        (funcall callback (cdr nael--tactic-names))
      (let ((buffer (current-buffer)))
        (message "Fetching the list of tactics…")
        (nael-loogle--retrieve
         url
         (lambda ()
           (if (and (boundp 'url-http-response-status)
                    (eql url-http-response-status 200))
               (nael--parse-tactic-names)
             (list :error "No list of tactics")))
         (lambda (names)
           (if (hash-table-p names)
               (progn (setq nael--tactic-names (cons url names))
                      (nael--continue buffer callback names))
             (message "Could not fetch %s: %s" url (plist-get names :error))
             (nael--continue buffer callback nil))))))))

(defun nael--tactic-word-at-point ()
  "Return the word at point as a tactic might be named, e.g. simp_all?."
  (save-excursion
    (skip-chars-backward "[:alnum:]_'?!")
    (when (looking-at "[[:alpha:]_][[:alnum:]_'?!]*")
      (match-string-no-properties 0))))

(defun nael--documented-tactic (word names)
  "Return the tactic in NAMES that WORD names, or nil.
Try WORD without its trailing ? and !, as in `simp?!', too."
  (when (and word names)
    (let ((candidate word) found)
      (while (and (not found) (not (string-empty-p candidate)))
        (if (gethash candidate names)
            (setq found candidate)
          (setq candidate (if (string-match-p "[?!]\\'" candidate)
                              (substring candidate 0 -1)
                            ""))))
      found)))

(defun nael--browse-docs-by-name (name)
  "Open the documentation of the declaration or tactic NAME.
Look declarations up with Loogle."
  (message "Looking up %s…" name)
  (nael--all
   (list (lambda (k) (nael--loogle-modules name k))
         (lambda (k) (nael--tactic-names k)))
   (lambda (results)
     (pcase-let* ((`(,found ,names) results)
                  (tactic (and (not (string-search "." name))
                               (gethash name (or names (make-hash-table)))
                               name))
                  (exact (or (seq-filter (lambda (c) (equal (car c) name)) found)
                             found))
                  (choices (append
                            (and tactic
                                 (list (cons (format "%s  (tactic)" tactic)
                                             (nael-tactic-docs-url tactic))))
                            (mapcar (lambda (c)
                                      (cons (format "%s  (%s)" (car c) (cdr c))
                                            (nael-docs-url (cdr c) (car c))))
                                    exact))))
       (cond
        ((null choices)
         (user-error "Neither Loogle nor the list of tactics knows %s" name))
        ((null (cdr choices)) (nael--browse (cdar choices)))
        (t (nael--browse (nael--choose "Documentation of: " choices))))))))

;;;###autoload
(defun nael-browse-docs (&optional name)
  "Open the online documentation of the declaration or tactic at point.
On an import, open the documentation of the imported module.  The
documentation is that of Mathlib, which includes Lean's core library,
Batteries and Mathlib's other dependencies; see `nael-loogle-docs-url'.
Tactics such as `simp' or `rfl' are documented on its page of tactics.
With a prefix argument, read NAME, a declaration to look up with Loogle
or a tactic."
  (interactive
   (list (and current-prefix-arg
              (read-string "Documentation of declaration or tactic: "
                           (thing-at-point 'symbol t)))))
  (cond
   (name (nael--browse-docs-by-name name))
   ((save-excursion
      (beginning-of-line)
      (looking-at nael--import-rx))
    (nael--browse (nael-docs-url (match-string-no-properties 2))))
   (t
    (unless (and (derived-mode-p 'nael-mode) (eglot-managed-p))
      (user-error "Looking up declarations needs Eglot; start it with M-x eglot"))
    (eglot--signal-textDocument/didChange)
    (let ((params (eglot--TextDocumentPositionParams))
          (word (nael--tactic-word-at-point))
          (symbol (thing-at-point 'symbol t)))
      (nael--all
       (list (lambda (k) (nael--request :textDocument/hover params k))
             (lambda (k) (nael--request :textDocument/definition params k)))
       (lambda (results)
         (pcase-let ((`(,hover ,definition) results))
           (nael--browse-docs-for hover definition word symbol))))))))

(defun nael--browse-docs-by-symbol (symbol)
  "Open the documentation of SYMBOL, the name at point, found by name.
For when the server knows nothing at point, e.g. in a part of the file
that it could not elaborate."
  (if (and symbol (string-match-p "\\`[[:alpha:]_«]" symbol))
      (nael--browse-docs-by-name (string-trim-right symbol "\\."))
    (user-error "No declaration or tactic at point")))

(defun nael--browse-docs-for (hover definition word &optional symbol)
  "Open the documentation for the server's HOVER and DEFINITION at point.
WORD is the word at point, which may name a tactic.  If the server
knows nothing, look SYMBOL, the name at point, up by name."
  (let* ((declaration (and hover (nael-hover-declaration hover)))
         (location (if (vectorp definition)
                       (and (> (length definition) 0) (aref definition 0))
                     definition))
         (uri (or (plist-get location :targetUri) (plist-get location :uri)))
         (file (and uri (eglot-uri-to-path uri))))
    (cond
     ((not (and declaration file))
      (if (and hover word)
          ;; Tactics have documentation but no declaration.
          (nael--tactic-names
           (lambda (names)
             (if-let* ((tactic (nael--documented-tactic word names)))
                 (nael--browse (nael-tactic-docs-url tactic))
               (nael--browse-docs-by-symbol symbol))))
        (nael--browse-docs-by-symbol symbol)))
     ((not (nael--library-file-p file))
      (user-error "%s is not from a library, so it has no online documentation; %s visits it"
                  (car declaration)
                  (substitute-command-keys "\\[xref-find-definitions]")))
     (t
      (let ((module (or (cdr declaration) (nael-module-of-file file)
                        (user-error "Cannot tell the module of %s"
                                    (car declaration)))))
        (nael--browse (nael-docs-url module (car declaration))))))))

;;;; Names of declarations in files:

(defconst nael--scope-rx
  (concat "^[ \t]*\\(?:noncomputable[ \t]+\\)?\\_<\\(namespace\\|section\\|end\\)\\_>"
          "\\(?:[ \t]+\\(" nael--name-rx "\\)\\)?")
  "Regexp matching `namespace', `section' or `end' and, in group 2, a name.")

(defun nael-namespaces-at (pos)
  "Return the components of the namespace open at POS, outermost first."
  (save-excursion
    (save-restriction
      (widen)
      (goto-char (point-min))
      (let ((case-fold-search nil)
            stack)
        ;; Each element is (KIND . COMPONENTS).
        (while (re-search-forward nael--scope-rx pos t)
          (unless (save-excursion (nth 8 (syntax-ppss (match-beginning 1))))
            (let ((kind (match-string-no-properties 1))
                  (name (match-string-no-properties 2)))
              (if (equal kind "end")
                  ;; `end A.B' closes `namespace A.B'; a bare `end' one scope.
                  (pop stack)
                (push (cons kind (and (equal kind "namespace") name
                                      (split-string name "\\." t)))
                      stack)))))
        (apply #'append (mapcar #'cdr (reverse stack)))))))

(defun nael-full-name-at (pos)
  "Return the full name of the declaration whose name is at POS.
That is the name with the namespaces open at POS.  A constructor or
field, which is not at the start of its declaration, is qualified by
the name of its declaration."
  (save-excursion
    (goto-char pos)
    (skip-syntax-backward "w_")
    (when (looking-at nael--name-rx)
      (let* ((name (match-string-no-properties 0))
             (start (point))
             (declaration
              (save-excursion
                (beginning-of-line)
                (and (not (and (re-search-forward nael--declaration-name-rx
                                                  (line-end-position) t)
                               (= (match-beginning 1) start)))
                     (ignore-errors (nael-current-defun-name))))))
        (if (string-prefix-p "_root_." name)
            (string-remove-prefix "_root_." name)
          (string-join
           (append (nael-namespaces-at start)
                   (and declaration (not (equal declaration name))
                        (split-string (string-remove-prefix "_root_." declaration)
                                      "\\." t))
                   (list name))
           "."))))))

(defun nael-full-name-in-file (file range)
  "Return the full name of the declaration at the LSP RANGE in FILE.
Use the buffer visiting FILE, if any."
  (if-let* ((buffer (find-buffer-visiting file)))
      (with-current-buffer buffer
        (nael-full-name-at (car (eglot-range-region range))))
    (with-temp-buffer
      (insert-file-contents file)
      (set-syntax-table nael-mode-syntax-table)
      (setq-local syntax-propertize-function nael--syntax-propertize-function)
      (setq-local comment-start "-- ")
      (setq-local comment-start-skip "--+[ \t]*")
      (nael-full-name-at (car (eglot-range-region range))))))

(defun nael-browse-docs-at-location (file range)
  "Open the online documentation of the declaration at RANGE in FILE.
RANGE is an LSP range, e.g. the selection range of a definition."
  (let ((name (or (nael-full-name-in-file file range)
                  (user-error "No declaration at %s" (file-name-nondirectory file)))))
    (unless (nael--library-file-p file)
      (user-error "%s is not from a library, so it has no online documentation; visit its definition instead"
                  name))
    (nael--browse (nael-docs-url (or (nael-module-of-file file)
                                     (user-error "Cannot tell the module of %s" name))
                                 name))))

(provide 'nael-commands)

;;; nael-commands.el ends here
