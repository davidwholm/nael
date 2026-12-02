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
(declare-function nael-loogle--request-sync "nael-loogle" (query))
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
  "Return a one-line summary of MESSAGE."
  (let* ((message (if (string-match-p "\\`Try th\\(?:is\\|ese\\):" message)
                      ;; Put the suggestions on the line of their header.
                      (replace-regexp-in-string "[ \t\n]+" " " message)
                    message))
         (lines (split-string (string-trim message) "\n"))
         (first (car lines)))
    (truncate-string-to-width
     (if (cdr lines) (concat first " …") first)
     nael-inline-max-width nil nil "…")))

(defun nael-inline-update (&optional buffer)
  "Redisplay the inline messages of BUFFER (default: current buffer)."
  (with-current-buffer (or buffer (current-buffer))
    (mapc #'delete-overlay nael-inline--overlays)
    (setq nael-inline--overlays nil)
    (when (and nael-inline-messages (derived-mode-p 'nael-mode))
      (let ((lines (make-hash-table)))
        (save-restriction
          (widen)
          (dolist (d nael-eglot-diagnostics)
            (when (and (memq (plist-get d :severity) nael-inline-severities)
                       (not (nael-eglot-diagnostic-silent-p d)))
              (let ((eol (save-excursion
                           (goto-char (car (nael-eglot-diagnostic-region d)))
                           (line-end-position))))
                (push (nael-inline--summary (plist-get d :message))
                      (gethash eol lines)))))
          (maphash
           (lambda (eol messages)
             (let ((ov (make-overlay eol eol nil t nil)))
               (overlay-put ov 'nael-inline t)
               (overlay-put ov 'after-string
                            (concat (propertize " " 'cursor t)
                                    (propertize
                                     (concat " ⇒ " (string-join (nreverse messages)
                                                                " │ "))
                                     'face 'nael-inline-message)))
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
  "Hash commands waiting for the scratch buffer, as (COMMAND TEXT LINE CALLBACK).")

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
    (with-current-buffer buffer
      (unless (eglot-managed-p)
        (error "Eglot does not manage the scratch file %s" buffer-file-name))
      (setq nael--command-queue
            (append nael--command-queue (list (list command text line callback))))
      (if nael--command-running
          (message "Queued %s" command)
        (nael--run-next-command buffer)))))

(defun nael--run-next-command (buffer)
  "Run the next queued hash command in the scratch BUFFER, if any."
  (when (buffer-live-p buffer)
    (with-current-buffer buffer
      (setq nael--command-running nil)
      (when-let* ((job (pop nael--command-queue)))
        (pcase-let ((`(,command ,text ,line ,callback) job))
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
               (when (buffer-live-p buffer)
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
                     (nael--run-next-command buffer)))))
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
Default to the region or the symbol at point."
  (interactive (list (nael--read-expression "#check"
                                            (thing-at-point 'symbol t))))
  (nael-run-command (concat "#check " expression)))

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


;;;; Suggestions:

;; Tactics such as exact?, apply?, simp? and rw? suggest what to write
;; instead ("Try this: exact Nat.add_comm a b").  The server offers each
;; suggestion as a code action, which these commands apply.

(defun nael--quickfixes (beg end)
  "Return the quick fixes that the server offers between BEG and END."
  (eglot--signal-textDocument/didChange)
  (let ((actions (jsonrpc-request
                  (eglot-current-server) :textDocument/codeAction
                  (list :textDocument (eglot--TextDocumentIdentifier)
                        :range (eglot-region-range beg end)
                        :context (list :diagnostics [])))))
    (seq-filter (lambda (a) (equal (plist-get a :kind) "quickfix"))
                (append actions nil))))

(defun nael--suggestion-title (action)
  "Return the title of ACTION without a \"Try this: \" prefix."
  (string-remove-prefix "Try this: " (plist-get action :title)))

;;;###autoload
(defun nael-apply-suggestion ()
  "Apply a suggestion of the server, such as one of \"Try this\".
Offer the quick fixes on the current line, or else in the current
declaration.  If there are several, choose one with completion."
  (interactive)
  (unless (and (derived-mode-p 'nael-mode) (eglot-managed-p))
    (user-error "Suggestions need Eglot; start it with M-x eglot"))
  (let* ((actions (or (nael--quickfixes (line-beginning-position)
                                        (line-end-position))
                      (save-excursion
                        (let ((end (progn (nael-end-of-defun) (point)))
                              (beg (progn (nael-beginning-of-defun) (point))))
                          (nael--quickfixes beg end)))))
         (action (cond
                  ((null actions) (user-error "No suggestions here"))
                  ((null (cdr actions)) (car actions))
                  (t (let* ((table (mapcar (lambda (a)
                                             (cons (nael--suggestion-title a) a))
                                           actions))
                            (choice (completing-read
                                     "Apply suggestion: "
                                     (lambda (string pred action)
                                       (if (eq action 'metadata)
                                           '(metadata (display-sort-function
                                                       . identity))
                                         (complete-with-action
                                          action table string pred)))
                                     nil t)))
                       (cdr (assoc choice table)))))))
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
  (let (edits)
    (dolist (d nael-eglot-diagnostics)
      (when (string-prefix-p "Try this:" (plist-get d :message))
        (pcase-let* ((`(,beg . ,end) (nael-eglot-diagnostic-region d))
                     (actions (seq-filter
                               (lambda (a)
                                 (string-prefix-p "Try this"
                                                  (plist-get a :title)))
                               (nael--quickfixes beg end))))
          (when (= (length actions) 1)
            (setq edits (append (nael--edits-of (car actions)) edits))))))
    (cond
     ((null edits) (message "No suggestions to apply"))
     ((yes-or-no-p (format "Apply %d suggestion%s? " (length edits)
                           (if (cdr edits) "s" "")))
      (message "Applied %d suggestion%s" (nael-apply-edits edits)
               (if (cdr edits) "s" ""))))))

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

(defun nael--resolve-action (action)
  "Return ACTION with its edit, resolving it with the server if needed."
  (if (or (plist-get action :edit) (not (plist-get action :data)))
      action
    (jsonrpc-request (eglot-current-server) :codeAction/resolve action)))

;;;###autoload
(defun nael-update-all-guard-msgs ()
  "Update the doc comments of all failing `#guard_msgs' in the buffer.
Each doc comment is replaced by the messages that its command now
produces, as one undoable change.  Check the result: this accepts the
current output as correct."
  (interactive)
  (unless (and (derived-mode-p 'nael-mode) (eglot-managed-p))
    (user-error "Updating #guard_msgs needs Eglot; start it with M-x eglot"))
  (let ((failures (seq-filter #'nael-guard-msgs-failure-p
                              nael-eglot-diagnostics))
        edits)
    (dolist (d failures)
      (pcase-let ((`(,beg . ,end) (nael-eglot-diagnostic-region d)))
        (when-let* ((action (seq-find
                             (lambda (a)
                               (string-prefix-p "Update #guard_msgs"
                                                (plist-get a :title)))
                             (nael--quickfixes beg end))))
          (setq edits (append (nael--edits-of (nael--resolve-action action))
                              edits)))))
    (cond
     ((null failures) (message "All #guard_msgs pass"))
     ((null edits) (message "The server offered no updates"))
     ((yes-or-no-p (format "Replace the expected output of %d #guard_msgs? "
                           (length edits)))
      (message "Updated %d #guard_msgs" (nael-apply-edits edits))))))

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

(defun nael--symbol-modules (name)
  "Return the alist of (FULL-NAME . MODULE) of declarations matching NAME.
Ask the server's index of declarations, see `nael-name-matches-p'."
  (let ((symbols (jsonrpc-request (eglot-current-server) :workspace/symbol
                                  (list :query name)))
        result)
    (seq-doseq (symbol symbols)
      (let* ((full (plist-get symbol :name))
             (uri (plist-get (plist-get symbol :location) :uri))
             (module (and uri (nael-module-of-file (eglot-uri-to-path uri)))))
        (when (and module (nael-name-matches-p name full)
                   (not (string-prefix-p "Init." module))
                   (not (equal module "Init")))
          (cl-pushnew (cons full module) result :test #'equal))))
    (nreverse result)))

(defun nael--loogle-modules (name)
  "Return the alist of (FULL-NAME . MODULE) for NAME found by Loogle."
  (require 'nael-loogle)
  (let ((last (car (last (split-string name "\\."))))
        result)
    (dolist (query (list name (format "%S" last)))
      (unless result
        (let ((response (nael-loogle--request-sync query)))
          (seq-doseq (hit (plist-get response :hits))
            (let ((full (plist-get hit :name)))
              (when (nael-name-matches-p name full)
                (cl-pushnew (cons full (plist-get hit :module)) result
                            :test #'equal)))))))
    (nreverse result)))

(defun nael--import-for-name (name)
  "Insert an import for the declaration NAME, found by the server or Loogle."
  (let* ((local (nael--symbol-modules name))
         (found (or local
                    (progn (message "Asking Loogle for %s..." name)
                           (nael--loogle-modules name))))
         (choice (cond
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
        (pcase-let* ((`(,ident ,beg ,end) here)
                     (actions (seq-filter #'nael--import-title-parts
                                          (nael--quickfixes beg end)))
                     (exact (seq-filter
                             (lambda (a)
                               (nael-name-matches-p
                                ident (car (nael--import-title-parts a))))
                             actions)))
          (cond
           ((null actions) (nael--import-for-name ident))
           (t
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
              (message "%s" (plist-get action :title))))))))))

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
         (action (seq-some
                  (lambda (u)
                    (seq-find (lambda (a)
                                (string-prefix-p "Import all "
                                                 (plist-get a :title)))
                              (nael--quickfixes (nth 1 u) (nth 2 u))))
                  unknown))
         ;; Lean has no quick fix for fields, e.g. `e.fold'.
         (modules (delete-dups
                   (seq-keep
                    (lambda (u)
                      (and (string-match-p "does not contain"
                                           (or (nael--diagnostic-text-at (nth 1 u))
                                               ""))
                           (let ((found (seq-filter
                                         (lambda (c) (equal (car c) (car u)))
                                         (nael--symbol-modules (car u)))))
                             (and found (null (cdr found)) (cdar found)))))
                    unknown)))
         (added (seq-filter #'nael-insert-import modules)))
    (when action
      (eglot-execute (eglot-current-server) action))
    (cond
     ((or action added)
      (message "Imported the modules of all unambiguous unknown identifiers%s"
               (if added (format " (%s)" (string-join added ", ")) "")))
     (t (user-error "Lean has no imports for the %d unknown identifier(s)"
                    (length unknown))))))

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

(defun nael--browse-docs-by-name (name)
  "Open the documentation of the declaration NAME, found with Loogle."
  (let* ((found (or (nael--loogle-modules name)
                    (user-error "Loogle knows no declaration named %s" name)))
         (exact (or (seq-filter (lambda (c) (equal (car c) name)) found) found))
         (choice (if (null (cdr exact))
                     (car exact)
                   (nael--choose (format "Documentation of: ")
                                 (mapcar (lambda (c)
                                           (cons (format "%s  (%s)" (car c) (cdr c)) c))
                                         exact)))))
    (nael--browse (nael-docs-url (cdr choice) (car choice)))))

;;;###autoload
(defun nael-browse-docs (&optional name)
  "Open the online documentation of the declaration at point.
On an import, open the documentation of the imported module.  The
documentation is that of Mathlib, which includes Lean's core library,
Batteries and Mathlib's other dependencies; see `nael-loogle-docs-url'.
With a prefix argument, read NAME, a declaration to look up with Loogle."
  (interactive
   (list (and current-prefix-arg
              (read-string "Documentation of declaration: "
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
    (let* ((server (eglot-current-server))
           (params (eglot--TextDocumentPositionParams))
           (declaration (nael-hover-declaration
                         (jsonrpc-request server :textDocument/hover params)))
           (definition (jsonrpc-request server :textDocument/definition params))
           (location (if (vectorp definition)
                         (and (> (length definition) 0) (aref definition 0))
                       definition))
           (uri (or (plist-get location :targetUri) (plist-get location :uri)))
           (file (and uri (eglot-uri-to-path uri))))
      (cond
       ((not (and declaration file))
        (user-error "No declaration at point"))
       ((not (nael--library-file-p file))
        (user-error "%s is not from a library, so it has no online documentation; %s visits it"
                    (car declaration)
                    (substitute-command-keys "\\[xref-find-definitions]")))
       (t
        (let ((module (or (cdr declaration) (nael-module-of-file file)
                          (user-error "Cannot tell the module of %s"
                                      (car declaration)))))
          (nael--browse (nael-docs-url module (car declaration))))))))))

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
