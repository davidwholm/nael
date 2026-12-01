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
                         (>= (plist-get (plist-get (plist-get d :range) :start)
                                        :line)
                             line))
                       nael-eglot-diagnostics))))
               (if callback
                   (funcall callback diagnostics)
                 (nael--display-output
                  command (nael--format-output command diagnostics))))))
         :error-fn (lambda (err)
                     (message "%s failed: %s" command
                              (or (plist-get err :message) err)))
         :timeout-fn (lambda ()
                       (message "%s timed out" command)))))))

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

(provide 'nael-commands)

;;; nael-commands.el ends here
