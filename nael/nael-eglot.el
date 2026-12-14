;;; nael-eglot.el --- Eglot for Nael  -*- lexical-binding: t; -*-

;; Copyright © 2024 Free Software Foundation, Inc.
;; Copyright © 2025 Mekeor Melire

;; SPDX-License-Identifier: GPL-3.0-only

;; This is licensed under GNU General Public License (version 3 only),
;; see LICENSE.GPL3.

;;; Commentary:

;; This file teaches Eglot about the Lean language server:
;;
;; - It registers the server program: `lake serve' inside a Lake
;;   project, `lean --server' otherwise.
;; - It shows the server's file progress in the fringe and mode line
;;   (`$/lean/fileProgress').
;; - It tells you when imports are out of date (`$/lean/staleDependency'),
;;   and `nael-eglot-restart-file' rebuilds and reloads them.
;; - It shows the goals and the expected type at point through ElDoc
;;   (`$/lean/plainGoal' and `$/lean/plainTermGoal').
;; - It enables Lean's semantic tokens, including `leanSorryLike'.
;;
;; `nael-mode' loads this file as soon as Eglot is loaded.

;;; Code:

(require 'cl-lib)
(require 'eglot)
(require 'jsonrpc)
(require 'nael)

(declare-function eglot--TextDocumentPositionParams "eglot" ())
(declare-function eglot--signal-textDocument/didOpen "eglot" ())
(declare-function eglot-semantic-tokens-mode "eglot" (&optional arg))
(declare-function eglot--signal-textDocument/didClose "eglot" ())

(defgroup nael-eglot nil
  "`eglot' and `eldoc' configured for `nael-mode'."
  :group 'nael
  :group 'eglot
  :link '(emacs-library-link :tag "Source Lisp File" "nael-eglot.el")
  :prefix "nael-eglot-")

;;;; Server:

(defclass nael-eglot-server (eglot-lsp-server) ()
  :documentation "The Lean language server.")

(defcustom nael-eglot-server-command nil
  "Command that starts the Lean language server.
If nil, use \"lake serve\" when the project has a Lake file and
\"lean --server\" otherwise.  Otherwise, a list of the program and its
arguments."
  :type '(choice (const :tag "Automatic" nil)
                 (repeat :tag "Program and arguments" string))
  :group 'nael-eglot)

(defcustom nael-eglot-edit-delay 200
  "Milliseconds the server waits after an edit before elaborating."
  :type 'natnum
  :group 'nael-eglot)

(defun nael-eglot--lake-project-p (dir)
  "Return non-nil if DIR contains a Lake file."
  (or (file-exists-p (expand-file-name "lakefile.lean" dir))
      (file-exists-p (expand-file-name "lakefile.toml" dir))))

(defun nael-eglot-contact (&optional _interactive project)
  "Return the Eglot contact for the Lean server of PROJECT."
  (let ((root (if project (project-root project) default-directory)))
    (cons 'nael-eglot-server
          (or nael-eglot-server-command
              (if (nael-eglot--lake-project-p root)
                  (list nael-lake-program "serve")
                (list nael-lean-program "--server"))))))

(defcustom nael-eglot-interactive-messages t
  "Whether the Lean server sends interactive messages.
If non-nil, the infoview shows messages whose terms you can inspect
and whose traces you can expand, like VS Code.  The plain messages
then show traces as \"(trace)\", for Flymake and inline messages.
Takes effect when the server starts."
  :type 'boolean
  :group 'nael-eglot)

(cl-defmethod eglot-initialization-options ((_server nael-eglot-server))
  "Return the initialization options for the Lean server."
  (list :editDelay nael-eglot-edit-delay
        :hasWidgets (if nael-eglot-interactive-messages t :json-false)))

(cl-defmethod eglot-client-capabilities :around ((_server nael-eglot-server))
  "Add Lean's extensions to the client capabilities, like VS Code.
With `silentDiagnosticSupport', the server sends silent diagnostics,
such as \"Goals accomplished\", for `nael-eglot-goal-decorations'."
  (append (cl-call-next-method)
          (list :lean (list :silentDiagnosticSupport t))))

(setq eglot-server-programs
      (cons (cons '(nael-mode :language-id "lean4") #'nael-eglot-contact)
            (seq-remove (lambda (entry)
                          (let ((modes (car entry)))
                            (or (eq modes 'nael-mode)
                                (and (consp modes)
                                     (or (eq (car modes) 'nael-mode)
                                         (memq 'nael-mode modes))))))
                        eglot-server-programs)))

;;;; File progress:

(defcustom nael-eglot-show-progress t
  "Whether to show the server's processing progress in the fringe."
  :type 'boolean
  :group 'nael-eglot)

(defcustom nael-eglot-progress-delay 0.2
  "Seconds to wait before redrawing progress after a notification.
Notifications arrive in bursts; redrawing is coalesced."
  :type 'number
  :group 'nael-eglot)

(defface nael-eglot-progress
  '((((class color) (background light)) :background "orange")
    (((class color) (background dark)) :background "navajo white")
    (t :inverse-video t))
  "Face of the fringe next to lines that are still being processed."
  :group 'nael-eglot)

(defface nael-eglot-progress-fatal
  '((((class color)) :background "red")
    (t :inverse-video t))
  "Face of the fringe next to lines where processing stopped with an error."
  :group 'nael-eglot)

(when (fboundp 'define-fringe-bitmap)
  (define-fringe-bitmap 'nael-eglot-progress-bitmap (vector) 16 8))

(defvar-local nael-eglot--progress nil
  "List of processing regions, as sent by the server.")

(defvar-local nael-eglot--progress-timer nil
  "Timer that redraws the progress overlays.")

(defvar-local nael-eglot--progress-overlays nil
  "Overlays showing the processing progress.")

(defvar-local nael-eglot--progress-percent nil
  "Percentage of the buffer processed, or nil when done.")

(defun nael-eglot--progress-redisplay (buffer)
  "Redraw progress overlays in BUFFER."
  (when (buffer-live-p buffer)
    (with-current-buffer buffer
      (setq nael-eglot--progress-timer nil)
      (mapc #'delete-overlay nael-eglot--progress-overlays)
      (setq nael-eglot--progress-overlays nil
            nael-eglot--progress-percent nil)
      (when (eglot-managed-p)
        (save-restriction
          (widen)
          (let ((first nil))
            (seq-doseq (item nael-eglot--progress)
              (pcase-let* ((`(,beg . ,end)
                            (eglot-range-region (plist-get item :range)))
                           (fatal (eql (plist-get item :kind) 2)))
                (setq first (if first (min first beg) beg))
                (when nael-eglot-show-progress
                  (let ((ov (make-overlay beg (max end (1+ beg)) nil t nil)))
                    (overlay-put ov 'nael-eglot-progress t)
                    (overlay-put ov 'line-prefix
                                 (propertize
                                  " " 'display
                                  `(left-fringe nael-eglot-progress-bitmap
                                                ,(if fatal
                                                     'nael-eglot-progress-fatal
                                                   'nael-eglot-progress))))
                    (overlay-put ov 'help-echo
                                 (if fatal
                                     "Lean: processing stopped"
                                   "Lean: processing…"))
                    (push ov nael-eglot--progress-overlays)))))
            (when first
              (setq nael-eglot--progress-percent
                    (floor (* 100 (- first (point-min)))
                           (max 1 (- (point-max) (point-min)))))))))
      (force-mode-line-update))))

(cl-defmethod eglot-handle-notification
  ((_server nael-eglot-server) (_method (eql $/lean/fileProgress))
   &key textDocument processing &allow-other-keys)
  "Handle `$/lean/fileProgress' with TEXTDOCUMENT and PROCESSING."
  (when-let* ((uri (plist-get textDocument :uri))
              (buffer (find-buffer-visiting (eglot-uri-to-path uri))))
    (with-current-buffer buffer
      (setq nael-eglot--progress processing)
      (unless (timerp nael-eglot--progress-timer)
        (setq nael-eglot--progress-timer
              (run-at-time nael-eglot-progress-delay nil
                           #'nael-eglot--progress-redisplay buffer))))))

;;;; Goals in the mode line:

(defcustom nael-eglot-mode-line-goals t
  "Whether the mode line shows the number of goals at point.
It shows \"2 goals\" in a tactic proof, \"no goals\" where the proof
is complete, and nothing outside tactic proofs."
  :type 'boolean
  :group 'nael-eglot)

(defcustom nael-eglot-mode-line-goals-delay 0.6
  "Seconds of idle time before the goal count in the mode line updates.
ElDoc's requests for the goals at point update it too."
  :type 'number
  :group 'nael-eglot)

(defvar-local nael-eglot--goals 'none
  "The goals at point as last reported: a list of strings, or `none'.
`none' means that point is not in a tactic proof.")

(defvar-local nael-eglot--goals-for nil
  "The key, see `nael-eglot--goals-key', that `nael-eglot--goals' is for.")

(defvar nael-eglot--goals-timer nil
  "Idle timer that updates the goal count in the mode line.")

(defun nael-eglot--goals-key ()
  "Return the position and version of the buffer that goals depend on."
  (cons (point) (buffer-chars-modified-tick)))

(defun nael-eglot--record-goals (buffer key response)
  "Record the RESPONSE to `$/lean/plainGoal' for KEY in BUFFER.
Ignore it if point moved or the buffer changed since the request."
  (when (buffer-live-p buffer)
    (with-current-buffer buffer
      (when (equal key (nael-eglot--goals-key))
        (setq nael-eglot--goals-for key
              nael-eglot--goals (if response
                                    (append (plist-get response :goals) nil)
                                  'none))
        (force-mode-line-update)))))

(defconst nael-eglot--parse-error-rx "\\`\\(?:unexpected\\|expected\\) "
  "Regexp matching the messages of Lean's parse errors.")

(defun nael-eglot-unparsed-line-p (&optional pos)
  "Return non-nil if the server reports a parse error on the line of POS.
Also if it reports one after the line with only whitespace in between.
POS defaults to point."
  (save-restriction
    (widen)
    (let* ((pos (or pos (point)))
           (bol (save-excursion (goto-char pos) (line-beginning-position)))
           ;; At the end of the file, Lean reports a missing term
           ;; where the next line starts.
           (eol (save-excursion (goto-char pos) (end-of-line)
                                (skip-chars-forward " \t\n")
                                (point))))
      (seq-some (lambda (d)
                  (and (eql (plist-get d :severity) 1)
                       (string-match-p nael-eglot--parse-error-rx
                                       (plist-get d :message))
                       (<= bol (car (nael-eglot-diagnostic-region d)) eol)))
                nael-eglot-diagnostics))))

(defun nael-eglot-goal-position (&optional pos)
  "Return where to ask for the goals at POS, which defaults to point.
That is POS, unless its line does not parse yet, as while typing
`exact ': Lean then fills in what is missing and reports the goals
after the line as solved, so ask at the start of the tactic, for the
goals it should solve."
  (let ((pos (or pos (point))))
    (if (not (nael-eglot-unparsed-line-p pos))
        pos
      (save-excursion
        (goto-char pos)
        (back-to-indentation)
        (when (looking-at "[·.][ \t]+")
          (goto-char (match-end 0)))
        (min pos (point))))))

(defun nael-eglot--update-goals (buffer)
  "Ask for the goals at point in BUFFER, unless they are known."
  (setq nael-eglot--goals-timer nil)
  (when (buffer-live-p buffer)
    (with-current-buffer buffer
      (let ((key (nael-eglot--goals-key)))
        (unless (equal key nael-eglot--goals-for)
          (nael-eglot-request-at
           buffer (nael-eglot-goal-position) :$/lean/plainGoal
           (lambda (response)
             (nael-eglot--record-goals buffer key response))))))))

(defun nael-eglot--schedule-goals ()
  "Update the goal count in the mode line once Emacs is idle.
For the buffer-local `post-command-hook'."
  (when (and nael-eglot-mode-line-goals
             (not (equal (nael-eglot--goals-key) nael-eglot--goals-for)))
    (when nael-eglot--goals-timer
      (cancel-timer nael-eglot--goals-timer))
    (setq nael-eglot--goals-timer
          (run-with-idle-timer nael-eglot-mode-line-goals-delay nil
                               #'nael-eglot--update-goals (current-buffer)))))

(defun nael-eglot--toggle-infoview-from-mode-line (event)
  "Toggle the infoview for the buffer whose mode line was clicked in EVENT."
  (interactive "e")
  (with-selected-window (posn-window (event-start event))
    (nael-infoview)))

(defvar nael-eglot--goals-map
  (let ((map (make-sparse-keymap)))
    (define-key map [mode-line mouse-1]
                #'nael-eglot--toggle-infoview-from-mode-line)
    map)
  "Keymap of the goal count in the mode line.")

(defun nael-eglot--goals-mode-line ()
  "Return the goal count at point for the mode line, or nil."
  (when (and nael-eglot-mode-line-goals (listp nael-eglot--goals))
    (let* ((goals nael-eglot--goals)
           (n (length goals))
           (text (string-join goals "\n\n")))
      (propertize
       (cond ((zerop n) " no goals")
             ((= n 1) " 1 goal")
             (t (format " %d goals" n)))
       'face (if (zerop n) 'success nil)
       'mouse-face 'mode-line-highlight
       'help-echo (concat (if (> (length text) 2000)
                              (concat (substring text 0 2000) "…")
                            text)
                          (if goals "\n\n" "")
                          "mouse-1: toggle the infoview")
       'local-map nael-eglot--goals-map))))

;;;; Stale dependencies and restarting:

(defcustom nael-eglot-restart-on-stale-dependency nil
  "Whether to restart files automatically when their imports are outdated.
The server reports imports as out of date when an imported file was
changed and saved, or rebuilt.  If nil, the mode line shows ↻imports,
which you click to restart; or restart with `nael-restart-file'.  If t,
restart such files as soon as they are displayed in a window.

Restarting rebuilds the outdated imports, which may take long."
  :type '(choice (const :tag "Show in the mode line" nil)
                 (const :tag "Restart automatically" t))
  :group 'nael-eglot)

(defconst nael-eglot--outdated-imports-rx
  "\\`Imports are out of date"
  "Regexp for the server's message that the imports of a file are outdated.")

(defvar-local nael-eglot--outdated nil
  "Non-nil if the server reported that the file's imports are outdated.")

(defvar-local nael-eglot--last-restart nil
  "Time of the last automatic restart of the file, to avoid loops.")

(defun nael-eglot--reset-semantic-tokens ()
  "Start the semantic tokens of the current buffer afresh.
Reopening a document drops the changes that Eglot has not sent yet,
without the signal that a waiting request for semantic tokens needs:
that request would wait forever, and the highlighting not follow
edits anymore.  The old tokens are also of the closed document."
  (when (bound-and-true-p eglot-semantic-tokens-mode)
    (eglot-semantic-tokens-mode 1)))

(defun nael-eglot-restart-file ()
  "Restart the Lean server's worker for the current file.
The server rebuilds out-of-date imports and processes the file anew.
Use this after changing a file that the current file imports."
  (interactive)
  (unless (eglot-managed-p)
    (user-error "Eglot does not manage this buffer; start it with M-x eglot"))
  (eglot--signal-textDocument/didClose)
  (eglot--signal-textDocument/didOpen)
  (nael-eglot--reset-semantic-tokens)
  (setq nael-eglot--progress nil)
  (nael-eglot--set-outdated (current-buffer) nil)
  (nael-eglot--progress-redisplay (current-buffer))
  (message "Restarting Lean for %s…" (buffer-name)))

(defun nael-eglot--restart-outdated (buffer)
  "Restart BUFFER automatically if its imports are still outdated."
  (when (buffer-live-p buffer)
    (with-current-buffer buffer
      (remove-hook 'window-buffer-change-functions
                   #'nael-eglot--restart-when-shown t)
      (when (and nael-eglot--outdated
                 (eglot-managed-p)
                 ;; Don't loop if restarting doesn't help.
                 (not (and nael-eglot--last-restart
                           (< (float-time (time-since nael-eglot--last-restart))
                              10))))
        (setq nael-eglot--last-restart (current-time))
        (nael-eglot-restart-file)))))

(defun nael-eglot--restart-when-shown (_window)
  "Restart the current buffer, now displayed, if its imports are outdated.
For the buffer-local `window-buffer-change-functions'."
  (nael-eglot--restart-outdated (current-buffer)))

(defun nael-eglot--set-outdated (buffer outdated)
  "Record whether the imports of BUFFER are OUTDATED, and act on it."
  (with-current-buffer buffer
    (let ((new (and outdated (not nael-eglot--outdated))))
      (setq nael-eglot--outdated outdated)
      (force-mode-line-update)
      (cond
       ((not outdated)
        (remove-hook 'window-buffer-change-functions
                     #'nael-eglot--restart-when-shown t))
       ((not new))
       ((not nael-eglot-restart-on-stale-dependency)
        (when (get-buffer-window buffer 'visible)
          (message "The imports of %s are out of date; restart it with %s"
                   (buffer-name)
                   (substitute-command-keys
                    "\\<nael-mode-map>\\[nael-restart-file]"))))
       ((get-buffer-window buffer t)
        ;; Not from within the notification handler.
        (run-at-time 0 nil #'nael-eglot--restart-outdated buffer))
       (t
        (add-hook 'window-buffer-change-functions
                  #'nael-eglot--restart-when-shown nil t))))))

(defun nael-eglot--restart-from-mode-line (event)
  "Restart the file whose mode line was clicked in EVENT."
  (interactive "e")
  (with-selected-window (posn-window (event-start event))
    (nael-eglot-restart-file)))

(defvar nael-eglot--outdated-map
  (let ((map (make-sparse-keymap)))
    (define-key map [mode-line mouse-1] #'nael-eglot--restart-from-mode-line)
    map)
  "Keymap of the mode line indicator of outdated imports.")

;;;; Quiet sorries:

(defcustom nael-eglot-quiet-sorries nil
  "Whether warnings about declarations that use `sorry' stay in the background.
The `sorry' itself is highlighted already.  If non-nil, Flymake shows
its warning about the declaration with a dim mark in the fringe instead
of an underline, sorts it after real warnings, and the mode line does
not count it.  `nael-list-problems' lists all sorries of the project."
  :type 'boolean
  :group 'nael-eglot)

;; A Flymake diagnostic type for these warnings: a note without face.
(put 'nael-sorry 'flymake-category 'flymake-note)
(put 'nael-sorry 'face nil)
(put 'nael-sorry 'flymake-bitmap '(exclamation-mark shadow))
(put 'nael-sorry 'flymake-type-name "sorry")

(defun nael-eglot--quiet-sorry (diagnostic)
  "Give Flymake's DIAGNOSTIC the type `nael-sorry' if it is about `sorry'.
For `:filter-return' advice on `eglot--flymake-make-diag'."
  (when (and nael-eglot-quiet-sorries
             (derived-mode-p 'nael-mode)
             (nael-eglot-sorry-warning-p
              (alist-get 'eglot-lsp-diag (flymake-diagnostic-data diagnostic))))
    ;; Keep Eglot's overlay control, e.g. its keymap for code actions.
    (unless (get 'nael-sorry 'flymake-overlay-control)
      (when-let* ((control (flymake--lookup-type-property
                            (flymake-diagnostic-type diagnostic)
                            'flymake-overlay-control)))
        (put 'nael-sorry 'flymake-overlay-control control)))
    (setf (flymake--diag-type diagnostic) 'nael-sorry))
  diagnostic)

(advice-add 'eglot--flymake-make-diag :filter-return #'nael-eglot--quiet-sorry)

(defcustom nael-eglot-compact-mode-line t
  "Whether Lean buffers show one compact indicator in the mode line.
If non-nil, the indicator of `nael-eglot-mode-line' also counts the
errors and warnings, and the indicators of Eglot and Flymake are hidden
in Lean buffers.  This takes effect when Eglot starts managing a buffer."
  :type 'boolean
  :group 'nael-eglot)

(defconst nael-eglot--sorry-warning-rx "declaration uses [`'‘]sorry"
  "Regexp for the server's warning about a declaration with `sorry'.")

(defun nael-eglot-sorry-warning-p (diagnostic)
  "Return non-nil if DIAGNOSTIC warns about a declaration using `sorry'."
  (and (eql (plist-get diagnostic :severity) 2)
       (stringp (plist-get diagnostic :message))
       (string-match-p nael-eglot--sorry-warning-rx
                       (plist-get diagnostic :message))))

(defvar nael-eglot--problems-map
  (let ((map (make-sparse-keymap)))
    (define-key map [mode-line mouse-1] #'nael-eglot--show-diagnostics-from-mode-line)
    map)
  "Keymap of the error and warning counts in the mode line.")

(defun nael-eglot--show-diagnostics-from-mode-line (event)
  "List the diagnostics of the buffer whose mode line was clicked in EVENT."
  (interactive "e")
  (with-selected-window (posn-window (event-start event))
    (flymake-show-buffer-diagnostics)))

(defun nael-eglot--problems-mode-line ()
  "Return the counts of errors and warnings for the mode line, or nil.
Warnings about `sorry' are not counted when `nael-eglot-quiet-sorries'."
  (let ((errors 0) (warnings 0))
    (dolist (d nael-eglot-diagnostics)
      (unless (nael-eglot-diagnostic-silent-p d)
        (pcase (plist-get d :severity)
          (1 (cl-incf errors))
          (2 (unless (and nael-eglot-quiet-sorries
                          (nael-eglot-sorry-warning-p d))
               (cl-incf warnings))))))
    (unless (and (zerop errors) (zerop warnings))
      (propertize
       (concat (if (zerop errors) ""
                 (propertize (format " ✗%d" errors) 'face 'error))
               (if (zerop warnings) ""
                 (propertize (format " ⚠%d" warnings) 'face 'warning)))
       'mouse-face 'mode-line-highlight
       'help-echo (format "%d error%s, %d warning%s; mouse-1: list them"
                          errors (if (= errors 1) "" "s")
                          warnings (if (= warnings 1) "" "s"))
       'local-map nael-eglot--problems-map))))

(defun nael-eglot-mode-line ()
  "Return the mode line indicator of the Lean server's progress.
It also shows the number of goals at point, whether the imports of the
file are out of date and, with `nael-eglot-compact-mode-line', the
numbers of errors and warnings."
  (concat
   (when nael-eglot--progress-percent
     (propertize (format " ⧗%d%%" nael-eglot--progress-percent)
                 'face 'mode-line-emphasis
                 'help-echo "Lean is processing this file"))
   (nael-eglot--goals-mode-line)
   (when nael-eglot--outdated
     (propertize " ↻imports"
                 'face 'warning
                 'mouse-face 'mode-line-highlight
                 'help-echo "Imports are out of date; mouse-1: restart the file"
                 'local-map nael-eglot--outdated-map))
   (when nael-eglot-compact-mode-line
     (nael-eglot--problems-mode-line))))

(defun nael-eglot--compact-mode-line (on)
  "Hide the mode line indicators of Eglot and Flymake if ON, else show them."
  (if on
      (progn
        (setq-local mode-line-misc-info
                    (seq-remove (lambda (entry)
                                  (and (consp entry)
                                       (eq (car entry) 'eglot--managed-mode)))
                                (default-value 'mode-line-misc-info)))
        (setq-local flymake-mode-line-format nil))
    (kill-local-variable 'mode-line-misc-info)
    (kill-local-variable 'flymake-mode-line-format)))

(cl-defmethod eglot-handle-notification
  ((_server nael-eglot-server) (_method (eql $/lean/staleDependency))
   &rest _)
  "Ignore `$/lean/staleDependency'.
The server also reports outdated imports as a diagnostic of each
affected file, which `nael-eglot--set-outdated' handles."
  nil)

;;;; Diagnostics:

;; Eglot hands diagnostics to Flymake, which drops Lean's extensions
;; (`fullRange', `isSilent', `leanTags').  Keep the raw diagnostics too,
;; for the infoview and for inline messages.

(defvar-local nael-eglot-diagnostics nil
  "The Lean server's latest diagnostics for this buffer.
A list of LSP Diagnostic plists.")

(defvar nael-eglot-diagnostics-functions nil
  "Abnormal hook run after the diagnostics of a buffer changed.
Each function is called with the buffer as argument.")

(defun nael-eglot--describe-traces (message)
  "Return MESSAGE with the placeholders for traces described.
With `nael-eglot-interactive-messages', the server replaces each trace
in plain messages by \"(trace)\"; the infoview shows them in full."
  (if (not (string-search "(trace)" message))
      message
    (let* ((count 0)
           (rest (replace-regexp-in-string
                  "(trace)" (lambda (_) (cl-incf count) "") message t t)))
      (concat (string-trim rest)
              (if (string-blank-p rest) "" "\n")
              (format "%d trace message%s; expand %s in the infoview (C-c C-i)"
                      count (if (= count 1) "" "s")
                      (if (= count 1) "it" "them"))))))

(defun nael-eglot--clean-message (message)
  "Return the plain MESSAGE cleaned up for Flymake and inline display."
  (nael-eglot--describe-traces
   ;; The links of suggestions only work in the infoview.
   (string-replace
    "use the \"Restart File\" command in your editor"
    (substitute-command-keys
     "restart the file with \\<nael-mode-map>\\[nael-restart-file]")
    (string-replace "[apply] " "" message))))

(cl-defmethod eglot-handle-notification :before
  ((_server nael-eglot-server) (_method (eql textDocument/publishDiagnostics))
   &key diagnostics &allow-other-keys)
  "Clean up the plain messages of DIAGNOSTICS, for Flymake.
Describe placeholders of traces and remove links of suggestions."
  (seq-doseq (d diagnostics)
    (let ((message (plist-get d :message)))
      (when (stringp message)
        (plist-put d :message (nael-eglot--clean-message message))))))

(defvar nael-eglot--published nil
  "All diagnostics of the notification being handled, or nil.
Including the silent ones, which Flymake does not get.")

(cl-defmethod eglot-handle-notification :around
  ((server nael-eglot-server) (method (eql textDocument/publishDiagnostics))
   &rest args &key diagnostics &allow-other-keys)
  "Keep silent DIAGNOSTICS from Flymake, but not from Nael.
SERVER, METHOD and ARGS are as for `eglot-handle-notification'."
  (if (not (seq-some #'nael-eglot-diagnostic-silent-p diagnostics))
      (cl-call-next-method)
    (let ((nael-eglot--published diagnostics))
      (apply #'cl-call-next-method server method
             :diagnostics (vconcat (seq-remove #'nael-eglot-diagnostic-silent-p
                                               diagnostics))
             (cl-loop for (key value) on args by #'cddr
                      unless (eq key :diagnostics)
                      append (list key value))))))

(cl-defmethod eglot-handle-notification :after
  ((_server nael-eglot-server) (_method (eql textDocument/publishDiagnostics))
   &key uri diagnostics &allow-other-keys)
  "Remember the DIAGNOSTICS of URI and run `nael-eglot-diagnostics-functions'.
They include the silent ones, see `nael-eglot--published'."
  (when-let* ((buffer (find-buffer-visiting (eglot-uri-to-path uri))))
    (with-current-buffer buffer
      (setq nael-eglot-diagnostics
            (append (or nael-eglot--published diagnostics) nil)))
    (nael-eglot--set-outdated
     buffer
     (seq-some (lambda (d)
                 (let ((message (plist-get d :message)))
                   (and (stringp message)
                        (string-match-p nael-eglot--outdated-imports-rx message)
                        t)))
               diagnostics))
    (run-hook-with-args 'nael-eglot-diagnostics-functions buffer)))

;;;; Goal decorations:

(defcustom nael-eglot-goal-decorations t
  "Whether to mark finished proofs and unsolved goals, like VS Code.
If non-nil, a check mark in the fringe marks the line where the server
reports \"Goals accomplished\", and 🛠 follows the line where an
\"unsolved goals\" error ends; see `nael-eglot-unsolved-goals-marks'."
  :type 'boolean
  :group 'nael-eglot)

(defcustom nael-eglot-unsolved-goals-marks '("🛠" "⚒")
  "Candidates for the mark after a line with unsolved goals.
The first that the frame's fonts can display is used, so that a font
without emoji shows ⚒ rather than a box with the character's code."
  :type '(repeat string)
  :group 'nael-eglot)

(defun nael-eglot--displayable-p (string)
  "Return non-nil if the selected frame has a font for each char of STRING.
On a text terminal, assume it has."
  (or (not (display-graphic-p))
      (not (fboundp 'internal-char-font))
      (seq-every-p (lambda (char) (internal-char-font nil char)) string)))

(defun nael-eglot--unsolved-goals-mark ()
  "Return the mark for unsolved goals, from `nael-eglot-unsolved-goals-marks'."
  (or (seq-find #'nael-eglot--displayable-p nael-eglot-unsolved-goals-marks)
      (car (last nael-eglot-unsolved-goals-marks))
      ""))

(defface nael-eglot-goals-accomplished
  '((t :inherit success))
  "Face of the fringe mark of a finished proof."
  :group 'nael-eglot)

(defface nael-eglot-unsolved-goals
  '((t :inherit font-lock-keyword-face))
  "Face of the mark after a line with unsolved goals."
  :group 'nael-eglot)

(when (fboundp 'define-fringe-bitmap)
  (define-fringe-bitmap 'nael-eglot-goals-accomplished
    [#b00000000
     #b00000011
     #b00000110
     #b10001100
     #b11011000
     #b01110000
     #b00100000
     #b00000000]
    nil nil 'center))

(defvar-local nael-eglot--goal-overlays nil
  "Overlays of the goal decorations.")

(defun nael-eglot--keep-mark-on-line (ov after beg end &rest _)
  "Keep the mark OV at the end of its line when a newline is inserted there.
The mark moves with text typed at the end of the line, but RET would
take it to the next line until the server's next report.  For the
insertion hooks of OV, with AFTER, BEG and END as they pass."
  (when (and after (overlay-buffer ov))
    (save-excursion
      (goto-char beg)
      (when (search-forward "\n" end t)
        (move-overlay ov (1- (point)) (1- (point)))))))

(defun nael-eglot--tagged-p (diagnostic tag)
  "Return non-nil if DIAGNOSTIC has the Lean TAG.
TAG is 1 for unsolved goals and 2 for goals accomplished."
  (seq-contains-p (or (plist-get diagnostic :leanTags) []) tag))

(defun nael-eglot--update-goal-decorations (buffer)
  "Redraw the goal decorations of BUFFER.
For `nael-eglot-diagnostics-functions'."
  (when (buffer-live-p buffer)
    (with-current-buffer buffer
      (mapc #'delete-overlay nael-eglot--goal-overlays)
      (setq nael-eglot--goal-overlays nil)
      (when nael-eglot-goal-decorations
        (save-restriction
          (widen)
          (let ((marked nil))           ; Lines with an unsolved-goals mark.
            (dolist (d nael-eglot-diagnostics)
              (cond
               ((nael-eglot--tagged-p d 2)
                (let* ((beg (car (nael-eglot-diagnostic-region d)))
                       (ov (make-overlay (save-excursion (goto-char beg)
                                                         (line-beginning-position))
                                         (save-excursion (goto-char beg)
                                                         (line-end-position)))))
                  (overlay-put ov 'before-string
                               (propertize "✓" 'display
                                           '(left-fringe nael-eglot-goals-accomplished
                                                         nael-eglot-goals-accomplished)))
                  (overlay-put ov 'help-echo "Goals accomplished")
                  (push ov nael-eglot--goal-overlays)))
               ((nael-eglot--tagged-p d 1)
                (pcase-let* ((`(,beg . ,end) (nael-eglot-diagnostic-region d t))
                             (eol (save-excursion
                                    (goto-char end)
                                    ;; An end at the start of a line is
                                    ;; exclusive: it ends the line before.
                                    (when (and (bolp) (> end beg))
                                      (backward-char))
                                    (line-end-position)))
                             (ov nil))
                  ;; One mark per line, even where several errors end.
                  (unless (memq eol marked)
                    (push eol marked)
                    ;; Text typed at the end of the line goes before the
                    ;; mark, not between it and the line.
                    (setq ov (make-overlay eol eol nil t t))
                  (overlay-put ov 'insert-in-front-hooks
                               '(nael-eglot--keep-mark-on-line))
                  (overlay-put ov 'insert-behind-hooks
                               '(nael-eglot--keep-mark-on-line))
                    ;; With point at the mark, show the cursor before it.
                    (overlay-put ov 'after-string
                                 (concat (propertize " " 'cursor t)
                                         (propertize (nael-eglot--unsolved-goals-mark)
                                                     'face 'nael-eglot-unsolved-goals
                                                     'help-echo "Unsolved goals")))
                    (push ov nael-eglot--goal-overlays))))))))))))

(add-hook 'nael-eglot-diagnostics-functions #'nael-eglot--update-goal-decorations)

(defun nael-eglot-diagnostic-region (diagnostic &optional full)
  "Return the region (BEG . END) of DIAGNOSTIC in the current buffer.
If FULL is non-nil, prefer Lean's `fullRange' extension."
  (save-restriction
    (widen)
    (eglot-range-region (or (and full (plist-get diagnostic :fullRange))
                            (plist-get diagnostic :range)))))

(defun nael-eglot-bullet-open-p (pos)
  "Return non-nil if the server reports unsolved goals for the dot at POS.
For `nael-bullet-open-function'."
  (seq-some (lambda (d)
              (and (eql (plist-get d :severity) 1)
                   (nael-eglot--tagged-p d 1)
                   (= (car (nael-eglot-diagnostic-region d)) pos)))
            nael-eglot-diagnostics))

(defun nael-eglot--reindent-new-bullet (buffer)
  "Reindent a bare new dot at point in BUFFER for the latest diagnostics.
A dot typed before the server caught up with the line above was placed
by stale diagnostics.  Only a line with nothing but the dot moves, and
not right after you indented it yourself.  For
`nael-eglot-diagnostics-functions'."
  (when (and (buffer-live-p buffer)
             (eq buffer (window-buffer (selected-window))))
    (with-current-buffer buffer
      (when (and (derived-mode-p 'nael-mode)
                 (bound-and-true-p electric-indent-mode)
                 (not (memq last-command '(indent-for-tab-command nael-indent-line)))
                 (save-excursion
                   (beginning-of-line)
                   (looking-at-p "[ \t]*·[ \t]*$")))
        (let ((column (nael-calculate-indentation)))
          (when (and column (/= column (current-indentation)))
            (save-excursion (indent-line-to column))))))))

(add-hook 'nael-eglot-diagnostics-functions #'nael-eglot--reindent-new-bullet)

(defun nael-eglot-diagnostic-silent-p (diagnostic)
  "Return non-nil if Lean marked DIAGNOSTIC as not to be displayed inline."
  (eq (plist-get diagnostic :isSilent) t))

;;;; ElDoc:

(defface nael-eglot-eldoc-header
  '((t (:inherit font-lock-function-name-face :weight bold)))
  "Face for section headers in Nael's ElDoc documentation."
  :group 'nael-eglot)

(defun nael-eglot-request-at (buffer pos method callback)
  "Send position request METHOD for POS in BUFFER to the Lean server.
Call CALLBACK with the result, or with nil on error or timeout.
Return non-nil if the request was sent."
  (when (buffer-live-p buffer)
    (with-current-buffer buffer
      (when-let* (((eglot-managed-p))
                  (server (eglot-current-server)))
        (let ((params (save-excursion
                        (save-restriction
                          (widen)
                          (goto-char pos)
                          (eglot--TextDocumentPositionParams))))
              (fail (lambda (&rest _) (funcall callback nil))))
          (jsonrpc-async-request server method params
                                 :success-fn callback
                                 :error-fn fail
                                 :timeout-fn fail)
          t)))))

(defun nael-eglot--request (method callback)
  "Send METHOD at point to the server, call CALLBACK with the result."
  (nael-eglot-request-at (current-buffer) (point) method
                         (lambda (result) (when result (funcall callback result)))))

(defun nael-eglot--indent (string)
  "Indent all lines of STRING by two columns."
  (replace-regexp-in-string "^" "  " string))

(defun nael-eglot--goal-target (goal)
  "Return the target line(s) of GOAL, i.e. everything after ⊢."
  (if (string-match "^⊢ \\(\\(?:.\\|\n\\)*\\)" goal)
      (concat "⊢ " (match-string 1 goal))
    goal))

(defun nael-eglot-format-goals (goals)
  "Return a cons (DOC . ECHO) for the sequence of GOALS."
  (let ((n (length goals)))
    (if (zerop n)
        (cons (propertize "No goals" 'face 'nael-eglot-eldoc-header)
              (propertize "No goals" 'face 'success))
      (let ((fontified (seq-map (lambda (g) (nael-fontify-string g t)) goals)))
        (cons (concat
               (propertize (if (= n 1) "1 goal\n" (format "%d goals\n" n))
                           'face 'nael-eglot-eldoc-header)
               (mapconcat (lambda (g) (concat "\n" (nael-eglot--indent g)))
                          fontified "\n"))
              (let ((target (car (split-string
                                  (nael-eglot--goal-target (seq-first fontified))
                                  "\n"))))
                (if (= n 1)
                    target
                  (concat target
                          (propertize (format "  (+%d more)" (1- n))
                                      'face 'shadow)))))))))

(defcustom nael-eglot-eldoc-goals 'unless-infoview
  "When ElDoc shows the goals and the expected type at point.
The infoview (\\[nael-infoview]) is the main display of goals; ElDoc is a
lighter one, in the echo area and \\[eldoc-doc-buffer].  With
`unless-infoview', ElDoc shows them only while the infoview is not
displayed, and otherwise only the documentation and diagnostics at
point.  With t, ElDoc always shows them; with nil, never."
  :type '(choice (const :tag "Unless the infoview is displayed" unless-infoview)
                 (const :tag "Always" t)
                 (const :tag "Never" nil))
  :group 'nael-eglot)

(declare-function nael-infoview--visible-p "nael-infoview" ())

(defun nael-eglot--eldoc-goals-p ()
  "Return non-nil if ElDoc should show the goals, see `nael-eglot-eldoc-goals'."
  (pcase nael-eglot-eldoc-goals
    ('nil nil)
    ('unless-infoview (not (and (fboundp 'nael-infoview--visible-p)
                                (nael-infoview--visible-p))))
    (_ t)))

(defun nael-eglot-eldoc-goal (callback &rest _)
  "ElDoc function showing the tactic goals at point.
CALLBACK is the ElDoc callback.  Uses `$/lean/plainGoal'.  The result
also updates the goal count in the mode line.  See
`nael-eglot-eldoc-goals' for when it shows them."
  (when (nael-eglot--eldoc-goals-p)
    (let ((buffer (current-buffer))
          (key (nael-eglot--goals-key)))
      (nael-eglot-request-at
       buffer (point) :$/lean/plainGoal
       (lambda (response)
         (nael-eglot--record-goals buffer key response)
         (if-let* ((goals (plist-get response :goals)))
             (pcase-let ((`(,doc . ,echo) (nael-eglot-format-goals goals)))
               (funcall callback doc :echo echo))
           (funcall callback nil)))))
    t))

(defun nael-eglot-eldoc-term-goal (callback &rest _)
  "ElDoc function showing the expected type at point.
CALLBACK is the ElDoc callback.  Uses `$/lean/plainTermGoal'.  See
`nael-eglot-eldoc-goals' for when it shows it."
  (when (nael-eglot--eldoc-goals-p)
    (nael-eglot--request
     :$/lean/plainTermGoal
     (lambda (response)
       (if-let* ((goal (plist-get response :goal))
                 ((not (string-empty-p goal))))
           (funcall callback
                    (concat (propertize "Expected type\n"
                                        'face 'nael-eglot-eldoc-header)
                            "\n"
                            (nael-eglot--indent (nael-fontify-string goal t)))
                    :echo 'skip)
         (funcall callback nil))))
    t))

;;;; Call hierarchy:

;; Eglot shows the call hierarchy (`eglot-show-call-hierarchy'): for a
;; Lean declaration, the declarations that use it ("called by") and
;; those it uses ("calls").  Lean reports uses in commands such as
;; `#eval' and in some tactics as "[anonymous]"; label them with their
;; source line instead.

(defun nael-eglot--source-line (uri line)
  "Return the text of LINE (from 0) of the file at URI, or nil."
  (let ((file (eglot-uri-to-path uri)))
    (when (and file (file-readable-p file))
      (let ((text (lambda ()
                    (save-excursion
                      (save-restriction
                        (widen)
                        (goto-char (point-min))
                        (when (zerop (forward-line line))
                          (string-trim
                           (buffer-substring-no-properties
                            (line-beginning-position) (line-end-position)))))))))
        (if-let* ((buffer (find-buffer-visiting file)))
            (with-current-buffer buffer (funcall text))
          (with-temp-buffer
            (insert-file-contents file)
            (funcall text)))))))

(defun nael-eglot-label-anonymous (items)
  "Give the anonymous call hierarchy ITEMS the text of their source line.
ITEMS are LSP CallHierarchyItems, modified in place; return them."
  (dolist (item items)
    (let ((name (plist-get item :name)))
      (when (and (stringp name)
                 (equal (substring-no-properties name) "[anonymous]"))
        (when-let* ((line (plist-get (plist-get (plist-get item :range) :start)
                                     :line))
                    (text (nael-eglot--source-line (plist-get item :uri) line))
                    ((not (string-empty-p text))))
          (plist-put item :name
                     (apply #'propertize
                            (truncate-string-to-width text 60 nil nil "…")
                            (text-properties-at 0 name)))))))
  items)

(defun nael-eglot--hierarchy-children (children node)
  "Call CHILDREN with NODE, labelling anonymous items for Lean servers.
For `:around' advice of `eglot--hierarchy-children'."
  (let ((items (funcall children node)))
    (if (cl-typep (eglot-current-server) 'nael-eglot-server)
        (nael-eglot-label-anonymous items)
      items)))

(when (fboundp 'eglot--hierarchy-children)
  (advice-add 'eglot--hierarchy-children :around
              #'nael-eglot--hierarchy-children))

;;;; Semantic tokens:

(defcustom nael-eglot-semantic-tokens t
  "Whether to fontify with the Lean server's semantic tokens."
  :type 'boolean
  :group 'nael-eglot)

(defface eglot-semantic-leanSorryLike
  '((t :inherit font-lock-warning-face))
  "Face for Lean's `leanSorryLike' semantic tokens, e.g. `sorry'."
  :group 'nael-eglot)

(with-eval-after-load 'eglot
  (when (boundp 'eglot-semantic-token-types)
    (add-to-list 'eglot-semantic-token-types "leanSorryLike" t)))

(defcustom nael-eglot-plain-bracket-notations t
  "Whether notations such as `#v[' and `#[' look like plain brackets.
Lean marks every token that starts with `#' as a keyword, so that the
opening of a literal such as `#v[1, 2]' would look like `#eval'.  If
non-nil, a keyword token that starts with `#' and ends with an opening
bracket, or is followed by one, does not get the keyword face."
  :type 'boolean
  :group 'nael-eglot)

(defconst nael-eglot--bracket-notation-rx
  (rx bos "#" (* (not (any " \t\n" "[({⟨"))) (any "[({⟨") eos)
  "Regexp for the text of a notation token that opens a bracket.")

(defun nael-eglot--plain-bracket-notations (beg end &rest _)
  "Remove the keyword face from notations like `#v[' between BEG and END.
See `nael-eglot-plain-bracket-notations'.  After Eglot's fontification
with semantic tokens."
  (when (and nael-eglot-plain-bracket-notations
             (derived-mode-p 'nael-mode))
    (save-excursion
      (save-restriction
        (widen)
        (with-silent-modifications
          (let ((pos (max beg (point-min)))
                (end (min end (point-max))))
            (while (< pos end)
              (let ((next (next-single-property-change
                           pos 'eglot--semtok-names nil end))
                    (names (get-text-property pos 'eglot--semtok-names)))
                (when (and (equal (car names) "keyword")
                           (eql (char-after pos) ?#)
                           (let ((text (buffer-substring-no-properties pos next)))
                             (string-match-p
                              nael-eglot--bracket-notation-rx
                              (if (and (not (string-match-p "[[({⟨]\\'" text))
                                       (memq (char-after next) '(?\[ ?\( ?\{ ?⟨)))
                                  (concat text (char-to-string (char-after next)))
                                text))))
                  (put-text-property pos next 'eglot--semtok-faces
                                     (remq 'eglot-semantic-keyword
                                           (get-text-property
                                            pos 'eglot--semtok-faces)))
                  (nael-eglot--remove-face-text-property
                   pos next 'eglot-semantic-keyword))
                (setq pos next)))))))))

(defun nael-eglot--remove-face-text-property (start end face)
  "Remove FACE from the `face' property between START and END."
  (let ((pos start))
    (while (< pos end)
      (let* ((next (next-single-property-change pos 'face nil end))
             (value (get-text-property pos 'face)))
        (cond
         ((eq value face) (remove-text-properties pos next '(face nil)))
         ((and (consp value) (memq face value))
          (put-text-property pos next 'face (remq face value))))
        (setq pos next)))))

(with-eval-after-load 'eglot
  (dolist (f '(eglot--semtok-font-lock-1 eglot--semtok-font-lock-2))
    (when (fboundp f)
      (advice-add f :after #'nael-eglot--plain-bracket-notations))))

;;;; Completion:

(defun nael-eglot--completion-syntax-table ()
  "Return a copy of the current syntax table where `.' is punctuation."
  (let ((table (copy-syntax-table (syntax-table))))
    (modify-syntax-entry ?. "." table)
    table))

(defun nael-eglot-completion-at-point ()
  "Eglot's `completion-at-point', completing the name after the last dot.
After `Or.in', Lean offers `inl' and `inr' with no range to replace, so
the text to complete is `in', not the whole symbol `Or.in' that Eglot
would take.  Likewise right after a dot it is empty.  TAB does not
complete where nothing has been typed yet, e.g. after `· ': only after
a name or a dot.  \\[complete-symbol] still does."
  (with-syntax-table (nael-eglot--completion-syntax-table)
    (unless (and (eq this-command 'indent-for-tab-command)
                 (not (bounds-of-thing-at-point 'symbol))
                 (not (eql (char-before) ?.)))
      (eglot-completion-at-point))))

(defun nael-eglot--swap-function (hook old new on)
  "Put NEW in place of OLD in the buffer-local HOOK if ON, else undo it."
  (let ((from (if on old new))
        (to (if on new old)))
    (when (and (local-variable-p hook) (memq from (symbol-value hook)))
      (set hook (mapcar (lambda (f) (if (eq f from) to f))
                        (symbol-value hook))))
    (unless on
      (remove-hook hook new t))))

(defun nael-eglot--use-own-completion (on)
  "Use `nael-eglot-completion-at-point' instead of Eglot's if ON, else undo it."
  (nael-eglot--swap-function 'completion-at-point-functions
                             #'eglot-completion-at-point
                             #'nael-eglot-completion-at-point on))

;;;; ElDoc for diagnostics:

(defun nael-eglot-flymake-eldoc (report-doc &rest _)
  "Like `flymake-eldoc-function', but echo information messages in full.
Flymake echoes only the first line of each diagnostic.  That cuts
short the output of commands such as #print, which is short enough to
show whole, while errors such as unsolved goals stay on one line;
the infoview shows them whole.  Call REPORT-DOC with the documentation."
  (flymake-eldoc-function
   (lambda (doc &rest plist)
     (let* ((diags (flymake-diagnostics (point)))
            (lines (split-string (or (plist-get plist :echo) "") "\n")))
       (apply report-doc doc
              (if (/= (length lines) (length diags))
                  plist
                (plist-put
                 plist :echo
                 (mapconcat
                  (lambda (pair)
                    (let ((d (car pair)))
                      (if (<= (flymake--severity (flymake-diagnostic-type d))
                              (flymake--severity :note))
                          (propertize (string-trim
                                       ;; Without the origin, which
                                       ;; newer Flymake puts in the text.
                                       (if (fboundp 'flymake-diagnostic-message)
                                           (flymake-diagnostic-message d)
                                         (flymake-diagnostic-text d)))
                                      'face 'flymake-note-echo)
                        (cdr pair))))
                  (cl-mapcar #'cons diags lines)
                  "\n"))))))))

(defun nael-eglot--use-own-flymake-eldoc (on)
  "Use `nael-eglot-flymake-eldoc' instead of Flymake's if ON, else undo it."
  (nael-eglot--swap-function 'eldoc-documentation-functions
                             #'flymake-eldoc-function
                             #'nael-eglot-flymake-eldoc on))

;;;; Configuration:

;;;###autoload
(defun nael-eglot-configure-when-managed ()
  "Buffer-locally set up ElDoc and Eglot for the Lean server.
For `eglot-managed-mode-hook'."
  (cond
   ((eglot-managed-p)
    (setq-local eldoc-documentation-strategy #'eldoc-documentation-compose)
    (add-hook 'eldoc-documentation-functions
              #'nael-eglot-eldoc-goal -90 t)
    (add-hook 'eldoc-documentation-functions
              #'nael-eglot-eldoc-term-goal -80 t)
    (setq-local mode-line-process '(:eval (nael-eglot-mode-line)))
    (nael-eglot--use-own-completion t)
    (nael-eglot--use-own-flymake-eldoc t)
    (setq-local nael-bullet-open-function #'nael-eglot-bullet-open-p)
    (when nael-eglot-compact-mode-line
      (nael-eglot--compact-mode-line t))
    (add-hook 'post-command-hook #'nael-eglot--schedule-goals nil t)
    (when (and (not nael-eglot-semantic-tokens)
               (bound-and-true-p eglot-semantic-tokens-mode))
      (eglot-semantic-tokens-mode -1)))
   (t
    (remove-hook 'eldoc-documentation-functions #'nael-eglot-eldoc-goal t)
    (remove-hook 'eldoc-documentation-functions #'nael-eglot-eldoc-term-goal t)
    (setq nael-eglot--progress nil)
    (nael-eglot--progress-redisplay (current-buffer))
    (kill-local-variable 'mode-line-process)
    (nael-eglot--use-own-completion nil)
    (nael-eglot--use-own-flymake-eldoc nil)
    (kill-local-variable 'nael-bullet-open-function)
    (nael-eglot--compact-mode-line nil)
    (remove-hook 'post-command-hook #'nael-eglot--schedule-goals t)
    (setq nael-eglot--goals 'none
          nael-eglot--goals-for nil)
    (setq nael-eglot-diagnostics nil)
    (run-hook-with-args 'nael-eglot-diagnostics-functions (current-buffer)))))

(provide 'nael-eglot)

;;; nael-eglot.el ends here
