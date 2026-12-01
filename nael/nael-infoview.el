;;; nael-infoview.el --- Goal and message view for Nael  -*- lexical-binding: t; -*-

;; Copyright © 2026 Mekeor Melire

;; SPDX-License-Identifier: GPL-3.0-only

;; This is licensed under GNU General Public License (version 3 only),
;; see LICENSE.GPL3.

;;; Commentary:

;; The infoview is a window that follows point in Lean buffers and
;; shows, like the infoview of VS Code:
;;
;; - the tactic state (all goals) at point,
;; - the expected type at point,
;; - the messages at point, e.g. the output of #eval, and
;; - all messages of the file, which you can visit with RET.
;;
;; Toggle it with `nael-infoview' (C-c C-i in `nael-mode').  In the
;; infoview, TAB folds sections, RET visits a message, `p' pins the
;; view to the current position, and `g' refreshes.
;;
;; The infoview needs Eglot to manage the Lean buffer.

;;; Code:

(require 'cl-lib)
(require 'outline)
(require 'nael)
(require 'nael-eglot)

(defgroup nael-infoview nil
  "Window showing goals and messages at point."
  :group 'nael
  :prefix "nael-infoview-")

(defcustom nael-infoview-delay 0.15
  "Seconds of idle time before the infoview follows point."
  :type 'number
  :group 'nael-infoview)

(defcustom nael-infoview-display-action
  '((display-buffer-reuse-window display-buffer-in-side-window)
    (side . right)
    (window-width . 0.4)
    (slot . 0))
  "Action for `display-buffer' when showing the infoview."
  :type 'sexp
  :group 'nael-infoview)

(defcustom nael-infoview-show-all-messages t
  "Whether the infoview lists all messages of the file."
  :type 'boolean
  :group 'nael-infoview)

(defface nael-infoview-heading
  '((t :inherit (outline-1 bold) :extend t))
  "Face for section headings in the infoview."
  :group 'nael-infoview)

(defface nael-infoview-goal-heading
  '((t :inherit font-lock-constant-face :weight bold))
  "Face for the heading of each goal in the infoview."
  :group 'nael-infoview)

(defface nael-infoview-location
  '((t :inherit link))
  "Face for message locations in the infoview."
  :group 'nael-infoview)

(defconst nael-infoview-buffer-name "*Lean Goals*"
  "Name of the infoview buffer.")

;;;; State:

(defvar nael-infoview--source nil
  "Marker of the position whose information is shown.")

(defvar nael-infoview--pinned nil
  "Non-nil if the infoview is pinned to `nael-infoview--source'.")

(defvar nael-infoview--generation 0
  "Counter that invalidates responses to outdated requests.")

(defvar nael-infoview--timer nil
  "Idle timer for following point.")

(defvar nael-infoview--last-key nil
  "Buffer, position and buffer tick of the last refresh.")

;;;; Mode:

(defvar-keymap nael-infoview-mode-map
  :doc "Keymap for `nael-infoview-mode'."
  :parent special-mode-map
  "g" #'nael-infoview-refresh
  "p" #'nael-infoview-pin
  "n" #'outline-next-heading
  "TAB" #'outline-cycle
  "<backtab>" #'outline-cycle-buffer
  "RET" #'nael-infoview-visit)

(define-derived-mode nael-infoview-mode special-mode "Lean-Goals"
  "Major mode of the Lean infoview buffer.

\\{nael-infoview-mode-map}"
  :group 'nael-infoview
  (setq-local outline-regexp "[^ \t\n]")
  (setq-local outline-level (lambda () 1))
  (setq-local truncate-lines nil)
  (setq-local word-wrap t)
  (setq-local buffer-undo-list t)
  (outline-minor-mode 1))

(defun nael-infoview--buffer ()
  "Return the infoview buffer, creating it if necessary."
  (or (get-buffer nael-infoview-buffer-name)
      (with-current-buffer (get-buffer-create nael-infoview-buffer-name)
        (nael-infoview-mode)
        (current-buffer))))

(defun nael-infoview--visible-p ()
  "Return non-nil if the infoview is displayed in some window."
  (when-let* ((buffer (get-buffer nael-infoview-buffer-name)))
    (get-buffer-window buffer t)))

;;;; Rendering:

(defun nael-infoview--heading (text &optional count)
  "Insert a section heading TEXT, with COUNT items if non-nil."
  (insert (propertize (if count (format "%s (%d)" text count) text)
                      'face 'nael-infoview-heading)
          "\n"))

(defun nael-infoview--insert-indented (string &optional indent)
  "Insert STRING with each line indented by INDENT (default 2) columns."
  (let ((prefix (make-string (or indent 2) ?\s)))
    (insert prefix
            (replace-regexp-in-string "\n" (concat "\n" prefix) string)
            "\n")))

(defun nael-infoview--insert-goals (goals)
  "Insert the section for the plain GOALS."
  (nael-infoview--heading "Tactic state"
                          (and (not (seq-empty-p goals)) (length goals)))
  (if (seq-empty-p goals)
      (insert "  " (propertize "No goals" 'face 'success) "\n")
    (let ((n (length goals)) (i 0))
      (seq-doseq (goal goals)
        (setq i (1+ i))
        (let ((case-name (and (string-match "\\`case \\([^\n]*\\)\n" goal)
                              (match-string 1 goal)))
              (body (if (string-prefix-p "case " goal)
                        (substring goal (1+ (or (string-search "\n" goal)
                                                (1- (length goal)))))
                      goal)))
          (insert "  "
                  (propertize (concat (if (> n 1) (format "Goal %d/%d" i n) "Goal")
                                      (if case-name (concat "  case " case-name) ""))
                              'face 'nael-infoview-goal-heading)
                  "\n")
          (nael-infoview--insert-indented (nael-fontify-string body t) 4)
          (when (< i n) (insert "\n"))))))
  (insert "\n"))

(defun nael-infoview--insert-term-goal (goal)
  "Insert the section for the expected type GOAL."
  (nael-infoview--heading "Expected type")
  (nael-infoview--insert-indented (nael-fontify-string goal t))
  (insert "\n"))

(defun nael-infoview--severity (diagnostic)
  "Return the name and face for the severity of DIAGNOSTIC."
  (pcase (plist-get diagnostic :severity)
    (1 '("error" . error))
    (2 '("warning" . warning))
    (3 '("info" . success))
    (_ '("hint" . shadow))))

(defun nael-infoview--insert-diagnostic (buffer diagnostic)
  "Insert DIAGNOSTIC of BUFFER with a button that visits its location."
  (pcase-let* ((`(,beg . ,_) (with-current-buffer buffer
                               (nael-eglot-diagnostic-region diagnostic)))
               (`(,name . ,face) (nael-infoview--severity diagnostic))
               (line (with-current-buffer buffer
                       (save-restriction (widen) (line-number-at-pos beg))))
               (column (with-current-buffer buffer
                         (save-excursion (goto-char beg) (current-column))))
               (message (plist-get diagnostic :message)))
    (insert "  ")
    (insert-text-button (format "%d:%d" line (1+ column))
                        'face 'nael-infoview-location
                        'nael-location (cons buffer beg)
                        'action (lambda (button)
                                  (nael-infoview--visit-location
                                   (button-get button 'nael-location)))
                        'help-echo "RET or mouse-1: visit this location")
    (insert " " (propertize name 'face face) "\n")
    (nael-infoview--insert-indented
     (if (string-match-p "⊢" message)
         (nael-fontify-string message t)
       message)
     4)))

(defun nael-infoview--diagnostics-at (buffer pos)
  "Return the diagnostics of BUFFER whose full range includes POS's line."
  (with-current-buffer buffer
    (save-restriction
      (widen)
      (let ((line (line-number-at-pos pos)))
        (seq-filter
         (lambda (d)
           (pcase-let ((`(,beg . ,end) (nael-eglot-diagnostic-region d t)))
             (<= (line-number-at-pos beg) line (line-number-at-pos end))))
         nael-eglot-diagnostics)))))

(defun nael-infoview--render (buffer pos goals term-goal)
  "Render the infoview for POS in BUFFER, with GOALS and TERM-GOAL.
GOALS is nil outside tactic blocks.  TERM-GOAL is nil or a string."
  (with-current-buffer (nael-infoview--buffer)
    (let* ((inhibit-read-only t)
           (folded (save-excursion
                     (goto-char (point-min))
                     (let (result)
                       (while (re-search-forward "^[^ \t\n].*" nil t)
                         (when (outline-invisible-p (line-end-position))
                           (push (replace-regexp-in-string
                                  " ([0-9]+)\\'" "" (match-string 0))
                                 result)))
                       result)))
           (here (nael-infoview--diagnostics-at buffer pos))
           (all (seq-remove #'nael-eglot-diagnostic-silent-p
                            (buffer-local-value 'nael-eglot-diagnostics buffer)))
           (line (with-current-buffer buffer
                   (save-restriction (widen) (line-number-at-pos pos)))))
      (erase-buffer)
      (setq header-line-format
            (concat (if nael-infoview--pinned "📌 " "")
                    (propertize (buffer-name buffer) 'face 'bold)
                    (format ":%d" line)
                    (with-current-buffer buffer
                      (or (nael-eglot-mode-line) ""))))
      (when goals (nael-infoview--insert-goals goals))
      (when (and term-goal (not (string-empty-p term-goal)))
        (nael-infoview--insert-term-goal term-goal))
      (when here
        (nael-infoview--heading "Messages here" (length here))
        (dolist (d here) (nael-infoview--insert-diagnostic buffer d))
        (insert "\n"))
      (when (and nael-infoview-show-all-messages all)
        (nael-infoview--heading "All messages" (length all))
        (dolist (d (sort (copy-sequence all)
                         (lambda (a b)
                           (let ((pa (plist-get (plist-get a :range) :start))
                                 (pb (plist-get (plist-get b :range) :start)))
                             (or (< (plist-get pa :line) (plist-get pb :line))
                                 (and (= (plist-get pa :line) (plist-get pb :line))
                                      (< (plist-get pa :character)
                                         (plist-get pb :character))))))))
          (nael-infoview--insert-diagnostic buffer d)))
      (when (= (point-min) (point-max))
        (insert (propertize "No information at point" 'face 'shadow) "\n"))
      ;; Restore folded sections.
      (goto-char (point-min))
      (while (re-search-forward "^[^ \t\n].*" nil t)
        (when (member (replace-regexp-in-string " ([0-9]+)\\'" ""
                                                (match-string 0))
                      folded)
          (outline-hide-subtree)))
      (goto-char (point-min)))))

;;;; Refreshing:

(defun nael-infoview--current-source ()
  "Return the marker whose information the infoview should show."
  (cond
   ((and nael-infoview--pinned (markerp nael-infoview--source)
         (buffer-live-p (marker-buffer nael-infoview--source)))
    nael-infoview--source)
   ((and (derived-mode-p 'nael-mode) (eglot-managed-p))
    (copy-marker (point)))
   (t nil)))

(defun nael-infoview-refresh (&optional source)
  "Refresh the infoview for SOURCE, a marker; default to point."
  (interactive)
  (let ((source (or source (nael-infoview--current-source))))
    (when (and (markerp source) (buffer-live-p (marker-buffer source)))
      (setq nael-infoview--source source
            nael-infoview--last-key
            (list (marker-buffer source) (marker-position source)
                  (buffer-chars-modified-tick (marker-buffer source))))
      (let* ((generation (cl-incf nael-infoview--generation))
             (buffer (marker-buffer source))
             (pos (marker-position source))
             (pending 2)
             goals term-goal
             (done (lambda ()
                     (when (and (= generation nael-infoview--generation)
                                (zerop (cl-decf pending))
                                (buffer-live-p buffer))
                       (nael-infoview--render buffer pos goals term-goal)))))
        (unless (and (nael-eglot-request-at
                      buffer pos :$/lean/plainGoal
                      (lambda (r) (setq goals (plist-get r :goals))
                        (funcall done)))
                     (nael-eglot-request-at
                      buffer pos :$/lean/plainTermGoal
                      (lambda (r) (setq term-goal (plist-get r :goal))
                        (funcall done))))
          (nael-infoview--render buffer pos nil nil))))))

(defun nael-infoview--schedule ()
  "Refresh the infoview soon, if it is visible and follows point."
  (when (and (nael-infoview--visible-p)
             (not nael-infoview--pinned)
             (derived-mode-p 'nael-mode))
    (let ((key (list (current-buffer) (point) (buffer-chars-modified-tick))))
      (unless (equal key nael-infoview--last-key)
        (when (timerp nael-infoview--timer)
          (cancel-timer nael-infoview--timer))
        (setq nael-infoview--timer
              (run-with-idle-timer
               nael-infoview-delay nil
               (lambda (buffer)
                 (setq nael-infoview--timer nil)
                 (when (and (buffer-live-p buffer)
                            (eq buffer (window-buffer (selected-window))))
                   (with-current-buffer buffer
                     (nael-infoview-refresh))))
               (current-buffer)))))))

(defun nael-infoview--on-diagnostics (buffer)
  "Refresh the infoview when the diagnostics of BUFFER change."
  (when (and (nael-infoview--visible-p)
             (markerp nael-infoview--source)
             (eq (marker-buffer nael-infoview--source) buffer))
    (setq nael-infoview--last-key nil)
    (if nael-infoview--pinned
        (nael-infoview-refresh nael-infoview--source)
      (with-current-buffer buffer
        (when (eq buffer (window-buffer (selected-window)))
          (nael-infoview--schedule))))))

;;;; Commands:

;;;###autoload
(defun nael-infoview ()
  "Toggle the Lean infoview, which shows goals and messages at point."
  (interactive)
  (if-let* ((window (nael-infoview--visible-p)))
      (quit-window nil window)
    (unless (and (derived-mode-p 'nael-mode) (eglot-managed-p))
      (user-error "The infoview needs Eglot; start it with M-x eglot"))
    (display-buffer (nael-infoview--buffer) nael-infoview-display-action)
    (setq nael-infoview--last-key nil)
    (nael-infoview-refresh)))

(defun nael-infoview-pin ()
  "Toggle pinning the infoview to the position it currently shows.
While pinned, the infoview keeps showing that position, even as you
edit elsewhere, and updates when the server's results change."
  (interactive)
  (setq nael-infoview--pinned (not nael-infoview--pinned))
  (when (and nael-infoview--pinned
             (derived-mode-p 'nael-mode))
    (setq nael-infoview--source (copy-marker (point))))
  (message (if nael-infoview--pinned "Infoview pinned" "Infoview follows point"))
  (setq nael-infoview--last-key nil)
  (if (and nael-infoview--pinned (markerp nael-infoview--source))
      (nael-infoview-refresh nael-infoview--source)
    (when-let* ((window (get-mru-window nil nil t))
                (buffer (window-buffer window)))
      (with-current-buffer buffer
        (when (derived-mode-p 'nael-mode)
          (save-excursion
            (goto-char (window-point window))
            (nael-infoview-refresh)))))))

(defun nael-infoview--visit-location (location)
  "Visit LOCATION, a cons (BUFFER . POSITION)."
  (pcase-let ((`(,buffer . ,pos) location))
    (when (buffer-live-p buffer)
      (pop-to-buffer buffer '(display-buffer-reuse-window
                              display-buffer-use-some-window))
      (goto-char pos))))

(defun nael-infoview-visit ()
  "Visit the location of the message at point."
  (interactive)
  (let ((pos (point)) location)
    (save-excursion
      (beginning-of-line)
      (while (and (not location) (not (bobp)))
        (setq location (get-text-property
                        (next-single-property-change
                         (point) 'nael-location nil (line-end-position))
                        'nael-location))
        (unless location (forward-line -1))))
    (if location
        (nael-infoview--visit-location location)
      (goto-char pos)
      (user-error "No message here"))))

;;;; Setup:

(add-hook 'post-command-hook #'nael-infoview--schedule)
(add-hook 'nael-eglot-diagnostics-functions #'nael-infoview--on-diagnostics)

(provide 'nael-infoview)

;;; nael-infoview.el ends here
