;;; nael-hover.el --- Mouse hover tooltips for Nael  -*- lexical-binding: t; -*-

;; Copyright © 2026 Mekeor Melire

;; SPDX-License-Identifier: GPL-3.0-only

;; This is licensed under GNU General Public License (version 3 only),
;; see LICENSE.GPL3.

;;; Commentary:

;; When the mouse rests on a term, show what the Lean server knows about
;; it in a tooltip, like VS Code does:
;;
;; - In Lean buffers, the hover information of the server: the type and
;;   documentation of the identifier, or the term's type.
;; - In the infoview, the type and documentation of the sub-term of a
;;   goal or message, which is also highlighted.
;;
;; The tooltip appears after `nael-hover-delay' seconds and disappears
;; when the mouse leaves the term.  Without `tooltip-mode', the
;; information is shown in the echo area.
;;
;; Mouse motion is noticed through a `help-echo' function on an overlay
;; that spans the buffer, so no command runs as the mouse moves.  Other
;; `help-echo' texts, e.g. those of Flymake's diagnostics, take
;; precedence.

;;; Code:

(require 'tooltip)

(declare-function eglot-managed-p "eglot" ())
(declare-function eglot-current-server "eglot" ())
(declare-function eglot-server-capable "eglot" (&rest feats))
(declare-function eglot-range-region "eglot" (range &optional markers))
(declare-function eglot--TextDocumentPositionParams "eglot" ())
(declare-function eglot--hover-info "eglot" (contents &optional range))
(declare-function eglot--signal-textDocument/didChange "eglot" ())
(declare-function jsonrpc-async-request "jsonrpc" (connection method params &rest args))

(defgroup nael-hover nil
  "Mouse hover tooltips in `nael-mode' and the infoview."
  :group 'nael
  :prefix "nael-hover-")

(defcustom nael-hover-tooltips t
  "Whether to show tooltips for the term under the mouse.
This applies to Lean buffers and the infoview that are created
afterwards; toggle it in a buffer with `nael-hover-mode'."
  :type 'boolean
  :group 'nael-hover)

(defcustom nael-hover-delay 0.5
  "Seconds the mouse has to rest on a term before its tooltip appears."
  :type 'number
  :group 'nael-hover)

(defvar-local nael-hover-function nil
  "Function that finds the tooltip for a buffer position.
It is called in the buffer with the position POS and a function
CALLBACK, and returns non-nil if it will call CALLBACK.  CALLBACK takes
the tooltip string and optionally the bounds BEG and END of the term it
describes; the tooltip stays while the mouse is within them.")

(defvar-local nael-hover-track-function nil
  "Function called with the position under the mouse, or nil.
It is called whenever the mouse moves within the buffer, e.g. to
highlight the term under the mouse.")

(defvar-local nael-hover--overlay nil
  "Overlay spanning the buffer, whose `help-echo' tracks the mouse.")

(defvar nael-hover--target nil
  "The (BUFFER . POS) under the mouse that a tooltip is pending for.")

(defvar nael-hover--timer nil
  "Timer that requests the tooltip for `nael-hover--target'.")

(defvar nael-hover--shown nil
  "(BUFFER BEG END) of the tooltip that is displayed, or nil.")

(defvar nael-hover--watch-timer nil
  "Timer that hides the tooltip once the mouse leaves its term.")

(defvar nael-hover--tracked nil
  "The (BUFFER . POS) last passed to `nael-hover-track-function', or nil.")

(defvar nael-hover--track-timer nil
  "Timer that follows the mouse while `nael-hover--tracked' is set.
Emacs only evaluates `help-echo' while the mouse is over text, so this
notices when the mouse moves past the end of a line, to the fringe or
mode line, or out of the window.")

(defvar nael-hover--check-mouse t
  "Whether to check that the mouse is still on the term before showing.
Tests bind it to nil.")

(defun nael-hover--hoverable-p (pos)
  "Return non-nil if there may be a tooltip for the character at POS."
  (and pos
       (< pos (point-max))
       (>= pos (point-min))
       (not (memq (char-after pos) '(?\s ?\t ?\n ?\f)))))

(defun nael-hover--mouse-position ()
  "Return (BUFFER . POS) of the text under the mouse, or nil."
  (pcase (mouse-pixel-position)
    (`(,frame ,x . ,y)
     (when (and (frame-live-p frame) x y)
       (let* ((posn (posn-at-x-y x y frame))
              (window (posn-window posn)))
         (when (and (windowp window) (null (posn-area posn))
                    (integerp (posn-point posn)))
           (cons (window-buffer window) (posn-point posn))))))))

(defun nael-hover--mouse-within-p (buffer beg end)
  "Return non-nil if the mouse is on the text from BEG to END of BUFFER."
  (or (not nael-hover--check-mouse)
      (pcase (nael-hover--mouse-position)
        (`(,b . ,pos) (and (eq b buffer) (<= beg pos) (< pos end))))))

(defun nael-hover-hide ()
  "Hide the tooltip and cancel pending ones."
  (when nael-hover--timer
    (cancel-timer nael-hover--timer)
    (setq nael-hover--timer nil))
  (when nael-hover--watch-timer
    (cancel-timer nael-hover--watch-timer)
    (setq nael-hover--watch-timer nil))
  (setq nael-hover--target nil)
  (when nael-hover--shown
    (setq nael-hover--shown nil)
    (tooltip-hide)))

(defun nael-hover--watch ()
  "Hide the tooltip if the mouse left its term."
  (pcase nael-hover--shown
    (`(,buffer ,beg ,end)
     (unless (and (buffer-live-p buffer)
                  (nael-hover--mouse-within-p buffer beg end))
       (nael-hover-hide)))
    (_ (nael-hover-hide))))

(defun nael-hover--show (buffer string beg end)
  "Show STRING as the tooltip for the text from BEG to END of BUFFER."
  (when (nael-hover--mouse-within-p buffer beg end)
    (let ((echo (not (and tooltip-mode (display-graphic-p)))))
      (tooltip-show string echo)
      (unless echo
        (setq nael-hover--shown (list buffer beg end)
              nael-hover--watch-timer
              (run-with-timer 0.2 0.2 #'nael-hover--watch))))))

(defun nael-hover--request (target)
  "Request the tooltip for TARGET, a (BUFFER . POS)."
  (setq nael-hover--timer nil)
  (pcase-let ((`(,buffer . ,pos) target))
    (when (and (equal nael-hover--target target)
               (buffer-live-p buffer))
      (with-current-buffer buffer
        (when (and nael-hover-function (nael-hover--hoverable-p pos))
          (funcall nael-hover-function pos
                   (lambda (string &optional beg end)
                     (when (and (equal nael-hover--target target)
                                (stringp string)
                                (not (string-empty-p (string-trim string))))
                       (nael-hover--show buffer (string-trim-right string)
                                         (or beg pos) (or end (1+ pos)))))))))))

(defun nael-hover--track (buffer pos)
  "Note that the mouse is at POS in BUFFER."
  (pcase nael-hover--shown
    (`(,b ,beg ,end)
     (unless (and (eq b buffer) pos (<= beg pos) (< pos end))
       (nael-hover-hide))))
  (let ((target (cons buffer pos)))
    (unless (or (equal target nael-hover--target) nael-hover--shown)
      (when nael-hover--timer (cancel-timer nael-hover--timer))
      (setq nael-hover--target target
            nael-hover--timer
            (and pos
                 (with-current-buffer buffer (nael-hover--hoverable-p pos))
                 (run-with-timer nael-hover-delay nil
                                 #'nael-hover--request target)))))
  (with-current-buffer buffer
    (when nael-hover-track-function
      (funcall nael-hover-track-function pos)
      (setq nael-hover--tracked (and pos (cons buffer pos)))
      (cond ((and pos (not nael-hover--track-timer))
             (setq nael-hover--track-timer
                   (run-with-timer 0.1 0.1 #'nael-hover--follow-mouse)))
            ((and (not pos) nael-hover--track-timer)
             (cancel-timer nael-hover--track-timer)
             (setq nael-hover--track-timer nil))))))

(defun nael-hover--follow-mouse ()
  "Track the mouse when it moved where `help-echo' is not evaluated."
  (pcase-let ((`(,buffer . ,_) nael-hover--tracked)
              (mouse (nael-hover--mouse-position)))
    (cond ((not (buffer-live-p buffer))
           (when nael-hover--track-timer
             (cancel-timer nael-hover--track-timer))
           (setq nael-hover--tracked nil
                 nael-hover--track-timer nil))
          ((equal mouse nael-hover--tracked))
          ((eq (car mouse) buffer)
           (nael-hover--track buffer (cdr mouse)))
          (t (nael-hover--track buffer nil)))))

(defun nael-hover--help-echo (window object pos)
  "Track the mouse at POS in WINDOW, for the `help-echo' of OBJECT.
Return the `help-echo' text property at POS, if any."
  (let ((buffer (if (overlayp object) (overlay-buffer object)
                  (window-buffer window))))
    (when (buffer-live-p buffer)
      (with-current-buffer buffer
        (nael-hover--track buffer (and (integerp pos) pos))
        (let ((help (and (integerp pos) (< pos (point-max))
                         (get-text-property pos 'help-echo))))
          (if (functionp help)
              (funcall help window (current-buffer) pos)
            help))))))

;;;###autoload
(define-minor-mode nael-hover-mode
  "Show a tooltip for the Lean term under the mouse.
See `nael-hover-function'."
  :group 'nael-hover
  (when nael-hover--overlay
    (delete-overlay nael-hover--overlay)
    (setq nael-hover--overlay nil))
  (nael-hover-hide)
  (when nael-hover-mode
    (save-restriction
      (widen)
      ;; Text inserted at either end belongs to the overlay.
      (setq nael-hover--overlay (make-overlay (point-min) (point-max) nil nil t)))
    (overlay-put nael-hover--overlay 'help-echo #'nael-hover--help-echo)
    (overlay-put nael-hover--overlay 'nael-hover t)))

;;;; Lean buffers:

(defun nael-hover-lean (pos callback)
  "Request the server's hover information at POS for CALLBACK.
For `nael-hover-function' in Lean buffers."
  (when (and (fboundp 'eglot-managed-p) (eglot-managed-p)
             (eglot-server-capable :hoverProvider))
    (let ((buffer (current-buffer)))
      (eglot--signal-textDocument/didChange)
      (jsonrpc-async-request
       (eglot-current-server) :textDocument/hover
       (save-excursion
         (save-restriction
           (widen)
           (goto-char pos)
           (eglot--TextDocumentPositionParams)))
       :timeout 10
       :success-fn
       (lambda (hover)
         (let ((contents (plist-get hover :contents))
               (range (plist-get hover :range)))
           (when (and contents (not (seq-empty-p contents))
                      (buffer-live-p buffer))
             (with-current-buffer buffer
               (let ((region (and range (eglot-range-region range))))
                 (funcall callback (eglot--hover-info contents)
                          (car region) (cdr region)))))))
       :error-fn #'ignore
       :timeout-fn #'ignore)
      t)))

(provide 'nael-hover)

;;; nael-hover.el ends here
