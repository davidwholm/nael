;;; nael-rpc.el --- Lean RPC and interactive code for Nael  -*- lexical-binding: t; -*-

;; Copyright © 2026 Mekeor Melire

;; SPDX-License-Identifier: GPL-3.0-only

;; This is licensed under GNU General Public License (version 3 only),
;; see LICENSE.GPL3.

;;; Commentary:

;; The Lean server offers richer information than plain LSP through
;; remote procedure calls (RPC), which VS Code's infoview uses: goals
;; whose sub-terms carry references to the elaborator's information
;; about them, so that the client can ask for their types,
;; documentation and definitions, and goal diffs that mark what a
;; tactic changed.
;;
;; This file implements the client side of that protocol:
;;
;; - `nael-rpc-call' calls an RPC method, connecting an RPC session for
;;   the buffer's file first if needed, keeping it alive, and
;;   reconnecting when the server restarted the file.
;;
;; - `nael-rpc-render-code' turns the server's "tagged text" into a
;;   string whose characters know the sub-term they belong to, see
;;   `nael-rpc-subexprs-at'.
;;
;; - `nael-rpc-release' frees the server's objects that references
;;   point to, once they are no longer displayed.

;;; Code:

(require 'cl-lib)
(require 'eglot)
(require 'nael-eglot)

(defgroup nael-rpc nil
  "Lean's remote procedure calls, for interactive goals."
  :group 'nael
  :prefix "nael-rpc-")

(defcustom nael-rpc-keep-alive-interval 10
  "Seconds between keep-alive notifications for RPC sessions.
The Lean server closes sessions that are silent for 30 seconds."
  :type 'number
  :group 'nael-rpc)

(defcustom nael-rpc-timeout 30
  "Seconds to wait for the result of a remote procedure call."
  :type 'number
  :group 'nael-rpc)

(defconst nael-rpc--needs-reconnect -32900
  "JSON-RPC error code for an outdated RPC session.")

;;;; Sessions:

(defvar-local nael-rpc--session nil
  "Identifier of the RPC session for the buffer's file, or nil.")

(defvar-local nael-rpc--waiting nil
  "Callbacks waiting for the RPC session that is being connected.")

(defvar nael-rpc--keep-alive-timer nil
  "Timer that keeps all RPC sessions alive.")

(defun nael-rpc--uri ()
  "Return the URI of the current buffer's file."
  (eglot-path-to-uri buffer-file-name))

(defun nael-rpc--live-p ()
  "Return non-nil if the current buffer has a live Lean server."
  (and (eglot-managed-p)
       (when-let* ((server (eglot-current-server)))
         (jsonrpc-running-p server))))

(defun nael-rpc--buffers ()
  "Return the buffers that have an RPC session."
  (seq-filter (lambda (b) (buffer-local-value 'nael-rpc--session b))
              (buffer-list)))

(defun nael-rpc--keep-alive ()
  "Notify the server that all RPC sessions are still in use."
  (let ((buffers (nael-rpc--buffers)))
    (dolist (buffer buffers)
      (with-current-buffer buffer
        (if (nael-rpc--live-p)
            (jsonrpc-notify (eglot-current-server) :$/lean/rpc/keepAlive
                            (list :uri (nael-rpc--uri)
                                  :sessionId nael-rpc--session))
          (nael-rpc-disconnect))))
    (unless (nael-rpc--buffers)
      (cancel-timer nael-rpc--keep-alive-timer)
      (setq nael-rpc--keep-alive-timer nil))))

(defun nael-rpc--finish-connect (buffer session)
  "Record SESSION for BUFFER and run the callbacks waiting for it."
  (when (buffer-live-p buffer)
    (with-current-buffer buffer
      (let ((waiting (nreverse nael-rpc--waiting)))
        (setq nael-rpc--session session
              nael-rpc--waiting nil)
        (when (and session (not nael-rpc--keep-alive-timer))
          (setq nael-rpc--keep-alive-timer
                (run-with-timer nael-rpc-keep-alive-interval
                                nael-rpc-keep-alive-interval
                                #'nael-rpc--keep-alive)))
        (dolist (callback waiting)
          (funcall callback session))))))

(defun nael-rpc--with-session (buffer callback)
  "Call CALLBACK with the RPC session of BUFFER, connecting if necessary.
Call it with nil if no session can be connected."
  (with-current-buffer buffer
    (cond
     ((not (nael-rpc--live-p)) (funcall callback nil))
     (nael-rpc--session (funcall callback nael-rpc--session))
     (nael-rpc--waiting (push callback nael-rpc--waiting))
     (t
      (setq nael-rpc--waiting (list callback))
      (let ((fail (lambda (&rest _) (nael-rpc--finish-connect buffer nil))))
        (jsonrpc-async-request
         (eglot-current-server) :$/lean/rpc/connect
         (list :uri (nael-rpc--uri))
         :timeout nael-rpc-timeout
         :success-fn (lambda (result)
                       (nael-rpc--finish-connect
                        buffer (plist-get result :sessionId)))
         :error-fn fail
         :timeout-fn fail))))))

(defun nael-rpc-disconnect ()
  "Forget the RPC session of the current buffer.
The server closes it once it no longer receives keep-alive
notifications."
  (setq nael-rpc--session nil
        nael-rpc--waiting nil))

;;;; Calls:

(defun nael-rpc-call (buffer pos method params callback &optional error-callback)
  "Call the RPC METHOD with PARAMS at POS in BUFFER.
If PARAMS is nil, use the text document position of POS, which is what
methods such as Lean.Widget.getInteractiveGoals take.  Call CALLBACK
with the result.  On error or timeout, call ERROR-CALLBACK without
arguments, or CALLBACK with nil if ERROR-CALLBACK is nil.  Return
non-nil if the call was attempted."
  (when (and (buffer-live-p buffer)
             (with-current-buffer buffer (nael-rpc--live-p)))
    (let ((retried nil)
          (fail (lambda (&rest _)
                  (if error-callback
                      (funcall error-callback)
                    (funcall callback nil)))))
      (cl-labels
          ((call (session)
             (if (not (and session (buffer-live-p buffer)))
                 (funcall fail)
               (with-current-buffer buffer
                 (let ((position (save-excursion
                                   (save-restriction
                                     (widen)
                                     (goto-char pos)
                                     (eglot--TextDocumentPositionParams)))))
                   (jsonrpc-async-request
                    (eglot-current-server) :$/lean/rpc/call
                    (append position
                            (list :sessionId session
                                  :method method
                                  :params (or params position)))
                    :timeout nael-rpc-timeout
                    :success-fn callback
                    :error-fn
                    (lambda (err)
                      (if (and (not retried)
                               (eql (plist-get err :code)
                                    nael-rpc--needs-reconnect)
                               (buffer-live-p buffer))
                          (progn
                            (setq retried t)
                            (with-current-buffer buffer
                              (when (equal nael-rpc--session session)
                                (nael-rpc-disconnect)))
                            (nael-rpc--with-session buffer #'call))
                        (funcall fail)))
                    :timeout-fn fail))))))
        (nael-rpc--with-session buffer #'call)
        t))))

(defun nael-rpc-ref-p (object)
  "Return non-nil if OBJECT is a reference to an object on the server."
  (and (consp object) (eq (car object) :p) (null (cddr object))))

(defun nael-rpc-collect-refs (object)
  "Return the list of server references within the JSON OBJECT."
  (let (refs)
    (cl-labels ((walk (o)
                  (cond
                   ((nael-rpc-ref-p o) (push o refs))
                   ((vectorp o) (mapc #'walk o))
                   ((and (consp o) (keywordp (car o)))
                    (cl-loop for (_ v) on o by #'cddr do (walk v))))))
      (walk object))
    refs))

(defun nael-rpc-release (buffer refs)
  "Tell the server that BUFFER no longer uses the references REFS."
  (when (and refs (buffer-live-p buffer))
    (with-current-buffer buffer
      (when (and nael-rpc--session (nael-rpc--live-p))
        (jsonrpc-notify (eglot-current-server) :$/lean/rpc/release
                        (list :uri (nael-rpc--uri)
                              :sessionId nael-rpc--session
                              :refs (vconcat refs)))))))

;;;; Interactive code:

(defface nael-rpc-diff-inserted
  '((((class color) (background light)) :background "#d8f0d8" :extend nil)
    (((class color) (background dark)) :background "#2a4a2a" :extend nil)
    (t :inherit diff-added))
  "Face for parts of a goal that the tactic at point inserted or changed."
  :group 'nael-rpc)

(defface nael-rpc-diff-removed
  '((((class color) (background light)) :background "#f6d8d8" :extend nil)
    (((class color) (background dark)) :background "#552a2a" :extend nil)
    (t :inherit diff-removed))
  "Face for parts of a goal that the tactic at point will remove or change."
  :group 'nael-rpc)

(defun nael-rpc-diff-face (status)
  "Return the face for the diff STATUS of a sub-term, or nil."
  (pcase status
    ((or "wasChanged" "wasInserted") 'nael-rpc-diff-inserted)
    ((or "willChange" "willDelete" "wasDeleted" "willInsert")
     'nael-rpc-diff-removed)))

(defun nael-rpc-render-code (code)
  "Return the tagged text CODE as a string.
Every character's `nael-subexprs' property is the list of the
sub-terms it belongs to, innermost first.  A sub-term is the plist
that the server sent, with an :info reference.  Sub-terms marked by a
goal diff have the `nael-diff' property, a face."
  (cl-labels
      ((render (tt)
         (cond
          ((plist-member tt :text) (copy-sequence (plist-get tt :text)))
          ((plist-member tt :append)
           (mapconcat #'render (plist-get tt :append) ""))
          ((plist-member tt :tag)
           (let* ((tag (plist-get tt :tag))
                  (info (aref tag 0))
                  (string (render (aref tag 1)))
                  (end (length string))
                  (pos 0))
             (while (< pos end)
               (let ((next (next-single-property-change
                            pos 'nael-subexprs string end)))
                 (put-text-property
                  pos next 'nael-subexprs
                  (append (get-text-property pos 'nael-subexprs string)
                          (list info))
                  string)
                 (setq pos next)))
             (when-let* ((face (nael-rpc-diff-face
                                (plist-get info :diffStatus))))
               (put-text-property 0 end 'nael-diff face string))
             string))
          (t ""))))
    (render code)))

(defun nael-rpc-subexprs-at (pos &optional object)
  "Return the sub-terms at POS in OBJECT, innermost first."
  (get-text-property pos 'nael-subexprs object))

(defun nael-rpc-subexpr-bounds (subexpr pos)
  "Return the bounds (BEG . END) of SUBEXPR around POS in the buffer."
  (let ((in (lambda (p) (memq subexpr (get-text-property p 'nael-subexprs))))
        (beg pos) (end pos))
    (while (and (> beg (point-min)) (funcall in (1- beg)))
      (setq beg (1- beg)))
    (while (and (< end (point-max)) (funcall in end))
      (setq end (1+ end)))
    (cons beg end)))

;;;; Setup:

(defun nael-rpc--on-managed ()
  "Forget the RPC session when Eglot stops managing the buffer."
  (unless (eglot-managed-p)
    (nael-rpc-disconnect)))

(add-hook 'eglot-managed-mode-hook #'nael-rpc--on-managed)

(provide 'nael-rpc)

;;; nael-rpc.el ends here
