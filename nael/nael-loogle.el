;;; nael-loogle.el --- Search Lean theorems with Loogle  -*- lexical-binding: t; -*-

;; Copyright © 2026 Mekeor Melire

;; SPDX-License-Identifier: GPL-3.0-only

;; This is licensed under GNU General Public License (version 3 only),
;; see LICENSE.GPL3.

;;; Commentary:

;; Loogle (https://loogle.lean-lang.org) searches the declarations of
;; Lean's core libraries and Mathlib by name and by type:
;;
;; - `Real.sin' finds declarations mentioning `Real.sin',
;; - `"differ"' finds declarations whose name contains "differ",
;; - `_ * (_ ^ _)' finds declarations whose type contains that pattern,
;; - `|- tsum _ = _ * tsum _' finds declarations whose conclusion
;;   matches, and
;; - `Real.sin, "two", tsum, _ * _' combines several of these.
;;
;; `nael-loogle' (C-c C-l in `nael-mode') shows the results in a buffer,
;; from which RET inserts a name where you searched, `o' opens its
;; documentation, and `w' copies it.  `nael-loogle-insert' instead
;; offers the results for completion and inserts the chosen name.
;;
;; Loogle is a web service: your query is sent to `nael-loogle-url'.
;; It searches the current Mathlib, which may differ from the version of
;; your project.

;;; Code:

(require 'cl-lib)
(require 'button)
(require 'url)
(require 'url-http)
(require 'nael)

(defvar url-http-end-of-headers)
(defvar nael-infoview--source)

(defgroup nael-loogle nil
  "Search Lean theorems with Loogle."
  :group 'nael
  :prefix "nael-loogle-")

(defcustom nael-loogle-url "https://loogle.lean-lang.org/json"
  "URL of the JSON interface of Loogle."
  :type 'string
  :group 'nael-loogle)

(defcustom nael-loogle-docs-url
  "https://leanprover-community.github.io/mathlib4_docs/"
  "Base URL of the documentation of Lean's libraries and Mathlib."
  :type 'string
  :group 'nael-loogle)

(defcustom nael-loogle-timeout 30
  "Seconds to wait for Loogle in `nael-loogle-insert'."
  :type 'number
  :group 'nael-loogle)

(defface nael-loogle-name
  '((t :inherit font-lock-function-name-face :weight bold))
  "Face for the names of declarations found by Loogle."
  :group 'nael-loogle)

(defvar nael-loogle-history nil
  "History of Loogle queries.")

;;;; Requests:

(defun nael-loogle--parse-response ()
  "Parse the JSON response in the current `url-retrieve' buffer."
  (goto-char (point-min))
  (if (not (and (boundp 'url-http-end-of-headers) url-http-end-of-headers))
      (list :error "No response from Loogle")
    (let ((status (and (looking-at "HTTP/[0-9.]+ \\([0-9]+\\)")
                       (string-to-number (match-string 1)))))
      (goto-char url-http-end-of-headers)
      (condition-case err
          (json-parse-string
           (decode-coding-string
            (buffer-substring-no-properties (point) (point-max)) 'utf-8)
           :object-type 'plist :array-type 'list
           :null-object nil :false-object nil)
        (error (list :error (format "Invalid response from Loogle (HTTP %s): %s"
                                    status (error-message-string err))))))))

(defun nael-loogle--request-url (query)
  "Return the URL that asks Loogle for QUERY."
  (concat nael-loogle-url "?q=" (url-hexify-string query)))

(defun nael-loogle--retrieve (url parse callback)
  "Fetch URL without waiting, then call CALLBACK with what PARSE returns.
PARSE is called in the response buffer.  If fetching fails, or takes
more than `nael-loogle-timeout' seconds, CALLBACK gets a plist with an
:error instead.  CALLBACK is called exactly once, from a timer."
  (let* (done timer
         (finish (lambda (value)
                   (unless done
                     (setq done t)
                     (when timer (cancel-timer timer))
                     ;; Not from the process sentinel, where C-g
                     ;; would not quit a prompt of CALLBACK.
                     (run-at-time 0 nil callback value))))
         (buffer (url-retrieve url
                               (lambda (status)
                                 (let ((value (if-let* ((err (plist-get status :error)))
                                                  (list :error (format "%S" err))
                                                (funcall parse))))
                                   (kill-buffer (current-buffer))
                                   (funcall finish value)))
                               nil t t)))
    (setq timer
          (run-at-time nael-loogle-timeout nil
                       (lambda ()
                         (when (buffer-live-p buffer)
                           (when-let* ((process (get-buffer-process buffer)))
                             (delete-process process))
                           (kill-buffer buffer))
                         (funcall finish (list :error (format "No response from %s"
                                                              (url-host (url-generic-parse-url url))))))))))

(defun nael-loogle--request (query callback)
  "Ask Loogle for QUERY and call CALLBACK with the parsed response."
  (nael-loogle--retrieve (nael-loogle--request-url query)
                         #'nael-loogle--parse-response callback))

;;;; Hits:

(defun nael-loogle-docs-url (hit)
  "Return the URL of the documentation of HIT."
  (concat nael-loogle-docs-url
          (string-replace "." "/" (plist-get hit :module))
          ".html#" (plist-get hit :name)))

(defun nael-loogle--signature (hit)
  "Return the signature of HIT, its name followed by its type."
  (concat (plist-get hit :name) (plist-get hit :type)))

(defun nael-loogle--read-query (prompt)
  "Read a Loogle query with PROMPT, defaulting to the region or symbol."
  (let ((default (if (use-region-p)
                     (buffer-substring-no-properties (region-beginning)
                                                     (region-end))
                   (thing-at-point 'symbol t))))
    (read-string (if default
                     (format "%s (default %s): " prompt default)
                   (concat prompt ": "))
                 nil 'nael-loogle-history default)))

;;;; Results buffer:

(defvar-local nael-loogle--query nil
  "The query whose results the buffer shows.")

(defvar-local nael-loogle--origin nil
  "Marker where `nael-loogle' was called, for inserting names.")

(defvar-keymap nael-loogle-mode-map
  :doc "Keymap for `nael-loogle-mode'."
  :parent special-mode-map
  "RET" #'nael-loogle-insert-name
  "o" #'nael-loogle-browse-docs
  "w" #'nael-loogle-copy-name
  "n" #'nael-loogle-next
  "p" #'nael-loogle-previous
  "TAB" #'nael-loogle-next
  "<backtab>" #'nael-loogle-previous
  "s" #'nael-loogle
  "g" #'nael-loogle-revert)

(define-derived-mode nael-loogle-mode special-mode "Loogle"
  "Major mode for the results of Loogle searches.

\\{nael-loogle-mode-map}"
  :group 'nael-loogle
  (setq-local truncate-lines nil)
  (setq-local word-wrap t)
  (setq-local revert-buffer-function
              (lambda (&rest _) (nael-loogle-revert))))

(defun nael-loogle--insert-hit (hit)
  "Insert HIT, a declaration found by Loogle."
  (let ((start (point))
        (doc (plist-get hit :doc)))
    (insert (propertize (plist-get hit :name) 'face 'nael-loogle-name))
    (insert (substring (nael-fontify-string (nael-loogle--signature hit))
                       (length (plist-get hit :name)))
            "\n")
    (insert "  " (propertize (plist-get hit :module) 'face 'shadow) "\n")
    (when (and doc (not (string-blank-p doc)))
      (insert "  " (propertize (car (split-string (string-trim doc) "\n"))
                               'face 'font-lock-doc-face)
              "\n"))
    (insert "\n")
    (put-text-property start (point) 'nael-loogle-hit hit)))

(defun nael-loogle--render (query response)
  "Show RESPONSE of Loogle for QUERY in the current buffer."
  (let ((inhibit-read-only t))
    (erase-buffer)
    (setq header-line-format
          (concat (propertize "Loogle: " 'face 'bold) query))
    (if-let* ((err (plist-get response :error)))
        (progn
          (insert (propertize "Error: " 'face 'error) err "\n")
          (when-let* ((suggestions (plist-get response :suggestions)))
            (insert "\nDid you mean:\n")
            (dolist (suggestion suggestions)
              (insert "  ")
              (insert-text-button suggestion
                                  'action (lambda (_) (nael-loogle suggestion))
                                  'help-echo "RET: search for this")
              (insert "\n"))))
      (insert (propertize (string-trim (or (plist-get response :header) ""))
                          'face 'shadow)
              "\n\n")
      (let ((hits (plist-get response :hits)))
        (if hits
            (mapc #'nael-loogle--insert-hit hits)
          (insert "No declarations found.\n"))
        (when (< (length hits) (or (plist-get response :count) 0))
          (insert (propertize
                   (format "Showing %d of %d.  Refine the query for more.\n"
                           (length hits) (plist-get response :count))
                   'face 'shadow)))))
    (goto-char (point-min))
    (unless (plist-get response :error)
      (nael-loogle-next))))

;;;###autoload
(defun nael-loogle (query &optional insert)
  "Search Lean declarations with Loogle for QUERY.
QUERY is a name such as Real.sin, a part of a name in quotes such as
\"comm\", a pattern such as _ * (_ + _), a conclusion such as
|- _ < _ → _, or several of these separated by commas.  See the
Commentary of `nael-loogle' for details.
With a prefix argument INSERT, offer the results for completion and
insert the chosen name instead, see `nael-loogle-insert'."
  (interactive (list (nael-loogle--read-query
                      (if current-prefix-arg "Loogle insert" "Loogle"))
                     current-prefix-arg))
  (when (string-blank-p query)
    (user-error "Empty query"))
  (if (and insert (not (derived-mode-p 'nael-loogle-mode)))
      (nael-loogle-insert query)
    (nael-loogle--search query)))

(defun nael-loogle--search (query)
  "Search Loogle for QUERY and show the results in the *Loogle* buffer."
  (let ((origin (cond ((derived-mode-p 'nael-loogle-mode) nael-loogle--origin)
                      ((derived-mode-p 'nael-mode) (point-marker))
                      ((markerp (bound-and-true-p nael-infoview--source))
                       (copy-marker nael-infoview--source))))
        (buffer (get-buffer-create "*Loogle*")))
    (with-current-buffer buffer
      (unless (derived-mode-p 'nael-loogle-mode)
        (nael-loogle-mode))
      (setq nael-loogle--query query
            nael-loogle--origin origin)
      (let ((inhibit-read-only t))
        (erase-buffer)
        (insert (propertize (format "Searching Loogle for %s…" query)
                            'face 'shadow))))
    (display-buffer buffer)
    (nael-loogle--request
     query
     (lambda (response)
       (when (buffer-live-p buffer)
         (with-current-buffer buffer
           (when (equal nael-loogle--query query)
             (nael-loogle--render query response)
             (when-let* ((window (get-buffer-window buffer t)))
               (set-window-point window (point))))))))))

(defun nael-loogle-revert ()
  "Search Loogle again for the query of the current buffer."
  (interactive)
  (when nael-loogle--query
    (nael-loogle--search nael-loogle--query)))

(defun nael-loogle--hit ()
  "Return the hit at point, or signal an error."
  (or (get-text-property (point) 'nael-loogle-hit)
      (user-error "No declaration at point")))

(defun nael-loogle--hit-start (pos)
  "Return the start of the hit at POS."
  (if (and (> pos (point-min))
           (eq (get-text-property (1- pos) 'nael-loogle-hit)
               (get-text-property pos 'nael-loogle-hit)))
      (or (previous-single-property-change pos 'nael-loogle-hit) (point-min))
    pos))

(defun nael-loogle-next (&optional n)
  "Move to the next hit, or N hits forward; backward if N is negative."
  (interactive "p")
  (let ((n (or n 1)))
    (dotimes (_ (abs n))
      (let ((pos (if (> n 0)
                     (next-single-property-change (point) 'nael-loogle-hit)
                   (let ((start (nael-loogle--hit-start (point))))
                     (and (> start (point-min))
                          (nael-loogle--hit-start (1- start)))))))
        (when (and pos (get-text-property pos 'nael-loogle-hit))
          (goto-char pos))))))

(defun nael-loogle-previous (&optional n)
  "Move to the previous hit, or N hits backward."
  (interactive "p")
  (nael-loogle-next (- (or n 1))))

(defun nael-loogle-copy-name ()
  "Copy the name of the hit at point to the kill ring."
  (interactive)
  (kill-new (plist-get (nael-loogle--hit) :name))
  (message "Copied %s" (current-kill 0)))

(defun nael-loogle-browse-docs ()
  "Open the documentation of the hit at point."
  (interactive)
  (browse-url (nael-loogle-docs-url (nael-loogle--hit))))

(defun nael-loogle-insert-name ()
  "Insert the name of the hit at point where Loogle was called."
  (interactive)
  (let ((name (plist-get (nael-loogle--hit) :name))
        (origin nael-loogle--origin))
    (unless (and (markerp origin) (buffer-live-p (marker-buffer origin)))
      (user-error "No Lean buffer to insert into; use w to copy instead"))
    (pop-to-buffer (marker-buffer origin)
                   '(display-buffer-reuse-window display-buffer-use-some-window))
    (goto-char origin)
    (insert name)
    (set-marker origin (point))))

;;;; Completion:

;;;###autoload
(defun nael-loogle-insert (query)
  "Search Loogle for QUERY and insert the name of the chosen declaration.
The candidates are annotated with their types.  The name is inserted
where point was when you started the search."
  (interactive (list (nael-loogle--read-query "Loogle insert")))
  (let ((origin (point-marker)))
    (message "Searching Loogle…")
    (nael-loogle--request
     query
     (lambda (response)
       (when (buffer-live-p (marker-buffer origin))
         (with-current-buffer (marker-buffer origin)
           (condition-case err
               (with-local-quit
                 (when-let* ((name (nael-loogle--choose-hit query response)))
                   (save-excursion
                     (goto-char origin)
                     (insert name))
                   (when (eq (window-buffer) (current-buffer))
                     (goto-char (+ origin (length name))))))
             (user-error (message "%s" (error-message-string err))))))))))

(defun nael-loogle--choose-hit (query response)
  "Return the name of a declaration chosen among the hits of RESPONSE.
QUERY is the query that RESPONSE answers."
  (let* ((hits (plist-get response :hits))
         (table (mapcar (lambda (hit) (cons (plist-get hit :name) hit)) hits)))
    (cond
     ((plist-get response :error)
      (user-error "Loogle: %s%s" (plist-get response :error)
                  (if-let* ((s (plist-get response :suggestions)))
                      (format " (did you mean %s?)" (string-join s ", "))
                    "")))
     ((null hits) (user-error "Loogle found nothing for %s" query)))
    (let ((completion-extra-properties
           (list :annotation-function
                 (lambda (name)
                   (let ((hit (cdr (assoc name table))))
                     (concat (propertize (plist-get hit :type)
                                         'face 'completions-annotations)
                             (propertize (concat "  " (plist-get hit :module))
                                         'face 'shadow)))))))
      (completing-read
       (format "Declaration (%d of %d): "
               (length hits) (plist-get response :count))
       (lambda (string pred action)
         (if (eq action 'metadata)
             '(metadata (category . nael-loogle)
                        (display-sort-function . identity))
           (complete-with-action action table string pred)))
       nil t))))

(provide 'nael-loogle)

;;; nael-loogle.el ends here
