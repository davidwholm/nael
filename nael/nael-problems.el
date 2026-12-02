;;; nael-problems.el --- List the sorries and errors of a Lean project  -*- lexical-binding: t; -*-

;; Copyright © 2026 Mekeor Melire

;; SPDX-License-Identifier: GPL-3.0-only

;; This is licensed under GNU General Public License (version 3 only),
;; see LICENSE.GPL3.

;;; Commentary:

;; `nael-list-problems' (C-c C-w in `nael-mode') lists what is left to do
;; in the current Lean project, as a worklist:
;;
;; - every `sorry' and `admit' in the project's own Lean files, with the
;;   declaration it is in, found by searching the files (and the
;;   unsaved contents of their buffers), so files need not be open;
;; - the errors and warnings that the Lean server reported for the
;;   project's files that are open in Emacs.
;;
;; The list is a compilation buffer: `n' and `p' move between entries,
;; RET visits one, `M-g n' and `M-g p' step through them from the list
;; and other buffers (in Lean buffers, they follow Flymake), and `g'
;; refreshes the list.  Errors of files that are not open appear
;; when you build the project with `nael-lake-build' (C-c C-b).

;;; Code:

(require 'cl-lib)
(require 'compile)
(require 'nael)

(defgroup nael-problems nil
  "Lists of the sorries and errors in a Lean project."
  :group 'nael
  :prefix "nael-problems-")

(defcustom nael-problems-ignored-directories
  '(".lake" "lake-packages" ".git" "build")
  "Names of directories whose Lean files are not searched for sorries."
  :type '(repeat string)
  :group 'nael-problems)

(defcustom nael-problems-show-warnings t
  "Whether the list includes the server's warnings, besides its errors."
  :type 'boolean
  :group 'nael-problems)

(defconst nael-problems--sorry-rx "\\_<\\(?:sorry\\|admit\\)\\_>"
  "Regexp for the placeholders of unfinished proofs.")

(defvar-local nael-problems--root nil
  "Root of the project whose problems the buffer lists.")

(declare-function eglot-range-region "eglot" (range &optional markers))
(declare-function nael-eglot-sorry-warning-p "nael-eglot" (diagnostic))

;;;; Collecting:

(defun nael-problems--files (root)
  "Return the Lean files of the project at ROOT, without dependencies.
Skip files whose names start with a dot, such as Emacs's lock files
.#Foo.lean, which are no Lean modules."
  (let ((ignored nael-problems-ignored-directories))
    (sort (directory-files-recursively
           root "\\`[^.].*\\.lean\\'" nil
           (lambda (dir)
             (not (member (file-name-nondirectory (directory-file-name dir))
                          ignored))))
          #'string<)))

(defun nael-problems--sorries-in-buffer ()
  "Return the sorries in the current buffer, a list of (LINE COL DECL).
COL counts characters from 0, and DECL is the enclosing declaration's
name or nil."
  (save-excursion
    (save-restriction
      (widen)
      (goto-char (point-min))
      (let ((case-fold-search nil) result)
        (while (re-search-forward nael-problems--sorry-rx nil t)
          (let ((beg (match-beginning 0)))
            (unless (save-excursion (nth 8 (syntax-ppss beg)))
              (push (list (line-number-at-pos beg)
                          (save-excursion (goto-char beg) (current-column))
                          (save-excursion
                            (goto-char beg)
                            (ignore-errors (nael-current-defun-name))))
                    result))))
        (nreverse result)))))

(defun nael-problems--sorries-in-file (file)
  "Return the sorries in FILE, see `nael-problems--sorries-in-buffer'.
Use the contents of the buffer visiting FILE, if any."
  (if-let* ((buffer (find-buffer-visiting file)))
      (with-current-buffer buffer
        (nael-problems--sorries-in-buffer))
    (with-temp-buffer
      (insert-file-contents file)
      (set-syntax-table nael-mode-syntax-table)
      (setq-local syntax-propertize-function nael--syntax-propertize-function)
      (setq-local comment-start "-- ")
      (setq-local comment-start-skip "--+[ \t]*")
      (nael-problems--sorries-in-buffer))))

(defun nael-problems--diagnostics (buffer)
  "Return the problems that the server reported for BUFFER.
Each is (LINE COL SEVERITY MESSAGE), SEVERITY being `error' or `warning'."
  (with-current-buffer buffer
    (when (bound-and-true-p nael-eglot-diagnostics)
      (save-restriction
        (widen)
        (let (result)
          (dolist (d nael-eglot-diagnostics)
            (let ((severity (pcase (plist-get d :severity)
                              (1 'error)
                              (2 (and nael-problems-show-warnings 'warning))))
                  (message (or (plist-get d :message) "")))
              (when (and severity
                         ;; The list has the sorry itself.
                         (not (nael-eglot-sorry-warning-p d)))
                (let ((beg (car (eglot-range-region (plist-get d :range)))))
                  (save-excursion
                    (goto-char beg)
                    (push (list (line-number-at-pos) (current-column)
                                severity message)
                          result))))))
          (sort result (lambda (a b) (or (< (car a) (car b))
                                         (and (= (car a) (car b))
                                              (< (cadr a) (cadr b)))))))))))

(defun nael-problems--open-buffers (root)
  "Return the alist of (FILE . BUFFER) of open Lean files in ROOT."
  (let (result)
    (dolist (buffer (buffer-list))
      (when-let* ((file (buffer-file-name buffer)))
        (with-current-buffer buffer
          (when (and (derived-mode-p 'nael-mode)
                     (file-in-directory-p file root))
            (push (cons (file-truename file) buffer) result)))))
    result))

(defun nael-problems-collect (root)
  "Return the problems of the project at ROOT.
The result is a list of (FILE LINE COL KIND TEXT), sorted by file and
position, where KIND is `error', `warning' or `sorry'."
  (let* ((root (file-truename root))
         (open (nael-problems--open-buffers root))
         (files (delete-dups
                 (append (mapcar #'file-truename (nael-problems--files root))
                         (mapcar #'car open))))
         result)
    (dolist (file files)
      (progn
        (dolist (s (nael-problems--sorries-in-file file))
          (pcase-let ((`(,line ,col ,decl) s))
            (push (list file line col 'sorry
                        (if decl (format "sorry in %s" decl) "sorry"))
                  result)))
        (when-let* ((buffer (alist-get file open nil nil #'equal)))
          (dolist (d (nael-problems--diagnostics buffer))
            (pcase-let ((`(,line ,col ,severity ,message) d))
              (push (list file line col severity message) result))))))
    (sort result
          (lambda (a b)
            (or (string< (nth 0 a) (nth 0 b))
                (and (equal (nth 0 a) (nth 0 b))
                     (or (< (nth 1 a) (nth 1 b))
                         (and (= (nth 1 a) (nth 1 b))
                              (< (nth 2 a) (nth 2 b))))))))))

;;;; Displaying:

(defvar-keymap nael-problems-mode-map
  :doc "Keymap for `nael-problems-mode'."
  "g" #'nael-problems-refresh)

(define-compilation-mode nael-problems-mode "Lean-Problems"
  "Major mode for the list of sorries and errors of a Lean project.
\\<nael-problems-mode-map>\\[nael-problems-refresh] refreshes the list.

\\{nael-problems-mode-map}"
  (setq-local compilation-error-regexp-alist '(lean))
  (setq-local compilation-scroll-output nil))

(defun nael-problems--entry-line (root problem)
  "Return the line of the list for PROBLEM, with file names relative to ROOT."
  (pcase-let ((`(,file ,line ,col ,kind ,text) problem))
    (format "%s:%d:%d: %s: %s\n"
            (file-relative-name file root) line col
            (pcase kind ('sorry "warning") (k (symbol-name k)))
            (let ((first (car (split-string (string-trim text) "\n"))))
              (if (eq kind 'sorry)
                  (propertize first 'face 'font-lock-warning-face)
                first)))))

(defun nael-problems--summary (problems)
  "Return a summary of the counts of PROBLEMS."
  (let ((count (lambda (kind) (cl-count kind problems :key #'cadddr))))
    (string-join
     (delq nil
           (list (let ((n (funcall count 'error)))
                   (format "%d error%s" n (if (= n 1) "" "s")))
                 (let ((n (funcall count 'sorry)))
                   (format "%d sorr%s" n (if (= n 1) "y" "ies")))
                 (and nael-problems-show-warnings
                      (let ((n (funcall count 'warning)))
                        (format "%d warning%s" n (if (= n 1) "" "s"))))))
     ", ")))

(defun nael-problems--render (root problems)
  "Fill the current buffer with the PROBLEMS of the project at ROOT."
  (let ((inhibit-read-only t))
    (erase-buffer)
    (setq default-directory (file-name-as-directory root)
          nael-problems--root root)
    (insert (propertize (format "Lean problems in %s: %s\n"
                                (abbreviate-file-name root)
                                (nael-problems--summary problems))
                        'face 'bold)
            (propertize (substitute-command-keys
                         "Errors are from the files open in Emacs; build \
with \\<nael-mode-map>\\[nael-lake-build] for the others.  \
\\<nael-problems-mode-map>\\[nael-problems-refresh]: refresh\n\n")
                        'face 'shadow))
    (if (null problems)
        (insert "Nothing to do.\n")
      (dolist (p problems)
        (insert (nael-problems--entry-line root p))))
    (goto-char (point-min))
    (compilation--flush-parse (point-min) (point-max))
    (setq compilation-current-error nil)
    (setq next-error-last-buffer (current-buffer))))

(defun nael-problems-refresh ()
  "Refresh the list of problems."
  (interactive)
  (let ((root (or nael-problems--root (user-error "No project"))))
    (let ((problems (nael-problems-collect root)))
      (nael-problems--render root problems)
      (message "%s" (nael-problems--summary problems)))))

;;;###autoload
(defun nael-list-problems ()
  "List the sorries and errors of the current Lean project.
Sorries are searched in all of the project's Lean files; errors and
warnings come from the files that are open.  In the list, RET visits a
problem, and \\[next-error] and \\[previous-error] step through them."
  (interactive)
  (let* ((root (file-truename
                (or (nael-project-root)
                    (user-error "Not inside a Lean project (no lean-toolchain found)"))))
         (problems (nael-problems-collect root))
         (buffer (get-buffer-create
                  (format "*Lean Problems: %s*"
                          (file-name-nondirectory (directory-file-name root))))))
    (with-current-buffer buffer
      (unless (derived-mode-p 'nael-problems-mode)
        (nael-problems-mode))
      (nael-problems--render root problems))
    (pop-to-buffer buffer)
    (message "%s" (nael-problems--summary problems))))

(provide 'nael-problems)

;;; nael-problems.el ends here
