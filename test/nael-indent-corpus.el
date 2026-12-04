;;; nael-indent-corpus.el --- Measure indentation against real Lean code  -*- lexical-binding: t -*-

;;; Commentary:

;; Nael's indentation is a set of rules about lines, and Lean code is
;; written in many styles, so the rules are checked against a corpus of
;; existing, well-indented Lean code rather than only against examples.
;; For each non-blank line, this compares the column that
;; `nael-calculate-indentation' computes with the column the line has,
;; and whether that column is at least among the candidates that
;; repeated TAB cycles through.
;;
;; Run it with `make indent-corpus'; by default the corpus is the Init
;; and Std libraries of the toolchain of `lean' in PATH, in their
;; style: signatures continued by 4 columns and bracketed lists by 2.  Compare the
;; summary, and the reports of the lines that differ, before and after a
;; change to the indentation rules.  Some differences are styles that
;; Nael does not guess first (e.g. signatures continued by 4 columns),
;; and nested focusing dots, which need a server, are always counted.

;;; Code:

(require 'cl-lib)
(require 'nael)

(defun nael-indent-corpus-file (file)
  "Return (TOTAL MISSES NOT-CANDIDATES . DIFFERENCES) for FILE.
DIFFERENCES are (LINE ACTUAL COMPUTED CODE) for the lines whose computed
column differs from their actual one."
  (with-temp-buffer
    (insert-file-contents file)
    (delay-mode-hooks (nael-mode))
    (setq-local nael-bullet-open-function nil)
    (let ((total 0) (misses 0) (not-candidates 0) differences)
      (goto-char (point-min))
      (while (not (eobp))
        (unless (looking-at-p "[ \t]*$")
          (let ((actual (current-indentation))
                (computed (ignore-errors (nael-calculate-indentation))))
            (when (integerp computed)
              (cl-incf total)
              (unless (= computed actual)
                (cl-incf misses)
                (unless (memq actual
                              (save-excursion
                                (back-to-indentation)
                                (ignore-errors
                                  (nael--indentation-candidates computed))))
                  (cl-incf not-candidates))
                (push (list (line-number-at-pos) actual computed
                            (buffer-substring-no-properties
                             (line-beginning-position) (line-end-position)))
                      differences)))))
        (forward-line 1))
      (cl-list* total misses not-candidates (nreverse differences)))))

(defun nael-indent-corpus (directories report)
  "Measure indentation in the Lean files of DIRECTORIES.
Write the lines whose computed column differs to the file REPORT, and
return the summary line."
  (let ((total 0) (misses 0) (not-candidates 0) (files 0) lines)
    (dolist (dir directories)
      (dolist (file (directory-files-recursively dir "\\.lean\\'"))
        (cl-incf files)
        (pcase-let ((`(,n ,m ,c . ,differences) (nael-indent-corpus-file file)))
          (cl-incf total n) (cl-incf misses m) (cl-incf not-candidates c)
          (dolist (d differences)
            (push (format "%s:%d: actual %d computed %d | %s"
                          file (nth 0 d) (nth 1 d) (nth 2 d) (nth 3 d))
                  lines)))))
    (let ((summary
           (format "%d files, %d lines: %d computed differently (%.1f%%), %d not among the candidates (%.1f%%)"
                   files total misses (/ (* 100.0 misses) (max 1 total))
                   not-candidates (/ (* 100.0 not-candidates) (max 1 total)))))
      (with-temp-file report
        (insert summary "\n")
        (dolist (line (nreverse lines))
          (insert line "\n")))
      summary)))

(defun nael-indent-corpus--style (value default)
  "Return the style that the string VALUE names: a number or `align'.
Return DEFAULT if VALUE is nil or empty."
  (cond ((or (null value) (string-empty-p value)) default)
        ((equal value "align") 'align)
        (t (string-to-number value))))

(defun nael-indent-corpus-batch ()
  "Measure indentation for `make indent-corpus', see the Commentary."
  (let* ((corpus (getenv "NAEL_CORPUS"))
         (directories
          (if (and corpus (not (string-empty-p corpus)))
              (split-string corpus ":" t)
            (let ((lean (or (executable-find "lean")
                            (error "Set NAEL_CORPUS, or put `lean' in PATH"))))
              (let ((src (expand-file-name
                          "src/lean" (car (process-lines lean "--print-prefix")))))
                (list (expand-file-name "Init" src)
                      (expand-file-name "Std" src))))))
         (report (expand-file-name (or (getenv "NAEL_CORPUS_REPORT")
                                       "indent-corpus.txt")))
         (offset (getenv "NAEL_SIGNATURE_OFFSET"))
         ;; Lean's own code continues signatures by 4 columns.
         (nael-signature-indent-offset
          (nael-indent-corpus--style offset 4))
         (nael-bracket-indent-offset
          (nael-indent-corpus--style (getenv "NAEL_BRACKET_OFFSET") 2)))
    (message "%s" (nael-indent-corpus directories report))
    (message "Lines that differ: %s" report)))

(provide 'nael-indent-corpus)

;;; nael-indent-corpus.el ends here
