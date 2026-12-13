;;; nael-batch.el --- Run Nael's checks in batch mode  -*- lexical-binding: t; -*-

;; SPDX-License-Identifier: GPL-3.0-only

;;; Commentary:

;; Used by the Makefile, from the repository root:
;;
;;   emacs -Q --batch -l test/nael-batch.el -f nael-batch-compile
;;   emacs -Q --batch -l test/nael-batch.el -f nael-batch-test
;;
;; Loading this file puts `nael' and `test' in `load-path', prefers
;; source files that are newer than their byte code, and activates the
;; installed packages, so that optional ones such as Tempel are found.
;; Set NAEL_PACKAGE_DIR to use another package directory than
;; `package-user-dir', or to "none" to use no packages at all.
;;
;; `nael-batch-integration' runs the integration tests, which start a
;; real Lean server; see `nael-integration-test'.
;;
;; `nael-batch-test' runs the tests matching NAEL_TEST_SELECTOR (a
;; regexp, by default all of them) and exits with a non-zero status if
;; one fails.  `nael-batch-compile' byte-compiles all of Nael's
;; libraries, treating warnings as errors.

;;; Code:

(defconst nael-batch-root
  (file-name-directory
   (directory-file-name
    (file-name-directory (or load-file-name buffer-file-name))))
  "The root of the repository.")

(defconst nael-batch-libraries
  '("nael-input-data" "nael" "nael-input" "nael-eglot" "nael-tempel"
    "nael-rpc" "nael-hover" "nael-infoview" "nael-commands" "nael-loogle"
    "nael-simp-steps" "nael-lake" "nael-step" "nael-problems")
  "Nael's libraries, in an order in which they can be compiled.")

(setq load-prefer-newer t)

(defun nael-batch--activate-packages ()
  "Activate the installed packages, see the Commentary.
An installed `nael' package is not activated, so that it does not
shadow the libraries of this repository."
  (let ((dir (getenv "NAEL_PACKAGE_DIR")))
    (unless (equal dir "none")
      (require 'package)
      (when (and dir (not (string-empty-p dir)))
        (setq package-user-dir (expand-file-name dir)))
      (when (file-directory-p package-user-dir)
        (setq package-load-list '((nael nil) all))
        (condition-case err
            (package-initialize)
          (error (message "Could not activate packages: %s"
                          (error-message-string err))))))))

(nael-batch--activate-packages)

;; After the packages, so that this repository comes first.
(dolist (dir '("test" "nael"))
  (add-to-list 'load-path (expand-file-name dir nael-batch-root)))

(defun nael-batch-library-files ()
  "Return the files of Nael's libraries."
  (mapcar (lambda (library)
            (expand-file-name (concat "nael/" library ".el") nael-batch-root))
          nael-batch-libraries))

(defun nael-batch-compile ()
  "Byte-compile Nael's libraries and exit, failing on any warning."
  ;; Load it first, so that the `let' below binds its special variable
  ;; dynamically, not lexically.
  (require 'bytecomp)
  (let ((byte-compile-error-on-warn t)
        (failed nil))
    (dolist (file (nael-batch-library-files))
      (unless (byte-compile-file file)
        (push (file-name-nondirectory file) failed)))
    (when failed
      (message "Failed to compile: %s" (string-join (nreverse failed) ", ")))
    (kill-emacs (if failed 1 0))))

(defun nael-batch-load ()
  "Load Nael's libraries and tests."
  (dolist (library nael-batch-libraries)
    (unless (and (equal library "nael-tempel")
                 (not (locate-library "tempel")))
      (require (intern library))))
  (require 'nael-test))

(defun nael-batch-selector ()
  "Return the regexp of the tests to run."
  (let ((selector (getenv "NAEL_TEST_SELECTOR")))
    (if (and selector (not (string-empty-p selector)))
        selector
      "^nael-test-")))

(defun nael-batch-test ()
  "Run Nael's tests and exit."
  (nael-batch-load)
  (unless (locate-library "tempel")
    (message "Tempel is not installed; its tests are skipped"))
  (ert-run-tests-batch-and-exit (nael-batch-selector)))

(defun nael-batch-integration ()
  "Run Nael's integration tests, which start a Lean server, and exit."
  (nael-batch-load)
  (require 'nael-integration-test)
  (unless (executable-find "lean")
    (message "Lean is not installed; the integration tests are skipped"))
  (ert-run-tests-batch-and-exit
   (let ((selector (getenv "NAEL_TEST_SELECTOR")))
     (if (and selector (not (string-empty-p selector)))
         selector
       "^nael-integration-"))))

(provide 'nael-batch)

;;; nael-batch.el ends here
