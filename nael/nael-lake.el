;;; nael-lake.el --- Lake commands for Nael  -*- lexical-binding: t; -*-

;; Copyright © 2026 Mekeor Melire

;; SPDX-License-Identifier: GPL-3.0-only

;; This is licensed under GNU General Public License (version 3 only),
;; see LICENSE.GPL3.

;;; Commentary:

;; Commands for Lake, Lean's build tool, in the current Lean project:
;;
;; - `nael-lake' (C-c C-o in `nael-mode') is a menu of all of them.
;; - `nael-lake-build-target', `nael-lake-clean', `nael-lake-exe',
;;   `nael-lake-test', `nael-lake-lint' and `nael-lake-shake' run the
;;   respective Lake commands in a compilation buffer, whose errors link
;;   to their locations.
;; - `nael-lake-update' updates the dependencies, and
;;   `nael-lake-cache-get' downloads Mathlib's build cache.  Afterwards,
;;   they offer to restart the Lean server, which otherwise keeps using
;;   the old dependencies.
;; - `nael-lake-restart-server' restarts the Lean server of the project.
;;   When you save the Lake configuration, the toolchain or the manifest,
;;   Nael offers to do so, see `nael-lake-restart-on-config-change'.

;;; Code:

(require 'cl-lib)
(require 'compile)
(require 'transient)
(require 'nael)

(declare-function eglot-current-server "eglot" ())
(declare-function eglot-reconnect "eglot" (server &optional interactive))
(declare-function eglot-managed-p "eglot" ())

(defgroup nael-lake nil
  "Lake commands in `nael-mode'."
  :group 'nael
  :prefix "nael-lake-")

(defcustom nael-lake-cache-command "exe cache get"
  "Lake arguments that download the build cache of Mathlib.
Mathlib provides `lake exe cache get'.  For packages that use Lake's own
cache service, use \"cache get\"."
  :type 'string
  :group 'nael-lake)

(defcustom nael-lake-restart-on-config-change 'ask
  "Whether to restart the Lean server when the Lake configuration changes.
This applies when you save `lakefile.lean', `lakefile.toml',
`lean-toolchain' or `lake-manifest.json', and after `nael-lake-update'
and `nael-lake-cache-get' finish.  If `ask', ask first."
  :type '(choice (const :tag "Ask" ask)
                 (const :tag "Always" t)
                 (const :tag "Never" nil))
  :group 'nael-lake)

(defconst nael-lake-config-files
  '("lakefile.lean" "lakefile.toml" "lean-toolchain" "lake-manifest.json")
  "Files whose change requires restarting the Lean server.")

;;;; Project information:

(defun nael-lake--root ()
  "Return the root of the current Lean project, or signal an error."
  (or (nael-project-root)
      (user-error "Not inside a Lean project (no lean-toolchain found)")))

(defun nael-lake--file-string (file)
  "Return the contents of FILE in the current project, or nil."
  (let ((file (expand-file-name file (nael-lake--root))))
    (when (file-readable-p file)
      (with-temp-buffer
        (insert-file-contents file)
        (buffer-string)))))

(defun nael-lake-targets (kind)
  "Return the names of the targets of KIND in the Lake configuration.
KIND is `exe' for executables or `lib' for libraries."
  (let ((toml (nael-lake--file-string "lakefile.toml"))
        (lean (nael-lake--file-string "lakefile.lean"))
        names)
    (when toml
      (let ((table (pcase kind ('exe "lean_exe") ('lib "lean_lib")))
            (start 0))
        (while (string-match (concat "^\\[\\[" table "\\]\\]") toml start)
          (setq start (match-end 0))
          ;; The name is in the table, before the next table.
          (let ((end (or (string-match "^\\[" toml start) (length toml))))
            (when (string-match "^name[ \t]*=[ \t]*\"\\([^\"]+\\)\"" toml start)
              (when (< (match-beginning 0) end)
                (push (match-string 1 toml) names)))
            (setq start end)))))
    (when lean
      (let ((keyword (pcase kind ('exe "lean_exe") ('lib "lean_lib")))
            (start 0))
        (while (string-match
                (concat "^\\(?:@\\[[^]\n]*\\][ \t]*\\)?" keyword
                        "[ \t]+\\(?:«\\([^»\n]+\\)»\\|\\([^ \t\n]+\\)\\)")
                lean start)
          (setq start (match-end 0))
          (push (or (match-string 1 lean) (match-string 2 lean)) names))))
    (nreverse names)))

(defun nael-lake-dependencies ()
  "Return the names of the dependencies in the Lake manifest."
  (when-let* ((json (nael-lake--file-string "lake-manifest.json")))
    (mapcar (lambda (package) (plist-get package :name))
            (plist-get (json-parse-string json :object-type 'plist
                                          :array-type 'list)
                       :packages))))

;;;; Running Lake:

(defun nael-lake-run (args &optional comint restart)
  "Run Lake with ARGS, a string, in the root of the current project.
If COMINT is non-nil, the compilation buffer accepts input.  If RESTART
is non-nil, offer to restart the Lean server once Lake succeeds."
  (let* ((root (nael-lake--root))
         (default-directory root)
         (buffer (compile (concat nael-lake-program " " args) comint)))
    (when (and restart (buffer-live-p buffer))
      (with-current-buffer buffer
        (add-hook 'compilation-finish-functions
                  (lambda (_buffer status)
                    (when (string-prefix-p "finished" status)
                      (nael-lake-maybe-restart-server
                       root (format "`lake %s' finished" args))))
                  nil t)))
    buffer))

(defun nael-lake--read-args (prompt)
  "Read additional Lake arguments with PROMPT, if `current-prefix-arg'."
  (if current-prefix-arg
      (let ((args (read-string prompt)))
        (if (string-blank-p args) "" (concat " " args)))
    ""))

;;;###autoload
(defun nael-lake-build-target (target)
  "Build TARGET of the current Lean project with `lake build'.
TARGET is a library, an executable or a module such as Foo.Bar."
  (interactive
   (list (completing-read "Build target: "
                          (append (nael-lake-targets 'lib)
                                  (nael-lake-targets 'exe))
                          nil nil)))
  (nael-lake-run (concat "build " (shell-quote-argument target))))

;;;###autoload
(defun nael-lake-clean ()
  "Remove the build outputs of the current Lean project."
  (interactive)
  (when (yes-or-no-p "Remove the build outputs of this project? ")
    (nael-lake-run "clean")))

;;;###autoload
(defun nael-lake-exe (exe args)
  "Build the executable EXE and run it with ARGS, a string.
ARGS is split into words like a shell command line, so quotes group
words, but nothing in it is expanded: `*' reaches the program as is.
The compilation buffer accepts input for the program."
  (interactive
   (let ((exes (nael-lake-targets 'exe)))
     (list (completing-read "Run executable: " exes nil nil nil nil (car exes))
           (read-string "Arguments: "))))
  (nael-lake-run (concat "exe "
                         (mapconcat #'shell-quote-argument
                                    (cons exe (split-string-shell-command args))
                                    " "))
                 t))

;;;###autoload
(defun nael-lake-update (&optional dependency)
  "Update the dependencies of the current Lean project.
With a prefix argument, update only DEPENDENCY, read with completion.
Afterwards, offer to restart the Lean server."
  (interactive
   (list (and current-prefix-arg
              (completing-read "Update dependency: "
                               (nael-lake-dependencies) nil t))))
  (nael-lake-run (concat "update"
                         (if dependency
                             (concat " " (shell-quote-argument dependency))
                           ""))
                 nil t))

;;;###autoload
(defun nael-lake-cache-get ()
  "Download Mathlib's build cache, see `nael-lake-cache-command'.
Afterwards, offer to restart the Lean server."
  (interactive)
  (nael-lake-run nael-lake-cache-command nil t))

;;;###autoload
(defun nael-lake-test ()
  "Run the test driver of the current Lean project with `lake test'.
With a prefix argument, read additional arguments."
  (interactive)
  (nael-lake-run (concat "test" (nael-lake--read-args "lake test arguments: "))))

;;;###autoload
(defun nael-lake-lint ()
  "Run the lint driver of the current Lean project with `lake lint'.
With a prefix argument, read additional arguments."
  (interactive)
  (nael-lake-run (concat "lint" (nael-lake--read-args "lake lint arguments: "))))

;;;###autoload
(defun nael-lake-shake (&optional module)
  "Find unused imports with `lake shake'.
With a prefix argument, check only the modules reachable from MODULE."
  (interactive
   (list (and current-prefix-arg
              (read-string "Module: " (car (nael-lake-targets 'lib))))))
  (nael-lake-run (concat "shake"
                         (if module (concat " " (shell-quote-argument module)) ""))))

;;;; Restarting the server:

(defun nael-lake--servers (root)
  "Return the Lean servers of Nael buffers in the project at ROOT."
  (let (servers)
    (dolist (buffer (buffer-list))
      (with-current-buffer buffer
        (when (and (derived-mode-p 'nael-mode)
                   (fboundp 'eglot-managed-p)
                   (eglot-managed-p)
                   (equal (nael-project-root) root))
          (when-let* ((server (eglot-current-server)))
            (cl-pushnew server servers)))))
    servers))

(defun nael-lake-restart-server (&optional root)
  "Restart the Lean server of the project at ROOT (default: current).
Restarting makes the server use changed dependencies, toolchains and
Lake configurations."
  (interactive)
  (let* ((root (or root (nael-lake--root)))
         (servers (nael-lake--servers root)))
    (if (null servers)
        (message "No Lean server runs for %s" (abbreviate-file-name root))
      (dolist (server servers)
        (eglot-reconnect server))
      (message "Restarted the Lean server of %s" (abbreviate-file-name root)))))

(defun nael-lake-maybe-restart-server (root reason)
  "Restart the Lean server of ROOT for REASON, if desired.
See `nael-lake-restart-on-config-change'."
  (when (and nael-lake-restart-on-config-change
             (nael-lake--servers root)
             (or (eq nael-lake-restart-on-config-change t)
                 (y-or-n-p (format "%s.  Restart the Lean server? " reason))))
    (nael-lake-restart-server root)))

(defun nael-lake--after-save ()
  "Offer to restart the Lean server after saving a Lake configuration file.
For `after-save-hook'."
  (when (and buffer-file-name
             (member (file-name-nondirectory buffer-file-name)
                     nael-lake-config-files))
    (when-let* ((root (nael-project-root)))
      (nael-lake-maybe-restart-server
       root (format "%s changed" (file-name-nondirectory buffer-file-name))))))

(add-hook 'after-save-hook #'nael-lake--after-save)

;;;; Menu:

;;;###autoload (autoload 'nael-lake "nael-lake" nil t)
(transient-define-prefix nael-lake ()
  "Run a Lake command in the current Lean project."
  [["Build"
    ("b" "Build" nael-lake-build)
    ("t" "Build target…" nael-lake-build-target)
    ("f" "Elaborate this file" nael-compile-file)
    ("c" "Clean" nael-lake-clean)
    ("x" "Run executable…" nael-lake-exe)]
   ["Dependencies"
    ("u" "Update (C-u: one)" nael-lake-update)
    ("g" "Get Mathlib cache" nael-lake-cache-get)]
   ["Checks"
    ("T" "Test" nael-lake-test)
    ("l" "Lint" nael-lake-lint)
    ("s" "Unused imports (shake)" nael-lake-shake)]
   ["Server"
    ("r" "Restart Lean server" nael-lake-restart-server)
    ("R" "Restart this file" nael-restart-file)]])

(provide 'nael-lake)

;;; nael-lake.el ends here
