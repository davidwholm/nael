;;; nael-integration-test.el --- Tests of Nael with a real Lean server  -*- lexical-binding: t; -*-

;; SPDX-License-Identifier: GPL-3.0-only

;;; Commentary:

;; Unlike the hermetic tests of `nael-test', these tests start a real
;; Lean server, on a small project in a temporary directory, and check
;; the features that talk to it: diagnostics, inline output, goals, the
;; goal count in the mode line, the interactive infoview, sub-term
;; types, hover, hash commands and the documentation of sub-terms.
;;
;; They need `lean' (from elan) in `exec-path' and are skipped
;; otherwise.  The project uses the toolchain of that `lean', or the one
;; NAEL_LEAN_TOOLCHAIN names, e.g. "leanprover/lean4:v4.36.0".  All
;; tests share one server, which `nael-integration-shutdown' stops, as does
;; exiting Emacs.  Run them with
;; `make integration'.

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'nael)
(require 'nael-eglot)
(require 'nael-infoview)
(require 'nael-commands)

(defvar nael-integration-timeout 180
  "Seconds to wait for the server to elaborate the test file.")

(defconst nael-integration-source
  "/-- Doubles a number. -/
def double (n : Nat) : Nat := 2 * n

#eval double 21

theorem double_add (a b : Nat) : double (a + b) = double a + double b := by
  unfold double
  omega

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  · exact hp
  · exact hq

theorem unfinished : 1 + 1 = 2 := by
  sorry

def broken : Nat := \"text\"

theorem open_goal (p : Prop) (hp : p) : p ∧ p := by
  constructor
  exact hp

example (a b c : Nat) (h₁ : a = b) (h₂ : b = c) : a = c := by
  exact Eq.trans h₁ h₂

inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)
  | dot

def area : Shape → Nat
  | .circle r => 3 * r * r
"
  "The Lean file the tests work on.")

(defvar nael-integration--dir nil
  "The temporary project directory, or nil.")

(defvar nael-integration--buffer nil
  "The buffer of the test file, managed by Eglot.")

;;;; Setup:

(defun nael-integration--toolchain ()
  "Return the toolchain for the test project, or nil without Lean."
  (let ((env (getenv "NAEL_LEAN_TOOLCHAIN")))
    (if (and env (not (string-empty-p env)))
        env
      (when-let* ((lean (executable-find "lean"))
                  (version (ignore-errors
                             (car (process-lines lean "--version")))))
        (when (string-match "version \\([0-9][^ ,]*\\)" version)
          (concat "leanprover/lean4:v" (match-string 1 version)))))))

(defun nael-integration--wait (predicate what &optional timeout)
  "Process server output until PREDICATE returns non-nil, and return that.
Fail the test, naming WHAT, after TIMEOUT seconds (default 30)."
  (let ((deadline (+ (float-time) (or timeout 30)))
        result)
    (while (and (not (setq result (funcall predicate)))
                (< (float-time) deadline))
      (accept-process-output nil 0.05))
    (or result (ert-fail (format "Timed out waiting for %s" what)))))

(defun nael-integration--wait-for-elaboration (buffer)
  "Wait until the server has elaborated BUFFER and sent its diagnostics."
  (with-current-buffer buffer
    (eglot--signal-textDocument/didChange)
    (jsonrpc-request (eglot-current-server) :textDocument/waitForDiagnostics
                     (list :uri (eglot-path-to-uri buffer-file-name)
                           :version eglot--docver)
                     :timeout nael-integration-timeout))
  (nael-integration--wait
   (lambda () (buffer-local-value 'nael-eglot-diagnostics buffer))
   "the diagnostics"))

(defun nael-integration--start ()
  "Create the test project, start the server and return the test buffer."
  (let* ((toolchain (or (nael-integration--toolchain)
                        (ert-fail "No Lean toolchain")))
         (dir (file-name-as-directory
               (file-truename (make-temp-file "nael-integration" t))))
         (file (expand-file-name "Main.lean" dir)))
    (setq nael-integration--dir dir)
    (with-temp-file (expand-file-name "lean-toolchain" dir)
      (insert toolchain "\n"))
    (with-temp-file file
      (insert nael-integration-source))
    (let ((buffer (let ((nael-input-method nil)
                        (nael-mode-hook nil))
                    (find-file-noselect file))))
      (with-current-buffer buffer
        (unless (eglot-managed-p)
          (apply #'eglot (eglot--guess-contact)))
        (nael-integration--wait #'eglot-managed-p "Eglot to manage the file"))
      (nael-integration--wait-for-elaboration buffer)
      (setq nael-integration--buffer buffer))))

(defun nael-integration--buffer ()
  "Return the test buffer, starting the server if needed.
Skip the test if Lean is not installed."
  (unless (nael-integration--toolchain)
    (ert-skip "Lean is not installed"))
  (if (and (buffer-live-p nael-integration--buffer)
           (with-current-buffer nael-integration--buffer
             (and (eglot-managed-p)
                  (jsonrpc-running-p (eglot-current-server)))))
      nael-integration--buffer
    (nael-integration-shutdown)
    (nael-integration--start)))

(defun nael-integration-shutdown (&optional exiting)
  "Stop the test server and delete the test project.
If EXITING, as when Emacs exits, kill the server's process instead of
asking it to shut down, which Emacs could not wait for."
  (interactive)
  (when nael-integration--dir
    (let ((dir nael-integration--dir))
      (setq nael-integration--dir nil
            nael-integration--buffer nil)
      (dolist (server (seq-uniq (apply #'append
                                       (hash-table-values eglot--servers-by-project))))
        (when (file-equal-p (project-root (eglot--project server)) dir)
          (ignore-errors
            (if exiting
                (progn
                  ;; So that Eglot does not reconnect.
                  (setf (eglot--shutdown-requested server) t)
                  (delete-process (jsonrpc--process server)))
              (eglot-shutdown server nil 5)))))
      (dolist (buffer (buffer-list))
        (let ((file (buffer-file-name buffer)))
          (when (and file (string-prefix-p dir (file-truename file)))
            (with-current-buffer buffer (set-buffer-modified-p nil))
            (kill-buffer buffer))))
      (delete-directory dir t))))

(defun nael-integration--on-exit ()
  "Stop the test server as Emacs exits."
  (nael-integration-shutdown t))

(add-hook 'kill-emacs-hook #'nael-integration--on-exit)

;;;; Helpers:

(defun nael-integration--pos (text &optional offset)
  "Return the position of the first TEXT in the test buffer, plus OFFSET."
  (with-current-buffer nael-integration--buffer
    (save-excursion
      (goto-char (point-min))
      (+ (or (search-forward text nil t) (error "No %S in the test file" text))
         (- (length text))
         (or offset 0)))))

(defun nael-integration--line (text)
  "Return the 0-based line of the first TEXT in the test buffer."
  (with-current-buffer nael-integration--buffer
    (1- (line-number-at-pos (nael-integration--pos text)))))

(defun nael-integration--request (pos method)
  "Send METHOD at POS of the test buffer and return the result."
  (let ((done nil) result)
    (should (nael-eglot-request-at nael-integration--buffer pos method
                                   (lambda (r) (setq result r done t))))
    (nael-integration--wait (lambda () done) (format "%s" method))
    result))

(defun nael-integration--diagnostic (line severity)
  "Return the message of the diagnostic of SEVERITY on LINE, or nil."
  (seq-some (lambda (d)
              (and (= (plist-get d :severity) severity)
                   (= (plist-get (plist-get (plist-get d :range) :start) :line)
                      line)
                   (plist-get d :message)))
            (buffer-local-value 'nael-eglot-diagnostics nael-integration--buffer)))

(defmacro nael-integration--with-infoview (&rest body)
  "Evaluate BODY with an infoview of its own, undisplayed.
This leaves a running infoview alone."
  (declare (indent 0) (debug t))
  `(let ((nael-infoview-buffer-name " *nael-integration-goals*")
         (nael-infoview-interactive t)
         (nael-infoview--source nil)
         (nael-infoview--last-key nil)
         (nael-infoview--pinned nil)
         (nael-infoview--history nil)
         (nael-infoview--history-index nil)
         (nael-infoview--history-key nil)
         (nael-infoview--solved 0))
     (unwind-protect
         (progn ,@body)
       (when-let* ((buffer (get-buffer nael-infoview-buffer-name)))
         (kill-buffer buffer)))))

(defun nael-integration--infoview-at (pos expected)
  "Show POS of the test buffer in the infoview, wait for EXPECTED text.
Return the infoview buffer."
  (let ((infoview (nael-infoview--buffer)))
    (with-current-buffer nael-integration--buffer
      (nael-infoview-refresh (copy-marker pos)))
    (nael-integration--wait
     (lambda ()
       (with-current-buffer infoview
         (save-excursion
           (goto-char (point-min))
           (search-forward expected nil t))))
     (format "the infoview to show %S" expected))
    infoview))

;;;; Tests:

(ert-deftest nael-integration-diagnostics ()
  (nael-integration--buffer)
  (should (string-match-p "type mismatch\\|String"
                          (or (nael-integration--diagnostic
                               (nael-integration--line "def broken") 1)
                              "")))
  (should (string-match-p "declaration uses .sorry."
                          (or (nael-integration--diagnostic
                               (nael-integration--line "theorem unfinished") 2)
                              "")))
  (should (equal (nael-integration--diagnostic
                  (nael-integration--line "#eval double 21") 3)
                 "42")))

(ert-deftest nael-integration-inline-messages ()
  (let ((buffer (nael-integration--buffer))
        (nael-inline-messages t))
    (with-current-buffer buffer
      (nael-inline-update)
      (let* ((eol (save-excursion
                    (goto-char (nael-integration--pos "#eval double 21"))
                    (line-end-position)))
             (strings (delq nil (mapcar (lambda (ov) (overlay-get ov 'after-string))
                                        (overlays-in eol eol)))))
        (should (seq-some (lambda (s) (string-search "⇒ 42" s)) strings))))))

(ert-deftest nael-integration-plain-goals ()
  (nael-integration--buffer)
  (let ((goals (plist-get (nael-integration--request
                           (nael-integration--pos "  constructor" 2)
                           :$/lean/plainGoal)
                          :goals)))
    (should (= (length goals) 1))
    (should (string-search "⊢ p ∧ q" (elt goals 0))))
  (should (string-search
           "⊢ 2 * (a + b) = 2 * a + 2 * b"
           (elt (plist-get (nael-integration--request
                            (nael-integration--pos "  omega" 2)
                            :$/lean/plainGoal)
                           :goals)
                0)))
  ;; Outside of tactic proofs, there are no goals.
  (should-not (nael-integration--request (nael-integration--pos "def double" 4)
                                         :$/lean/plainGoal)))

(ert-deftest nael-integration-mode-line-goals ()
  (let ((buffer (nael-integration--buffer))
        (nael-eglot-mode-line-goals t))
    (with-current-buffer buffer
      (save-excursion
        ;; After `constructor', two goals.
        (goto-char (nael-integration--pos "  · exact hp"))
        (nael-eglot--update-goals buffer)
        (nael-integration--wait
         (lambda () (equal nael-eglot--goals-for (nael-eglot--goals-key)))
         "the goal count")
        (should (equal (substring-no-properties (nael-eglot--goals-mode-line))
                       " 2 goals"))
        ;; Outside of proofs, nothing.
        (goto-char (nael-integration--pos "def double" 4))
        (nael-eglot--update-goals buffer)
        (nael-integration--wait
         (lambda () (equal nael-eglot--goals-for (nael-eglot--goals-key)))
         "the goal count")
        (should-not (nael-eglot--goals-mode-line))))))

(ert-deftest nael-integration-infoview ()
  (nael-integration--buffer)
  (nael-integration--with-infoview
    (let ((infoview (nael-integration--infoview-at
                     (nael-integration--pos "  omega" 2)
                     "⊢ 2 * (a + b) = 2 * a + 2 * b")))
      (with-current-buffer infoview
        (let ((text (buffer-string)))
          (should (string-search "Tactic state (1)" text))
          (should (string-search "a b : Nat" text))
          ;; `omega' closes the goal.
          (should (string-search "solved by this tactic" text))
          ;; All messages of the file, interactive too.
          (should (string-search "All messages" text))
          (should (string-search "declaration uses" text)))
        ;; The goal is interactive.
        (goto-char (point-min))
        (search-forward "(a + b)")
        (should (nael-rpc-subexprs-at (- (point) 3)))))
    ;; `sorry' closes the goal too, but it admits it.
    (let ((infoview (nael-integration--infoview-at
                     (nael-integration--pos "  sorry" 2)
                     "⊢ 1 + 1 = 2")))
      (with-current-buffer infoview
        (let ((text (buffer-string)))
          (should (string-search "admitted with sorry" text))
          (should-not (string-search "solved by this tactic" text)))))))

(ert-deftest nael-integration-subexpr-type ()
  (nael-integration--buffer)
  (nael-integration--with-infoview
    (let ((infoview (nael-integration--infoview-at
                     (nael-integration--pos "  omega" 2)
                     "⊢ 2 * (a + b)")))
      (with-current-buffer infoview
        (goto-char (point-min))
        (search-forward "(a + b)")
        (let* ((pos (- (point) 4))
               (subexpr (car (nael-rpc-subexprs-at pos)))
               result)
          (should subexpr)
          (should (nael-infoview--describe-subexpr
                   subexpr pos (lambda (string &rest _) (setq result string))))
          (nael-integration--wait (lambda () result) "the sub-term's type")
          (should (string-search "(a + b) : Nat" result))
          (should (string-search "explicit: @HAdd.hAdd Nat Nat Nat" result)))))))

(ert-deftest nael-integration-hover ()
  (let ((buffer (nael-integration--buffer))
        result)
    (with-current-buffer buffer
      (should (nael-hover-lean (nael-integration--pos "double 21" 2)
                               (lambda (string &rest _) (setq result string))))
      (nael-integration--wait (lambda () result) "the hover information")
      (should (string-search "double" result))
      (should (string-search "Doubles a number" result)))))

(ert-deftest nael-integration-run-command ()
  (let ((buffer (nael-integration--buffer))
        (diagnostics 'pending)
        (before nil))
    (with-current-buffer buffer
      (setq before (buffer-string))
      (save-excursion
        (goto-char (nael-integration--pos "theorem double_add"))
        (cl-letf (((symbol-function 'message) #'ignore))
          (nael-run-command "#eval double 100"
                            (lambda (ds) (setq diagnostics ds)))))
      (nael-integration--wait (lambda () (listp diagnostics)) "the command's output"
                              nael-integration-timeout)
      (should (equal (mapcar (lambda (d) (plist-get d :message)) diagnostics)
                     '("200")))
      ;; The file itself is left alone.
      (should (equal (buffer-string) before)))))

(ert-deftest nael-integration-type-of-region ()
  "The type of a selected term, with the proof's hypotheses in scope."
  (let ((buffer (nael-integration--buffer))
        (shown nil)
        (before nil))
    (with-current-buffer buffer
      (setq before (buffer-string))
      (let ((beg (nael-integration--pos "Eq.trans h₁")))
        (cl-letf (((symbol-function 'message)
                   (lambda (format &rest args)
                     (let ((text (apply #'format-message format args)))
                       (when (string-search " : " text)
                         (setq shown (substring-no-properties text)))))))
          (nael-type-of-region beg (+ beg (length "Eq.trans h₁")))
          (nael-integration--wait (lambda () shown) "the type"
                                  nael-integration-timeout)))
      (should (equal shown "Eq.trans h₁ : b = ?_1 → a = ?_1"))
      (should (equal (buffer-string) before)))))

(defun nael-integration--shown-type (thunk)
  "Call THUNK and return the type it then shows with `message'."
  (let ((shown nil))
    (cl-letf (((symbol-function 'message)
               (lambda (format &rest args)
                 (let ((text (and format (apply #'format-message format args))))
                   (when (and text (string-search " : " text))
                     (setq shown (substring-no-properties text)))))))
      (funcall thunk)
      (nael-integration--wait (lambda () shown) "the type"
                              nael-integration-timeout))))

(ert-deftest nael-integration-type-in-match-arm ()
  "C-c C-t knows the variables that a match arm binds."
  (with-current-buffer (nael-integration--buffer)
    (let ((before (buffer-string))
          (r (+ (nael-integration--pos "3 * r") 4)))
      (should (equal (save-excursion
                       (goto-char r)
                       (nael-integration--shown-type (lambda () (nael-check "r"))))
                     "r : Nat"))
      ;; A term whose type comes from where it stands.
      (should (equal (nael-integration--shown-type
                      (lambda () (nael-type-of-region r (+ r 5))))
                     "r * r : Nat"))
      (should (equal (buffer-string) before)))))

(ert-deftest nael-integration-match-arms ()
  "C-c C-g c on a match arm inserts the missing constructors' arms."
  (with-current-buffer (nael-integration--buffer)
    (let ((before (buffer-string)))
      (unwind-protect
          (progn
            (goto-char (nael-integration--pos "| .circle r"))
            (should (nael-insert-match-arms))
            (nael-integration--wait
             (lambda () (string-search "| .dot => sorry" (buffer-string)))
             "the arms" nael-integration-timeout)
            (should (string-suffix-p
                     (concat "  | .circle r => 3 * r * r\n"
                             "  | .rect w h => sorry\n"
                             "  | .dot => sorry\n")
                     (buffer-string))))
        (erase-buffer)
        (insert before)
        (set-buffer-modified-p nil)))))

(ert-deftest nael-integration-goal-decorations ()
  (let ((buffer (nael-integration--buffer))
        (nael-eglot-goal-decorations t))
    (with-current-buffer buffer
      (nael-eglot--update-goal-decorations buffer)
      (let ((checks (seq-filter (lambda (o) (overlay-get o 'before-string))
                                nael-eglot--goal-overlays))
            (tools (seq-filter (lambda (o) (overlay-get o 'after-string))
                               nael-eglot--goal-overlays)))
        ;; Finished proofs are marked, the unfinished one is not.
        (should checks)
        ;; The silent diagnostics behind the marks are not shown.
        (should-not (seq-some (lambda (d)
                                (string-match-p "accomplished"
                                                (flymake-diagnostic-text d)))
                              (flymake-diagnostics)))
        (should (seq-some (lambda (o)
                            (<= (1+ (nael-integration--line "theorem double_add"))
                                (line-number-at-pos (overlay-start o))
                                (1+ (nael-integration--line "  omega"))))
                          checks))
        (should-not (seq-some (lambda (o)
                                (= (line-number-at-pos (overlay-start o))
                                   (1+ (nael-integration--line "theorem unfinished"))))
                              checks))
        ;; The unsolved goals of `open_goal' end on its last line.
        (should (= (length tools) 1))
        (should (= (line-number-at-pos (overlay-start (car tools)))
                   (1+ (nael-integration--line "  exact hp\n"))))))))

(ert-deftest nael-integration-browse-docs ()
  (nael-integration--buffer)
  (nael-integration--with-infoview
    (let ((infoview (nael-integration--infoview-at
                     (nael-integration--pos "  omega" 2)
                     "a b : Nat"))
          url)
      (with-current-buffer infoview
        (goto-char (point-min))
        (search-forward "a b : Nat")
        (backward-char 1)
        (cl-letf (((symbol-function 'browse-url) (lambda (u &rest _) (setq url u)))
                  ((symbol-function 'message) #'ignore))
          (nael-infoview-browse-docs)
          (nael-integration--wait (lambda () url) "the documentation URL")))
      (should (string-match-p "/Init/.*\\.html#Nat\\'" url)))))

(provide 'nael-integration-test)

;;; nael-integration-test.el ends here
