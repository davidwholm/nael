;;; nael-test.el --- Tests for Nael  -*- lexical-binding: t; -*-

;; SPDX-License-Identifier: GPL-3.0-only

;;; Commentary:

;; Hermetic tests: they start no language server and need no Lean
;; toolchain.  Load this file with the `nael' directory in `load-path'
;; and run `ert'.

;;; Code:

(require 'ert)
(require 'nael)
(require 'nael-input)

(defmacro nael-test-with-buffer (text &rest body)
  "Evaluate BODY in a `nael-mode' buffer containing TEXT.
Point is at the beginning, or where TEXT contains the first `¦', which
is removed."
  (declare (indent 1) (debug t))
  `(with-temp-buffer
     (let ((nael-mode-hook nil)
           (nael-input-method nil))
       (insert ,text)
       (goto-char (point-min))
       (when (search-forward "¦" nil t)
         (delete-char -1))
       (let ((pos (point)))
         (nael-mode)
         (font-lock-ensure)
         (goto-char pos)
         ,@body))))

(defun nael-test--face-at (string &optional nth)
  "Return the face at the start of the NTH occurrence of STRING."
  (save-excursion
    (goto-char (point-min))
    (let ((case-fold-search nil))
      (search-forward string nil nil (or nth 1)))
    (get-text-property (match-beginning 0) 'face)))

;;;; Syntax:

(ert-deftest nael-test-syntax-comments ()
  (nael-test-with-buffer "def a := 1 -- comment\n/- block /- nested -/ still -/\ndef b := 2"
    (goto-char (point-min))
    (search-forward "comment")
    (should (nth 4 (syntax-ppss)))
    (search-forward "still")
    (should (nth 4 (syntax-ppss)))
    (search-forward "def b")
    (should-not (nth 4 (syntax-ppss)))))

(ert-deftest nael-test-syntax-quoted-identifier-is-not-comment ()
  (nael-test-with-buffer "def «my name» := 1\ndef c := 2"
    (search-forward "my")
    (should-not (nth 4 (syntax-ppss)))
    (search-forward "def c")
    (should-not (nth 8 (syntax-ppss)))))

(ert-deftest nael-test-syntax-char-literal ()
  (nael-test-with-buffer "def c := 'a'\ndef q := '\\''\ndef h' := h''"
    (search-forward "'a")
    (should (nth 3 (syntax-ppss)))
    (search-forward "q := '")
    (should (nth 3 (syntax-ppss)))
    (search-forward "def h'")
    (should-not (nth 3 (syntax-ppss)))
    (end-of-line)
    (should-not (nth 3 (syntax-ppss)))))

(ert-deftest nael-test-syntax-identifiers ()
  (nael-test-with-buffer "#check Nat.succ_le_of_lt'"
    (search-forward "succ")
    (should (equal (thing-at-point 'symbol) "Nat.succ_le_of_lt'"))))

;;;; Font-lock:

(ert-deftest nael-test-font-lock-declarations ()
  (nael-test-with-buffer "theorem foo_bar : True := trivial
structure Point where
class inductive Bar
private noncomputable def baz := 1
instance : Inhabited Point := ⟨⟩"
    (should (eq (nael-test--face-at "theorem") 'font-lock-keyword-face))
    (should (eq (nael-test--face-at "foo_bar") 'font-lock-function-name-face))
    (should (eq (nael-test--face-at "Point") 'font-lock-type-face))
    (should (eq (nael-test--face-at "Bar") 'font-lock-type-face))
    (should (eq (nael-test--face-at "baz") 'font-lock-function-name-face))
    (should (eq (nael-test--face-at "private") 'font-lock-keyword-face))))

(ert-deftest nael-test-font-lock-commands-and-warnings ()
  (nael-test-with-buffer "#check Nat\n#eval 1 + 1\n#print axioms foo\nexample : 1 = 1 := sorry\n@[simp] theorem t : Type := Nat"
    (should (eq (nael-test--face-at "#check") 'nael-command-face))
    (should (eq (nael-test--face-at "#eval") 'nael-command-face))
    (should (eq (nael-test--face-at "axioms") 'nael-command-face))
    (should (eq (nael-test--face-at "sorry") 'font-lock-warning-face))
    (should (eq (nael-test--face-at "@[simp]") 'nael-attribute-face))
    (should (eq (nael-test--face-at "Type") 'font-lock-type-face))))

(ert-deftest nael-test-font-lock-doc-comments ()
  (nael-test-with-buffer "/-- A doc. -/\ndef a := 1\n/-! Module doc -/\n/- plain -/"
    (should (eq (nael-test--face-at "A doc") 'font-lock-doc-face))
    (should (eq (nael-test--face-at "Module doc") 'font-lock-doc-face))
    (should (eq (nael-test--face-at "plain") 'font-lock-comment-face))))

(ert-deftest nael-test-font-lock-not-in-comment ()
  (nael-test-with-buffer "-- def notaname := 1"
    (should (eq (nael-test--face-at "notaname") 'font-lock-comment-face))))

(ert-deftest nael-test-fontify-goal ()
  (let ((s (nael-fontify-string "case succ\nn ih : Nat\nx✝ : Nat\n⊢ n + 1 = n" t)))
    (should (eq (get-text-property (string-search "succ" s) 'face s)
                'font-lock-constant-face))
    (should (eq (get-text-property (string-search "n ih" s) 'face s)
                'font-lock-variable-name-face))
    (should (memq 'shadow (ensure-list
                           (get-text-property (string-search "x✝" s) 'face s))))
    (should-not (eq (get-text-property (string-search "⊢" s) 'face s)
                    'font-lock-variable-name-face))))

;;;; Indentation:

(defun nael-test--check-indentation (text)
  "Check that each line of TEXT gets its indentation computed.
Lines ending in \"-- ?\" are ambiguous and skipped."
  (nael-test-with-buffer text
    (goto-char (point-min))
    (let (failures)
      (while (not (eobp))
        (unless (or (looking-at-p "[[:blank:]]*$")
                    (looking-at-p ".*-- \\?$"))
          (let ((expected (current-indentation))
                (computed (nael-calculate-indentation)))
            (unless (or (null computed) (= expected computed))
              (push (list (line-number-at-pos)
                          (buffer-substring-no-properties
                           (line-beginning-position) (line-end-position))
                          :expected expected :computed computed)
                    failures))))
        (forward-line 1))
      (should (equal (nreverse failures) nil)))))

(ert-deftest nael-test-indent-tactic-proofs ()
  (nael-test--check-indentation "theorem foo (a b : Nat) (h : a = b) :
    b = a := by
  have h' : b = a := by
    rw [h]
  exact h' -- ?

theorem bar : True := by
  constructor
  · simp
    simp
  · trivial

example (n : Nat) : n + 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp
"))

(ert-deftest nael-test-indent-open-bullet ()
  "A new dot nests below a dot whose goals the server reports open."
  (skip-unless (require 'eglot nil t))
  (require 'nael-eglot)
  (nael-test-with-buffer "theorem t : p ∧ q ∧ p := by
  apply And.intro
  · exact hp
  · apply And.intro
·"
    (setq-local nael-bullet-open-function #'nael-eglot-bullet-open-p)
    (goto-char (point-max))
    ;; Without diagnostics, a sibling.
    (should (= (nael-calculate-indentation) 2))
    ;; The second dot leaves goals open: nest.
    (setq nael-eglot-diagnostics
          (list (append (nael-test--diagnostic 3 2 19 1 "unsolved goals\\ncase left")
                        '(:leanTags [1]))))
    (should (= (nael-calculate-indentation) 4))
    ;; The first one does not count, even with an error of its own.
    (setq nael-eglot-diagnostics
          (list (nael-test--diagnostic 2 2 12 1 "No goals to be solved")))
    (should (= (nael-calculate-indentation) 2)))
  ;; Once an inner dot's goals are solved, the next goal is an outer
  ;; dot's: back out to it.
  (nael-test-with-buffer "theorem t : r := by
  · intro h
    apply Or.elim h
    · intro hpq
      apply And.intro
      · exact And.left hpq
      · apply Or.inl
        exact And.right hpq
        ·"
    (setq-local nael-bullet-open-function #'nael-eglot-bullet-open-p)
    (goto-char (point-max))
    (setq nael-eglot-diagnostics
          (list (append (nael-test--diagnostic 1 2 11 1 "unsolved goals\ncase right")
                        '(:leanTags [1]))))
    (should (= (nael-calculate-indentation) 4))
    ;; While the server still reports the inner dot open, stay inside it,
    (setq nael-eglot-diagnostics
          (list (append (nael-test--diagnostic 6 6 20 1 "unsolved goals")
                        '(:leanTags [1]))
                (append (nael-test--diagnostic 1 2 11 1 "unsolved goals")
                        '(:leanTags [1]))))
    (should (= (nael-calculate-indentation) 8))
    (indent-line-to 8)
    (end-of-line)
    ;; and move out once it reports it solved.
    (set-window-buffer (selected-window) (current-buffer))
    (setq nael-eglot-diagnostics
          (list (append (nael-test--diagnostic 1 2 11 1 "unsolved goals")
                        '(:leanTags [1]))))
    (let ((electric-indent-mode t) (last-command 'self-insert-command))
      (nael-eglot--reindent-new-bullet (current-buffer)))
    (should (= (current-indentation) 4))
    (should (eolp))))

(ert-deftest nael-test-goal-position-unparsed ()
  "On a line that does not parse, goals are asked for at the tactic."
  (skip-unless (require 'eglot nil t))
  (require 'nael-eglot)
  (nael-test-with-buffer "example : p := by\n  · exact \n  exact h\n"
    (goto-char (point-min))
    (forward-line 1)
    (end-of-line)
    (should (= (nael-eglot-goal-position) (point)))
    (setq nael-eglot-diagnostics
          (list (nael-test--diagnostic 1 10 10 1 "unexpected end of input")))
    (should (= (nael-eglot-goal-position)
               (+ (line-beginning-position) 4)))
    ;; Other lines and other errors are left alone.
    (forward-line 1)
    (end-of-line)
    (should (= (nael-eglot-goal-position) (point)))
    ;; At the end of the file, the error is where the next line starts.
    (forward-line -1)
    (end-of-line)
    (save-excursion (delete-region (point) (point-max)) (insert "\n"))
    (setq nael-eglot-diagnostics
          (list (nael-test--diagnostic 2 0 0 1 "unexpected end of input")))
    (should (= (nael-eglot-goal-position) (+ (line-beginning-position) 4)))
    (forward-line 1)
    (setq nael-eglot-diagnostics
          (list (nael-test--diagnostic 1 10 10 1 "unknown identifier 'x'")))
    (forward-line -1)
    (end-of-line)
    (should (= (nael-eglot-goal-position) (point)))))

(ert-deftest nael-test-probe-type ()
  "The type of a selected term is read from the goals after the probe."
  (require 'nael-commands)
  (should (equal (nael--probe-type
                  ["case refine'_1\na b c : Nat\n⊢ Nat"
                   "case refine'_2\nh_1 : a = b\nnael_check : b = ?refine'_1 →\n  a = ?refine'_1\n⊢ a = c"])
                 "b = ?_1 → a = ?_1"))
  ;; Hypotheses of the same type share a line.
  (should (equal (nael--probe-type ["h_1 nael_check : a = b\n⊢ a = c"]) "a = b"))
  (should-not (nael--probe-type ["h : a = b\n⊢ a = c"]))
  (should-not (nael--probe-type nil))
  (nael-test-with-buffer "  · case left => exact Eq.tr¦ans h"
    (should (= (nael--tactic-start (point)) 18)))
  ;; A match arm's pattern is not part of the tactic.
  (nael-test-with-buffer "  | .cons a b => exact a¦"
    (should (= (nael--tactic-start (point)) 18)))
  ;; In term position, a bare placeholder means the expected type.
  (should (equal (nael--probe-type ["n : Nat\nnael_check : ?refine'_1\n⊢ Instr Γ\n  Τ"] t)
                 "Instr Γ Τ"))
  (should (equal (nael--probe-type ["nael_check : ?refine'_1\n⊢ Nat"]) "?_1"))
  (nael-test-with-buffer "def f : Nat → Nat\n  | n => ¦n + 1\n\ndef g := 1\n"
    (pcase-let ((`(,text . ,pos) (nael--term-probe (point) (+ (point) 5) "n + 1")))
      (should (equal text (concat "def f : Nat → Nat\n  | n => "
                                  "(by refine' (have nael_check := (n + 1); ?_);"
                                  " exact sorry)\n\n")))
      (should (equal (substring text (1- pos)) "exact sorry)\n\n")))))

(ert-deftest nael-test-indent-hanging-blocks ()
  "Lines continue a block that hangs after `=>' or a declaration's `:='."
  (nael-test--check-indentation "def compile : Expr Γ α → Code Γ Τ Γ (α :: Τ)
  | .nat n => .cons (.pushNat n) .nil
  | .eq e₁ e₂ => let c₁ := compile e₁
                 let c₂ := compile e₂
                 c₁.append (c₂.append (.cons .eq .nil))
  | .var x => by simp
  | .bool b => .cons (.pushBool b) .nil

def run : (i : Instr) → Stack → Stack
  | .add => match τ with
            | ⟨n₁, n₂, τ⟩ => ⟨γ, extend τ (n₁ + n₂)⟩
  | .eq => match τ with -- ?
           | ⟨n₁, n₂, τ⟩ => ⟨γ, extend τ (n₁ == n₂)⟩

theorem foo (p : Prop) (hp : p) : p ∧ p := by constructor
                                              all_goals exact hp

theorem bar (p : Prop) (hp : p) : p := by
  have h : p := by exact hp
  exact h

def baz : IO Unit := do IO.println \"a\"
                        IO.println \"b\"

theorem compile_correct (e : Expr Γ α) : exec (compile e) = eval e := by
  induction e with
  | nat n => intro γ τ
             rw [eval]
             sorry
  | bool b => sorry
  | var x =>
    simp
  cases h with -- ?
  | inl h => exact h
             done
"))

(ert-deftest nael-test-indent-long-signature ()
  "The body follows the declaration, however its signature continues."
  (let ((nael-signature-indent-offset 4))
    (nael-test--check-indentation "theorem canReturn_bind_imp' [Monad m] [LawfulMonad m]
    [MonadAttach m] [LawfulMonadAttach m]
    {x : m α} {f : α → m β} :
    MonadAttach.CanReturn (x >>= f) b → MonadAttach.CanReturn x b := by
  intro h
  exact h

theorem filterMapM_unattach [Monad m]
    {P : α → Prop} {xs : Array (Subtype P)} :
    xs.filterMapM f = xs.filterMapM fun ⟨x, h⟩ =>
      binderNameHint x f <| f (wfParam x) := by
  simp
")))

(ert-deftest nael-test-indent-members ()
  "Comments on fields and constructors go with them, not to the top level."
  (nael-test--check-indentation "class LawfulMonadLift (m n) [inst : MonadLift m n] : Prop where
  /-- Lifting preserves `pure` -/
  monadLift_pure {α : Type u} (a : α) : inst.monadLift (pure a) = pure a
  /-- Lifting preserves `bind` -/
  monadLift_bind {α β : Type u} (ma : m α) : inst.monadLift ma = ma

  /--
  An explanation over several lines.
  -/
  [intCast : IntCast α]
  -- An ordinary comment.
  foo : Nat := 1

/-- Documents the next declaration, after the members. -/
def bar := 1

inductive Shape where
  /-- A circle. -/
  | circle (r : Nat)

  /-- A dot. -/
  | dot

structure IterM (α : Type) where
  /-- Internal. -/
  internalState : α

/-- A doc comment for a command that Nael does not know. -/
add_decl_doc IterM.mk

instance : Foo where
  next := fun x =>
    -- A comment within a member's definition.
    x
"))

(ert-deftest nael-test-indent-openers-in-brackets ()
  "A block opened within brackets is indented, unlike arms and arguments."
  (nael-test--check-indentation "class LawfulApplicative (f : Type u → Type v) [Applicative f] : Prop where
  comp_map g h x := (by
    repeat rw [← pure_seq]
    simp [seq_assoc, map_pure, seq_pure])

instance : LawfulMonad Id :=
  { map_const := funext fun x => funext (map_const x)
    seqRight_eq := fun x y => by
      rw [seqRight_eq, ← bind_map]; simp [pure_bind, id_map] }

def update (st : State) : State :=
  { st with
    count := 0 }

theorem exists_sum {p : α ⊕ β → Prop} :
    (∃ x, p x) ↔ (∃ a, p (inl a)) ∨ ∃ b, p (inr b) :=
  ⟨ fun
    | ⟨inl a, h⟩ => Or.inl ⟨a, h⟩
    | ⟨inr b, h⟩ => Or.inr ⟨b, h⟩,
    fun
    | Or.inl ⟨a, h⟩ => ⟨inl a, h⟩
    | Or.inr ⟨b, h⟩ => ⟨inr b, h⟩⟩
"))

(ert-deftest nael-test-indent-bracket-styles ()
  "Bracketed lists align with the first element, or indent by a number."
  (let ((nael-bracket-indent-offset 'align))
    (nael-test--check-indentation "example : a = b := by
  simp only [Nat.add_comm, Nat.mul_comm,
             Nat.add_assoc]
"))
  (let ((nael-bracket-indent-offset 2))
    (nael-test--check-indentation "example : a = b := by
  simp only [Nat.add_comm, Nat.mul_comm,
    Nat.add_assoc]
  exact foo (bar baz
    qux)
  exact { start := 0,
          stop := 1 }
"))
  ;; Either way, repeated TAB offers both columns.
  (dolist (style '(align 2))
    (let ((nael-bracket-indent-offset style))
      (nael-test-with-buffer "example : a = b := by
  simp only [Nat.add_comm, Nat.mul_comm,
¦Nat.add_assoc]
"
        (let ((candidates (nael--indentation-candidates
                           (nael-calculate-indentation))))
          (should (memq 13 candidates))
          (should (memq 4 candidates)))))))

(ert-deftest nael-test-indent-signature-styles ()
  "Further binders align with the first one, or are indented by a number."
  (let ((nael-signature-indent-offset 'align))
    (nael-test--check-indentation "example (x y : Nat) (p : Nat → Prop) (q : Prop) (h : q → x = y)
        (h' : p y) (hq : q) : p x := by
  rw [h hq]; assumption

theorem foo {α : Type} (a : α)
            (b : α) :
    a = a := rfl

instance : Inhabited Nat :=
  ⟨0⟩
"))
  (let ((nael-signature-indent-offset 4))
    (nael-test--check-indentation "example (x y : Nat) (p : Nat → Prop) (q : Prop) (h : q → x = y)
    (h' : p y) (hq : q) : p x := by
  rw [h hq]; assumption
"))
  ;; TAB offers both.
  (let ((nael-signature-indent-offset 'align))
    (nael-test-with-buffer "example (x : Nat)\n¦(h : x = x) : True := trivial"
      (should (equal (seq-take (nael--indentation-candidates
                                (nael-calculate-indentation))
                               1)
                     '(8)))
      (should (memq 4 (nael--indentation-candidates (nael-calculate-indentation)))))))

(ert-deftest nael-test-indent-declarations ()
  (nael-test--check-indentation "namespace Foo

structure Point where
  x : Nat
  y : Nat
deriving Repr -- ?

inductive Tree where
  | leaf
  | node (l r : Tree)

def size : Tree → Nat
  | .leaf => 1
  | .node l r => size l + size r

/-- A doc comment. -/
def double (n : Nat) : Nat :=
  2 * n

instance : Inhabited Point where
  default := ⟨0, 0⟩

end Foo
"))

(ert-deftest nael-test-indent-brackets ()
  (nael-test--check-indentation "example : True := by
  simp only [foo,
             bar]
  exact (f
    x) -- ?
def l := [
  1,
  2
]
"))

(ert-deftest nael-test-indent-do-and-match ()
  (nael-test--check-indentation "def main : IO Unit := do
  let x := 1
  if x = 1 then
    IO.println \"one\"
  else
    IO.println \"other\"

def f (n : Nat) : Nat :=
  match n with
  | 0 => 1
  | _ => 2
"))

(ert-deftest nael-test-indent-cycling ()
  "Repeated TAB moves the line deeper, and backtab moves it back out."
  (nael-test-with-buffer "theorem t : True := by\n  have : True := by\n    trivial\n¦exact this"
    (cl-flet ((press (command)
                (setq this-command command)
                (funcall command)
                (setq last-command command)
                (current-indentation)))
      (let ((this-command nil)
            (last-command nil))
        (should (= (press #'nael-indent-line) 4))
        (should (= (press #'nael-indent-line) 6))
        ;; The deepest column is where it stops.
        (should (= (press #'nael-indent-line) 6))
        (should (= (press #'nael-dedent-line) 4))
        (should (= (press #'nael-dedent-line) 2))
        (should (= (press #'nael-dedent-line) 0))
        (should (= (press #'nael-dedent-line) 0))
        (should (= (press #'nael-indent-line) 2))
        ;; Backtab dedents on its own too, not only after TAB.
        (setq last-command nil)
        (indent-line-to 4)
        (should (= (press #'nael-dedent-line) 2))))))

(ert-deftest nael-test-indent-inwards-anywhere ()
  "TAB and S-TAB move the line in and out wherever point is."
  (dolist (text '("  exact foo¦" "  exa¦ct foo" "  ¦exact foo" "  exact (foo) ¦"))
    (nael-test-with-buffer (concat "theorem t : True := by\n  have : True := by\n    trivial\n" text)
      (let ((rest (buffer-substring (point) (line-end-position))))
        (cl-flet ((press (command)
                    (setq this-command command)
                    (funcall command)
                    (setq last-command command)
                    (should (looking-at-p (regexp-quote rest)))
                    (current-indentation))
                  (indent-to-afresh (column)
                    (let ((offset (- (current-column) (current-indentation))))
                      (indent-line-to column)
                      (forward-char offset)
                      (setq last-command nil))))
          (let ((this-command nil)
                (last-command nil))
            ;; Shallower than the computed column, so TAB goes there.
            (should (= (press #'nael-indent-inwards) 4))
            (should (= (press #'nael-indent-inwards) 6))
            (should (= (press #'nael-indent-inwards) 6))
            (should (= (press #'nael-dedent-line) 4))
            (should (= (press #'nael-dedent-line) 2))
            (should (= (press #'nael-dedent-line) 0))
            ;; Right after S-TAB, TAB takes one step back in.
            (should (= (press #'nael-indent-inwards) 2))
            ;; Afresh, a line shallower than computed goes to it.
            (indent-to-afresh 0)
            (should (= (press #'nael-indent-inwards) 4))
            ;; At it, TAB goes deeper.
            (setq last-command nil)
            (should (= (press #'nael-indent-inwards) 6))
            ;; And an implausible column is fixed.
            (indent-to-afresh 5)
            (should (= (press #'nael-indent-inwards) 4))))))))

(ert-deftest nael-test-indent-inwards-inline-by ()
  "TAB reaches the column of a tactic after `by' on the line above."
  (nael-test-with-buffer "theorem t : True := by\n  have : True := by intro x\n¦\n  sorry"
    (let ((this-command 'nael-indent-inwards)
          (last-command nil))
      (nael-indent-inwards)
      (should (= (current-indentation) 2))
      (setq last-command 'nael-indent-inwards)
      (nael-indent-inwards)
      (should (= (current-indentation) 4))
      (nael-indent-inwards)
      (should (= (current-indentation) 20))
      (setq this-command 'nael-dedent-line)
      (nael-dedent-line)
      (should (= (current-indentation) 4)))))

(ert-deftest nael-test-tab-after-bare-dot ()
  "TAB after a lone dot cycles its column and does not complete."
  (skip-unless (require 'eglot nil t))
  (require 'nael-eglot)
  (nael-test-with-buffer "theorem t : True := by\n  constructor\n  · trivial\n  · ¦"
    (let ((tab-always-indent 'complete)
          (this-command 'indent-for-tab-command)
          (last-command 'indent-for-tab-command))
      (nael--note-command-tick)
      (nael-indent-line)
      (nael--note-command-tick)
      (nael-indent-line)
      (should-not (= (current-indentation) 2))
      (should (looking-back "· " (line-beginning-position)))
      (cl-letf (((symbol-function 'eglot-completion-at-point)
                 (lambda () (list (point) (point) '("x")))))
        (should-not (nael-eglot-completion-at-point))
        (insert "ex")
        (should (nael-eglot-completion-at-point))
        (insert " Or.")
        (should (nael-eglot-completion-at-point))
        (insert " ")
        (should-not (nael-eglot-completion-at-point))
        (let ((this-command 'complete-symbol))
          (should (nael-eglot-completion-at-point)))))))

(ert-deftest nael-test-indent-tab-completes ()
  ;; With point after plausibly indented code, TAB leaves the line alone,
  ;; so that `tab-always-indent' `complete' completes.
  (nael-test-with-buffer "theorem t : True := by\n  have : True := by\n    trivial\n  exa¦"
    (let ((tab-always-indent 'complete)
          (this-command 'indent-for-tab-command)
          (last-command 'indent-for-tab-command))
      (nael--note-command-tick)
      (nael-indent-line)
      (should (= (current-indentation) 2))
      (nael--note-command-tick)
      (nael-indent-line)
      (should (= (current-indentation) 2))
      (should (looking-back "exa" (line-beginning-position)))
      ;; After an edit in the same command, it indents as computed.
      (nael--note-command-tick)
      (insert "c")
      (nael-indent-line)
      (should (= (current-indentation) 4))))
  ;; Implausible indentation is still fixed.
  (nael-test-with-buffer "theorem t : True := by\n     exa¦"
    (let ((tab-always-indent 'complete)
          (this-command 'indent-for-tab-command)
          (last-command nil))
      (nael-indent-line)
      (should (= (current-indentation) 2))))
  ;; A TAB after an edit, e.g. a template inserted by the previous TAB,
  ;; indents afresh instead of cycling.
  (nael-test-with-buffer "theorem t : True := by\n  have : True := by\n    trivial\n¦exact this"
    (let ((this-command 'indent-for-tab-command)
          (last-command nil))
      (nael-indent-line)
      (should (= (current-indentation) 4))
      (setq last-command 'indent-for-tab-command)
      (save-excursion (goto-char (point-min)) (insert "-- x\n"))
      (nael-indent-line)
      (should (= (current-indentation) 4)))))
(ert-deftest nael-test-indent-tab-after-code ()
  "TAB reindents and cycles anywhere on a line except after a name or a dot."
  (nael-test-with-buffer "theorem t : True := by\n  have : True := by\n    trivial\n  exact (this)¦"
    (let ((tab-always-indent 'complete)
          (this-command 'indent-for-tab-command)
          (last-command nil))
      (nael--note-command-tick)
      (nael-indent-line)
      (should (= (current-indentation) 4))
      (setq last-command 'indent-for-tab-command)
      (nael--note-command-tick)
      (nael-indent-line)
      (should (= (current-indentation) 6))
      (should (looking-back "(this)" (line-beginning-position)))))
  (nael-test-with-buffer "theorem t : True := by\n  trivial\n  exact foo ¦"
    (let ((tab-always-indent 'complete)
          (this-command 'indent-for-tab-command)
          (last-command 'indent-for-tab-command))
      (nael--note-command-tick)
      (nael-indent-line)
      (nael--note-command-tick)
      (nael-indent-line)
      (should-not (= (current-indentation) 2)))))

(ert-deftest nael-test-hash-notation ()
  "Notations that start with `#', such as `#v[…]', are not hash commands."
  (nael-test--check-indentation
   "def p : Program 1 :=\n  Program.mk\n  #v[x]\n")
  (nael-test-with-buffer "#eval #v[1, 2]\n#check_failure x\n#exit\n"
    (should (eq (nael-test--face-at "#eval") 'nael-command-face))
    (should (eq (nael-test--face-at "#check_failure") 'nael-command-face))
    (should (eq (nael-test--face-at "#exit") 'nael-command-face))
    (should-not (eq (nael-test--face-at "#v") 'nael-command-face))))

(ert-deftest nael-test-indent-after-local-definition-body ()
  "After the body of `have h :=' on its own line, the next tactic."
  (nael-test--check-indentation
   "example : True := by
  have h : a = b :=
    foo.symm
  obtain ⟨x, y⟩ :=
    ⟨foo,
     bar⟩
  let z :=
    f x
      (g y) -- ?
  exact z

def g : Nat :=
  let x :=
    1
  x + 1

theorem t : p :=
  have : q :=
    have h : r := foo
    bar h
  this.elim
"))

(ert-deftest nael-test-indent-after-blank-line ()
  ;; Right after a proof, the next line continues it.
  (nael-test-with-buffer "theorem t : True := by\n  trivial\n¦"
    (should (= (nael-calculate-indentation) 2)))
  ;; After a blank line, an empty line or comment starts at the top level.
  (nael-test-with-buffer "theorem t : True := by\n  trivial\n\n¦"
    (should (= (nael-calculate-indentation) 0)))
  (nael-test-with-buffer "theorem t : True := by\n  trivial\n\n  ¦-- note"
    (should (= (nael-calculate-indentation) 0)))
  ;; Below a comment, an empty line aligns with the comment.
  (nael-test-with-buffer "theorem t : True := by\n  trivial\n\n-- note\n¦"
    (should (= (nael-calculate-indentation) 0)))
  (nael-test-with-buffer "theorem t : True := by\n  -- first\n¦"
    (should (= (nael-calculate-indentation) 2)))
  (nael-test-with-buffer "theorem t : True := by\n  trivial\n\n/-- A doc\n  comment. -/\n¦"
    (should (= (nael-calculate-indentation) 0)))
  ;; Code after a blank line still continues the block.
  (nael-test-with-buffer "theorem t : True := by\n  skip\n\n¦trivial"
    (should (= (nael-calculate-indentation) 2)))
  ;; Repeated TAB offers the deeper column.
  (nael-test-with-buffer "theorem t : True := by\n  trivial\n\n¦"
    (let ((this-command 'indent-for-tab-command)
          (last-command nil))
      (nael-indent-line)
      (should (= (current-indentation) 0))
      (setq last-command 'indent-for-tab-command)
      (nael-indent-line)
      (should (> (current-indentation) 0)))))

(ert-deftest nael-test-indent-region-keeps-plausible ()
  (nael-test-with-buffer "theorem t : True := by\n  have : True := by\n    trivial\n  exact this\n"
    (let ((before (buffer-string)))
      (indent-region (point-min) (point-max))
      (should (equal (buffer-string) before)))))

(ert-deftest nael-test-indent-calc-and-else ()
  (nael-test--check-indentation "theorem t (a b c : Nat) (h₁ : a = b) (h₂ : b = c) : a = c := by
  calc a = b := by rw [h₁]
    _ = c := by rw [h₂]

def g (x : Nat) : Nat := Id.run do
  if x > 0 then
    return 1
  else
    return 2
"))

;;;; Navigation:

(ert-deftest nael-test-navigation ()
  (nael-test-with-buffer "def a := 1

/-- Doc of b. -/
@[simp]
theorem b : True := by
  ¦trivial

def c := 3"
    (should (equal (nael-current-defun-name) "b"))
    (beginning-of-defun)
    (should (looking-at-p "/-- Doc of b"))
    (end-of-defun)
    (should (looking-at-p "\ndef c\\|def c"))
    (goto-char (point-min))
    (end-of-defun)
    (should (< (point) (save-excursion (search-forward "/--"))))))

(ert-deftest nael-test-imenu ()
  (nael-test-with-buffer "namespace X\ntheorem t : True := trivial\nstructure S where\ndef d := 1\n"
    (let ((index (imenu--generic-function nael-imenu-generic-expression)))
      (should (assoc "t" (cdr (assoc "Theorems" index))))
      (should (assoc "S" (cdr (assoc "Types" index))))
      (should (assoc "X" (cdr (assoc "Namespaces" index))))
      (should (assoc "d" index)))))

;;;; Input method:

(ert-deftest nael-test-input-method-translates ()
  (with-temp-buffer
    (activate-input-method nael-input-method-name)
    (should (equal current-input-method "Lean"))
    (let* ((map (quail-lookup-key "\\alpha"))
           (trans (car map)))
      (should (equal (cond ((characterp trans) (string trans))
                           ((vectorp trans) (aref trans 0))
                           ((consp trans) (aref (cdr trans) 0)))
                     "α")))))

(ert-deftest nael-test-input-cursor-placement ()
  (with-temp-buffer
    (insert (nael-input--translation "⟨$CURSOR⟩"))
    (nael-input--post-self-insert)
    (should (equal (buffer-string) "⟨⟩"))
    (should (= (point) 2)))
  (with-temp-buffer
    (insert (nael-input--translation "⌊$CURSOR⌋₊"))
    (nael-input--post-self-insert)
    (should (equal (buffer-string) "⌊⌋₊"))
    (should (= (point) 2))))

(ert-deftest nael-test-input-describe ()
  (should (member "a" (nael-input--abbreviations-for "α")))
  (should (member "<>" (nael-input--abbreviations-for "⟨")))
  (should (equal (car (nael-input--abbreviations-for "→")) "r")))

(ert-deftest nael-test-input-capf ()
  (nael-test-with-buffer "example := \\alph¦"
    (let* ((res (nael-input-capf))
           (table (nth 2 res)))
      (should res)
      (should (member "\\alpha" (all-completions "\\alph" table)))
      ;; Simulate the completion UI inserting the candidate.
      (delete-region (nth 0 res) (nth 1 res))
      (insert "\\alpha")
      (funcall (plist-get (nthcdr 3 res) :exit-function) "\\alpha" 'finished)
      (should (equal (buffer-substring (line-beginning-position) (point))
                     "example := α")))))

(ert-deftest nael-test-input-method-in-mode ()
  (with-temp-buffer
    (let ((nael-mode-hook nil)
          (nael-input-method t))
      (nael-mode)
      (should (equal current-input-method nael-input-method-name))
      (should (memq #'nael-input--post-self-insert post-self-insert-hook)))))

;;;; Projects:

(ert-deftest nael-test-project-root-outermost ()
  (let* ((root (file-name-as-directory (make-temp-file "nael-test" t)))
         (dep (expand-file-name ".lake/packages/dep/" root)))
    (unwind-protect
        (progn
          (make-directory dep t)
          (dolist (dir (list root dep))
            (write-region "leanprover/lean4:v4.0.0\n" nil
                          (expand-file-name "lean-toolchain" dir)))
          (write-region "" nil (expand-file-name "lakefile.toml" root))
          (should (file-equal-p (nael-project-root dep) root))
          (should (file-equal-p (project-root (nael-project-find dep)) root)))
      (delete-directory root t))))

(ert-deftest nael-test-project-none ()
  (let ((dir (make-temp-file "nael-test" t)))
    (unwind-protect
        (should-not (nael-project-root dir))
      (delete-directory dir t))))

;;;; Eglot and Tempel (only if installed):

(ert-deftest nael-test-eglot-contact ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-eglot)
  (let ((dir (make-temp-file "nael-test" t)))
    (unwind-protect
        (let ((default-directory (file-name-as-directory dir)))
          (should (equal (cdr (nael-eglot-contact)) '("lean" "--server")))
          (write-region "" nil (expand-file-name "lakefile.lean" dir))
          (should (equal (car (nael-eglot-contact)) 'nael-eglot-server))
          (should (equal (cdr (nael-eglot-contact)) '("lake" "serve"))))
      (delete-directory dir t)))
  (should (eq (cdr (assoc '(nael-mode :language-id "lean4")
                          eglot-server-programs))
              #'nael-eglot-contact)))

(ert-deftest nael-test-eglot-format-goals ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-eglot)
  (pcase-let ((`(,doc . ,echo)
               (nael-eglot-format-goals
                ["h : a = b\n⊢ b = a" "case two\n⊢ True"])))
    (should (string-match-p "2 goals" doc))
    (should (string-match-p "case two" doc))
    (should (string-match-p "\\`⊢ b = a" echo))
    (should (string-match-p "+1 more" echo)))
  (should (string-match-p "No goals" (car (nael-eglot-format-goals [])))))

(ert-deftest nael-test-tempel-templates ()
  (skip-unless (require 'tempel nil t))
  (require 'nael-tempel)
  (should (memq #'nael-tempel-templates tempel-template-sources))
  (nael-test-with-buffer ""
    (should (assq 'thm (nael-tempel-templates))))
  (with-temp-buffer
    (should-not (nael-tempel-templates)))
  (nael-test-with-buffer "theorem t (n : Nat) : n = n := by\n  ¦"
    (let ((tempel-template-sources '(nael-tempel-templates)))
      (tempel-insert 'induct)
      (tempel-done)
      (should (string-suffix-p
               "by\n  induction  with\n  | zero => \n  | succ n ih => "
               (buffer-substring-no-properties (point-min) (point-max)))))))

;;;; Infoview and hash commands (need Eglot for position conversion):

(defun nael-test--diagnostic (line col end-col severity message &optional silent)
  "Return a fake LSP diagnostic."
  (let ((range (list :start (list :line line :character col)
                     :end (list :line line :character end-col))))
    (append (list :range range :fullRange range :severity severity
                  :message message)
            (when silent (list :isSilent t)))))


(ert-deftest nael-test-tempel-expand-first ()
  (skip-unless (require 'tempel nil t))
  (require 'nael-tempel)
  (nael-test-with-buffer ""
    (setq-local completion-at-point-functions
                '(eglot-completion-at-point tempel-expand nael-input-capf t))
    (nael-tempel--expand-first)
    (should (equal completion-at-point-functions
                   '(tempel-expand eglot-completion-at-point nael-input-capf t))))
  ;; Without `tempel-expand', nothing changes.
  (nael-test-with-buffer ""
    (setq-local completion-at-point-functions '(eglot-completion-at-point t))
    (nael-tempel--expand-first)
    (should (equal completion-at-point-functions '(eglot-completion-at-point t)))))
(ert-deftest nael-test-inline-messages ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-commands)
  (nael-test-with-buffer "def x := 1\n#eval x\n#check x\ntheorem t : True := sorry\n"
    (setq nael-eglot-diagnostics
          (list (nael-test--diagnostic 1 0 5 3 "1")
                (nael-test--diagnostic 2 0 6 3 "x : Nat\nmore")
                (nael-test--diagnostic 3 8 9 2 "declaration uses `sorry`")
                (nael-test--diagnostic 3 0 7 3 "Goals accomplished!" t)))
    (nael-inline-update)
    (let ((shown (sort (mapcar (lambda (ov)
                                 (cons (line-number-at-pos (overlay-start ov))
                                       (substring-no-properties
                                        (overlay-get ov 'after-string))))
                               nael-inline--overlays)
                       (lambda (a b) (< (car a) (car b))))))
      (should (equal shown '((2 . "  ⇒ 1") (3 . "  ⇒ x : Nat more")))))
    ;; Nothing was shortened, so ElDoc has nothing to add.
    (goto-char (point-min))
    (forward-line 2)
    (should-not (nael-inline-eldoc))
    ;; A message too long for the line is cut, and ElDoc shows it whole.
    (let ((nael-inline-max-width 30))
      (setq nael-eglot-diagnostics
            (list (nael-test--diagnostic 2 0 6 3 "theorem x : 1 = 1 :=\nfun p q hp hq => rfl")))
      (nael-inline-update)
      (let ((after (substring-no-properties
                    (overlay-get (car nael-inline--overlays) 'after-string))))
        (should (string-suffix-p "…" after))
        (should (<= (string-width after) 34)))
      (should (equal (nael-inline-eldoc)
                     "theorem x : 1 = 1 :=\nfun p q hp hq => rfl")))
    (let ((nael-inline-messages nil))
      (nael-inline-update)
      (should-not nael-inline--overlays))))

(ert-deftest nael-test-infoview-render ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-infoview)
  (nael-test-with-buffer "theorem t : True := by\n  trivial\n#eval 1\n"
    (setq nael-eglot-diagnostics
          (list (nael-test--diagnostic 2 0 5 3 "1")))
    (let ((src (current-buffer))
          (nael-infoview--solved 0)
          (nael-infoview--history nil)
          (nael-infoview--history-index nil))
      (nael-infoview--render src 25 ["case a\nh : x\n⊢ True" "⊢ False"] "Prop")
      (with-current-buffer nael-infoview-buffer-name
        (let ((text (buffer-string)))
          (should (string-match-p "Tactic state (2)" text))
          (should (string-match-p "Goal 1/2  case a" text))
          (should (string-match-p "⊢ False" text))
          (should (string-match-p "Expected type" text))
          (should-not (string-match-p "Messages here" text))
          (should (string-match-p "All messages (1 info)" text))))
      (nael-infoview--render src (with-current-buffer src
                                   (save-excursion (goto-char (point-min))
                                                   (search-forward "#eval")))
                             nil nil)
      (with-current-buffer nael-infoview-buffer-name
        (should (string-match-p "Messages here (1)" (buffer-string)))
        (goto-char (point-min))
        (search-forward "3:1")
        (let ((button (button-at (1- (point)))))
          (should button)
          (should (eq (car (button-get button 'nael-location)) src))))
      (nael-infoview--render src 1 [] nil)
      (with-current-buffer nael-infoview-buffer-name
        (should (string-match-p "\\`Tactic state\n  No goals" (buffer-string)))))))

(ert-deftest nael-test-scratch-set-text ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-commands)
  (with-temp-buffer
    (insert "import Foo\n\n#eval 1\n")
    (let ((changes nil))
      (add-hook 'after-change-functions
                (lambda (beg _end _len) (push beg changes)) nil t)
      (nael--scratch-set-text "import Foo\n\n#eval 2\n")
      (should (equal (buffer-string) "import Foo\n\n#eval 2\n"))
      ;; Only the changed end was touched.
      (should (cl-every (lambda (pos) (>= pos 18)) changes))
      (should-not (buffer-modified-p)))))

(ert-deftest nael-test-command-queue ()
  "Hash commands share the scratch buffer, so they run one at a time."
  (skip-unless (require 'eglot nil t))
  (require 'nael-commands)
  (let ((scratch (generate-new-buffer " *nael-test-scratch*"))
        requests outputs)
    (unwind-protect
        (with-temp-buffer
          (nael-mode)
          (insert "def x := 1\n")
          (cl-letf (((symbol-function 'eglot-managed-p) (lambda () t))
                    ((symbol-function 'nael--scratch-buffer) (lambda () scratch))
                    ((symbol-function 'eglot--signal-textDocument/didChange) #'ignore)
                    ((symbol-function 'eglot-current-server) #'ignore)
                    ((symbol-function 'eglot-path-to-uri) #'identity)
                    ((symbol-function 'jsonrpc-async-request)
                     (lambda (_server _method _params &rest args)
                       (push (plist-get args :success-fn) requests))))
            (dolist (command '("#eval 1" "#eval 2"))
              (nael-run-command command
                                (lambda (ds) (push (mapcar (lambda (d) (plist-get d :message)) ds)
                                                   outputs))))
            ;; The second command waits for the first.
            (should (= (length requests) 1))
            (should (string-suffix-p "#eval 1\n" (with-current-buffer scratch (buffer-string))))
            (let ((done (pop requests)))
              (with-current-buffer scratch
                (setq-local nael-eglot-diagnostics
                            (list (list :message "1" :range '(:start (:line 2 :character 0))))))
              (funcall done nil))
            (should (equal outputs '(("1"))))
            (should (= (length requests) 1))
            (should (string-suffix-p "#eval 2\n" (with-current-buffer scratch (buffer-string))))
            (with-current-buffer scratch
              (setq-local nael-eglot-diagnostics
                          (list (list :message "2" :range '(:start (:line 2 :character 0))))))
            (funcall (pop requests) nil)
            (should (equal outputs '(("2") ("1"))))
            (should-not (buffer-local-value 'nael--command-running scratch))))
      (kill-buffer scratch))))

(ert-deftest nael-test-command-context ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-commands)
  (nael-test-with-buffer "def a := 1\n\ntheorem b : True := by\n  ¦trivial\n\n/-- doc -/\ndef c := 2\n"
    (should (equal (buffer-substring-no-properties (point-min) (nael--context-end))
                   "def a := 1\n\ntheorem b : True := by\n  trivial\n\n"))
    (goto-char (point-max))
    (should (= (nael--context-end) (point-max)))))

(ert-deftest nael-test-format-output ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-commands)
  (should (equal (substring-no-properties
                  (nael--format-output "#eval x"
                                       (list (list :severity 3 :message "42\n"))))
                 "42"))
  (should (string-prefix-p "error: "
                           (nael--format-output
                            "#eval y" (list (list :severity 1 :message "Unknown")))))
  (should (string-match-p "no output" (nael--format-output "#check z" nil))))

;;;; Interactive goals:

(defconst nael-test--code
  '(:tag [(:info (:p "1") :subexprPos "/")
          (:append [(:tag [(:diffStatus "wasChanged" :info (:p "2") :subexprPos "/0")
                           (:append [(:text "2 * ")
                                     (:tag [(:info (:p "3") :subexprPos "/0/1")
                                            (:text "a")])])])
                    (:text " = ")
                    (:tag [(:info (:p "4") :subexprPos "/1") (:text "b")])])])
  "Tagged text for `2 * a = b', as sent by the Lean server.")

(ert-deftest nael-test-rpc-render-code ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-rpc)
  (let ((s (nael-rpc-render-code nael-test--code)))
    (should (equal (substring-no-properties s) "2 * a = b"))
    ;; Innermost sub-term first, then its ancestors.
    (should (equal (mapcar (lambda (i) (plist-get (plist-get i :info) :p))
                           (nael-rpc-subexprs-at 4 s))
                   '("3" "2" "1")))
    (should (equal (mapcar (lambda (i) (plist-get (plist-get i :info) :p))
                           (nael-rpc-subexprs-at 5 s))
                   '("1")))
    (should (eq (get-text-property 0 'nael-diff s) 'nael-rpc-diff-inserted))
    (should-not (get-text-property 6 'nael-diff s))
    (should (equal (sort (mapcar (lambda (r) (plist-get r :p))
                                 (nael-rpc-collect-refs nael-test--code))
                         #'string<)
                   '("1" "2" "3" "4")))
    (with-temp-buffer
      (insert s)
      (let ((subexprs (nael-rpc-subexprs-at 5)))
        (should (equal (nael-rpc-subexpr-bounds (car subexprs) 5) '(5 . 6)))
        (should (equal (nael-rpc-subexpr-bounds (nth 1 subexprs) 5) '(1 . 6)))
        (should (equal (nael-rpc-subexpr-bounds (nth 2 subexprs) 5) '(1 . 10)))))))

(ert-deftest nael-test-infoview-interactive ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-infoview)
  (nael-test-with-buffer "theorem t : True := by\n  trivial\n"
    (setq nael-eglot-diagnostics nil)
    (let ((src (current-buffer))
          (goals (vector (list :userName "succ"
                               :goalPrefix "⊢ "
                               :hyps (vector (list :names ["a" "b"]
                                                   :type '(:text "Nat"))
                                             (list :names ["h"]
                                                   :type '(:text "a = b")
                                                   :isInserted t))
                               :type nael-test--code))))
      (nael-infoview--render src 25 goals nil)
      (with-current-buffer nael-infoview-buffer-name
        (should (string-match-p
                 "Goal  case succ\n    a b : Nat\n    h : a = b\n    ⊢ 2 \\* a = b"
                 (buffer-string)))
        (let ((diffs (mapcar (lambda (o)
                               (cons (buffer-substring-no-properties
                                      (overlay-start o) (overlay-end o))
                                     (overlay-get o 'face)))
                             (seq-filter (lambda (o) (overlay-get o 'nael-diff))
                                         (overlays-in (point-min) (point-max))))))
          (should (member '("h" . nael-rpc-diff-inserted) diffs))
          (should (member '("2 * a" . nael-rpc-diff-inserted) diffs)))
        ;; Selecting sub-terms.
        (goto-char (point-min))
        (search-forward "⊢ 2 * a")
        (backward-char)
        (nael-infoview--highlight-subexpr)
        (should (equal (buffer-substring-no-properties
                        (overlay-start nael-infoview--subexpr-overlay)
                        (overlay-end nael-infoview--subexpr-overlay))
                       "a"))
        (nael-infoview-select-parent)
        (nael-infoview--highlight-subexpr)
        (should (equal (buffer-substring-no-properties
                        (overlay-start nael-infoview--subexpr-overlay)
                        (overlay-end nael-infoview--subexpr-overlay))
                       "2 * a"))
        (nael-infoview-select-parent 5)
        (should (equal (plist-get (plist-get (nael-infoview--subexpr) :info) :p)
                       "1"))
        (nael-infoview-select-child 2)
        (should (equal (plist-get (plist-get (nael-infoview--subexpr) :info) :p)
                       "3"))))))

(ert-deftest nael-test-infoview-popup-string ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-infoview)
  (let ((popup (list :exprExplicit '(:append [(:text "@HAdd.hAdd Nat a b")])
                     :type '(:text "Nat")
                     :doc "Addition.")))
    (should (equal (substring-no-properties
                    (nael-infoview--popup-string popup "a + b"))
                   "a + b : Nat\nexplicit: @HAdd.hAdd Nat a b\n\nAddition."))
    (should (equal (substring-no-properties
                    (nael-infoview--popup-string (list :exprExplicit '(:text "a")
                                                       :type '(:text "Nat"))
                                                 "a"))
                   "a : Nat"))))

;;;; Interactive messages:

(defun nael-test--trace (cls text collapsed &rest children)
  "Return a trace embed of class CLS with message TEXT and CHILDREN."
  (list :tag (vector (list :trace (list :cls cls :indent 0
                                        :collapsed (if collapsed t :json-false)
                                        :msg (list :text text)
                                        :children (list :strict (vconcat children))))
                     '(:text ""))))

(defconst nael-test--message
  (list :append
        (vector '(:text "Type mismatch ")
                '(:tag [(:expr (:tag [(:info (:p "1") :subexprPos "/")
                                      (:text "x.succ")]))
                        (:text "")])
                (nael-test--trace "Meta.a" "first" nil
                                  (nael-test--trace "Meta.b" "child" t
                                                    (nael-test--trace "Meta.c" "leaf" nil)))
                (nael-test--trace "Meta.a" "second" nil)))
  "An interactive message with a sub-term and nested traces.")

(ert-deftest nael-test-infoview-message-string ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-infoview)
  (clrhash nael-infoview--trace-states)
  (let ((s (nael-infoview--message-string nael-test--message '(0 0 3))))
    (should (equal (substring-no-properties s)
                   (concat "Type mismatch x.succ\n"
                           "▼ [Meta.a] first\n"
                           "  ▶ [Meta.b] child\n"
                           "  [Meta.a] second")))
    (should (nael-rpc-subexprs-at (string-search "x.succ" s) s))
    (should (equal (get-text-property (string-search "▶" s) 'nael-trace s)
                   '((0 0 3) (1 1)))))
  ;; Expanding the collapsed child shows its leaf.
  (puthash '((0 0 3) (1 1)) t nael-infoview--trace-states)
  (should (string-match-p
           "  ▼ \\[Meta.b\\] child\n      \\[Meta.c\\] leaf"
           (substring-no-properties
            (nael-infoview--message-string nael-test--message '(0 0 3)))))
  (clrhash nael-infoview--trace-states))

(ert-deftest nael-test-infoview-toggle-trace ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-infoview)
  (clrhash nael-infoview--trace-states)
  (nael-test-with-buffer "#check 1\n"
    (setq nael-eglot-diagnostics nil)
    (let ((diagnostic (list :range '(:start (:line 0 :character 0)
                                     :end (:line 0 :character 8))
                            :severity 3
                            :message nael-test--message)))
      (nael-infoview--render (current-buffer) 1 nil nil (vector diagnostic))
      (with-current-buffer nael-infoview-buffer-name
        (should (string-match-p "Messages here (1)" (buffer-string)))
        (goto-char (point-min))
        (search-forward "[Meta.b]")
        (nael-infoview-visit)
        (should (string-match-p "▼ \\[Meta.b\\] child" (buffer-string)))
        (should (string-match-p "\\[Meta.c\\] leaf" (buffer-string)))
        ;; Point stays on the trace.
        (should (string-match-p "Meta.b" (buffer-substring (line-beginning-position)
                                                          (line-end-position))))
        (nael-infoview-toggle-trace)
        (should-not (string-match-p "leaf" (buffer-string))))))
  (clrhash nael-infoview--trace-states))

(ert-deftest nael-test-eglot-describe-traces ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-eglot)
  (should (equal (nael-eglot--describe-traces "plain") "plain"))
  (should (equal (nael-eglot--describe-traces "(trace)(trace)")
                 "2 trace messages; expand them in the infoview (C-c C-i)"))
  (should (equal (nael-eglot--describe-traces "result\n(trace)")
                 "result\n1 trace message; expand it in the infoview (C-c C-i)")))

;;;; Hypothesis filters:

(ert-deftest nael-test-infoview-filters ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-infoview)
  (let* ((hyps (vector (list :names ["α"] :type '(:text "Type") :isType t)
                       (list :names ["inst✝"] :type '(:text "Inhabited α")
                             :isInstance t)
                       (list :names ["x" "a✝"] :type '(:text "α"))
                       (list :names ["y"] :type '(:text "Nat")
                             :val '(:text "5"))))
         (goal (list :goalPrefix "⊢ " :hyps hyps :type '(:text "x = x")))
         (text (lambda () (substring-no-properties
                           (nael-infoview--goal-string goal)))))
    (let ((nael-infoview-hide-instances nil) (nael-infoview-hide-types nil)
          (nael-infoview-hide-inaccessible nil) (nael-infoview-hide-let-values nil))
      (should (equal (funcall text)
                     "α : Type\ninst✝ : Inhabited α\nx a✝ : α\ny : Nat := 5\n⊢ x = x"))
      (should (equal (cdr (nael-infoview--filter-hyps hyps)) 0))
      (should-not (nael-infoview--filters-description)))

    (let ((nael-infoview-hide-instances t) (nael-infoview-hide-types t)
          (nael-infoview-hide-inaccessible t) (nael-infoview-hide-let-values t))
      (should (equal (funcall text) "x : α\ny : Nat\n⊢ x = x"))
      (should (equal (cdr (nael-infoview--filter-hyps hyps)) 3))
      (should (equal (nael-infoview--filters-description)
                     "hiding instances, types, inaccessible, let values"))
      ;; The original hypotheses are not modified.
      (should (equal (plist-get (aref hyps 2) :names) ["x" "a✝"]))
      (nael-test-with-buffer "example : True := by\n  trivial\n"
        (setq nael-eglot-diagnostics nil)
        (nael-infoview--render (current-buffer) 25 (vector goal) nil)
        (with-current-buffer nael-infoview-buffer-name
          (should (string-match-p "Goal  · 3 hidden" (buffer-string))))))))

;;;; Loogle:

(defconst nael-test--loogle-response
  '(:count 3 :header "Found 3 declarations mentioning Nat.add_comm.\n"
    :hits ((:name "Nat.add_comm" :type " (n m : ℕ) : n + m = m + n"
            :module "Init.Data.Nat.Basic" :doc nil)
           (:name "Nat.add_comm'" :type " (n m : ℕ) : m + n = n + m"
            :module "Mathlib.Algebra.Group.Nat" :doc "Commutativity.\nMore.")))
  "A Loogle response, with fewer hits than its count.")

(ert-deftest nael-test-loogle-render ()
  (require 'nael-loogle)
  (should (string-match-p "q=%22comm%22%2C%20_%20%2A%20_"
                          (nael-loogle--request-url "\"comm\", _ * _")))
  (with-temp-buffer
    (nael-loogle-mode)
    (nael-loogle--render "Nat.add_comm" nael-test--loogle-response)
    (let ((text (buffer-string)))
      (should (string-search "Nat.add_comm (n m : ℕ) : n + m = m + n\n  Init.Data.Nat.Basic"
                             text))
      (should (string-match-p "  Commutativity\\.\n" text))
      (should-not (string-search "More." text))
      (should (string-match-p "Showing 2 of 3" text)))
    ;; Point starts on the first hit.
    (should (equal (plist-get (nael-loogle--hit) :name) "Nat.add_comm"))
    (nael-loogle-next)
    (should (equal (plist-get (nael-loogle--hit) :name) "Nat.add_comm'"))
    (nael-loogle-next)
    (should (equal (plist-get (nael-loogle--hit) :name) "Nat.add_comm'"))
    (nael-loogle-previous)
    (should (equal (plist-get (nael-loogle--hit) :name) "Nat.add_comm"))
    (should (equal (nael-loogle-docs-url (nael-loogle--hit))
                   (concat nael-loogle-docs-url
                           "Init/Data/Nat/Basic.html#Nat.add_comm")))
    ;; Errors show suggestions as buttons.
    (nael-loogle--render "Foo" '(:error "unknown identifier 'Foo'"
                                 :suggestions ("\"Foo\"")))
    (should (string-match-p "Error: unknown identifier" (buffer-string)))
    (goto-char (point-min))
    (search-forward "\"Foo\"")
    (should (button-at (1- (point))))))

(ert-deftest nael-test-loogle-insert-name ()
  (require 'nael-loogle)
  (nael-test-with-buffer "theorem t (a b : Nat) : a + b = b + a := ¦"
    (let ((origin (point-marker))
          (source (current-buffer)))
      (with-temp-buffer
        (nael-loogle-mode)
        (setq nael-loogle--origin origin)
        (nael-loogle--render "Nat.add_comm" nael-test--loogle-response)
        (cl-letf (((symbol-function 'pop-to-buffer)
                   (lambda (buffer &rest _) (set-buffer buffer))))
          (nael-loogle-insert-name)))
      (with-current-buffer source
        (should (string-suffix-p ":= Nat.add_comm" (buffer-string))))))
  (nael-test-with-buffer "example := ¦"
    (cl-letf (((symbol-function 'nael-loogle--request)
               (lambda (_ callback) (funcall callback nael-test--loogle-response)))
              ((symbol-function 'completing-read)
               (lambda (_prompt table &rest _)
                 (should (equal (all-completions "" table)
                                '("Nat.add_comm" "Nat.add_comm'")))
                 "Nat.add_comm'")))
      (nael-loogle-insert "Nat.add_comm"))
    (should (equal (buffer-string) "example := Nat.add_comm'"))))

;;;; Suggestions:

(ert-deftest nael-test-apply-edits ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-commands)
  (with-temp-buffer
    (buffer-enable-undo)
    (insert "by\n  exact?\n  simp?\n")
    (undo-boundary)
    (should (= 2 (nael-apply-edits
                  (list (cons '(:start (:line 1 :character 2) :end (:line 1 :character 8))
                              "exact h")
                        (cons '(:start (:line 2 :character 2) :end (:line 2 :character 7))
                              "simp only [foo]")))))
    (should (equal (buffer-string) "by\n  exact h\n  simp only [foo]\n"))
    ;; Both edits are undone at once.
    (undo-boundary)
    (primitive-undo 1 (cdr buffer-undo-list))
    (should (equal (buffer-string) "by\n  exact?\n  simp?\n"))))

(ert-deftest nael-test-suggestion-messages ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-commands)
  (should (equal (nael-inline--summary "Try this:\n  exact Nat.add_comm a b")
                 "Try this: exact Nat.add_comm a b"))
  (should (equal (nael-inline--summary "first\n  second") "first second"))
  (should (equal (nael-eglot--clean-message "Try this:\n  [apply] simp only [foo]")
                 "Try this:\n  simp only [foo]")))

(ert-deftest nael-test-infoview-suggestion ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-infoview)
  (require 'nael-commands)
  (clrhash nael-infoview--trace-states)
  (nael-test-with-buffer "example : True := by\n  exact?\n"
    (setq nael-eglot-diagnostics nil)
    (let* ((src (current-buffer))
           (props '(:suggestion "trivial"
                    :range (:start (:line 1 :character 2) :end (:line 1 :character 8))
                    :acceptSuggestionProps (:linkText "[apply]")))
           (message (list :append
                          (vector '(:tag [(:expr (:text "Try this:\n  ")) (:text "")])
                                  (list :tag (vector (list :widget
                                                           (list :wi (list :props props)
                                                                 :alt '(:text "[apply]")))
                                                     '(:text "")))
                                  '(:tag [(:expr (:text " trivial")) (:text "")]))))
           (diagnostic (list :range '(:start (:line 1 :character 2)
                                      :end (:line 1 :character 8))
                             :severity 3 :message message)))
      (setq nael-infoview--last-key (list src 25 (buffer-chars-modified-tick)))
      (nael-infoview--render src 25 nil nil (vector diagnostic))
      (with-current-buffer nael-infoview-buffer-name
        (should (string-match-p "Try this:\n      \\[apply\\] trivial" (buffer-string)))
        (goto-char (point-min))
        (search-forward "[apply")
        (should (get-text-property (point) 'nael-suggestion))
        (nael-infoview-apply-suggestion))
      (should (equal (buffer-string) "example : True := by\n  trivial\n"))
      ;; A stale link is refused.
      (with-current-buffer nael-infoview-buffer-name
        (should-error (nael-infoview-apply-suggestion) :type 'user-error)))))

;;;; Compilation errors:

(ert-deftest nael-test-compilation-errors ()
  (require 'compile)
  (with-temp-buffer
    (insert "⚠ [2/14] Replayed Demo.Basic\n"
            "info: Demo/Basic.lean:4:0: 42\n"
            "warning: Demo/Basic.lean:16:8: declaration uses `sorry`\n"
            "error: Demo/Err.lean:1:29: Unknown identifier `x`\n"
            "error: build failed\n"
            "Demo/Err.lean:1:29: error(lean.unknownIdentifier): Unknown identifier `x`\n"
            "Demo/Err.lean:3:8: warning: declaration uses `sorry`\n"
            ".lake/packages/x/X.lean:2:4: info: hello\n")
    (compilation-mode)
    (font-lock-ensure)
    (let (messages)
      (goto-char (point-min))
      (while (not (eobp))
        (when-let* ((m (get-text-property (point) 'compilation-message)))
          (let ((loc (compilation--message->loc m)))
            (push (list (line-number-at-pos)
                        (compilation--message->type m)
                        (caar (compilation--loc->file-struct loc))
                        (compilation--loc->line loc)
                        (compilation--loc->col loc))
                  messages)))
        (forward-line 1))
      (should (equal (nreverse messages)
                     '((2 0 "Demo/Basic.lean" 4 0)
                       (3 1 "Demo/Basic.lean" 16 8)
                       (4 2 "Demo/Err.lean" 1 29)
                       (6 2 "Demo/Err.lean" 1 29)
                       (7 1 "Demo/Err.lean" 3 8)
                       (8 0 ".lake/packages/x/X.lean" 2 4))))))
  ;; Lean counts columns from 0, in characters.
  (nael-test-with-buffer "def x := 1\n"
    (should (eql compilation-first-column 0))
    (should-not compilation-error-screen-columns)))

;;;; Lake:

(ert-deftest nael-test-lake-project-information ()
  (require 'nael-lake)
  (let ((root (make-temp-file "nael-lake" t)))
    (unwind-protect
        (let ((default-directory (file-name-as-directory root)))
          (write-region "leanprover/lean4:v4.36.0\n" nil "lean-toolchain")
          (write-region (concat "name = \"P\"\n\n[[lean_lib]]\nname = \"Lib\"\n\n"
                                "[[lean_exe]]\nroot = \"Main\"\nname = \"tool\"\n\n"
                                "[[lean_exe]]\nname = \"other\"\n")
                        nil "lakefile.toml")
          (should (equal (nael-lake-targets 'lib) '("Lib")))
          (should (equal (nael-lake-targets 'exe) '("tool" "other")))
          (should-not (nael-lake-dependencies))
          (write-region (concat "{\"version\": \"1.1.0\", \"packages\": "
                                "[{\"name\": \"mathlib\"}, {\"name\": \"batteries\"}]}")
                        nil "lake-manifest.json")
          (should (equal (nael-lake-dependencies) '("mathlib" "batteries")))
          (delete-file "lakefile.toml")
          (write-region (concat "import Lake\nopen Lake DSL\n\npackage p\n\n"
                                "@[default_target]\nlean_lib «My Lib» where\n\n"
                                "lean_exe tool where\n  root := `Main\n")
                        nil "lakefile.lean")
          (should (equal (nael-lake-targets 'lib) '("My Lib")))
          (should (equal (nael-lake-targets 'exe) '("tool"))))
      (delete-directory root t))))

(ert-deftest nael-test-lake-exe-arguments ()
  "Arguments of `nael-lake-exe' are split like a shell's, not expanded."
  (require 'nael-lake)
  (let (args)
    (cl-letf (((symbol-function 'nael-lake-run) (lambda (a &rest _) (setq args a))))
      (nael-lake-exe "lab" "+ * 2 \"x y\"")
      (should (equal args "exe lab \\+ \\* 2 x\\ y"))
      (nael-lake-exe "lab" "")
      (should (equal args "exe lab")))))

(ert-deftest nael-test-lake-restart-prompt ()
  (require 'nael-lake)
  (let ((asked nil) (restarted nil))
    (cl-letf (((symbol-function 'nael-lake--servers) (lambda (_) '(server)))
              ((symbol-function 'nael-lake-restart-server)
               (lambda (root) (push root restarted)))
              ((symbol-function 'y-or-n-p)
               (lambda (prompt) (push prompt asked) t)))
      (let ((nael-lake-restart-on-config-change 'ask))
        (nael-lake-maybe-restart-server "/p/" "lakefile.toml changed"))
      (should (equal asked '("lakefile.toml changed.  Restart the Lean server? ")))
      (should (equal restarted '("/p/")))
      (let ((nael-lake-restart-on-config-change nil))
        (nael-lake-maybe-restart-server "/q/" "x"))
      (let ((nael-lake-restart-on-config-change t))
        (nael-lake-maybe-restart-server "/r/" "x"))
      (should (equal restarted '("/r/" "/p/")))
      (should (= (length asked) 1)))))

;;;; #guard_msgs:

(ert-deftest nael-test-guard-msgs ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-commands)
  (require 'nael-infoview)
  (let ((failure (list :severity 1
                       :range '(:start (:line 1 :character 0)
                                :end (:line 1 :character 14))
                       :message "❌️ Docstring on `#guard_msgs` does not match generated message:\n\n- info: 5\n+ info: 4\n")))
    (should (nael-guard-msgs-failure-p failure))
    (should-not (nael-guard-msgs-failure-p (list :severity 3 :message "4")))
    ;; Updating all failures applies the edits of the quick fixes.
    (nael-test-with-buffer "/-- info: 5 -/\n#guard_msgs in\n#eval 2 + 2\n"
      (setq nael-eglot-diagnostics (list failure))
      (cl-letf* (((symbol-function 'eglot-managed-p) #'always)
                 ((symbol-function 'eglot-path-to-uri) (lambda (_) "file:///x.lean"))
                 ((symbol-function 'nael--quickfixes)
                  (lambda (_beg _end callback)
                    (funcall callback
                             (list (list :title "Update #guard_msgs with generated message"
                                         :data '(:lazy t))))))
                 ((symbol-function 'nael--resolve-action)
                  (lambda (action callback)
                    (funcall callback
                    (append action
                            (list :edit
                                  (list :documentChanges
                                        (vector
                                         (list :textDocument '(:uri "file:///x.lean")
                                               :edits
                                               (vector
                                                (list :range '(:start (:line 0 :character 0)
                                                               :end (:line 1 :character 0))
                                                      :newText "/-- info: 4 -/\n"))))))))))
                 ((symbol-function 'yes-or-no-p) #'always))
        (let ((buffer-file-name "/x.lean"))
          (nael-update-all-guard-msgs)))
      (should (equal (buffer-string) "/-- info: 4 -/\n#guard_msgs in\n#eval 2 + 2\n")))
    ;; The infoview highlights the diff.
    (with-temp-buffer
      (insert "    ❌️ Docstring on `#guard_msgs` does not match generated message:\n"
              "    \n    - info: 5\n    + info: 4\n")
      (nael-infoview--fontify-diff (point-min) (point-max))
      (goto-char (point-min))
      (search-forward "- info")
      (should (memq 'diff-removed (ensure-list (get-text-property (point) 'face))))
      (search-forward "+ info")
      (should (memq 'diff-added (ensure-list (get-text-property (point) 'face)))))))

;;;; Goal changes:

(ert-deftest nael-test-goal-changes ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-infoview)
  (let* ((g (lambda (id) (list :mvarId id :goalPrefix "⊢ " :type '(:text "p"))))
         (changes (lambda (result)
                    (cons (mapcar (lambda (x) (plist-get x :nael-change)) (car result))
                          (cdr result)))))
    ;; After `constructor': two goals replace one.
    (should (equal (funcall changes (nael-infoview-goal-changes
                                     (vector (funcall g "l") (funcall g "r"))
                                     (vector (funcall g "g")) 'after))
                   '((new new) . 0)))
    ;; Before `constructor'.
    (should (equal (funcall changes (nael-infoview-goal-changes
                                     (vector (funcall g "g"))
                                     (vector (funcall g "l") (funcall g "r")) 'before))
                   '(((split . 2)) . 0)))
    ;; After `exact': the goal is solved, another one is untouched.
    (should (equal (funcall changes (nael-infoview-goal-changes
                                     (vector (funcall g "b"))
                                     (vector (funcall g "a") (funcall g "b")) 'after))
                   '((nil) . 1)))
    ;; Before `exact'.
    (should (equal (funcall changes (nael-infoview-goal-changes
                                     (vector (funcall g "a") (funcall g "b"))
                                     (vector (funcall g "b")) 'before))
                   '((solved nil) . 0)))
    ;; A tactic that changes a goal marks nothing.
    (should (equal (funcall changes (nael-infoview-goal-changes
                                     (vector (funcall g "g2"))
                                     (vector (funcall g "g1")) 'after))
                   '((nil) . 0)))
    ;; All goals solved.
    (should (equal (cdr (nael-infoview-goal-changes
                         [] (vector (funcall g "a")) 'after))
                   1)))
  ;; The other side of a tactic line.
  (nael-test-with-buffer "example : p ∧ q := by\n  constructor\n  · exact hp\n\n"
    (let ((src (current-buffer)))
      (goto-char (point-min))
      (search-forward "constructor")
      (should (equal (nael-infoview--other-side src (point))
                     (cons (- (point) 11) 'after)))
      (should (equal (nael-infoview--other-side src (- (point) 11))
                     (cons (point) 'before)))
      (search-forward "exact hp")
      (should (equal (nael-infoview--other-side src (point))
                     (cons (- (point) 8) 'after)))
      (forward-line 1)
      (should-not (nael-infoview--other-side src (point))))))

;;;; Hover tooltips:

(ert-deftest nael-test-hover ()
  (require 'nael-hover)
  (let ((nael-hover-tooltips t)
        (nael-hover--check-mouse nil)
        (nael-hover-delay 0.01)
        (shown nil))
    (nael-test-with-buffer "theorem foo : True := trivial\n"
      (should nael-hover-mode)
      (should (eq nael-hover-function #'nael-hover-lean))
      ;; The overlay grows with text inserted at either end.
      (goto-char (point-min))
      (insert "-- a\n")
      (goto-char (point-max))
      (insert "#check foo")
      (should (= (overlay-start nael-hover--overlay) (point-min)))
      (should (= (overlay-end nael-hover--overlay) (point-max)))
      ;; Other `help-echo' texts are passed on.
      (put-text-property 1 3 'help-echo "comment")
      (should (equal (nael-hover--help-echo nil nael-hover--overlay 1) "comment"))
      (nael-hover-hide)
      ;; Whitespace has no tooltip, words do.
      (cl-letf (((symbol-function 'tooltip-show)
                 (lambda (text &rest _) (push text shown)))
                ((symbol-function 'tooltip-hide) #'ignore)
                (tooltip-mode t)
                ((symbol-function 'display-graphic-p) (lambda (&rest _) t)))
        (setq-local nael-hover-function
                    (lambda (pos callback)
                      (funcall callback (format "at %d " pos) pos (+ pos 3))
                      t))
        (let ((space (save-excursion (goto-char (point-min))
                                     (search-forward "foo") (match-end 0))))
          (nael-hover--help-echo nil nael-hover--overlay space)
          (should-not nael-hover--timer))
        (let ((foo (save-excursion (goto-char (point-min))
                                   (search-forward "foo") (match-beginning 0))))
          (nael-hover--help-echo nil nael-hover--overlay foo)
          (should nael-hover--timer)
          (nael-hover--request nael-hover--target)
          (should (equal shown (list (format "at %d" foo))))
          (should (equal nael-hover--shown
                         (list (current-buffer) foo (+ foo 3))))
          ;; Within the term the tooltip stays, outside it disappears.
          (nael-hover--help-echo nil nael-hover--overlay (1+ foo))
          (should nael-hover--shown)
          (nael-hover--help-echo nil nael-hover--overlay (+ foo 4))
          (should-not nael-hover--shown)))
      (nael-hover-hide)
      (nael-hover-mode -1)
      (should-not nael-hover--overlay))))

(ert-deftest nael-test-infoview-mouse-highlight ()
  "Each sub-term has a `mouse-face' overlay, innermost on top."
  (skip-unless (require 'eglot nil t))
  (require 'nael-infoview)
  (with-temp-buffer
    (insert "  ⊢ " (nael-rpc-render-code nael-test--code))
    (let ((a (save-excursion (goto-char (point-min)) (search-forward "a") (1- (point))))
          (two (save-excursion (goto-char (point-min)) (search-forward "2") (1- (point))))
          (top (lambda (pos)
                 (when-let* ((ovs (seq-filter
                                   (lambda (ov) (overlay-get ov 'mouse-face))
                                   (overlays-at pos))))
                   (let ((ov (car (seq-sort-by
                                   (lambda (ov) (overlay-get ov 'priority)) #'> ovs))))
                     (buffer-substring-no-properties
                      (overlay-start ov) (overlay-end ov)))))))
      (nael-infoview--add-mouse-faces)
      (should (equal (funcall top a) "a"))
      (should (equal (funcall top two) "2 * a"))
      (should-not (funcall top 1))
      ;; Running it again replaces the overlays.
      (let ((n (length (overlays-in (point-min) (point-max)))))
        (nael-infoview--add-mouse-faces)
        (should (= n (length (overlays-in (point-min) (point-max)))))))))

;;;; Imports:

(ert-deftest nael-test-imports ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-commands)
  ;; Error messages.
  (dolist (case '(("Unknown identifier `HashMap.insertMany`" . "HashMap.insertMany")
                  ("unknown identifier 'foo'" . "foo")
                  ("Unknown constant `Nat.foo`" . "Nat.foo")
                  ("Hint: The identifier `HashMap` is unknown, and" . "HashMap")
                  ("Invalid field `fold`: The environment does not contain `Lab.Expr.fold`, so"
                   . "Lab.Expr.fold")))
    (should (string-match nael--unknown-identifier-rx (car case)))
    (should (equal (match-string 1 (car case)) (cdr case))))
  (should-not (string-match-p nael--unknown-identifier-rx "unknown universe level `u`"))
  ;; Matching names.
  (should (nael-name-matches-p "HashMap.insertMany" "Std.HashMap.insertMany"))
  (should (nael-name-matches-p "Std.HashMap.ofList" "HashMap.ofList"))
  (should-not (nael-name-matches-p "HashMap.insertMany" "DHashMap.insertMany"))
  (should-not (nael-name-matches-p "ofList" "ofList_nil"))
  (should (equal (nael--import-title-parts
                  '(:title "Import HashMap.ofList from Std.Data.HashMap.Basic"))
                 '("HashMap.ofList" . "Std.Data.HashMap.Basic")))
  (should-not (nael--import-title-parts
               '(:title "Import all unambiguous unknown identifiers")))
  ;; Modules of files.
  (cl-letf (((symbol-function 'nael-project-root) (lambda () "/p/proj/"))
            ((symbol-function 'file-truename) #'identity))
    (should (equal (nael-module-of-file "/p/proj/Proj/Foo/Bar.lean") "Proj.Foo.Bar"))
    (should (equal (nael-module-of-file
                    "/p/proj/.lake/packages/mathlib/Mathlib/Order/Basic.lean")
                   "Mathlib.Order.Basic"))
    (should (equal (nael-module-of-file
                    "/h/.elan/toolchains/v4/src/lean/Std/Data/HashMap.lean")
                   "Std.Data.HashMap"))
    (should-not (nael-module-of-file "/elsewhere/Foo.lean")))
  ;; Inserting imports.
  (dolist (case
           '(("/- Copyright. -/\nimport A\n\n/-! Doc. -/\ndef x := 1\n"
              . "/- Copyright. -/\nimport A\nimport B\n\n/-! Doc. -/\ndef x := 1\n")
             ("-- Comment\n\n/-! Doc. -/\ndef x := 1\n"
              . "-- Comment\n\nimport B\n\n/-! Doc. -/\ndef x := 1\n")
             ("def x := 1\n" . "import B\n\ndef x := 1\n")
             ("module\n\npublic import A\n\ndef x := 1\n"
              . "module\n\npublic import A\npublic import B\n\ndef x := 1\n")))
    (nael-test-with-buffer (car case)
      (should (nael-insert-import "B"))
      (should (equal (buffer-string) (cdr case)))
      (should-not (nael-insert-import "B"))
      (should (member "B" (nael-imports))))))

;;;; Outdated imports:

(ert-deftest nael-test-outdated-imports ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-eglot)
  (should (string-search
           "restart the file with "
           (nael-eglot--clean-message
            "Imports are out of date and should be rebuilt; use the \"Restart File\" command in your editor.")))
  (nael-test-with-buffer "import Foo\n"
    (let ((restarts 0))
      (cl-letf (((symbol-function 'nael-eglot-restart-file)
                 (lambda () (cl-incf restarts) (nael-eglot--set-outdated (current-buffer) nil)))
                ((symbol-function 'eglot-managed-p) (lambda () t))
                ((symbol-function 'message) #'ignore))
        ;; By default, only the mode line tells.
        (let ((nael-eglot-restart-on-stale-dependency nil))
          (nael-eglot--set-outdated (current-buffer) t)
          (should nael-eglot--outdated)
          (should (string-search "↻imports" (nael-eglot-mode-line)))
          (should-not (local-variable-p 'window-buffer-change-functions))
          (nael-eglot--set-outdated (current-buffer) nil)
          (should-not (string-search "↻imports" (nael-eglot-mode-line))))
        ;; Automatically, once the buffer is displayed.
        (let ((nael-eglot-restart-on-stale-dependency t))
          (nael-eglot--set-outdated (current-buffer) t)
          (should (memq #'nael-eglot--restart-when-shown window-buffer-change-functions))
          (nael-eglot--restart-when-shown nil)
          (should (= restarts 1))
          (should-not nael-eglot--outdated)
          (should-not (memq #'nael-eglot--restart-when-shown
                            window-buffer-change-functions))
          ;; No second automatic restart right away.
          (nael-eglot--set-outdated (current-buffer) t)
          (nael-eglot--restart-when-shown nil)
          (should (= restarts 1))
          (should nael-eglot--outdated))))))

;;;; Proof stepping:

(defconst nael-test--steps-source
  "/-- A doc comment. -/
def double (n : Nat) : Nat := 2 * n

theorem double_add (a b : Nat) : double (a + b) = double a + double b := by
  unfold double
  omega

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  · exact hp -- first
  · exact hq

example (a b c : Nat) (h₁ : a = b) (h₂ : b = c) : a = c := by
  rw [h₁,
    h₂]

example (n : Nat) : n + 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp

theorem t (p : Prop) (hp : p) : p ∧ p := by
  have h : p := by
    exact hp
  exact ⟨h, by exact h⟩

def f : Nat → Nat := fun x =>
  x + 1

theorem short : 1 + 1 = 2 := by decide
"
  "Lean source with tactic proofs of various layouts.")

(defun nael-test--step-lines (positions)
  "Return the line numbers and the text before each of POSITIONS."
  (mapcar (lambda (p)
            (save-excursion
              (goto-char p)
              (format "%d:%s" (line-number-at-pos)
                      (string-trim-left
                       (buffer-substring-no-properties (line-beginning-position) p)))))
          positions))

(ert-deftest nael-test-infoview-side ()
  "The infoview goes on the right of wide frames and below on narrow ones."
  (require 'nael-infoview)
  (cl-letf (((symbol-function 'frame-width) (lambda (&optional _) 200)))
    (should (eq (nael-infoview--side) 'right)))
  (cl-letf (((symbol-function 'frame-width) (lambda (&optional _) 120)))
    (should (eq (nael-infoview--side) 'bottom))
    (let ((nael-infoview-side 'left))
      (should (eq (nael-infoview--side) 'left))))
  (let ((buffer (get-buffer-create " *nael-test-side*"))
        (nael-infoview-side 'bottom))
    (unwind-protect
        (let ((window (display-buffer buffer nael-infoview-display-action)))
          (should (eq (window-parameter window 'window-side) 'bottom))
          (delete-window window))
      (kill-buffer buffer))))

(ert-deftest nael-test-keybindings ()
  "The keys of Lean buffers and of the infoview, and prefix arguments."
  (require 'nael-infoview)
  (require 'nael-commands)
  (require 'nael-loogle)
  (dolist (binding '(("C-c C-c" . nael-lake-build) ("C-c C-b" . nael-lake)
                     ("C-c C-o" . nael-browse-docs) ("C-c C-l" . nael-loogle)
                     ("C-c C-n" . nael-step-forward) ("C-c C-s" . nael-apply-suggestion)
                     ("C-c C-k" . nael-describe-input-at-point)))
    (should (eq (keymap-lookup nael-mode-map (car binding)) (cdr binding))))
  ;; No shifted keys, and no second key for the same command.
  (dolist (key '("C-c C-f" "C-c C-S-n" "C-c C-S-l"))
    (should-not (keymap-lookup nael-mode-map key)))
  ;; In the infoview, n and p step through the proof, like C-c C-g n and p.
  (dolist (binding '(("n" . nael-infoview-step-forward) ("p" . nael-infoview-step-backward)
                     ("<" . nael-infoview-step-first) (">" . nael-infoview-step-last)
                     ("M-n" . outline-next-heading)))
    (should (eq (keymap-lookup nael-infoview-mode-map (car binding)) (cdr binding))))
  ;; C-u: all suggestions, insert from Loogle, insert a symbol by name.
  (let (called)
    (cl-letf (((symbol-function 'eglot-managed-p) #'always)
              ((symbol-function 'nael-apply-all-suggestions) (lambda () (push 'all called)))
              ((symbol-function 'nael-loogle-insert) (lambda (q) (push (list 'insert q) called)))
              ((symbol-function 'nael-input-insert)
               (lambda (&rest _) (interactive) (push 'input called))))
      (nael-test-with-buffer "example"
        (nael-apply-suggestion t)
        (nael-loogle "Nat.add_comm" t)
        (let ((current-prefix-arg '(4)))
          (call-interactively #'nael-describe-input-at-point))))
    (should (equal called '(input (insert "Nat.add_comm") all)))))

(ert-deftest nael-test-infoview-step ()
  "Stepping from the infoview moves in the Lean buffer and shows its goals."
  (require 'nael-infoview)
  (require 'nael-step)
  (nael-test-with-buffer nael-test--steps-source
    (let ((source (current-buffer))
          (nael-step-show-infoview nil)
          shown)
      (goto-char (point-min))
      (search-forward "unfold double")
      (cl-letf (((symbol-function 'set-transient-map)
                 (lambda (&rest _) (error "No repeat keys from the infoview")))
                ((symbol-function 'message) #'ignore)
                ((symbol-function 'nael-infoview-refresh)
                 (lambda (marker) (setq shown (marker-position marker)))))
        (with-temp-buffer
          (let ((nael-infoview--source (with-current-buffer source (point-marker)))
                (nael-infoview--history-index nil))
            (nael-infoview-step-forward)
            (should (equal (with-current-buffer source
                             (nael-test--step-lines (list shown)))
                           '("6:omega")))
            (nael-infoview-step-first)
            (should (equal (with-current-buffer source
                             (nael-test--step-lines (list shown)))
                           '("4:theorem double_add (a b : Nat) : double (a + b) = double a + double b := by")))))))))

(ert-deftest nael-test-step-positions ()
  (require 'nael-step)
  (nael-test-with-buffer nael-test--steps-source
    (should (equal (nael-test--step-lines (nael-step-positions (point-min) (point-max)))
                   '("4:theorem double_add (a b : Nat) : double (a + b) = double a + double b := by"
                     "5:unfold double" "6:omega"
                     "8:example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by"
                     "9:constructor" "10:· exact hp" "11:· exact hq"
                     "13:example (a b c : Nat) (h₁ : a = b) (h₂ : b = c) : a = c := by"
                     ;; After the first lemma of the `rw'.
                     "14:rw [h₁,"
                     "15:h₂]"
                     "17:example (n : Nat) : n + 0 = n := by"
                     "18:induction n with" "19:| zero => rfl" "20:| succ n ih =>" "21:simp"
                     "23:theorem t (p : Prop) (hp : p) : p ∧ p := by"
                     "24:have h : p := by" "25:exact hp" "26:exact ⟨h, by exact h⟩"
                     "31:theorem short : 1 + 1 = 2 := by decide"))))
  (nael-test-with-buffer "example : p := by\n  simp only [a, f (b, c), d] at h\n  nth_rw 2 [e, g]\n  rw? -- [x, y]\n"
    (let ((positions (nael-step-positions (point-min) (point-max))))
      (should (equal (mapcar (lambda (p)
                               (save-excursion
                                 (goto-char p)
                                 (buffer-substring (line-beginning-position) p)))
                             positions)
                     '("example : p := by"
                       "  simp only [a,"
                       "  simp only [a, f (b, c),"
                       "  simp only [a, f (b, c), d] at h"
                       "  nth_rw 2 [e,"
                       "  nth_rw 2 [e, g]"
                       "  rw?"))))
    (let ((nael-step-lemmas nil))
      (should (= (length (nael-step-positions (point-min) (point-max))) 4)))))

(ert-deftest nael-test-step-navigation ()
  (require 'nael-step)
  (nael-test-with-buffer nael-test--steps-source
    (cl-letf (((symbol-function 'set-transient-map) #'ignore)
              ((symbol-function 'message) #'ignore))
      (let ((nael-step-show-infoview nil))
        ;; Forward from the start, into the next declaration.
        (goto-char (point-min))
        (nael-step-forward)
        (should (equal (nael-test--step-lines (list (point)))
                       '("4:theorem double_add (a b : Nat) : double (a + b) = double a + double b := by")))
        (nael-step-forward 3)
        (should (equal (nael-test--step-lines (list (point)))
                       '("8:example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by")))
        ;; Backward, into the previous declaration.
        (nael-step-backward)
        (should (equal (nael-test--step-lines (list (point))) '("6:omega")))
        ;; From within a continued tactic.
        (goto-char (point-min))
        (search-forward "h₁,")
        (nael-step-forward)
        (should (equal (nael-test--step-lines (list (point))) '("15:h₂]")))
        ;; Start and end of the proof.
        (search-backward "rw")
        (nael-step-first)
        (should (equal (line-number-at-pos) 13))
        (nael-step-last)
        (should (equal (nael-test--step-lines (list (point))) '("15:h₂]")))
        ;; The end.
        (goto-char (point-max))
        (should-error (nael-step-forward) :type 'user-error)))))

;;;; Goal count in the mode line:

(ert-deftest nael-test-mode-line-goals ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-eglot)
  (nael-test-with-buffer "example : True := by\n  trivial\n"
    (let ((nael-eglot-mode-line-goals t)
          (key (nael-eglot--goals-key)))
      ;; Outside tactic proofs, nothing.
      (should-not (nael-eglot--goals-mode-line))
      (nael-eglot--record-goals (current-buffer) key '(:goals ["⊢ True" "⊢ False"]))
      (should (equal (substring-no-properties (nael-eglot--goals-mode-line)) " 2 goals"))
      (should (string-search "⊢ False" (get-text-property 1 'help-echo (nael-eglot--goals-mode-line))))
      (nael-eglot--record-goals (current-buffer) key '(:goals ["⊢ True"]))
      (should (equal (substring-no-properties (nael-eglot--goals-mode-line)) " 1 goal"))
      (nael-eglot--record-goals (current-buffer) key '(:goals []))
      (should (equal (substring-no-properties (nael-eglot--goals-mode-line)) " no goals"))
      (nael-eglot--record-goals (current-buffer) key nil)
      (should-not (nael-eglot--goals-mode-line))
      ;; Responses for another position are ignored.
      (forward-char 1)
      (nael-eglot--record-goals (current-buffer) key '(:goals []))
      (should-not (nael-eglot--goals-mode-line))
      ;; Known goals need no request.
      (nael-eglot--record-goals (current-buffer) (nael-eglot--goals-key) '(:goals []))
      (let ((nael-eglot--goals-timer nil))
        (nael-eglot--schedule-goals)
        (should-not nael-eglot--goals-timer)
        (insert " ")
        (nael-eglot--schedule-goals)
        (should nael-eglot--goals-timer)
        (cancel-timer nael-eglot--goals-timer))
      (let ((nael-eglot-mode-line-goals nil))
        (should-not (nael-eglot--goals-mode-line))))))

;;;; Problem lists:

(ert-deftest nael-test-problems-files ()
  "The problems list skips dependencies and dotfiles such as lock files."
  (require 'nael-problems)
  (let ((root (make-temp-file "nael-problems" t)))
    (unwind-protect
        (progn
          (make-directory (expand-file-name "A" root))
          (make-directory (expand-file-name ".lake/packages/b" root) t)
          (dolist (f '("Main.lean" "A/B.lean" ".lake/packages/b/C.lean"))
            (write-region "" nil (expand-file-name f root)))
          ;; An Emacs lock file: a dangling symbolic link.
          (make-symbolic-link "user@host.1:2" (expand-file-name "A/.#B.lean" root))
          (should (equal (mapcar (lambda (f) (file-relative-name f root))
                                 (nael-problems--files root))
                         '("A/B.lean" "Main.lean"))))
      (delete-directory root t))))

(ert-deftest nael-test-problems ()
  (require 'nael-problems)
  (let* ((root (file-name-as-directory (make-temp-file "nael-problems" t)))
         (write (lambda (file text)
                  (let ((file (expand-file-name file root)))
                    (make-directory (file-name-directory file) t)
                    (with-temp-file file (insert text))))))
    (unwind-protect
        (progn
          (funcall write "Proj/A.lean"
                   (concat "-- sorry in a comment\n"
                           "def s : String := \"sorry\"\n"
                           "theorem t : True := by\n  sorry\n"
                           "/- sorry -/\n"
                           "example : 1 = 1 := by admit\n"))
          (funcall write "Proj/B.lean" "def x := 1\n")
          (funcall write ".lake/packages/dep/Dep.lean" "theorem d : True := sorry\n")
          (let ((problems (nael-problems-collect root)))
            (should (equal (mapcar (lambda (p) (list (file-relative-name (nth 0 p) (file-truename root))
                                                     (nth 1 p) (nth 2 p) (nth 3 p)))
                                   problems)
                           '(("Proj/A.lean" 4 2 sorry) ("Proj/A.lean" 6 22 sorry))))
            (should (equal (nth 4 (car problems)) "sorry in t"))
            (should (equal (nael-problems--summary problems)
                           "0 errors, 2 sorries, 0 warnings"))
            (with-temp-buffer
              (nael-problems-mode)
              (nael-problems--render root problems)
              (should (string-search "Proj/A.lean:4:2: warning: sorry in t\n"
                                     (buffer-string)))
              (compilation--ensure-parse (point-max))
              (goto-char (point-min))
              (search-forward "A.lean:6")
              (let ((loc (compilation--message->loc
                          (get-text-property (line-beginning-position)
                                             'compilation-message))))
                (should (equal (list (compilation--loc->line loc)
                                     (compilation--loc->col loc))
                               '(6 22)))))))
      (delete-directory root t))))

;;;; Documentation:

(ert-deftest nael-test-browse-docs ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-commands)
  (should (equal (nael-hover-declaration
                  '(:contents (:kind "markdown" :value "```lean\nNat.add_comm (n m : Nat) : n + m = m + n\n```\n***\n*import Init.Data.Nat.Basic*")))
                 '("Nat.add_comm" . "Init.Data.Nat.Basic")))
  (should (equal (nael-hover-declaration
                  '(:contents (:kind "markdown" :value "```lean\nStd.HashMap.{u, v} (α : Type u) (β : Type v) : Type (max u v)\n```")))
                 '("Std.HashMap")))
  (should-not (nael-hover-declaration '(:contents (:kind "markdown" :value "The `omega` tactic"))))
  (let ((nael-loogle-docs-url "https://docs/"))
    (should (equal (nael-docs-url "Init.Prelude" "List.map")
                   "https://docs/Init/Prelude.html#List.map"))
    (should (equal (nael-docs-url "Std.Data.HashMap") "https://docs/Std/Data/HashMap.html")))
  (cl-letf (((symbol-function 'file-truename) #'identity))
    (should (nael--library-file-p "/h/.elan/toolchains/v4/src/lean/Init/Prelude.lean"))
    (should (nael--library-file-p "/p/.lake/packages/mathlib/Mathlib/Order/Basic.lean"))
    (should-not (nael--library-file-p "/p/Proj/Basic.lean")))
  ;; On an import, the module's page.
  (nael-test-with-buffer "import Mathlib.Order.Basic\n"
    (let ((nael-loogle-docs-url "https://docs/") url)
      (cl-letf (((symbol-function 'browse-url) (lambda (u &rest _) (setq url u)))
                ((symbol-function 'message) #'ignore))
        (nael-browse-docs))
      (should (equal url "https://docs/Mathlib/Order/Basic.html")))))

(ert-deftest nael-test-full-name-at ()
  (require 'nael-commands)
  (nael-test-with-buffer "namespace Foo.Bar
-- namespace Ignored
section S
theorem baz : True := trivial
end S
protected def _root_.Top : Nat := 1
inductive Color where
  | red
structure P where
  fst : Nat
end Foo.Bar
def after := 1
"
    (let ((at (lambda (text)
                (save-excursion
                  (goto-char (point-min))
                  (search-forward text)
                  (nael-full-name-at (1- (point)))))))
      (should (equal (funcall at "baz") "Foo.Bar.baz"))
      (should (equal (funcall at "_root_.Top") "Top"))
      (should (equal (funcall at "Color") "Foo.Bar.Color"))
      (should (equal (funcall at "| red") "Foo.Bar.Color.red"))
      (should (equal (funcall at "fst") "Foo.Bar.P.fst"))
      (should (equal (funcall at "after") "after")))))

(ert-deftest nael-test-async-helpers ()
  (require 'nael-commands)
  ;; `nael--all' keeps the order of its starters, whenever they finish.
  (let (pending result)
    (nael--all (list (lambda (k) (push (lambda () (funcall k 1)) pending))
                     (lambda (k) (push (lambda () (funcall k 2)) pending)))
               (lambda (values) (setq result values)))
    (should-not result)
    (mapc #'funcall pending)            ; The second finishes first.
    (should (equal result '(1 2))))
  (let (result)
    (nael--all nil (lambda (values) (setq result (list values))))
    (should (equal result '(nil))))
  ;; `nael--continue' runs in the buffer and reports user errors.
  (let (seen reported)
    (cl-letf (((symbol-function 'run-at-time)
               (lambda (_time _repeat function &rest args) (apply function args)))
              ((symbol-function 'message)
               (lambda (format &rest args) (setq reported (apply #'format format args)))))
      (with-temp-buffer
        (rename-buffer "nael-continue-test" t)
        (let ((buffer (current-buffer)))
          (with-temp-buffer
            (nael--continue buffer (lambda (x) (setq seen (list (buffer-name) x))) 1)
            (nael--continue buffer (lambda () (user-error "Nothing here")))))))
    (should (string-prefix-p "nael-continue-test" (car seen)))
    (should (equal (cadr seen) 1))
    (should (equal reported "Nothing here"))))

(ert-deftest nael-test-tactic-docs ()
  (require 'nael-commands)
  (let ((nael-loogle-docs-url "https://docs/"))
    (should (equal (nael-tactic-docs-url "simp") "https://docs/tactics.html#userName-simp"))
    (should (equal (nael-tactic-docs-url "exact?")
                   "https://docs/tactics.html#userName-exact%3F")))
  ;; The page lists tactics by kind and by the name you type.
  (with-temp-buffer
    (insert "<div id=\"Lean.Parser.Tactic.tacticRfl\"><div id=\"userName-rfl\"><h2>rfl</h2>"
            "<div id=\"userName-simp?\"></div><div id=\"userName-&lt;;&gt;\"></div>")
    (let ((names (nael--parse-tactic-names)))
      (should (gethash "rfl" names))
      (should (gethash "<;>" names))
      (should-not (gethash "Lean.Parser.Tactic.tacticRfl" names))
      (should (equal (nael--documented-tactic "simp?" names) "simp?"))
      (should (equal (nael--documented-tactic "rfl?!" names) "rfl"))
      (should-not (nael--documented-tactic "frobnicate" names))))
  (nael-test-with-buffer "  simp_all?¦ [foo]"
    (should (equal (nael--tactic-word-at-point) "simp_all?")))
  ;; A tactic has documentation but no declaration: open its entry.
  (let ((names (make-hash-table :test #'equal))
        (nael-loogle-docs-url "https://docs/")
        url)
    (puthash "rfl" t names)
    (cl-letf (((symbol-function 'eglot-managed-p) #'always)
              ((symbol-function 'eglot--signal-textDocument/didChange) #'ignore)
              ((symbol-function 'eglot--TextDocumentPositionParams) #'ignore)
              ((symbol-function 'nael--request)
               (lambda (method _params callback)
                 (funcall callback
                          (and (eq method :textDocument/hover)
                               '(:contents (:kind "markdown"
                                            :value "This tactic applies to a goal…"))))))
              ((symbol-function 'nael--tactic-names)
               (lambda (callback) (funcall callback names)))
              ((symbol-function 'nael--loogle-modules)
               (lambda (_name callback) (funcall callback '(("rfl" . "Init.Prelude")))))
              ((symbol-function 'completing-read)
               (lambda (_prompt table &rest _)
                 (should (equal (all-completions "" table)
                                '("rfl  (tactic)" "rfl  (Init.Prelude)")))
                 "rfl  (Init.Prelude)"))
              ((symbol-function 'browse-url) (lambda (u &rest _) (setq url u)))
              ((symbol-function 'message) #'ignore))
      (nael-test-with-buffer "example : 1 = 1 := by r¦fl"
        (nael-browse-docs))
      (should (equal url "https://docs/tactics.html#userName-rfl"))
      ;; By name, choose between the tactic and the declaration.
      (nael-test-with-buffer "example"
        (nael-browse-docs "rfl"))
      (should (equal url "https://docs/Init/Prelude.html#rfl"))))
  ;; Where the server knows nothing, e.g. in a part of the file it could
  ;; not elaborate, look the name at point up by name.
  (let ((nael-loogle-docs-url "https://docs/")
        url)
    (cl-letf (((symbol-function 'eglot-managed-p) #'always)
              ((symbol-function 'eglot--signal-textDocument/didChange) #'ignore)
              ((symbol-function 'eglot--TextDocumentPositionParams) #'ignore)
              ((symbol-function 'nael--request)
               (lambda (_method _params callback) (funcall callback nil)))
              ((symbol-function 'nael--tactic-names)
               (lambda (callback) (funcall callback (make-hash-table :test #'equal))))
              ((symbol-function 'nael--loogle-modules)
               (lambda (name callback)
                 (should (equal name "Eq.trans"))
                 (funcall callback '(("Eq.trans" . "Init.Prelude")))))
              ((symbol-function 'browse-url) (lambda (u &rest _) (setq url u)))
              ((symbol-function 'message) #'ignore))
      (nael-test-with-buffer "  exact Eq.tr¦ans h₁ h₂"
        (nael-browse-docs))
      (should (equal url "https://docs/Init/Prelude.html#Eq.trans")))))

(ert-deftest nael-test-browse-docs-at-location ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-commands)
  (let* ((dir (make-temp-file "nael-docs" t))
         (file (expand-file-name ".lake/packages/mathlib/Mathlib/Logic/Basic.lean" dir)))
    (unwind-protect
        (progn
          (make-directory (file-name-directory file) t)
          (with-temp-file file
            (insert "namespace Classical\n\ntheorem not_not' : True := trivial\n"))
          (let ((nael-loogle-docs-url "https://docs/") url)
            (cl-letf (((symbol-function 'browse-url) (lambda (u &rest _) (setq url u)))
                      ((symbol-function 'message) #'ignore))
              (nael-browse-docs-at-location
               file '(:start (:line 2 :character 8) :end (:line 2 :character 16))))
            (should (equal url "https://docs/Mathlib/Logic/Basic.html#Classical.not_not'")))
          ;; Declarations of the project have no online documentation.
          (let ((own (expand-file-name "Proj/Basic.lean" dir)))
            (make-directory (file-name-directory own) t)
            (with-temp-file own (insert "def x := 1\n"))
            (should-error (nael-browse-docs-at-location
                           own '(:start (:line 0 :character 4) :end (:line 0 :character 5)))
                          :type 'user-error)))
      (delete-directory dir t))))

;;;; Call hierarchy:

(ert-deftest nael-test-call-hierarchy-labels ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-eglot)
  (let ((file (make-temp-file "nael-hierarchy" nil ".lean"
                              "def double (n : Nat) := 2 * n\n\n  #eval double 21  \n")))
    (unwind-protect
        (let* ((uri (eglot-path-to-uri file))
               (anonymous (list :name (propertize "[anonymous]" 'nael-test t)
                                :uri uri
                                :range '(:start (:line 2 :character 8)
                                         :end (:line 2 :character 14))))
               (named (list :name "double_add" :uri uri
                            :range '(:start (:line 0 :character 0)
                                     :end (:line 0 :character 3))))
               (items (nael-eglot-label-anonymous (list anonymous named))))
          (should (equal (mapcar (lambda (i) (substring-no-properties (plist-get i :name)))
                                 items)
                         '("#eval double 21" "double_add")))
          ;; Eglot's text properties on the name are kept.
          (should (get-text-property 0 'nael-test (plist-get (car items) :name))))
      (delete-file file))))

(ert-deftest nael-test-infoview-keys ()
  (require 'nael-infoview)
  (should (eq (keymap-lookup nael-infoview-mode-map "M-n") #'outline-next-heading))
  (should (eq (keymap-lookup nael-infoview-mode-map "M-p") #'outline-previous-heading))
  (should (eq (keymap-lookup nael-infoview-mode-map "P") #'nael-infoview-pin)))

(ert-deftest nael-test-goals-map ()
  (require 'nael-infoview)
  (should (eq (keymap-lookup nael-mode-map "C-c C-g l") #'nael-infoview-history-back))
  (should (eq (keymap-lookup nael-mode-map "C-c C-g f i") #'nael-infoview-toggle-instances))
  (should (eq (keymap-lookup nael-mode-map "C-c C-g P") #'nael-infoview-pin))
  (should (eq (keymap-lookup nael-mode-map "C-c C-g n") #'nael-step-forward))
  (should (eq (keymap-lookup nael-mode-map "C-c C-g p") #'nael-step-backward))
  (should (eq (keymap-lookup nael-mode-map "C-c C-g <") #'nael-step-first))
  (should (eq (keymap-lookup nael-mode-map "C-c C-g >") #'nael-step-last)))

(ert-deftest nael-test-browse-docs-from-source ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-infoview)
  (should (eq (keymap-lookup nael-mode-map "C-c C-g o") #'nael-infoview-browse-docs))
  (nael-test-with-buffer "#check Nat.add_comm\n"
    (let (called)
      (cl-letf (((symbol-function 'nael-browse-docs)
                 (lambda () (interactive) (push 'source called)))
                ((symbol-function 'nael-infoview--browse-docs-at-point)
                 (lambda () (push 'infoview called))))
        ;; Without a visible infoview: the declaration at point.
        (cl-letf (((symbol-function 'nael-infoview--visible-p) #'ignore))
          (nael-infoview-browse-docs))
        ;; With a sub-term at point in the infoview's window: that one.
        (cl-letf (((symbol-function 'nael-infoview--visible-p) #'selected-window)
                  ((symbol-function 'nael-infoview--subexpr) (lambda () '(:info x))))
          (nael-infoview-browse-docs))
        ;; Without one: the declaration at point again.
        (cl-letf (((symbol-function 'nael-infoview--visible-p) #'selected-window)
                  ((symbol-function 'nael-infoview--subexpr) #'ignore))
          (nael-infoview-browse-docs)))
      (should (equal (nreverse called) '(source infoview source))))))

(ert-deftest nael-test-loogle-from-source ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-infoview)
  (should (eq (keymap-lookup nael-mode-map "C-c C-g s") #'nael-infoview-loogle))
  (should (eq (keymap-lookup nael-mode-map "C-c C-g c") #'nael-insert-case-skeleton))
  (nael-test-with-buffer "#check Nat.add_comm\n"
    (let (prompts)
      (cl-letf (((symbol-function 'nael-loogle) #'ignore)
                ((symbol-function 'read-string)
                 (lambda (prompt &rest _) (push prompt prompts) ""))
                ((symbol-function 'nael-loogle--read-query)
                 (lambda (prompt) (push (concat prompt " (source)") prompts) "")))
        ;; With a sub-term at point in the infoview's window: it is the default.
        (cl-letf (((symbol-function 'nael-infoview--visible-p) #'selected-window)
                  ((symbol-function 'nael-infoview--subexpr-text) (lambda () "a + b")))
          (call-interactively #'nael-infoview-loogle))
        ;; Without one: as `nael-loogle' in the Lean buffer.
        (cl-letf (((symbol-function 'nael-infoview--visible-p) #'ignore))
          (call-interactively #'nael-infoview-loogle)))
      (should (equal (nreverse prompts)
                     '("Loogle (default a + b): " "Loogle (source)"))))))

(ert-deftest nael-test-case-skeleton ()
  (require 'nael-infoview)
  (let* ((hyp (lambda (names ids) (list :names (vconcat names) :fvarIds (vconcat ids))))
         (before (vector (list :hyps (vector (funcall hyp '("inst✝") '("i"))
                                             (funcall hyp '("a") '("a"))
                                             (funcall hyp '("ih") '("ih"))))))
         (after (vector
                 (list :hyps (vector (funcall hyp '("inst✝") '("i"))
                                     (funcall hyp '("a") '("a"))
                                     (funcall hyp '("ih") '("ih"))
                                     (funcall hyp '("x✝" "b✝" "a✝") '("x" "b" "a2"))
                                     (funcall hyp '("heq✝") '("h"))))
                 (list :hyps (vector (funcall hyp '("inst✝") '("i"))
                                     (funcall hyp '("a") '("a")))))))
    ;; New inaccessible names are named, avoiding clashes with `a';
    ;; `inst✝', which was there before, is not.
    (should (equal (nael-infoview--case-skeleton before after 2)
                   "  next x b a' h =>\n    sorry\n  · sorry"))))

(ert-deftest nael-test-history-from-source ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-infoview)
  (nael-test-with-buffer "theorem t1 : A := by\n  sorry\n"
    (setq nael-eglot-diagnostics nil)
    (let* ((src (current-buffer))
           (nael-infoview--history nil)
           (nael-infoview--pending nil)
           (nael-infoview--history-index nil)
           (nael-infoview--history-key nil)
           (nael-infoview--solved 0)
           (nael-infoview--last-key '(a))
           (nael-infoview-history-min-time 0)
           (transient nil))
      (nael-infoview--render src 22 ["⊢ A"] nil)
      (save-excursion (goto-char (point-max)) (insert " "))
      (nael-infoview--render src 22 ["⊢ B"] nil)
      (cl-letf (((symbol-function 'nael-infoview--visible-p) #'always)
                ((symbol-function 'set-transient-map)
                 (lambda (map &rest _) (setq transient map))))
        ;; From the Lean buffer: back in the history, with the keys to
        ;; go on active.
        (nael-infoview-history-back)
        (should (= nael-infoview--history-index 0))
        (should (eq transient nael-infoview-history-repeat-map))
        (with-current-buffer nael-infoview-buffer-name
          (should (string-search "⊢ A" (buffer-string))))
        (nael-infoview-history-forward)
        (should-not nael-infoview--history-index)))))

;;;; Quieter defaults:

(ert-deftest nael-test-infoview-fold-all-messages ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-infoview)
  (should (equal (nael-infoview--severity-summary
                  (list '(:severity 1) '(:severity 2) '(:severity 2)
                        '(:severity 3) '(:severity 4)))
                 "1 error, 2 warnings, 2 info"))
  (nael-test-with-buffer "#check 1\n"
    (setq nael-eglot-diagnostics (list (nael-test--diagnostic 0 0 6 3 "Nat")))
    (let ((src (current-buffer))
          (nael-infoview--all-messages-open 'default)
          (nael-infoview-fold-all-messages t)
          (nael-infoview--history nil)
          (nael-infoview--history-index nil)
          (nael-infoview--solved 0))
      (cl-flet ((folded-p ()
                  (with-current-buffer nael-infoview-buffer-name
                    (goto-char (point-min))
                    (search-forward "All messages (1 info)")
                    (outline-invisible-p (1+ (point))))))
        ;; Folded at first, with the counts in the heading.
        (nael-infoview--render src 1 nil nil)
        (should (folded-p))
        ;; Unfolded by the user, it stays unfolded.
        (with-current-buffer nael-infoview-buffer-name
          (goto-char (point-min))
          (search-forward "All messages")
          (outline-show-subtree))
        (nael-infoview--render src 1 nil nil)
        (should-not (folded-p))
        ;; And folded again, folded.
        (with-current-buffer nael-infoview-buffer-name
          (goto-char (point-min))
          (search-forward "All messages")
          (outline-hide-subtree))
        (nael-infoview--render src 1 nil nil)
        (should (folded-p))))))

(ert-deftest nael-test-quiet-sorries ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-eglot)
  (let ((sorry '(:severity 2 :message "declaration uses `sorry`"))
        (warning '(:severity 2 :message "unused variable `x`"))
        (err '(:severity 1 :message "type mismatch")))
    (should (nael-eglot-sorry-warning-p sorry))
    (should-not (nael-eglot-sorry-warning-p warning))
    (should-not (nael-eglot-sorry-warning-p '(:severity 1 :message "declaration uses `sorry`")))
    ;; The mode line counts errors and real warnings.
    (with-temp-buffer
      (let ((nael-eglot-quiet-sorries t)
            (nael-eglot-compact-mode-line t))
        (setq nael-eglot-diagnostics (list sorry))
        (should-not (nael-eglot--problems-mode-line))
        (setq nael-eglot-diagnostics (list sorry warning err err))
        (should (equal (substring-no-properties (nael-eglot--problems-mode-line))
                       " ✗2 ⚠1"))
        (should (string-search "✗2" (nael-eglot-mode-line)))
        (let ((nael-eglot-quiet-sorries nil))
          (should (equal (substring-no-properties (nael-eglot--problems-mode-line))
                         " ✗2 ⚠2")))
        (let ((nael-eglot-compact-mode-line nil))
          (should-not (string-search "✗" (nael-eglot-mode-line))))))
    ;; Flymake gets a quiet type for the sorry warning only.
    (nael-test-with-buffer "theorem t : True := sorry\n"
      (let ((nael-eglot-quiet-sorries t)
            (make (lambda (spec)
                    (flymake-make-diagnostic
                     (current-buffer) 1 8 'refactor-warning "m"
                     `((eglot-lsp-diag . ,spec))))))
        (should (eq (flymake-diagnostic-type
                     (nael-eglot--quiet-sorry (funcall make sorry)))
                    'nael-sorry))
        (should (eq (flymake-diagnostic-type
                     (nael-eglot--quiet-sorry (funcall make warning)))
                    'refactor-warning))
        (should-not (flymake--lookup-type-property 'nael-sorry 'face 'flymake-error))))
    ;; The compact mode line hides Eglot's and Flymake's indicators.
    (with-temp-buffer
      (nael-eglot--compact-mode-line t)
      (should-not (assq 'eglot--managed-mode mode-line-misc-info))
      (should (local-variable-p 'flymake-mode-line-format))
      (should-not flymake-mode-line-format)
      (nael-eglot--compact-mode-line nil)
      (should-not (local-variable-p 'mode-line-misc-info))
      (should-not (local-variable-p 'flymake-mode-line-format)))))

(ert-deftest nael-test-eldoc-goals-unless-infoview ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-eglot)
  (let ((requests 0) (visible nil))
    (cl-letf (((symbol-function 'nael-eglot-request-at)
               (lambda (&rest _) (cl-incf requests) t))
              ((symbol-function 'nael-infoview--visible-p) (lambda () visible)))
      (with-temp-buffer
        (let ((nael-eglot-eldoc-goals 'unless-infoview))
          ;; Without the infoview, ElDoc asks for the goals.
          (should (nael-eglot-eldoc-goal #'ignore))
          (should (nael-eglot-eldoc-term-goal #'ignore))
          (should (= requests 2))
          ;; With it, ElDoc leaves them to the infoview.
          (setq visible t)
          (should-not (nael-eglot-eldoc-goal #'ignore))
          (should-not (nael-eglot-eldoc-term-goal #'ignore))
          (should (= requests 2)))
        (let ((nael-eglot-eldoc-goals t))
          (should (nael-eglot-eldoc-goal #'ignore))
          (should (= requests 3)))
        (let ((nael-eglot-eldoc-goals nil)
              (visible nil))
          (should-not (nael-eglot-eldoc-goal #'ignore))
          (should (= requests 3)))))))

;;;; Interactive "All messages":

(ert-deftest nael-test-infoview-all-messages ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-infoview)
  (nael-test-with-buffer "#check 1\n#check 2\n"
    (setq nael-eglot-diagnostics
          (list (list :range '(:start (:line 0 :character 0) :end (:line 0 :character 6))
                      :severity 3 :message "plain")))
    (let ((src (current-buffer))
          (all (vector (list :range '(:start (:line 1 :character 0)
                                      :end (:line 1 :character 6))
                             :severity 3
                             :message (list :tag (vector (list :expr nael-test--code)
                                                         '(:text "2 * a = b")))))))
      ;; Interactive messages replace the plain ones in "All messages".
      (nael-infoview--render src 1 nil nil nil all)
      (with-current-buffer nael-infoview-buffer-name
        (should (string-search "All messages (1 info)\n  2:1 info\n    2 * a = b"
                               (buffer-string)))
        (goto-char (point-min))
        (search-forward "All messages")
        (should-not (search-forward "plain" nil t))
        (goto-char (point-min))
        (search-forward "2 * a = b")
        (should (nael-rpc-subexprs-at (- (point) 3))))
      ;; Without them, the plain ones.
      (nael-infoview--render src 1 nil nil)
      (with-current-buffer nael-infoview-buffer-name
        (goto-char (point-min))
        (search-forward "All messages")
        (should (search-forward "plain" nil t)))
      ;; The cache is valid until the buffer or its diagnostics change.
      (let ((nael-infoview--all-messages nil)
            (released nil))
        (cl-letf (((symbol-function 'nael-rpc-release)
                   (lambda (_buffer refs) (setq released refs))))
          (nael-infoview--cache-all-messages
           (nael-infoview--all-messages-key src) all)
          (should (eq (nael-infoview--cached-all-messages src) all))
          (setq nael-eglot-diagnostics (copy-sequence nael-eglot-diagnostics))
          (should-not (nael-infoview--cached-all-messages src))
          (nael-infoview--cache-all-messages (nael-infoview--all-messages-key src) all)
          (insert " ")
          (should-not (nael-infoview--cached-all-messages src))
          (nael-infoview-forget-all-messages)
          (should (equal released '((:p "4") (:p "3") (:p "2") (:p "1"))))
          (should-not nael-infoview--all-messages))))))

;;;; Goal history:

(ert-deftest nael-test-infoview-history ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-infoview)
  (nael-test-with-buffer "theorem t1 : A := by\n  sorry\n\ntheorem t2 : A := by\n  sorry\n"
    (setq nael-eglot-diagnostics nil)
    (let* ((src (current-buffer))
           (p1 (save-excursion (goto-char (point-min)) (forward-line 1) (point)))
           (p2 (save-excursion (goto-char (point-min)) (forward-line 4) (point)))
           (nael-infoview--history nil)
           (nael-infoview--pending nil)
           (nael-infoview--history-index nil)
           (nael-infoview--history-key nil)
           (nael-infoview--solved 0)
           (nael-infoview--last-key '(a))
           (nael-infoview-history-size 3)
           (nael-infoview-history-min-time 0)
           (edit (lambda () (with-current-buffer src
                              (save-excursion (goto-char (point-max)) (insert " ")))))
           (text (lambda ()
                   (with-current-buffer nael-infoview-buffer-name
                     (string-trim (buffer-substring-no-properties (point-min) (point-max)))))))
      (cl-letf (((symbol-function 'nael-infoview--visible-p) #'always)
                ((symbol-function 'set-transient-map) #'ignore))
      ;; Moving point records nothing.
      (nael-infoview--render src p1 ["⊢ A"] nil)
      (nael-infoview--render src p2 ["⊢ X"] nil)
      (nael-infoview--render src p1 ["⊢ A"] nil)
      (should-not nael-infoview--history)
      ;; An edit that changes the goals records the state it replaced.
      (funcall edit)
      (nael-infoview--render src p1 ["⊢ A"] nil)
      (should-not nael-infoview--history)
      (nael-infoview--render src p1 ["⊢ B" "⊢ C"] nil)
      (should (= (length nael-infoview--history) 1))
      (should (string-match-p "\\`sorry +1 goal  "
                             (nael-infoview--history-label (car nael-infoview--history))))
      (should (equal (plist-get (car nael-infoview--history) :decl) "t1"))
      ;; Briefly shown states are left out.
      (let ((nael-infoview-history-min-time 60))
        (funcall edit)
        (nael-infoview--render src p1 ["⊢ D"] nil))
      (should (= (length nael-infoview--history) 1))
      (funcall edit)
      (nael-infoview--render src p1 ["⊢ E"] nil)
      (should (= (length nael-infoview--history) 2))
      ;; A state of the other declaration.
      (nael-infoview--render src p2 ["⊢ X"] nil)
      (funcall edit)
      (nael-infoview--render src p2 ["⊢ Y"] nil)
      (should (= (length nael-infoview--history) 3))
      ;; Back, within the declaration of t1, skipping that of t2.
      (nael-infoview--render src p1 ["⊢ E"] nil)
      (nael-infoview-history-back)
      (should (= nael-infoview--history-index 1))
      (should (string-search "⊢ D" (funcall text)))
      (nael-infoview-history-back)
      (should (= nael-infoview--history-index 2))
      (should (string-search "⊢ A" (funcall text)))
      (should-error (nael-infoview-history-back) :type 'user-error)
      ;; A refresh for the same source keeps the history in view.
      (nael-infoview--maybe-leave-history)
      (nael-infoview--render src p1 ["⊢ E"] nil)
      (should (string-search "⊢ A" (funcall text)))
      ;; Forward, past the newest state, is live again.
      (nael-infoview-history-forward)
      (should (= nael-infoview--history-index 1))
      (nael-infoview-history-forward)
      (should-not nael-infoview--history-index)
      (should (string-search "⊢ E" (funcall text)))
      (should-error (nael-infoview-history-forward) :type 'user-error)
      ;; A change of the source leaves the history.
      (nael-infoview-history-back)
      (setq nael-infoview--last-key '(b))
      (nael-infoview--maybe-leave-history)
      (should-not nael-infoview--history-index)
      ;; The size is limited.
      (funcall edit)
      (nael-infoview--render src p1 ["⊢ F"] nil)
      (should (= (length nael-infoview--history) 3))
      ;; Kept states have no references to the server.
      (should-not (text-property-not-all
                   0 (length (plist-get (car nael-infoview--history) :text))
                   'nael-subexprs nil (plist-get (car nael-infoview--history) :text)))))))

(ert-deftest nael-test-electric-alternative ()
  (with-temp-buffer
    (nael-mode)
    (electric-indent-local-mode 1)
    (insert "def f : Nat → Nat")
    (newline 1 t)
    (let ((last-command-event ?|)) (self-insert-command 1))
    (should (equal (buffer-substring (line-beginning-position) (point)) "  |"))
    (insert " 0 => 0")
    (newline 1 t)
    (insert "x ")
    (let ((last-command-event ?|)) (self-insert-command 1))
    (should (equal (buffer-substring (line-beginning-position) (point)) "  x |"))))

(ert-deftest nael-test-infoview-message-order ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-infoview)
  (let* ((d (lambda (line col end)
              (nael-test--diagnostic line col end 2 (format "%d:%d" line col))))
         (messages (list (funcall d 0 0 3) (funcall d 5 2 4) (funcall d 9 0 1)
                         (funcall d 6 0 8)))
         (names (lambda (ms) (mapcar (lambda (m) (plist-get m :message)) ms))))
    (let ((nael-infoview-message-order 'location))
      (should (equal (funcall names (nael-infoview--sort-messages
                                     messages '(:line 6 :character 3)))
                     '("0:0" "5:2" "6:0" "9:0"))))
    ;; Nearest first: the one containing point, then by line distance.
    (let ((nael-infoview-message-order 'proximity))
      (should (equal (funcall names (nael-infoview--sort-messages
                                     messages '(:line 6 :character 3)))
                     '("6:0" "5:2" "9:0" "0:0"))))))

(ert-deftest nael-test-goal-decorations ()
  (skip-unless (require 'eglot nil t))
  (require 'nael-eglot)
  (nael-test-with-buffer "theorem t : True := by\n  trivial\n\ntheorem u : 1 = 2 := by\n  skip\n"
    (let ((nael-eglot-goal-decorations t))
      (setq nael-eglot-diagnostics
            (list (append (nael-test--diagnostic 0 8 9 3 "Goals accomplished!" t)
                          '(:leanTags [2]))
                  (append (list :range '(:start (:line 3 :character 22)
                                         :end (:line 3 :character 24))
                                :fullRange '(:start (:line 3 :character 22)
                                             :end (:line 5 :character 0))
                                :severity 1 :message "unsolved goals")
                          '(:leanTags [1]))))
      (nael-eglot--update-goal-decorations (current-buffer))
      (should (= (length nael-eglot--goal-overlays) 2))
      (let ((check (seq-find (lambda (o) (overlay-get o 'before-string))
                             nael-eglot--goal-overlays))
            (tools (seq-find (lambda (o) (overlay-get o 'after-string))
                             nael-eglot--goal-overlays)))
        (should (= (line-number-at-pos (overlay-start check)) 1))
        ;; After the last line of the error, whose end is exclusive.
        (should (= (overlay-start tools)
                   (save-excursion (goto-char (point-min)) (forward-line 4)
                                   (line-end-position)))))
      (let ((nael-eglot-goal-decorations nil))
        (nael-eglot--update-goal-decorations (current-buffer))
        (should-not nael-eglot--goal-overlays)))))

(ert-deftest nael-test-completion-after-dot ()
  "Completion replaces only the name after the last dot."
  (skip-unless (require 'eglot nil t))
  (require 'nael-eglot)
  (nael-test-with-buffer "example := Or.in"
    (goto-char (point-max))
    (cl-letf (((symbol-function 'eglot-completion-at-point)
               (lambda () (let ((b (or (bounds-of-thing-at-point 'symbol)
                                       (cons (point) (point)))))
                            (list (car b) (cdr b) nil)))))
      (should (equal (buffer-substring (car (nael-eglot-completion-at-point))
                                       (point))
                     "in"))
      (insert "l.")
      (let ((r (nael-eglot-completion-at-point)))
        (should (= (car r) (cadr r) (point))))
      ;; The buffer's own syntax is untouched.
      (should (equal (thing-at-point 'symbol t) "Or.inl.")))
    (setq-local completion-at-point-functions '(eglot-completion-at-point t))
    (nael-eglot--use-own-completion t)
    (should (equal completion-at-point-functions
                   '(nael-eglot-completion-at-point t)))
    (nael-eglot--use-own-completion nil)
    (should (equal completion-at-point-functions '(eglot-completion-at-point t)))))

(ert-deftest nael-test-flymake-eldoc ()
  "Information messages are echoed whole, errors on one line."
  (skip-unless (require 'eglot nil t))
  (require 'nael-eglot)
  (nael-test-with-buffer "#print test\n"
    (let ((note (flymake-make-diagnostic (current-buffer) 1 7 :note
                                         "theorem test : p :=\nfun hp => hp"))
          (err (flymake-make-diagnostic (current-buffer) 1 7 :error
                                        "unsolved goals\np : Prop"))
          echo)
      (cl-letf (((symbol-function 'flymake-diagnostics)
                 (lambda (&rest _) (list note err))))
        (goto-char 3)
        (nael-eglot-flymake-eldoc
         (lambda (_doc &rest plist) (setq echo (plist-get plist :echo))))
        ;; The error is as Flymake formats it, maybe after its origin.
        (should (equal (mapcar #'string-trim
                               (split-string (substring-no-properties echo) "\n"))
                       '("theorem test : p :=" "fun hp => hp" "unsolved goals")))))
    (setq-local eldoc-documentation-functions '(flymake-eldoc-function t))
    (nael-eglot--use-own-flymake-eldoc t)
    (should (equal eldoc-documentation-functions '(nael-eglot-flymake-eldoc t)))
    (nael-eglot--use-own-flymake-eldoc nil)
    (should (equal eldoc-documentation-functions '(flymake-eldoc-function t)))))

(ert-deftest nael-test-infoview-admits ()
  "Lines with `sorry' or `admit' admit goals; comments do not count."
  (require 'nael-infoview)
  (nael-test-with-buffer "  case left => sorry\n  exact h -- sorry\n  admit\n"
    (should (nael-infoview--admits-p (current-buffer) 3))
    (should-not (nael-infoview--admits-p (current-buffer) 25))
    (should (nael-infoview--admits-p (current-buffer) (- (point-max) 2)))))

(ert-deftest nael-test-unsolved-goals-while-typing ()
  "Text typed at the unsolved-goals mark goes before it, as does the cursor."
  (skip-unless (require 'eglot nil t))
  (require 'nael-eglot)
  (nael-test-with-buffer "theorem u : 1 = 2 := by\n  skip\n"
    (let ((nael-eglot-goal-decorations t))
      (setq nael-eglot-diagnostics
            (list (append (list :range '(:start (:line 0 :character 22)
                                         :end (:line 0 :character 24))
                                :fullRange '(:start (:line 0 :character 22)
                                             :end (:line 1 :character 6))
                                :severity 1 :message "unsolved goals")
                          '(:leanTags [1]))))
      (nael-eglot--update-goal-decorations (current-buffer))
      (let ((mark (seq-find (lambda (o) (overlay-get o 'after-string))
                            nael-eglot--goal-overlays)))
        (should (get-text-property 0 'cursor (overlay-get mark 'after-string)))
        (goto-char (overlay-start mark))
        (insert " x")
        (should (= (overlay-start mark) (point)))
        (should (equal (buffer-substring (line-beginning-position) (point))
                       "  skip x"))
        ;; A newline leaves it at the end of its line.
        (insert "\n  ")
        (should (= (overlay-start mark)
                   (save-excursion (forward-line -1) (line-end-position))))))
    ;; Two errors ending on the same line, e.g. of a theorem and of an
    ;; empty case at its end, make one mark.
    (let ((nael-eglot-goal-decorations t))
      (setq nael-eglot-diagnostics
            (mapcar (lambda (start)
                      (append (list :range `(:start (:line ,start :character 0)
                                             :end (:line ,start :character 2))
                                    :fullRange `(:start (:line ,start :character 0)
                                                 :end (:line 1 :character 6))
                                    :severity 1 :message "unsolved goals")
                              '(:leanTags [1])))
                    '(0 1)))
      (nael-eglot--update-goal-decorations (current-buffer))
      (should (= (length (seq-filter (lambda (o) (overlay-get o 'after-string))
                                     nael-eglot--goal-overlays))
                 1)))))

(ert-deftest nael-test-infoview-status-label ()
  "Goal labels are tags whose highlight leaves out the space before them."
  (require 'nael-infoview)
  (let ((label (nael-infoview--status-label "new" 'nael-infoview-goal-new)))
    (should (equal (substring-no-properties label) "  new"))
    (should-not (get-text-property 0 'face label))
    (should-not (get-text-property 1 'face label))
    (should (eq (get-text-property 2 'face label) 'nael-infoview-goal-new)))
  (let ((nael-infoview--admitted t))
    (should (eq (get-text-property 2 'face (nael-infoview--closed-label))
                'nael-infoview-goal-admitted)))
  (let ((nael-infoview--admitted nil))
    (should (equal (substring-no-properties (nael-infoview--closed-label))
                   "  solved by this tactic"))))

(ert-deftest nael-test-unsolved-goals-mark ()
  "The mark falls back to a glyph the font has."
  (skip-unless (require 'eglot nil t))
  (require 'nael-eglot)
  (cl-letf (((symbol-function 'display-graphic-p) (lambda (&rest _) t))
            ((symbol-function 'internal-char-font)
             (lambda (_ char) (and (< char #x10000) 'font))))
    (should (equal (nael-eglot--unsolved-goals-mark) "⚒")))
  (cl-letf (((symbol-function 'display-graphic-p) (lambda (&rest _) nil)))
    (should (equal (nael-eglot--unsolved-goals-mark) "🛠"))))

(ert-deftest nael-test-plain-bracket-notations ()
  "Keyword tokens like `#v[' lose the keyword face, `#eval' keeps it."
  (require 'nael-eglot)
  (nael-test-with-buffer "#eval #v[{a := 1}] ++ #[2] ++ #m {3}\n"
    (let ((inhibit-read-only t))
      (dolist (token '("#eval" "#v[" "#[" "#m"))
        (goto-char (point-min))
        (search-forward token)
        (let ((beg (match-beginning 0)) (end (match-end 0)))
          (put-text-property beg end 'eglot--semtok-names '("keyword"))
          (put-text-property beg end 'eglot--semtok-faces '(eglot-semantic-keyword))
          (add-face-text-property beg end 'eglot-semantic-keyword))))
    (nael-eglot--plain-bracket-notations (point-min) (point-max))
    (cl-flet ((keyword-p (token)
                (memq 'eglot-semantic-keyword
                      (ensure-list (nael-test--face-at token)))))
      (should (keyword-p "#eval"))
      (should-not (keyword-p "#v["))
      (should-not (keyword-p "#["))
      ;; Followed by a space, not a bracket.
      (should (keyword-p "#m")))))

;;;; Simp steps:

(ert-deftest nael-test-simp-steps-tactic ()
  (require 'nael-simp-steps)
  (nael-test-with-buffer "example : p := by\n  simp only [foo, (bar x), ← baz] at h -- note\n"
    (let ((tactic (nael-simp-steps-tactic-at (line-beginning-position 2))))
      (should (equal (plist-get tactic :name) "simp"))
      (should (plist-get tactic :only))
      (should (equal (mapcar (lambda (e) (buffer-substring (car e) (cdr e)))
                             (plist-get tactic :elements))
                     '("foo" "(bar x)" "← baz")))
      (should (equal (nael-simp-steps-variant tactic '("foo"))
                     "simp only [foo] at h"))
      ;; The step of the lemma at point.
      (goto-char (point-min))
      (search-forward "(bar")
      (should (= (nael-simp-steps-index tactic (point)) 2))
      (search-forward ",")
      (should (= (nael-simp-steps-index tactic (point)) 2))
      (search-backward "[")
      (should (= (nael-simp-steps-index tactic (1+ (point))) 0))
      (search-backward "simp")
      (should-not (nael-simp-steps-index tactic (point)))))
  (nael-test-with-buffer "example : p := by\n  simp (config := {}) [h] at h'; rfl\n"
    (let ((tactic (nael-simp-steps-tactic-at (line-beginning-position 2))))
      (should-not (plist-get tactic :only))
      (should (equal (nael-simp-steps-variant tactic '("h" "foo"))
                     "simp (config := {}) [h, foo] at h'"))
      (should (equal (nael-simp-steps-suggestion-variant tactic)
                     "simp? (config := {}) [h] at h'"))))
  (nael-test-with-buffer "example : p := by\n  dsimp at h\n  simp?\n  -- simp\n"
    (let ((tactic (nael-simp-steps-tactic-at (line-beginning-position 2))))
      (should (equal (nael-simp-steps-variant tactic '("f"))
                     "dsimp only [f] at h")))
    (should-not (nael-simp-steps-tactic-at (line-beginning-position 3)))
    (should-not (nael-simp-steps-tactic-at (line-beginning-position 4))))
  (should (equal (nael-simp-steps-suggested-lemmas
                  "Try this:\n  [apply] simp only [h, Nat.add_zero, f (a, b)]")
                 '("h" "Nat.add_zero" "f (a, b)")))
  (should-not (nael-simp-steps-suggested-lemmas "Goals accomplished!")))

(ert-deftest nael-test-simp-steps-run ()
  "The steps run `simp?', then one variant per lemma, in the scratch file."
  (require 'nael-simp-steps)
  (require 'nael-eglot)
  (nael-test-with-buffer "example : p := by\n  simp at h\n"
    (let ((source (current-buffer))
          (scratch (generate-new-buffer " scratch"))
          texts done)
      (unwind-protect
          (cl-letf (((symbol-function 'eglot-managed-p) #'always)
                    ((symbol-function 'nael--scratch-buffer) (lambda () scratch))
                    ((symbol-function 'nael--queue-job)
                     (lambda (buffer job)
                       (should (eq buffer scratch))
                       (pcase-let ((`(,_ ,text ,_ ,callback ,goals) job))
                         (push text texts)
                         (funcall callback
                                  (cond
                                   ((null goals)
                                    (list (list :message "Try this: simp only [h, foo]")))
                                   ((string-search "[h, foo]" text) nil)
                                   ((string-search "[h, g]" text) nil)
                                   ((string-search "[h]" text) ["⊢ q"])
                                   (t ["⊢ p"])))))))
            (let ((steps (nael-simp-steps source (line-beginning-position 2)
                                          (lambda () (setq done t)))))
              (should done)
              (should-not (plist-get steps :pending))
              (setq steps (nael-simp-steps source (line-beginning-position 2)
                                           #'ignore))
              (should (equal (plist-get steps :lemmas) '("h" "foo")))
              (should (equal (plist-get steps :before) ["⊢ p"]))
              (should (equal (plist-get steps :goals) '(["⊢ q"] nil)))
              (should (equal (nreverse texts)
                             '("example : p := by\n  simp? at h\n"
                               "example : p := by\n  \n"
                               "example : p := by\n  simp only [h] at h\n"
                               "example : p := by\n  simp only [h, foo] at h\n")))
              (with-temp-buffer
                (nael-simp-steps-insert steps 1 (lambda (s _) (insert s "\n")))
                (should (equal (buffer-string)
                               "Simp steps (2)\n  h\n⊢ q\n  + foo\n    No goals\n\n")))))
        (kill-buffer scratch)))))

(ert-deftest nael-test-simp-steps-goals-at ()
  "Within the list of a `simp', the goals after the lemmas up to point."
  (require 'nael-simp-steps)
  (require 'nael-eglot)
  (nael-test-with-buffer "example : p := by\n  simp [h, g]\n"
    (let ((source (current-buffer))
          (scratch (generate-new-buffer " scratch"))
          texts)
      (unwind-protect
          (cl-letf (((symbol-function 'eglot-managed-p) #'always)
                    ((symbol-function 'nael--scratch-buffer) (lambda () scratch))
                    ((symbol-function 'nael--queue-job)
                     (lambda (_ job)
                       (pcase-let ((`(,_ ,text ,_ ,callback ,_) job))
                         (push text texts)
                         (funcall callback
                                  (cond ((string-search "[h, g]" text) nil)
                                        ((string-search "[h]" text) ["⊢ q"])
                                        (t ["⊢ p"])))))))
            (let ((pos (line-beginning-position 2)))
              (nael-simp-steps source pos #'ignore)
              ;; No `simp?': the steps keep the list's own lemmas.
              (should (equal (nreverse texts)
                             '("example : p := by\n  \n"
                               "example : p := by\n  simp [h]\n"
                               "example : p := by\n  simp [h, g]\n")))
              (goto-char (point-min))
              (search-forward "[")
              (should (equal (nael-simp-steps-goals-at
                              (nael-simp-steps source pos #'ignore) (point))
                             '(0 2 nil ["⊢ p"])))
              (search-forward "h,")
              (should (equal (nael-simp-steps-goals-at
                              (nael-simp-steps source pos #'ignore) (point))
                             '(1 2 "h" ["⊢ q"])))
              ;; After the last lemma, the server's goals apply.
              (search-forward "g")
              (should-not (nael-simp-steps-goals-at
                           (nael-simp-steps source pos #'ignore) (point)))))
        (kill-buffer scratch)))))

(ert-deftest nael-test-simp-steps-interactive ()
  "With an RPC session, the steps ask for interactive goals, and calls on
their sub-terms go to the scratch buffer."
  (require 'nael-simp-steps)
  (require 'nael-infoview)
  (nael-test-with-buffer "example : p := by\n  simp [h, g]\n"
    (let ((source (current-buffer))
          (scratch (generate-new-buffer " scratch"))
          specs released)
      (unwind-protect
          (cl-letf (((symbol-function 'eglot-managed-p) #'always)
                    ((symbol-function 'nael-rpc--live-p) #'always)
                    ((symbol-function 'nael-rpc-release)
                     (lambda (buffer refs) (push (cons buffer refs) released)))
                    ((symbol-function 'nael--scratch-buffer) (lambda () scratch))
                    ((symbol-function 'nael--queue-job)
                     (lambda (_ job)
                       (pcase-let ((`(,_ ,_ ,_ ,callback ,goals) job))
                         (push goals specs)
                         (funcall callback
                                  (vector (list :type '(:text "p")
                                                :ref '(:p "1"))))))))
            (let ((pos (line-beginning-position 2)))
              (nael-simp-steps source pos #'ignore)
              (should (seq-every-p (lambda (spec) (eq (car-safe spec) 'interactive))
                                   specs))
              (should (eq (plist-get (nael-simp-steps source pos #'ignore) :scratch)
                          scratch))
              ;; A new version of the tactic releases the old references.
              (goto-char (point-max))
              (insert " ")
              (nael-simp-steps source pos #'ignore)
              (should (eq (car (car (last released))) scratch))))
        (kill-buffer scratch))))
  ;; Text from the scratch buffer's session routes the calls there.
  (let ((scratch (generate-new-buffer " scratch")))
    (unwind-protect
        (with-current-buffer (get-buffer-create nael-infoview-buffer-name)
          (let ((inhibit-read-only t)
                (nael-infoview--source nil))
            (erase-buffer)
            (insert (propertize "goal" 'nael-rpc-buffer scratch) " other")
            (should (eq (car (nael-infoview--rpc-target 2)) scratch))
            (should-not (nael-infoview--rpc-target 7))))
      (kill-buffer scratch)
      (kill-buffer nael-infoview-buffer-name))))

(ert-deftest nael-test-simp-steps-section-interactive ()
  "The Simp steps section keeps the sub-terms of interactive goals."
  (require 'nael-simp-steps)
  (let ((scratch (generate-new-buffer " scratch"))
        (goal-string (lambda (goal)
                       (propertize (plist-get goal :text)
                                   'nael-subexprs (list (plist-get goal :text))))))
    (unwind-protect
        (with-temp-buffer
          (nael-simp-steps-insert
           (list :tactic (list :start 1 :end 5 :name "simp")
                 :lemmas '("foo" "bar")
                 :before (vector '(:text "h : p\n⊢ q"))
                 :goals (list (vector '(:text "h : p\n⊢ r"))
                              (vector '(:text "h : s\n⊢ r")))
                 :scratch scratch)
           1 (lambda (string indent)
               (insert (make-string indent ?\s) string "\n"))
           goal-string)
          (should (equal (buffer-substring-no-properties (point-min) (point-max))
                         "Simp steps (2)\n  foo\n    ⊢ r\n  + bar\n    h : s\n⊢ r\n\n"))
          (goto-char (point-min))
          (search-forward "⊢ r")
          (should (get-text-property (match-beginning 0) 'nael-subexprs))
          (should (eq (get-text-property (match-beginning 0) 'nael-rpc-buffer)
                      scratch)))
      (kill-buffer scratch))))

(defun nael-test--term (info text)
  "Return a sub-term with INFO and TEXT, as Lean's tagged text."
  (list :tag (vector (list :info info) (list :text text))))

(defun nael-test--goal (lhs &optional hyp diff)
  "Return an interactive goal `LHS = b' with hypothesis `h : HYP'.
DIFF is added to the info of the equation."
  (list :type (list :tag (vector (append (list :info "eq") diff)
                                 (list :append
                                       (vector (nael-test--term "l" lhs)
                                               (list :text " = ")
                                               (nael-test--term "r" "b")))))
        :hyps (vector (list :names ["h"]
                            :type (nael-test--term "h" (or hyp "p"))))))

(defun nael-test--status (code &optional part)
  "Return the diff status of CODE, or of its sub-term PART."
  (let ((code (if part
                  (aref (plist-get (aref (plist-get code :tag) 1) :append) part)
                code)))
    (plist-get (aref (plist-get code :tag) 0) :diffStatus)))

(ert-deftest nael-test-simp-steps-diff ()
  "Each step marks what changed since the previous one."
  (require 'nael-simp-steps)
  (let* ((result (nael-simp-steps--diff
                  ;; Lean's own marking is removed.
                  (vector (nael-test--goal "a + 0" nil '(:diffStatus "wasChanged")))
                  (list (vector (nael-test--goal "a"))
                        (vector (nael-test--goal "a" "q")))))
         (before (aref (car result) 0))
         (step1 (aref (nth 1 result) 0))
         (step2 (aref (nth 2 result) 0)))
    (should-not (nael-test--status (plist-get before :type)))
    (should (equal (nael-test--status (plist-get before :type) 0) "willChange"))
    (should-not (nael-test--status (plist-get before :type) 2))
    (should (equal (nael-test--status (plist-get step1 :type) 0) "wasChanged"))
    (should-not (nael-test--status (plist-get step1 :type) 2))
    (should-not (nael-test--status (plist-get step2 :type) 0))
    (should (equal (nael-test--status
                    (plist-get (aref (plist-get step2 :hyps) 0) :type))
                   "wasChanged"))))

(ert-deftest nael-test-simp-steps-markers ()
  "Steps compare with the previous step, and their labels name the lemma."
  (require 'nael-simp-steps)
  (require 'nael-infoview)
  (let ((steps (list :before ["b"] :goals '(["1"] ["2"] ["3"]))))
    (should (equal (nael-simp-steps-neighbour steps 0) ["1"]))
    (should (equal (nael-simp-steps-neighbour steps 1) ["b"]))
    (should (equal (nael-simp-steps-neighbour steps 3) ["2"])))
  ;; A step that leaves no goals solved the goals of the previous one.
  (pcase-let ((`(,marked . ,solved)
               (nael-infoview-goal-changes [] (vector '(:mvarId "a")) 'after)))
    (should (seq-empty-p marked))
    (should (= solved 1)))
  (with-temp-buffer
    (let ((nael-infoview--solved 1)
          (nael-infoview--admitted nil)
          (nael-infoview--change-unit "this lemma"))
      (nael-infoview--insert-solved)
      (should (equal (buffer-string) "  ✓ 1 goal solved by this lemma\n"))))
  (let ((nael-infoview--admitted nil)
        (nael-infoview--change-unit "the first lemma"))
    (should (equal (substring-no-properties (nael-infoview--closed-label))
                   "  solved by the first lemma"))))

(ert-deftest nael-test-after-rewrite ()
  "After the lemmas of a `rw', the start of its last lemma."
  (require 'nael-infoview)
  (nael-test-with-buffer "example : p := by\n  rw [h, f (a, b)] at h2\n  nth_rw 2 [e]\n  rw? -- [x]\n  rw [h,\n    g]\n"
    (cl-flet ((at (line col)
                (goto-char (point-min))
                (forward-line (1- line))
                (move-to-column col)
                (when-let* ((p (nael-infoview--after-rewrite (current-buffer) (point))))
                  (save-excursion (goto-char p) (buffer-substring p (line-end-position))))))
      (should (equal (at 2 100) "f (a, b)] at h2"))
      (should (equal (at 2 18) "f (a, b)] at h2"))
      ;; Inside the list, Lean's goals mark the lemma at point already.
      (should-not (at 2 8))
      (should (equal (at 3 100) "e]"))
      (should-not (at 4 100))
      (should (equal (at 6 100) "g]"))))
  (nael-test-with-buffer "example : p := by\n  simp_rw [h, ← g] at h2\n"
    (goto-char (point-max))
    (forward-line -1)
    (end-of-line)
    (should (= (nael-infoview--after-rewrite (current-buffer) (point))
               (save-excursion (search-backward "←"))))))

(ert-deftest nael-test-simp-steps-same-shape ()
  "Sub-terms pair up only between terms of the same shape."
  (require 'nael-simp-steps)
  (let ((b '(:tag [(:info 1) (:text "b")]))
        (two '(:tag [(:info 2) (:text "2")])))
    (should (nael-simp-steps--same-shape-p
             (vector b '(:text " + ") two) (vector two '(:text " + ") b)))
    (should-not (nael-simp-steps--same-shape-p
                 (vector b '(:text " * ") two) (vector b '(:text " + ") two)))
    ;; `b * 2' against `b * 2 + 0' marks `b * 2' as a whole.
    (let* ((new (list :tag (vector '(:info 3)
                                   (list :append (vector b '(:text " * ") two)))))
           (old (list :tag (vector '(:info 4)
                                   (list :append (vector new '(:text " + ")
                                                         '(:tag [(:info 5) (:text "0")]))))))
           (marked (nael-simp-steps--mark new old "wasChanged")))
      (should (equal (plist-get (aref (plist-get marked :tag) 0) :diffStatus)
                     "wasChanged"))
      (should-not (string-match-p "diffStatus"
                                  (prin1-to-string (aref (plist-get marked :tag) 1)))))))

(ert-deftest nael-test-simp-steps-tactic-at-line-end ()
  "A `simp' is found with nothing after it, at the end of a line or buffer."
  (require 'nael-simp-steps)
  (dolist (end '("" "\n" " \n" "\n  rfl\n"))
    (nael-test-with-buffer (concat "example : p := by\n  simp" end)
      (let ((tactic (nael-simp-steps-tactic-at
                     (save-excursion (goto-char (point-min)) (line-end-position 2)))))
        (should (equal (plist-get tactic :name) "simp"))
        (should-not (plist-get tactic :list)))))
  (dolist (text '("simp?" "simp!" "simp_rw"))
    (nael-test-with-buffer (concat "example : p := by\n  " text "\n")
      (should-not (nael-simp-steps-tactic-at
                   (save-excursion (goto-char (point-min)) (line-end-position 2)))))))

(ert-deftest nael-test-simp-steps-diff-sub-term ()
  "A term that became a part of the old one is marked as a whole."
  (require 'nael-simp-steps)
  (cl-labels ((leaf (text) (list :tag (vector '(:info 1) (list :text text))))
              (sum (a b) (list :tag (vector '(:info 2)
                                            (list :append (vector a '(:text " + ") b)))))
              (marked (code)
                (cond
                 ((plist-member code :tag)
                  (let ((tag (plist-get code :tag)))
                    (append (and (plist-get (aref tag 0) :diffStatus)
                                 (list (nael-simp-steps--text code)))
                            (marked (aref tag 1)))))
                 ((plist-member code :append)
                  (mapcan #'marked (append (plist-get code :append) nil)))))
              (diff (new old)
                (marked (nael-simp-steps--mark new old "wasChanged"))))
    (let ((a (leaf "a")) (b (leaf "b")) (c (leaf "c")) (zero (leaf "0")))
      ;; a + b + 0 becomes a + b, and the other way around.
      (should (equal (diff (sum a b) (sum (sum a b) zero)) '("a + b")))
      (should (equal (diff (sum (sum a b) zero) (sum a b)) '("a + b + 0")))
      ;; Also within a larger term, whose other parts stay unmarked.
      (should (equal (diff (sum (sum a b) c) (sum (sum (sum a b) zero) c))
                     '("a + b")))
      ;; Parts that do correspond are still marked one by one.
      (should (equal (diff (sum a c) (sum a b)) '("c")))
      (should (equal (diff (sum b b) (sum a a)) '("b" "b"))))))

(provide 'nael-test)

;;; nael-test.el ends here
