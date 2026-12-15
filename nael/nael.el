;;; nael.el --- Major mode for Lean  -*- lexical-binding: t; -*-

;; Copyright © 2013-2014 Microsoft Corp.
;; Copyright © 2014-2015 Soonho Kong
;; Copyright © 2024 Free Software Foundation, Inc.
;; Copyright © 2025 Mekeor Melire

;; Author: Adam Topaz <topaz@ualberta.ca>
;;         Akira Komamura <akira.komamura@gmail.com>
;;         Bao Zhiyuan <bzy_sustech@foxmail.com>
;;         Daniel Selsam <daniel.selsam@protonmail.com>
;;         Gabriel Ebner <gebner@gebner.org>
;;         Henrik Böving <hargonix@gmail.com>
;;         Hongyu Ouyang <oyhy0214@163.com>
;;         Jakub Bartczuk <bartczukkuba@gmail.com>
;;         Leonardo de Moura <leonardo@microsoft.com>
;;         Mauricio Collares <mauricio@collares.org>
;;         Mekeor Melire <mekeor@posteo.de>
;;         Philip Kaludercic <philipk@posteo.net>
;;         Richard Copley <buster@buster.me.uk>
;;         Sebastian Ullrich <sebasti@nullri.ch>
;;         Siddharth Bhat <siddu.druid@gmail.com>
;;         Simon Hudon <simon.hudon@gmail.com>
;;         Soonho Kong <soonhok@cs.cmu.edu>
;;         Tomáš Skřivan <skrivantomas@seznam.cz>
;;         Wojciech Nawrocki <wjnawrocki@protonmail.com>
;;         Yael Dillies <yael.dillies@gmail.com>
;;         Yury G. Kudryashov <urkud@urkud.name>
;; Keywords: languages
;; Maintainer: Mekeor Melire <mekeor@posteo.de>
;; Package-Requires: ((emacs "29.1"))
;; SPDX-License-Identifier: Apache-2.0 AND GPL-3.0-only
;; URL: https://codeberg.org/mekeor/nael
;; Version: 0.9.0

;; This is licensed under GNU General Public License (version 3 only),
;; see LICENSE.GPL3.  To be precise, it is licensed under Apache-2.0,
;; see LICENSE.APACHE2, and sublicensed under GPL3.

;;; Commentary:

;; `nael-mode' is a major mode for the Lean 4 language.  It relies on
;; built-in Emacs facilities only:
;;
;; - Eglot talks to the Lean language server (see `nael-eglot').
;; - ElDoc shows goals and expected types at point.
;; - Quail provides the \-prefixed Unicode input method (see
;;   `nael-input').
;; - Tempel templates are provided when Tempel is installed (see
;;   `nael-tempel').
;;
;; For more information, read the manual: README.org in the `nael'
;; folder, or (info "(nael) Top") after installation.

;;; Code:

(require 'project)
(require 'rx)
(require 'seq)
(require 'subr-x)

(declare-function flymake-goto-next-error "flymake"
                  (&optional n filter interactive))
(declare-function nael-eglot-configure-when-managed "nael-eglot" ())
(declare-function nael-eglot-restart-file "nael-eglot" ())
(declare-function nael-input-describe-at-point "nael-input" (&optional pos))
(declare-function nael-input-capf "nael-input" ())
(declare-function nael-hover-mode "nael-hover" (&optional arg))
(declare-function nael-hover-lean "nael-hover" (pos callback))
(defvar nael-hover-tooltips)
(declare-function eglot-code-actions "eglot")
(declare-function eglot-rename "eglot")
(defvar nael-input-method-name)

(defgroup nael nil
  "Major mode for Lean."
  :group 'languages
  :link '(info-link :tag "Info Manual" "(nael)")
  :link '(emacs-library-link :tag "Source Lisp File" "nael.el")
  :link '(url-link :tag "Website" "https://codeberg.org/mekeor/nael")
  :prefix "nael-"
  :tag "Nael")

;;;; Syntax:

(defvar nael-mode-syntax-table
  (let ((table (make-syntax-table)))
    ;; Brackets.  Lean's anonymous constructor ⟨…⟩, strict implicit
    ;; binders ⦃…⦄, and quoted identifiers «…» are balanced too, so that
    ;; sexp motion and `show-paren-mode' work on them.
    (modify-syntax-entry ?\[ "(]" table)
    (modify-syntax-entry ?\] ")[" table)
    (modify-syntax-entry ?\{ "(}" table)
    (modify-syntax-entry ?\} "){" table)
    (modify-syntax-entry ?⟨ "(⟩" table)
    (modify-syntax-entry ?⟩ ")⟨" table)
    (modify-syntax-entry ?⦃ "(⦄" table)
    (modify-syntax-entry ?⦄ ")⦃" table)
    (modify-syntax-entry ?⟦ "(⟧" table)
    (modify-syntax-entry ?⟧ ")⟦" table)
    (modify-syntax-entry ?« "(»" table)
    (modify-syntax-entry ?» ")«" table)

    ;; Comments: "--" to end of line, and nestable "/-" … "-/".
    (modify-syntax-entry ?/  ". 14nb" table)
    (modify-syntax-entry ?-  ". 123"  table)
    (modify-syntax-entry ?\n ">"      table)

    ;; Identifier characters.  Letters, digits, and most of Unicode are
    ;; already word constituents in the standard table.  The rest
    ;; mirrors `Lean.isLetterLike' and `Lean.isSubScriptAlnum'.
    (dolist (range '((?α . ?ω) (?Α . ?Ω) (?ϊ . ?ϻ) (?ἀ . ?῾)
                     (?℀ . ?⅏) (#x1D49C . #x1D59F)
                     (?₀ . ?₉) (?ₐ . ?ₜ) (?ᵢ . ?ᵪ) (?ⱼ . ?ⱼ)))
      (modify-syntax-entry range "w" table))
    ;; Binder symbols are not part of identifiers.
    (dolist (c '(?λ ?Π ?Σ))
      (modify-syntax-entry c "." table))
    ;; Symbol constituents: may occur inside or at the end of names,
    ;; as in `h'', `get!', `get?', and `Nat.succ'.
    (dolist (c '(?_ ?' ?! ?? ?.))
      (modify-syntax-entry c "_" table))

    ;; Operators:
    (dolist (c '(?# ?$ ?% ?& ?* ?+ ?< ?= ?> ?@ ?^ ?| ?~ ?: ?, ?\;
                 ?← ?→ ?↔ ?↦ ?∀ ?∃ ?¬ ?∧ ?∨ ?≠ ?≤ ?≥ ?× ?∘ ?· ?⊢ ?▸))
      (modify-syntax-entry c "." table))

    ;; Whitespace:
    (modify-syntax-entry ?\s " " table)
    (modify-syntax-entry ?\t " " table)

    ;; Strings:
    (modify-syntax-entry ?\" "\"" table)
    (modify-syntax-entry ?\\ "\\" table)

    table)
  "Syntax table used in `nael-mode'.")

(defconst nael--syntax-propertize-function
  (syntax-propertize-rules
   ;; Character literals such as 'a', '\n', '\'' and '\x41'.  A prime
   ;; that follows an identifier character is part of the name instead,
   ;; as in x' or h''.
   ((rx (or line-start (not (any word "_" "'" "." "»" ")" "]" "}" "⟩")))
        (group "'")
        (or (seq "\\" (or (any "\\\"'nrt0")
                          (seq "x" (= 2 xdigit))
                          (seq "u" (= 4 xdigit))))
            (not (any "\\" "'" "\n")))
        (group "'"))
    (1 "\"") (2 "\"")))
  "Function for `syntax-propertize-function' in `nael-mode'.")

;;;; Keywords:

(defconst nael-declaration-keywords
  '("abbrev" "axiom" "class" "coinductive" "def" "example" "inductive"
    "instance" "lemma" "opaque" "structure" "theorem"
    ;; Metaprogramming:
    "declare_syntax_cat" "elab" "elab_rules" "infix" "infixl" "infixr"
    "macro" "macro_rules" "notation" "postfix" "prefix" "syntax"
    "simproc" "dsimproc" "initialize" "builtin_initialize"
    ;; Mathlib:
    "alias" "irreducible_def")
  "Keywords that start a declaration.")

(defconst nael-named-declaration-keywords
  '("abbrev" "axiom" "class" "coinductive" "def" "inductive" "instance"
    "lemma" "opaque" "structure" "theorem" "simproc" "dsimproc"
    "alias" "irreducible_def")
  "Declaration keywords that are directly followed by the declared name.")

(defconst nael-type-declaration-keywords
  '("class" "coinductive" "inductive" "structure")
  "Declaration keywords that declare a type.")

(defconst nael-modifier-keywords
  '("local" "meta" "noncomputable" "nonrec" "partial" "private"
    "protected" "public" "scoped" "unsafe")
  "Keywords that modify a declaration.")

(defconst nael-command-keywords
  '("attribute" "deriving" "end" "export" "import" "include" "module"
    "mutual" "namespace" "omit" "open" "prelude" "section" "set_option"
    "universe" "variable" "run_cmd" "run_elab" "run_meta")
  "Keywords that start a command other than a declaration.")

(defconst nael-term-keywords
  '("at" "by" "calc" "decreasing_by" "do" "else" "extends" "for" "from"
    "fun" "have" "hiding" "if" "in" "let" "match" "mut" "nofun" "nomatch"
    "renaming" "return" "show" "suffices" "termination_by" "then" "this"
    "try" "catch" "finally" "unless" "using" "where" "with" "break"
    "continue" "generalizing")
  "Keywords that occur inside terms, tactic blocks and `do' blocks.")

(defconst nael-warning-keywords
  '("sorry" "admit" "stop" "panic!" "unreachable!" "assert!" "dbg_trace"
    "dbgTraceIfShared")
  "Keywords that indicate unfinished or debugging code.")

;;;; Font-Lock:

(defgroup nael-faces nil
  "Faces used by `nael-mode'."
  :group 'nael
  :group 'faces
  :prefix "nael-")

(defface nael-command-face
  '((t :inherit font-lock-preprocessor-face :weight bold))
  "Face for hash commands such as #check, #eval and #print."
  :group 'nael-faces)

(defface nael-attribute-face
  '((t :inherit font-lock-preprocessor-face))
  "Face for attributes such as @[simp]."
  :group 'nael-faces)

(defface nael-hole-face
  '((t :inherit font-lock-builtin-face))
  "Face for holes and synthetic holes such as _ and ?_."
  :group 'nael-faces)

(defun nael--symbols-rx (words)
  "Return a regexp matching any of WORDS as a whole symbol."
  (rx-to-string `(seq symbol-start (or ,@words) symbol-end) t))

(defconst nael--name-rx
  "\\(?:\\sw\\|\\s_\\|«[^»\n]*»\\)+"
  "Regexp matching a (possibly dotted or «quoted») Lean name.")

(defconst nael--modifiers-rx
  (rx-to-string
   `(zero-or-more
     (or (seq "@[" (zero-or-more (not (any "]"))) "]")
         (seq symbol-start (or ,@nael-modifier-keywords) symbol-end))
     (one-or-more (any " \t")))
   t)
  "Regexp matching attributes and modifiers in front of a declaration.")

(defconst nael--declaration-start-rx
  (concat "^" nael--modifiers-rx
          (nael--symbols-rx nael-declaration-keywords))
  "Regexp matching the start of a top-level declaration.")

(defconst nael--declaration-name-rx
  (concat "\\_<\\(?:class[ \t]+inductive\\|"
          (regexp-opt nael-named-declaration-keywords)
          "\\)\\_>[ \t]+\\(" nael--name-rx "\\)")
  "Regexp matching a declaration keyword and, in group 1, the name.")

(defun nael--match-declaration-name (limit)
  "Font-lock matcher for declared names up to LIMIT.
Match data group 1 is the declared name."
  (let (found)
    (while (and (not found)
                (re-search-forward nael--declaration-name-rx limit t))
      (let ((name (match-string 1))
            (data (match-data)))
        (unless (or (save-match-data
                      (nth 8 (save-excursion
                               (syntax-ppss (match-beginning 0)))))
                    (member name nael-declaration-keywords)
                    (member name nael-modifier-keywords))
          (set-match-data data)
          (setq found t))))
    found))

(defvar nael-font-lock-keywords
  `(;; Hash commands: #check, #eval, #print axioms, #guard_msgs, …
    ;; Not notations that start with `#', such as `#v[1, 2]'.
    (,(rx (or line-start (not (any word "_" "#")))
          (group "#" (any "a-z") (zero-or-more (any "a-z_")) (opt "!"))
          (or space eol))
     1 'nael-command-face)
    (,(rx "#print" (one-or-more space) (group "axioms") symbol-end)
     1 'nael-command-face)

    ;; Attributes:
    (,(rx (group "@[" (zero-or-more (not (any "]"))) "]"))
     1 'nael-attribute-face)
    (,(rx symbol-start "attribute" symbol-end (zero-or-more space)
          (group "[" (zero-or-more (not (any "]"))) "]"))
     1 'nael-attribute-face)

    ;; Declared names:
    (nael--match-declaration-name
     (1 (if (string-match-p
             (rx bos (or "class" "coinductive" "inductive" "structure"))
             (match-string 0))
            'font-lock-type-face
          'font-lock-function-name-face)
        nil t))
    (,(concat (nael--symbols-rx '("namespace" "section" "end"))
              "[ \t]+\\(" nael--name-rx "\\)")
     1 'font-lock-type-face)
    (,(concat (nael--symbols-rx '("universe")) "\\(\\(?:[ \t]+"
              nael--name-rx "\\)+\\)")
     1 'font-lock-variable-name-face)

    ;; Keywords:
    (,(nael--symbols-rx nael-declaration-keywords) . 'font-lock-keyword-face)
    (,(nael--symbols-rx nael-modifier-keywords) . 'font-lock-keyword-face)
    (,(nael--symbols-rx nael-command-keywords) . 'font-lock-keyword-face)
    (,(nael--symbols-rx nael-term-keywords) . 'font-lock-keyword-face)
    (,(rx (or "λ" "∀" "∃" "Π" "Σ" "∃!")) . 'font-lock-keyword-face)
    (,(rx symbol-start "set_option" symbol-end (one-or-more space)
          (group (one-or-more (or (syntax word) (syntax symbol)))))
     1 'font-lock-constant-face)

    ;; Warnings:
    (,(nael--symbols-rx nael-warning-keywords) . 'font-lock-warning-face)

    ;; Types and constants:
    (,(nael--symbols-rx '("Prop" "Type" "Sort")) . 'font-lock-type-face)
    (,(nael--symbols-rx '("true" "false" "True" "False"))
     . 'font-lock-constant-face)
    (,(rx symbol-start
          (or (seq "0x" (one-or-more xdigit))
              (seq "0b" (one-or-more (any "01")))
              (seq "0o" (one-or-more (any "0-7")))
              (seq (one-or-more digit)
                   (opt "." (one-or-more digit))
                   (opt (any "eE") (opt (any "+-")) (one-or-more digit))))
          symbol-end)
     . 'font-lock-number-face)

    ;; Holes:
    (,(rx symbol-start (or "_" (seq "?" (one-or-more (or (syntax word) "_"))))
          symbol-end)
     . 'nael-hole-face)

    ;; Operators:
    (,(rx (or ":=" "=>" "←" "→" "↔" "↦" "<|" "|>" "<;>" "·" "⊢" "▸"))
     . 'font-lock-operator-face))
  "Font-lock keywords for `nael-mode'.")

(defun nael-font-lock-syntactic-face (state)
  "Return the face for the string or comment described by STATE.
Doc comments (/-- … -/) and module docs (/-! … -/) get
`font-lock-doc-face'."
  (cond ((nth 3 state) 'font-lock-string-face)
        ((save-excursion
           (goto-char (nth 8 state))
           (looking-at-p "/-[-!]"))
         'font-lock-doc-face)
        (t 'font-lock-comment-face)))

(defvar nael-font-lock-defaults
  '(nael-font-lock-keywords
    nil nil nil nil
    (font-lock-syntactic-face-function . nael-font-lock-syntactic-face))
  "Value of `font-lock-defaults' in `nael-mode'.")

;;;;; Fontifying goals and other server output:

(defconst nael-goal-font-lock-keywords
  `((,(rx line-start (group "case") (one-or-more space)
          (group (one-or-more (not (any "\n")))))
     (1 'font-lock-keyword-face) (2 'font-lock-constant-face))
    (,(rx line-start
          (group (not (any "⊢ \t\n")) (zero-or-more (not (any ":\n"))))
          (one-or-more space) ":" (any " \n"))
     1 'font-lock-variable-name-face)
    (,(rx (one-or-more (or (syntax word) (syntax symbol))) "✝"
          (zero-or-more (any "¹²³⁴⁵⁶⁷⁸⁹⁰")))
     0 'shadow t))
  "Additional font-lock keywords for goals, as printed by Lean.
Hypotheses are highlighted, and inaccessible names (marked by ✝) are
shadowed.")

(defun nael-fontify-string (string &optional goal)
  "Return STRING fontified as Lean code.
If GOAL is non-nil, also apply `nael-goal-font-lock-keywords'."
  (with-current-buffer
      (get-buffer-create (if goal " *nael-fontify-goal*" " *nael-fontify*"))
    (unless (eq (syntax-table) nael-mode-syntax-table)
      (set-syntax-table nael-mode-syntax-table)
      (setq-local syntax-propertize-function nael--syntax-propertize-function)
      (setq-local font-lock-defaults
                  (if goal
                      `(,(append nael-goal-font-lock-keywords
                                 nael-font-lock-keywords)
                        ,@(cdr nael-font-lock-defaults))
                    nael-font-lock-defaults)))
    (let ((inhibit-read-only t))
      (erase-buffer)
      (insert string)
      (font-lock-ensure)
      ;; Font-lock uses `face'; copy it to `font-lock-face' so that the
      ;; result survives insertion into buffers with `font-lock-mode'.
      (let ((pos (point-min)))
        (while (< pos (point-max))
          (let ((next (next-single-property-change pos 'face nil (point-max)))
                (face (get-text-property pos 'face)))
            (when face
              (put-text-property pos next 'font-lock-face face))
            (setq pos next))))
      (buffer-string))))

;;;; Indentation:

(defcustom nael-indent-offset 2
  "Number of columns for each indentation step."
  :type 'natnum
  :safe #'natnump
  :group 'nael)

(defcustom nael-signature-indent-offset 'align
  "Indentation of continuation lines of a declaration's signature.
The symbol `align' lines them up with the first binder after the
declaration's name, as in Theorem Proving in Lean:

  example (x y : Nat) (h : x = y)
          (h' : y = x) : x = x := by

A number indents them by that many columns.  Mathlib's style guide asks
for 4, so that the signature is visually distinct from the proof, which
is indented by `nael-indent-offset'.  Without a binder to align with,
`align' indents by 4 too.  Repeated \\[indent-for-tab-command] offers both."
  :type '(choice (const :tag "Align with the first binder" align)
                 (natnum :tag "Columns"))
  :safe (lambda (v) (or (eq v 'align) (natnump v)))
  :group 'nael)

(defcustom nael-bracket-indent-offset 'align
  "Indentation of the lines that continue a bracketed list or argument.
That is when the opening bracket is followed by code on its line.  The
symbol `align' lines them up with that code:

  simp only [Nat.add_comm, Nat.mul_comm,
             Nat.add_assoc]

A number indents them by that many columns from the line of the
opening bracket, as in Lean's and Mathlib's code, where it is 2:

  simp only [Nat.add_comm, Nat.mul_comm,
    Nat.add_assoc]

That is for parentheses and square brackets: the fields of a structure
instance in braces, and the elements of an anonymous constructor in
angle brackets, align either way.  Repeated \\[indent-for-tab-command] offers both."
  :type '(choice (const :tag "Align with the first element" align)
                 (natnum :tag "Columns"))
  :safe (lambda (v) (or (eq v 'align) (natnump v)))
  :group 'nael)

(defun nael--bracket-columns (open)
  "Return the columns for a line continuing the brackets opened at OPEN.
That is (ALIGNED . OFFSET): the column of the code after the bracket, or
nil if there is none on its line, and the indentation of the bracket's
line plus `nael-bracket-indent-offset', or 2 if that is `align'."
  (save-excursion
    (goto-char open)
    (let ((offset (+ (current-indentation)
                     (if (natnump nael-bracket-indent-offset)
                         nael-bracket-indent-offset
                       2))))
      (forward-char 1)
      (skip-chars-forward " \t")
      (cons (and (not (or (eolp) (looking-at-p "--")))
                 (current-column))
            offset))))

(defconst nael--opener-rx
  (rx (or (seq symbol-start
               (or "by" "do" "then" "else" "where" "with" "calc" "from"
                   "fun" "try" "catch" "finally")
               symbol-end)
          ":=" "=>" "←" "<|" "↦")
      eos)
  "Regexp matching code at the end of a line that opens a block.")

(defconst nael--block-opener-rx
  (rx (or (seq symbol-start
               (or "by" "do" "then" "else" "where" "calc" "from"
                   "fun" "try" "catch" "finally")
               symbol-end)
          ":=" "=>" "↦")
      eos)
  "Regexp matching code at the end of a line that opens an indented block.
Unlike `nael--opener-rx', not `←' or `<|', after which an argument
continues, nor `with', which in brackets is mostly `{ s with'.")

(defconst nael--toplevel-rx
  (concat "\\(?:" nael--modifiers-rx
          (nael--symbols-rx (append nael-declaration-keywords
                                    (remove "deriving" nael-command-keywords)))
          "\\|#[a-z][a-z_]*!?\\(?:[ \t]\\|$\\)\\|@\\[\\|/-[-!]\\)")
  "Regexp matching code that starts a top-level command.
A hash command such as `#eval' is followed by a space or the end of the
line, unlike a notation that starts with `#', such as `#v[1, 2]'.")

(defun nael--ppss (pos)
  "Return `syntax-ppss' at POS without moving point."
  (save-excursion (syntax-ppss pos)))

(defun nael--line-code ()
  "Return the code on the current line, without comments and indentation."
  (save-excursion
    (let* ((bol (progn (back-to-indentation) (point)))
           (eol (line-end-position))
           (ppss (syntax-ppss eol))
           (end (if (nth 4 ppss) (nth 8 ppss) eol)))
      (if (< end bol)
          ""
        (string-trim-right (buffer-substring-no-properties bol end))))))

(defun nael--code-line-p ()
  "Return non-nil if the current line contains code."
  (and (not (nth 8 (nael--ppss (line-beginning-position))))
       (not (string-empty-p (nael--line-code)))))

(defun nael--previous-code-line ()
  "Move to the previous line containing code.
Return non-nil on success.  Point is left at its indentation."
  (let (found)
    (while (and (not found) (zerop (forward-line -1)))
      (when (nael--code-line-p)
        (setq found t)))
    (when found (back-to-indentation))
    found))

(defun nael--opener-line-p ()
  "Return non-nil if the current line ends with a block opener."
  (string-match-p nael--opener-rx (nael--line-code)))

(defun nael--bullet-line-p ()
  "Return non-nil if the current line starts with a focusing dot."
  (string-match-p (rx bos (or "·" ". ")) (nael--line-code)))

(defun nael--alternative-line-p ()
  "Return non-nil if the current line starts with a `|' alternative."
  (string-match-p (rx bos "|" (not (any "|>"))) (concat (nael--line-code) " ")))

(defun nael--statement-start ()
  "Move to the first line of the statement containing the current line.
A statement continues onto the next line, when that next line is more
indented and the current line does not end with a block opener.  Lines
inside brackets belong to the line of the opening bracket."
  (back-to-indentation)
  (let ((continue t))
    (while continue
      (setq continue nil)
      (let ((depth (nth 0 (nael--ppss (line-beginning-position))))
            (open (nth 1 (nael--ppss (line-beginning-position)))))
        (if (and (> depth 0) open)
            (progn (goto-char open) (back-to-indentation) (setq continue t))
          (let ((indent (current-indentation)))
            (unless (or (nael--bullet-line-p) (nael--alternative-line-p))
              (save-excursion
                (when (and (nael--previous-code-line)
                           (< (current-indentation) indent)
                           (not (nael--opener-line-p))
                           (not (nael--bullet-line-p)))
                  (setq continue (point))))
              (when continue (goto-char continue))))))))
  (point))

(defun nael--declaration-start-before (pos)
  "Return the start of the declaration whose signature runs up to POS.
POS is on the current line, typically at the declaration's `:='.  The
signature starts on this line or continues from lines above, at any
indentation, as long signatures do.  Return nil if POS is not in a
signature, e.g. after `have' in a proof or in a type."
  (save-excursion
    (back-to-indentation)
    (cond
     ((looking-at-p (rx (or "have" "haveI" "let" "letI" "show" "suffices"
                            "obtain" "|" "·")
                        symbol-end))
      nil)
     ((nael--declaration-signature-p (point) pos) (point))
     (t
      (let ((indent (current-indentation))
            result)
        (while (and (not result) (> indent 0) (nael--previous-code-line))
          (let ((this (current-indentation)))
            (cond
             ((>= this indent))
             ((nael--declaration-signature-p
               (progn (back-to-indentation) (point)) pos)
              (setq result (point)))
             (t (setq indent this)))))
        result)))))

(defconst nael--assignment-end-rx
  (rx ":=" (opt (+ blank) (or "by" "do")) eos)
  "Regexp matching a line's code that ends with `:=', `:= by' or `:= do'.")

(defun nael--assignment-declaration-start ()
  "Return the declaration start if this line ends with the declaration's `:='.
That is with `:=', `:= by' or `:= do' after a signature that may run
over several lines."
  (let ((code (nael--line-code)))
    (when (string-match nael--assignment-end-rx code)
      (save-excursion
        (back-to-indentation)
        (let ((pos (+ (point) (match-beginning 0))))
          (nael--declaration-assignment-start pos))))))

(defun nael--declaration-assignment-start (pos)
  "Return the declaration start if the `:=' at POS is the declaration's.
Not, e.g., a default value at the end of a binder: the `:=' must be as
deep in brackets as the declaration, which is usually not at all, but
may be inside a quotation."
  (when-let* ((decl (nael--declaration-start-before pos)))
    (and (= (nth 0 (nael--ppss pos)) (nth 0 (nael--ppss decl)))
         decl)))

(defconst nael--hanging-rx
  (rx (or ":=" "=>") (+ blank)
      (or (group-n 2 (group-n 1 (seq symbol-start
                                     (or "let" "have" "haveI" "letI" "show"
                                         "suffices")
                                     symbol-end)))
          (seq (or "by" "do") (+ blank)
               (group-n 1 (not (any blank "\n"))))))
  "Regexp matching where a block hangs after `:=' or `=>' on a line.
Group 1 starts the code that further lines of the block align with;
group 2 matches if that is a `let' or the like rather than a tactic or
action after `by' or `do'.")

(defun nael--hanging-column ()
  "Return the column of a block that hangs at the end of this line, or nil.
For example the `let' in `| .add a b => let x := f a': the lines that
continue the arm's body align with it.  After `:= by tac' or `=> do
act' they align with the first tactic or action, as Lean requires.  Only
the first `=>' of a match arm and the `:=' of a declaration count:
after `have h := by simp' in a proof, the next tactic is a sibling."
  (save-excursion
    (back-to-indentation)
    (let* ((bol (point))
           (eol (line-end-position))
           (depth (nth 0 (nael--ppss bol)))
           (arm (nael--alternative-line-p))
           result)
      (while (and (not result) (re-search-forward nael--hanging-rx eol t))
        (let* ((token (match-beginning 0))
               (ppss (nael--ppss token)))
          (when (and (not (nth 8 ppss)) (= (nth 0 ppss) depth)
                     (if (eq (char-after token) ?:)
                         (nael--declaration-assignment-start token)
                       ;; After `| p => by simp', the next line is rarely
                       ;; more of that tactic block.
                       (and arm (match-beginning 2)
                            (not (save-excursion
                                       (goto-char bol)
                                       (search-forward "=>" token t))))))
            (setq result (save-excursion (goto-char (match-beginning 1))
                                         (current-column))))
          (goto-char (+ token 2))))
      (or result
          (and arm (nael--tactic-alternative-column))))))

(defun nael--tactic-alternative-column ()
  "Return the column of the tactics after this tactic alternative's `=>'.
That is in an alternative of `induction … with' or `cases … with', as
in `| succ n ih => simp', whose further tactics Lean requires at the
column of the first.  Return nil if there is no tactic on the line, or
the alternative is not a tactic's."
  (save-excursion
    (back-to-indentation)
    (let ((column (current-column))
          (eol (line-end-position))
          (depth (nth 0 (nael--ppss (point))))
          result)
      (when (and (re-search-forward "=>[ \t]*" eol t)
                 (= depth (nth 0 (nael--ppss (point))))
                 (not (eolp))
                 (not (looking-at-p "--"))
                 (save-excursion
                   (goto-char eol)
                   (not (nael--opener-line-p))))
        (setq result (current-column))
        ;; Find the line that the alternatives belong to.
        (let (header)
          (while (and (not header) (nael--previous-code-line)
                      (>= (current-indentation) (min column 1)))
            (when (and (<= (current-indentation) column)
                       (not (nael--alternative-line-p)))
              (setq header (nael--line-code))))
          (and header
               (string-match-p
                (rx bos (opt (any "·.") (+ blank))
                    (or "induction" "cases" "fun_induction" "fun_cases"
                        "induction'" "cases'")
                    symbol-end (* nonl) symbol-start "with" eos)
                header)
               result))))))

(defun nael--signature-binder-column (start)
  "Return the column of the first binder of the declaration at START, or nil.
That is the bracket after the keyword and the name, as `(' in
`theorem foo (a : Nat)' or `example (a : Nat)'."
  (save-excursion
    (goto-char start)
    (when (looking-at (concat nael--modifiers-rx
                              (nael--symbols-rx nael-declaration-keywords)
                              "[ \t]+\\(?:[^ \t\n([{⦃:]+[ \t]+\\)?[([{⦃]"))
      (goto-char (1- (match-end 0)))
      (current-column))))

(defun nael--signature-offset-column (start)
  "Return the column of the declaration at START plus the signature offset."
  (+ (save-excursion (goto-char start) (current-indentation))
     (if (natnump nael-signature-indent-offset) nael-signature-indent-offset 4)))

(defun nael--signature-binders-column (start)
  "Return the column for further binders of the declaration at START.
See `nael-signature-indent-offset'."
  (or (and (eq nael-signature-indent-offset 'align)
           (nael--signature-binder-column start))
      (nael--signature-offset-column start)))

(defun nael--signature-columns (start)
  "Return both columns for continuing the signature of the declaration at START."
  (delete-dups (delq nil (list (nael--signature-binder-column start)
                               (nael--signature-offset-column start)))))

(defun nael--declaration-signature-p (start end)
  "Return non-nil if START begins a declaration whose signature reaches END.
That is, START is at a declaration keyword, and there is no top-level
:=, `where' or `|' between START and END."
  (save-excursion
    (goto-char start)
    (and (looking-at-p (concat nael--modifiers-rx
                               (nael--symbols-rx nael-declaration-keywords)))
         (let ((depth (nth 0 (nael--ppss start)))
               (found nil))
           (while (and (not found)
                       (re-search-forward
                        (rx (or ":=" (seq symbol-start "where" symbol-end)
                                (seq bol (zero-or-more space) "|")))
                        end t))
             (let ((ppss (nael--ppss (match-beginning 0))))
               (unless (or (nth 8 ppss) (> (nth 0 ppss) depth))
                 (setq found t))))
           (not found)))))

(defvar-local nael-bullet-open-function nil
  "Function telling whether a focusing dot leaves goals open, or nil.
It is called with the position of the dot, and returns non-nil if the
goals of its block are not all solved.  Then a new dot below it starts
a nested block instead of a sibling.  Nael's Eglot support sets it to
ask the server's diagnostics.")

(defun nael--open-bullet-column ()
  "Return the column inside the innermost enclosing dot with open goals.
Walk out from the line above through the dots enclosing it, and ask
`nael-bullet-open-function' about each.  Return nil if none is open."
  (when nael-bullet-open-function
    (save-excursion
      (let (threshold result)
        (while (and (not result)
                    (or (null threshold) (> threshold 0))
                    (nael--previous-code-line))
          (let ((indent (current-indentation)))
            (when (or (null threshold) (< indent threshold))
              (when (and (nael--bullet-line-p)
                         (progn (back-to-indentation)
                                (funcall nael-bullet-open-function (point))))
                (setq result (+ indent 2)))
              (setq threshold indent))))
        result))))

(defun nael--bullet-indentation ()
  "Return the column for a line starting with a focusing dot.
Nest inside the innermost enclosing dot whose goals the server reports
open, as after `· apply And.intro', or when an inner dot's goals are
solved and the next goal is an outer one.  Otherwise align with the
previous dot."
  (or (nael--open-bullet-column)
      (nael--alternative-indentation "·")))

(defun nael--hanging-match-column ()
  "Return the column of a `match' that hangs after an arm's `=>', or nil.
As in `| .add => match t with': its own arms align with the `match',
and Lean ends the inner match at the first arm to the left of them."
  (save-excursion
    (back-to-indentation)
    (when (nael--alternative-line-p)
      (let ((depth (nth 0 (nael--ppss (point))))
            (eol (line-end-position))
            result)
        (when (re-search-forward "=>" eol t)
          (when (and (looking-at "[ \t]+\\(match\\)\\_>")
                     (= depth (nth 0 (nael--ppss (point)))))
            (setq result (save-excursion (goto-char (match-beginning 1))
                                         (current-column)))))
        result))))

(defun nael--alternative-indentation (pattern)
  "Return the column for a line starting with PATTERN, `|' or `·'.
Align with the previous sibling, or indent below the opening line.
The first arm of a `match' hanging after an arm's `=>' aligns with it."
  (save-excursion
    (let ((min-indent most-positive-fixnum)
          (result (and (equal pattern "|")
                       (save-excursion
                         (and (nael--previous-code-line)
                              (string-match-p (rx symbol-start "with" eos)
                                              (nael--line-code))
                              (nael--hanging-match-column))))))
      (while (and (not result) (nael--previous-code-line))
        (let ((indent (current-indentation))
              (code (nael--line-code)))
          (cond
           ((and (string-prefix-p pattern code) (<= indent min-indent))
            (setq result indent))
           ((> indent min-indent))
           ;; The first step of a `calc' block may be on the calc line.
           ((and (equal pattern "_ ")
                 (string-match-p (rx symbol-start "calc" symbol-end) code))
            (setq result (+ indent nael-indent-offset)))
           ((nael--opener-line-p)
            (setq result
                  (if (and (equal pattern "|")
                           (string-match-p (rx symbol-start "with" eos) code))
                      (or (nael--hanging-match-column)
                          (save-excursion (nael--statement-start)
                                          (current-indentation)))
                    (+ (save-excursion (nael--statement-start)
                                       (current-indentation))
                       nael-indent-offset))))
           ((zerop indent)
            (setq result nael-indent-offset))
           (t (setq min-indent indent)))))
      (or result 0))))

(defun nael--keyword-indentation (regexp)
  "Return the indentation of the closest enclosing line matching REGEXP.
Only lines that are not more indented than the lines in between are
considered.  Return nil if there is none."
  (save-excursion
    (let ((min-indent most-positive-fixnum) result)
      (while (and (not result) (nael--previous-code-line))
        (let ((indent (current-indentation)))
          (when (<= indent min-indent)
            (if (string-match-p regexp (nael--line-code))
                (setq result indent)
              (setq min-indent indent)
              (when (zerop indent)
                (setq result 'none))))))
      (and (numberp result) result))))

(defun nael--end-indentation ()
  "Return the column of the `namespace' or `section' that `end' closes."
  (save-excursion
    (let ((depth 1) result)
      (while (and (not result)
                  (re-search-backward
                   (rx line-start (zero-or-more space)
                       (or (seq (opt "noncomputable" (one-or-more space))
                                (group-n 1 (or "namespace" "section" "mutual")))
                           (group-n 2 "end"))
                       symbol-end)
                   nil t))
        (unless (nth 8 (syntax-ppss))
          (if (match-beginning 2)
              (setq depth (1+ depth))
            (setq depth (1- depth))
            (when (zerop depth)
              (setq result (current-indentation))))))
      (or result 0))))

(defun nael--member-column ()
  "Return the column of the members of the declaration around this line.
That is the column of the fields after the `where' of a structure,
class, instance or definition, or of the constructors of an inductive
type, if this line comes after the first of them.  Return nil
otherwise, e.g. in a proof."
  (save-excursion
    (let ((bol (line-beginning-position))
          header)
      (while (and (not header) (nael--previous-code-line))
        (when (zerop (current-indentation))
          (setq header (point))))
      (when header
        (goto-char header)
        (let ((inductive (looking-at-p
                          (concat nael--modifiers-rx
                                  (nael--symbols-rx '("inductive" "coinductive")))))
              result)
          (while (and (not result) (< (point) bol))
            (let ((code (nael--line-code)))
              (cond
               ((and inductive (string-prefix-p "|" code) (> (point) header))
                (setq result (current-column)))
               ((and (string-match-p (rx symbol-start "where" eos) code)
                     (or (= (line-beginning-position) header)
                         (nael--declaration-signature-p
                          header (line-beginning-position))))
                (when (and (nael--next-code-line) (< (point) bol))
                  (setq result (current-column))))
               ((not (nael--next-code-line))
                (goto-char bol)))))
          (and result (> result 0) result))))))

(defun nael--next-code-line ()
  "Move to the next line containing code.
Return non-nil on success.  Point is left at its indentation."
  (let (found)
    (while (and (not found) (zerop (forward-line 1)) (not (eobp)))
      (when (nael--code-line-p)
        (setq found t)))
    (when found (back-to-indentation))
    found))

(defun nael--member-column-for-comment ()
  "Return the column for a comment on a member, or nil.
The comment on this line, such as a doc comment, is on a field or
constructor if the code after it looks like one, `name … :', `name :='
or `| ctor', at the column of the members: see `nael--member-column'."
  (save-excursion
    (back-to-indentation)
    (let* ((indent nil)
           (documented
            (save-excursion
              ;; Past the comment and any comments after it.
              (forward-comment (buffer-size))
              (setq indent (current-indentation))
              (and (not (eobp))
                   (buffer-substring-no-properties (point) (line-end-position)))))
           (column nil))
      (and documented
           (string-match-p (rx bos (or "|"
                                       (seq (opt (any "[({"))
                                            (+ (not (any " \t:")))
                                            (* nonl)
                                            (or " :" ":="))))
                           documented)
           (not (string-match-p (concat "\\`" nael--toplevel-rx) documented))
           (setq column (nael--member-column))
           ;; Not a comment within a member's definition.
           (= indent column)
           column))))

(defconst nael--local-definition-rx
  (rx bos (or "have" "haveI" "let" "letI" "obtain" "replace" "suffices"
              "show" "set" "generalize")
      symbol-end)
  "Regexp for code that starts a local definition with a body after `:='.")

(defun nael--local-definition-column ()
  "Return the column of the local definition whose body starts here, or nil.
That is when the current line starts the body of a `have', `let' or
similar, whose line ends with `:='.  The line after the body continues
at the definition's column:

  have h : p :=
    proof
  exact h"
  (save-excursion
    (back-to-indentation)
    (let ((indent (current-indentation)))
      (and ;; A body that is itself a `have' or `let' in term mode
           ;; continues with the term after it, at its column.
           (not (string-match-p nael--local-definition-rx (nael--line-code)))
           ;; The body starts with the chain of those above it.
           (progn
             (while (and (save-excursion
                           (and (nael--previous-code-line)
                                (= (current-indentation) indent)
                                (string-match-p nael--local-definition-rx
                                                (nael--line-code))))
                         (nael--previous-code-line)))
             t)
           (nael--previous-code-line)
           (string-match-p (rx ":=" eos) (nael--line-code))
           (progn (nael--statement-start)
                  (string-match-p nael--local-definition-rx (nael--line-code)))
           (< (current-indentation) indent)
           (current-indentation)))))

(defun nael-calculate-indentation ()
  "Return the column to which the current line should be indented.
Return nil if the line should be left alone, e.g. inside a comment."
  (save-excursion
    (back-to-indentation)
    (let* ((adjacent nil)
           (ppss (nael--ppss (line-beginning-position)))
           (code (buffer-substring-no-properties (point)
                                                 (line-end-position))))
      (cond
       ;; Inside a block comment or a string: leave as is.
       ((nth 8 ppss) nil)
       ;; Inside brackets: align with the first element, or indent one
       ;; step relative to the line of the opening bracket.
       ((and (> (nth 0 ppss) 0) (nth 1 ppss))
        (let ((open (nth 1 ppss))
              (bol (line-beginning-position)))
          (save-excursion
            (goto-char open)
            (cond
             ((string-match-p (rx bos (syntax close-parenthesis)) code)
              (save-excursion (nael--statement-start) (current-indentation)))
             ;; After a block opener within the brackets, as in
             ;; `{ f := fun x => by' or `(by', indent the block.  Arms
             ;; after `match … with' or `fun' align as usual.
             ((and (not (string-match-p (rx bos "|") code))
                   (save-excursion
                     (goto-char bol)
                     (and (nael--previous-code-line)
                          (>= (line-end-position) open)
                          (string-match-p nael--block-opener-rx
                                          (nael--line-code)))))
              (save-excursion
                (goto-char bol)
                (nael--previous-code-line)
                (+ (cond
                    ((when-let* ((decl (nael--assignment-declaration-start)))
                       (save-excursion (goto-char decl) (current-indentation))))
                    ((< (point) open)
                     (save-excursion (nael--statement-start)
                                     (current-indentation)))
                    (t (current-indentation)))
                   nael-indent-offset)))
             ;; The brackets hold a block, as in `(by' or `(fun x =>'.
             ((save-excursion
                (forward-char 1)
                (string-match-p (concat "\\`[ \t]*\\(?:\\_<fun\\_>.*\\)?"
                                        nael--block-opener-rx)
                                (buffer-substring-no-properties
                                 (point) (line-end-position))))
              (+ (save-excursion (nael--statement-start) (current-indentation))
                 nael-indent-offset))
             ((car (nael--bracket-columns open))
              (pcase-let ((`(,aligned . ,offset) (nael--bracket-columns open)))
                ;; The fields of a structure instance align either way.
                (if (or (eq nael-bracket-indent-offset 'align)
                        (memq (char-after open) '(?\{ ?⟨)))
                    aligned
                  offset)))
             (t (+ (save-excursion (nael--statement-start)
                                   (current-indentation))
                   nael-indent-offset))))))
       ((string-match-p (rx bos "end" symbol-end) code)
        (nael--end-indentation))
       ;; A comment on a field or constructor goes with the members.
       ((and (string-match-p (rx bos (or "/-" "--")) code)
             (nael--member-column-for-comment)))
       ((string-match-p (concat "\\`" nael--toplevel-rx) code)
        (if (save-excursion
              (and (nael--previous-code-line)
                   (nael--opener-line-p)))
            ;; E.g. `open Foo in' or `have' inside a proof.
            (save-excursion (nael--previous-code-line)
                            (+ (save-excursion (nael--statement-start)
                                               (current-indentation))
                               nael-indent-offset))
          0))
       ((and (string-match-p (rx bos "else" symbol-end) code)
             (nael--keyword-indentation (rx symbol-start "if" symbol-end))))
       ((and (string-match-p (rx bos (or "catch" "finally") symbol-end) code)
             (nael--keyword-indentation (rx symbol-start "try" symbol-end))))
       ((string-match-p (rx bos "|" (not (any "|>"))) (concat code " "))
        (max (nael--alternative-indentation "|") nael-indent-offset))
       ((string-match-p (rx bos "·") code)
        (nael--bullet-indentation))
       ;; Steps of a `calc' block.
       ((string-match-p (rx bos "_" (any " \t")) code)
        (nael--alternative-indentation "_ "))
       ((not (save-excursion (nael--previous-code-line)))
        0)
       ;; After a blank line, an empty line or a comment most likely
       ;; starts something new at the top level: Lean code rarely has
       ;; blank lines within declarations.  Repeated indentation still
       ;; offers the deeper columns.
       ((and (or (string-blank-p code) (string-match-p (rx bos (or "--" "/-")) code))
             (save-excursion
               (and (zerop (forward-line -1))
                    (looking-at-p "[ \t]*$"))))
        0)
       ;; Below a comment, an empty line or comment aligns with it.
       ((and (or (string-blank-p code) (string-match-p (rx bos (or "--" "/-")) code))
             (save-excursion
               (and (zerop (forward-line -1))
                    (not (looking-at-p "[ \t]*$"))
                    (not (nael--code-line-p)))))
        (save-excursion
          (forward-line -1)
          (goto-char (or (nth 8 (nael--ppss (line-beginning-position)))
                         (progn (back-to-indentation) (point))))
          (current-indentation)))
       (t
        (save-excursion
          (let ((bol (line-beginning-position)))
            (nael--previous-code-line)
            ;; Lean code rarely continues a block after a blank line.
            (setq adjacent (save-excursion (forward-line 1) (= (point) bol))))
          (let* ((prev (point))
                 (prev-indent (current-indentation))
                 (prev-code (nael--line-code))
                 (start (save-excursion (nael--statement-start)))
                 (start-indent (save-excursion (goto-char start)
                                               (current-indentation))))
            (cond
             ((nael--opener-line-p)
              (cond
               ((nael--bullet-line-p)
                (+ prev-indent 2 nael-indent-offset))
               ;; The body of a declaration whose signature spans lines.
               ((when-let* ((decl (nael--assignment-declaration-start)))
                  (+ (save-excursion (goto-char decl) (current-indentation))
                     nael-indent-offset)))
               (t (+ start-indent nael-indent-offset))))
             ((and adjacent (nael--hanging-column)))
             ((nael--declaration-signature-p start (line-end-position))
              (cond
               ;; The type after the binders: indented, not aligned.
               ((string-match-p (rx ":" eos) prev-code)
                (nael--signature-offset-column start))
               ((= prev start) (nael--signature-binders-column start))
               (t prev-indent)))
             ((nael--bullet-line-p)
              (+ prev-indent 2))
             ;; After the body of `have h :=', the next tactic, unless
             ;; the line continues the body, as with `(f x)' or `then'.
             ((and (or (string-blank-p code)
                       (and (string-match-p "\\`[[:alpha:]_@]" code)
                            (not (string-match-p
                                  (rx bos (or "then" "else" "with" "fun")
                                      symbol-end)
                                  code))))
                   (save-excursion
                     (goto-char start)
                     (nael--local-definition-column))))
             ;; The previous line continues a bracketed expression.
             ((> (nth 0 (nael--ppss (line-beginning-position))) 0)
              start-indent)
             (t prev-indent)))))))))

(defvar-local nael--command-tick nil
  "The buffer's modification tick when the current command started.")

(defun nael--note-command-tick ()
  "Remember the modification tick, for `nael-indent-line'.
For `pre-command-hook'."
  (setq nael--command-tick (buffer-chars-modified-tick)))

(defvar-local nael--indent-cycle nil
  "Candidate columns of the current run of indentation commands.
A list (TICK LINE-START . COLUMNS): the buffer's modification tick and
the line after the last indentation, and the candidate columns.")

(defun nael--inline-block-columns ()
  "Return the columns of tactics or actions after `by' or `do' on this line.
As in `have h : p := by intro x', where the next line may continue the
tactic block at the column of `intro'."
  (save-excursion
    (back-to-indentation)
    (let ((eol (line-end-position))
          columns)
      (while (re-search-forward (rx symbol-start (or "by" "do") symbol-end
                                    (+ blank))
                                eol t)
        (unless (or (nth 8 (nael--ppss (match-beginning 0)))
                    (eolp)
                    (looking-at-p "--"))
          (push (current-column) columns)))
      columns)))

(defun nael--indentation-candidates (computed)
  "Return candidate columns for the current line, starting with COMPUTED.
The other candidates are the indentation levels of the enclosing lines,
up to the closest top-level line, and the columns of the tactics after a
`by' on the line above, to continue that block."
  (let ((levels (cons 0 (save-excursion
                          (and (nael--previous-code-line)
                               (nael--inline-block-columns))))))
    (save-excursion
      (let ((continue t))
        (while (and continue (nael--previous-code-line))
          (let ((indent (current-indentation)))
            (push indent levels)
            (push (+ indent nael-indent-offset) levels)
            ;; Both styles of continuing a signature.
            (let ((start (save-excursion (nael--statement-start))))
              (when (nael--declaration-signature-p start (line-end-position))
                (setq levels (append (nael--signature-columns start) levels))))
            (when (nael--bullet-line-p)
              (push (+ indent 2) levels))
            (when (zerop indent) (setq continue nil))))))
    ;; Both styles of continuing a bracketed list.
    (let ((open (nth 1 (nael--ppss (line-beginning-position)))))
      (when open
        (pcase-let ((`(,aligned . ,offset) (nael--bracket-columns open)))
          (when aligned (push aligned levels))
          (push offset levels))))
    (let* ((sorted (sort (delete-dups (cons computed levels)) #'>))
           (tail (member computed sorted)))
      (append tail (seq-take sorted (- (length sorted) (length tail)))))))

(defun nael--completion-context-p ()
  "Return non-nil if TAB at point completes: right after a name or a dot.
Like `nael-eglot-completion-at-point', a dot ends a name, as in `Or.'."
  (let ((before (char-before)))
    (and before
         (or (eql before ?.)
             (memq (char-syntax before) '(?w ?_))))))

(defconst nael--indent-cycle-commands
  '(indent-for-tab-command nael-indent-line nael-indent-inwards
    nael-dedent-line)
  "Commands that continue a run of `nael-indent-line' cycling.")

(defun nael--indent-cycle-repeated-p ()
  "Return non-nil if this command continues the current indentation cycle.
That is when this and the last command cycle indentation, and nothing
else changed since, e.g. a template inserted by the previous TAB."
  (and (memq last-command nael--indent-cycle-commands)
       (memq this-command nael--indent-cycle-commands)
       nael--indent-cycle
       (eql (car nael--indent-cycle) (buffer-chars-modified-tick))
       (eql (cadr nael--indent-cycle) (line-beginning-position))))

(defun nael-indent-line ()
  "Indent the current line as Lean code.
The first invocation indents the line to the computed column, and
repeated invocations on the same line move it to the next deeper
plausible column, wherever point is on the line, up to the deepest.
\\[nael-dedent-line] moves it back out.  Only right after
a name or a dot, where TAB completes when `tab-always-indent' is
`complete', a line that is already indented plausibly is left alone."
  (interactive)
  (let* ((computed (nael-calculate-indentation))
         (offset (- (current-column) (current-indentation)))
         ;; Where TAB completes, it does not reindent a plausible line.
         (completing (and (> offset 0)
                          (not (eq tab-always-indent t))
                          (nael--completion-context-p))))
    (when computed
      (let* ((repeated (and (not completing) (nael--indent-cycle-repeated-p)))
             (candidates (if repeated
                             (cddr nael--indent-cycle)
                           (nael--indentation-candidates computed)))
             (column
              (cond
               (repeated
                (nael--next-indentation candidates #'>))
               ((and completing
                     ;; Not after an edit of the same command, e.g. the
                     ;; insertion of a template or a newline.
                     (eql nael--command-tick (buffer-chars-modified-tick))
                     (member (current-indentation) candidates))
                (current-indentation))
               (t computed))))
        (unless (= column (current-indentation))
          (indent-line-to column)
          (when (> offset 0)
            (forward-char offset)))
        (setq nael--indent-cycle
              (cons (buffer-chars-modified-tick)
                    (cons (line-beginning-position) candidates)))))))

(defun nael--next-indentation (candidates direction)
  "Return the closest of CANDIDATES beyond the current indentation.
DIRECTION is `>' for a deeper column and `<' for a shallower one.
Without one, return the current indentation."
  (let ((current (current-indentation)))
    (or (seq-find (lambda (c) (funcall direction c current))
                  (sort (copy-sequence candidates)
                        (if (eq direction #'>) #'< #'>)))
        current)))

(defun nael-indent-inwards ()
  "Move the current line in, wherever point is on the line.
A line that is not at a plausible column, or that is shallower than the
computed column, goes to the computed column.  Otherwise, and when
repeated or right after \\[nael-dedent-line], it goes to the next deeper
plausible column, up to the deepest.  \\[nael-dedent-line] moves
it back out.  With an active region, indent the region instead.

Unlike `indent-for-tab-command', this never completes; \\[completion-at-point]
does."
  (interactive)
  (if (use-region-p)
      (indent-region (region-beginning) (region-end))
    (when-let* ((computed (nael-calculate-indentation)))
      (let* ((offset (- (current-column) (current-indentation)))
             (current (current-indentation))
             (repeated (nael--indent-cycle-repeated-p))
             (candidates (if repeated
                             (cddr nael--indent-cycle)
                           (nael--indentation-candidates computed)))
             (column (if (and (not repeated)
                              (or (< current computed)
                                  (not (memq current candidates))))
                         computed
                       (nael--next-indentation candidates #'>))))
        (unless (= column current)
          (indent-line-to column)
          (when (> offset 0)
            (forward-char offset)))
        (setq nael--indent-cycle
              (cons (buffer-chars-modified-tick)
                    (cons (line-beginning-position) candidates)))))))

(defun nael-dedent-line ()
  "Move the current line out to the next shallower plausible column.
It considers the same columns as `nael-indent-inwards', which moves
the line back in, and stops at column 0.  It works wherever point is on
the line."
  (interactive)
  (when (nael-calculate-indentation)
    (let* ((offset (- (current-column) (current-indentation)))
           (candidates (if (nael--indent-cycle-repeated-p)
                           (cddr nael--indent-cycle)
                         (nael--indentation-candidates
                          (nael-calculate-indentation))))
           (column (nael--next-indentation candidates #'<)))
      (unless (= column (current-indentation))
        (indent-line-to column)
        (when (> offset 0)
          (forward-char offset)))
      (setq nael--indent-cycle
            (cons (buffer-chars-modified-tick)
                  (cons (line-beginning-position) candidates))))))

(defun nael-indent-region (start end)
  "Indent the lines between START and END.
Unlike repeated `nael-indent-line', lines whose indentation is already
plausible are left alone, because the layout of Lean code cannot always
be inferred, e.g. where a tactic block ends."
  (save-excursion
    (goto-char start)
    (beginning-of-line)
    (let ((end (copy-marker end)))
      (while (< (point) end)
        (unless (and (bolp) (eolp))
          (let ((computed (nael-calculate-indentation)))
            (when (and computed
                       (not (member (current-indentation)
                                    (nael--indentation-candidates computed))))
              (indent-line-to computed))))
        (forward-line 1))
      (set-marker end nil))))

(defun nael--electric-reindent ()
  "Reindent the line if the character just typed, `|' or `·', starts it.
For `post-self-insert-hook'.  `electric-indent-chars' cannot do this,
since `electric-indent-inhibit' keeps them from reindenting."
  (when (and electric-indent-mode
             (memq last-command-event '(?| ?·))
             (save-excursion
               (backward-char 1)
               (skip-chars-backward " \t")
               (bolp))
             (not (nth 8 (nael--ppss (point)))))
    (indent-according-to-mode)))

;;;; Comments and filling:

(defcustom nael-comment-use-block nil
  "Whether `comment-region' and friends use block comments /- … -/.
If nil, line comments -- are used."
  :type 'boolean
  :group 'nael)

(defun nael-fill-paragraph (&optional justify)
  "Fill the comment or doc-string paragraph at point.  Maybe JUSTIFY.
Return nil outside of comments, so that `fill-paragraph' handles it."
  (interactive)
  (let ((ppss (syntax-ppss)))
    (when (nth 4 ppss)
      (let ((com-beg (nth 8 ppss)))
        (if (eq (char-after com-beg) ?/)
            ;; Block comment: fill the paragraph within the comment.
            (let* ((com-end (save-excursion
                              (goto-char com-beg)
                              (forward-comment 1)
                              (point)))
                   (par-beg (save-excursion
                              (if (re-search-backward "^[[:blank:]]*$" com-beg t)
                                  (line-beginning-position 2)
                                com-beg)))
                   (par-end (save-excursion
                              (if (re-search-forward "^[[:blank:]]*$" com-end t)
                                  (line-beginning-position)
                                com-end)))
                   (fill-prefix nil))
              (save-restriction
                (narrow-to-region par-beg par-end)
                (fill-region (point-min) (point-max) justify))
              t)
          (let ((comment-start "-- ") (comment-end ""))
            (fill-comment-paragraph justify)))))))

;;;; Navigation:

(defun nael--skip-doc-comment-backward ()
  "Move back over attribute lines and a doc comment preceding point."
  (beginning-of-line)
  (while (save-excursion
           (and (zerop (forward-line -1))
                (looking-at-p "@\\[")))
    (forward-line -1))
  (let ((pos (point)))
    (forward-comment -1)
    (if (looking-at-p "/--")
        (beginning-of-line)
      (goto-char pos))))

(defun nael-beginning-of-defun (&optional arg)
  "Move backward to the beginning of a declaration.
With ARG, do it that many times; negative ARG means move forward.
For `beginning-of-defun-function'."
  (let ((arg (or arg 1))
        (found t))
    (while (and found (> arg 0))
      (setq found nil)
      ;; When at the start of a doc comment, skip it.
      (when (looking-at-p "/--") (forward-char -1))
      (while (and (not found)
                  (re-search-backward nael--declaration-start-rx nil t))
        (unless (nth 8 (syntax-ppss))
          (setq found t)))
      (when found (nael--skip-doc-comment-backward))
      (setq arg (1- arg)))
    (when (< arg 0)
      (while (and found (< arg 0))
        (setq found nil)
        (end-of-line)
        (while (and (not found)
                    (re-search-forward nael--declaration-start-rx nil t))
          (unless (nth 8 (syntax-ppss))
            (setq found t)))
        (setq arg (1+ arg)))
      (when found (nael--skip-doc-comment-backward)))
    found))

(defconst nael--command-start-rx
  (concat "^\\(?:" nael--toplevel-rx "\\)")
  "Regexp matching the start of any top-level command.")

(defun nael-end-of-defun ()
  "Move to the end of the declaration at point.
For `end-of-defun-function'."
  ;; Skip the declaration's own doc comment and attributes.
  (when (looking-at-p "[[:space:]]*\\(?:/--\\|@\\[\\)")
    (re-search-forward nael--declaration-start-rx nil t))
  (end-of-line)
  (let (found)
    (while (and (not found)
                (re-search-forward nael--command-start-rx nil t))
      (unless (nth 8 (save-excursion (syntax-ppss (match-beginning 0))))
        (setq found t)))
    (if (not found)
        (goto-char (point-max))
      (beginning-of-line)
      (nael--skip-doc-comment-backward))
    (skip-chars-backward " \t\n")))

(defun nael-current-defun-name ()
  "Return the name of the declaration at point.
For `add-log-current-defun-function'."
  (save-excursion
    (end-of-line)
    (when (nael-beginning-of-defun)
      (when (re-search-forward nael--declaration-start-rx nil t)
        (skip-chars-forward " \t")
        (when (looking-at nael--name-rx)
          (match-string-no-properties 0))))))

(defun nael--imenu-rx (keywords)
  "Return an Imenu regexp for declarations introduced by KEYWORDS."
  (concat "^" nael--modifiers-rx (nael--symbols-rx keywords)
          "[ \t]+\\(" nael--name-rx "\\)"))

(defvar nael-imenu-generic-expression
  `(("Namespaces" ,(concat "^" (nael--symbols-rx '("namespace"))
                           "[ \t]+\\(" nael--name-rx "\\)")
     1)
    ("Types" ,(nael--imenu-rx nael-type-declaration-keywords) 1)
    ("Instances" ,(nael--imenu-rx '("instance")) 1)
    ("Theorems" ,(nael--imenu-rx '("theorem" "lemma")) 1)
    (nil ,(nael--imenu-rx '("def" "abbrev" "opaque" "axiom" "irreducible_def"))
         1))
  "Value of `imenu-generic-expression' in `nael-mode'.
When Eglot manages the buffer, it replaces this by the server's
document symbols.")

(defun nael-outline-level ()
  "Return the outline level of the heading at point."
  (if (looking-at-p (rx (zero-or-more space) (or "namespace" "section" "/-!")))
      1
    2))

;;;; Projects and Lake:

(defcustom nael-lake-program "lake"
  "Name or path of the Lake executable."
  :type 'string
  :group 'nael)

(defcustom nael-lean-program "lean"
  "Name or path of the Lean executable."
  :type 'string
  :group 'nael)

(defun nael-project-root (&optional dir)
  "Return the root directory of the Lean project containing DIR.
That is the outermost directory that contains a `lean-toolchain' file.
Being outermost matters for dependencies in `.lake/packages', which are
built by, and must be served from, the enclosing project.  Return nil
if there is no such directory.  DIR defaults to `default-directory'."
  (let ((dir (expand-file-name (or dir default-directory)))
        root)
    (while-let ((found (locate-dominating-file dir "lean-toolchain")))
      (setq root found
            dir (file-name-directory (directory-file-name found))))
    root))

(defun nael-project-find (dir)
  "Find the Lean project containing DIR, for `project-find-functions'.
Return a VC project rooted at the Lean project root when possible, so
that `project-find-file' and friends stay fast, or a transient project."
  (when-let* ((root (nael-project-root dir)))
    (let ((vc (project-try-vc root)))
      (cond ((null vc) (cons 'transient root))
            ((file-equal-p (project-root vc) root) vc)
            ;; The Lean project lives in a subdirectory of a VC
            ;; repository: keep the VC backend but use the Lean root.
            ((and (eq (car-safe vc) 'vc) (symbolp (nth 1 vc)))
             (list 'vc (nth 1 vc) root))
            (t (cons 'transient root))))))

(defun nael--project-root-or-error ()
  "Return the current Lean project root or signal an error."
  (or (nael-project-root)
      (user-error "Not inside a Lean project (no lean-toolchain found)")))

;;;; Compilation errors:

(defconst nael-compilation-error-regexp-alist-alist
  `((lake
     ,(rx line-start
          (or (group-n 4 "warning") (group-n 5 "info") "error")
          ": " (group-n 1 (+ (not (any ":\n"))) ".lean")
          ":" (group-n 2 (+ digit)) ":" (group-n 3 (+ digit)) ":")
     1 2 3 (4 . 5))
    (lean
     ,(rx line-start
          (group-n 1 (+ (not (any ": \n"))) ".lean")
          ":" (group-n 2 (+ digit)) ":" (group-n 3 (+ digit)) ": "
          (or (group-n 4 "warning") (group-n 5 "info") "error")
          (? "(" (* (not (any ")\n"))) ")")
          ":")
     1 2 3 (4 . 5)))
  "Compilation error regexps for the output of `lake build' and `lean'.
Lake prints \"error: FILE:LINE:COL: message\", and Lean prints
\"FILE:LINE:COL: error(name): message\".  Columns are counted from 0,
see `compilation-first-column' in `nael-mode'.")

(defvar compilation-error-regexp-alist-alist)
(defvar compilation-error-regexp-alist)
(defvar compilation-first-column)
(defvar compilation-error-screen-columns)

(with-eval-after-load 'compile
  (dolist (entry nael-compilation-error-regexp-alist-alist)
    (setf (alist-get (car entry) compilation-error-regexp-alist-alist)
          (cdr entry))
    ;; First, since the first match wins: generic rules such as `gnu'
    ;; take every line of Lake for an error.
    (setq compilation-error-regexp-alist
          (cons (car entry) (delq (car entry) compilation-error-regexp-alist)))))

(defun nael-lake-build (&optional edit)
  "Build the current Lean project with `lake build'.
With prefix argument EDIT, edit the command before running it."
  (interactive "P")
  (let* ((default-directory (nael--project-root-or-error))
         (command (concat nael-lake-program " build")))
    (compile (if edit (compilation-read-command command) command))))

(defun nael-compile-file (&optional edit)
  "Elaborate the current file with Lean, in the project's environment.
The output includes the results of #eval, #check and other commands.
With prefix argument EDIT, edit the command before running it."
  (interactive "P")
  (unless buffer-file-name
    (user-error "Buffer is not visiting a file"))
  (when (buffer-modified-p) (save-buffer))
  (let* ((root (nael-project-root))
         (default-directory (or root default-directory))
         (file (shell-quote-argument
                (if root
                    (file-relative-name buffer-file-name root)
                  buffer-file-name)))
         (command (if (and root (or (file-exists-p "lakefile.lean")
                                    (file-exists-p "lakefile.toml")))
                      (format "%s env %s %s" nael-lake-program
                              nael-lean-program file)
                    (format "%s %s" nael-lean-program file))))
    (compile (if edit (compilation-read-command command) command))))

;;;; Eglot preparation:

;; Avoid loading `eglot' until the user starts it.  When it is loaded,
;; `nael-eglot' registers the server program.

(defcustom nael-prepare-eglot t
  "Whether `eglot' should be prepared for `nael-mode'."
  :type 'boolean
  :group 'nael)

(defun nael-prepare-eglot ()
  "Prepare `eglot' for `nael-mode'."
  (when nael-prepare-eglot
    (add-hook 'eglot-managed-mode-hook
              #'nael-eglot-configure-when-managed nil 'local)))

;;;; Mode:

(defcustom nael-mode-hook nil
  "Hook run when entering `nael-mode'."
  :options '(eglot-ensure imenu-add-menubar-index outline-minor-mode)
  :type 'hook
  :group 'nael)

(defcustom nael-input-method t
  "Whether to activate the Lean input method in `nael-mode' buffers.
The input method converts \\-prefixed abbreviations such as \\a or
\\forall into Unicode characters as you type."
  :type 'boolean
  :group 'nael)

(defun nael-restart-file ()
  "Restart the Lean server's worker for the current file.
This rebuilds and reloads the file's imports.  Requires Eglot."
  (interactive)
  (require 'nael-eglot)
  (nael-eglot-restart-file))

(defun nael-describe-input-at-point (&optional insert)
  "Show how to type the character at point with the Lean input method.
With a prefix argument INSERT, insert a symbol chosen by name instead,
see `nael-input-insert'."
  (interactive "P")
  (require 'nael-input)
  (call-interactively (if insert #'nael-input-insert #'nael-input-describe-at-point)))

;; Commands of other Nael libraries, loaded on first use:
(autoload 'nael-infoview "nael-infoview"
  "Toggle the Lean infoview, which shows goals and messages at point." t)
;; At compile time too, so that the compiler knows them for the keymap.
(eval-and-compile
  (dolist (command '(nael-infoview-history-back nael-infoview-history-forward
                     nael-infoview-history-choose nael-infoview-refresh
                     nael-infoview-pin nael-infoview-toggle-instances
                     nael-infoview-toggle-types nael-infoview-toggle-inaccessible
                     nael-infoview-toggle-let-values nael-infoview-clear-filters
                     nael-infoview-browse-docs nael-infoview-loogle
                     nael-insert-case-skeleton))
    (autoload command "nael-infoview" nil t)))

(defvar-keymap nael-goals-map
  :doc "Keymap for the infoview's goal commands, from a Lean buffer.
They show the infoview if it is hidden."
  "l" #'nael-infoview-history-back
  "r" #'nael-infoview-history-forward
  "h" #'nael-infoview-history-choose
  "g" #'nael-infoview-refresh
  "n" #'nael-step-forward
  "p" #'nael-step-backward
  "<" #'nael-step-first
  ">" #'nael-step-last
  "P" #'nael-infoview-pin
  "o" #'nael-infoview-browse-docs
  "s" #'nael-infoview-loogle
  "c" #'nael-insert-case-skeleton
  "f i" #'nael-infoview-toggle-instances
  "f t" #'nael-infoview-toggle-types
  "f a" #'nael-infoview-toggle-inaccessible
  "f l" #'nael-infoview-toggle-let-values
  "f c" #'nael-infoview-clear-filters)
(autoload 'nael-eval "nael-commands"
  "Evaluate an expression with #eval in the context of point." t)
(autoload 'nael-check "nael-commands"
  "Show the type of an expression with #check in the context of point." t)
(autoload 'nael-reduce "nael-commands"
  "Reduce an expression with #reduce in the context of point." t)
(autoload 'nael-print-axioms "nael-commands"
  "Show the axioms that a declaration depends on." t)
(autoload 'nael-run-command "nael-commands"
  "Run a hash command in the context of point." t)
(autoload 'nael-toggle-inline-messages "nael-commands"
  "Toggle the display of inline messages in the current buffer." t)
(autoload 'nael-apply-suggestion "nael-commands"
  "Apply a suggestion of the server, such as one of \"Try this\"." t)
(autoload 'nael-apply-all-suggestions "nael-commands"
  "Apply every \"Try this\" suggestion in the buffer." t)
(autoload 'nael-browse-docs "nael-commands"
  "Open the online documentation of the declaration at point." t)
(autoload 'nael-list-problems "nael-problems"
  "List the sorries and errors of the current Lean project." t)
(autoload 'nael-step-forward "nael-step"
  "Move to the end of the next tactic." t)
(autoload 'nael-step-backward "nael-step"
  "Move to the end of the previous tactic." t)
(autoload 'nael-step-first "nael-step"
  "Move to the start of the current proof." t)
(autoload 'nael-step-last "nael-step"
  "Move to the end of the last tactic of the current proof." t)
(autoload 'nael-add-import "nael-commands"
  "Import the module that declares the unknown identifier at point." t)
(autoload 'nael-add-all-imports "nael-commands"
  "Import the modules of all unambiguous unknown identifiers." t)
(autoload 'nael-lake "nael-lake"
  "Menu of Lake commands for the current Lean project." t)
(dolist (command '(nael-lake-build-target nael-lake-clean nael-lake-exe
                   nael-lake-update nael-lake-cache-get nael-lake-test
                   nael-lake-lint nael-lake-shake nael-lake-restart-server))
  (autoload command "nael-lake" nil t))
(autoload 'nael-update-all-guard-msgs "nael-commands"
  "Update the doc comments of all failing #guard_msgs in the buffer." t)
(autoload 'nael-loogle "nael-loogle"
  "Search Lean declarations with Loogle." t)
(autoload 'nael-loogle-insert "nael-loogle"
  "Search Loogle and insert the name of the chosen declaration." t)
(autoload 'nael-input-insert "nael-input"
  "Insert a Lean symbol chosen with completion." t)

(defvar-keymap nael-mode-map
  :doc "Keymap for `nael-mode'.
With a prefix argument, several of these commands act by name or on
the whole buffer: \\[universal-argument] \\[nael-browse-docs] reads a declaration or tactic,
\\[universal-argument] \\[nael-add-import] a declaration to import, \\[universal-argument] \\[nael-loogle] inserts a name
found by Loogle, \\[universal-argument] \\[nael-describe-input-at-point] inserts a symbol by name, and
\\[universal-argument] \\[nael-apply-suggestion] applies all suggestions of the buffer."
  "<remap> <display-local-help>" #'eldoc-doc-buffer
  "TAB" #'nael-indent-inwards
  "<backtab>" #'nael-dedent-line
  ;; Server and project.
  "C-c C-e" #'eglot
  "C-c C-d" #'nael-restart-file
  "C-c C-c" #'nael-lake-build
  "C-c C-b" #'nael-lake
  "C-c C-x" #'nael-compile-file
  "C-c C-w" #'nael-list-problems
  ;; Goals.
  "C-c C-i" #'nael-infoview
  "C-c C-n" #'nael-step-forward
  "C-c C-g" nael-goals-map
  ;; Hash commands.
  "C-c C-v" #'nael-eval
  "C-c C-t" #'nael-check
  "C-c C-p" #'nael-print-axioms
  ;; Changing code.
  "C-c C-s" #'nael-apply-suggestion
  "C-c C-m" #'nael-add-import
  "C-c C-a" (if (fboundp 'refactor) #'refactor 'eglot-code-actions)
  "C-c C-r" (if (fboundp 'refactor-rename) #'refactor-rename 'eglot-rename)
  ;; Finding things.
  "C-c C-o" #'nael-browse-docs
  "C-c C-l" #'nael-loogle
  "C-c C-j" 'eglot-show-call-hierarchy
  "C-c C-k" #'nael-describe-input-at-point)

(easy-menu-define nael-mode-menu nael-mode-map
  "Menu for `nael-mode'."
  '("Lean"
    ["Start language server" eglot]
    ["Restart file (reload imports)" nael-restart-file]
    "---"
    ["List sorries and errors" nael-list-problems]
    ["Next tactic step" nael-step-forward]
    ["Previous tactic step" nael-step-backward]
    ["Start of proof" nael-step-first]
    ["End of proof" nael-step-last]
    "---"
    ["Code actions" (call-interactively (keymap-lookup nael-mode-map "C-c C-a"))]
    ["Rename symbol" (call-interactively (keymap-lookup nael-mode-map "C-c C-r"))]
    "---"
    ["Toggle infoview" nael-infoview]
    ["Evaluate expression (#eval)" nael-eval]
    ["Type of expression (#check)" nael-check]
    ["Reduce expression (#reduce)" nael-reduce]
    ["Axioms of declaration" nael-print-axioms]
    ["Run hash command" nael-run-command]
    ["Apply suggestion (Try this)" nael-apply-suggestion]
    ["Apply all suggestions in buffer" nael-apply-all-suggestions]
    ["Update all failing #guard_msgs" nael-update-all-guard-msgs]
    ["Import module of unknown identifier" nael-add-import]
    ["Import modules of all unknown identifiers" nael-add-all-imports]
    ["Search declarations (Loogle)" nael-loogle]
    ["Documentation of declaration" nael-browse-docs]
    ["Uses and dependencies (call hierarchy)" eglot-show-call-hierarchy
     :active (fboundp 'eglot-show-call-hierarchy)]
    ["Insert declaration found by Loogle" nael-loogle-insert]
    ["Toggle inline messages" nael-toggle-inline-messages]
    "---"
    ["Elaborate file with Lean" nael-compile-file]
    ["Build project (lake build)" nael-lake-build]
    ["Lake commands…" nael-lake]
    ["Update dependencies (lake update)" nael-lake-update]
    ["Get Mathlib cache" nael-lake-cache-get]
    ["Restart Lean server" nael-lake-restart-server]
    "---"
    ["Show goals and docs" eldoc-doc-buffer]
    ["Describe input of char at point" nael-describe-input-at-point]
    ["Insert symbol by name" nael-input-insert]
    ["Toggle input method" toggle-input-method]
    "---"
    ["Customize Nael" (customize-group 'nael)]))

;;;###autoload
(define-derived-mode nael-mode prog-mode "Lean"
  "Major mode for Lean 4.

\\{nael-mode-map}"
  :group 'nael
  ;; Syntax:
  (setq-local syntax-propertize-function nael--syntax-propertize-function)
  ;; Font-lock:
  (setq-local font-lock-defaults nael-font-lock-defaults)
  ;; Comments:
  (setq-local comment-start (if nael-comment-use-block "/- " "-- "))
  (setq-local comment-end (if nael-comment-use-block " -/" ""))
  (setq-local comment-start-skip "\\(?:--\\|/-[-!]?\\)[[:space:]]*")
  (setq-local comment-end-skip "[[:space:]]*\\(?:-/\\|\\s>\\)")
  (setq-local comment-padding 1)
  (setq-local comment-use-syntax t)
  (setq-local comment-quote-nested nil)
  (setq-local comment-style (if nael-comment-use-block 'multi-line 'indent))
  (setq-local parse-sexp-ignore-comments t)
  ;; Paragraphs and filling:
  (setq-local paragraph-start "[[:blank:]]*$")
  (setq-local paragraph-separate "[[:blank:]]*$")
  (setq-local fill-paragraph-function #'nael-fill-paragraph)
  ;; Indentation:
  (setq-local indent-tabs-mode nil)
  (setq-local indent-line-function #'nael-indent-line)
  (setq-local indent-region-function #'nael-indent-region)
  ;; RET does not reindent the line it leaves, which may be ambiguous.
  (setq-local electric-indent-inhibit t)
  (add-hook 'post-self-insert-hook #'nael--electric-reindent nil t)
  (add-hook 'pre-command-hook #'nael--note-command-tick nil t)
  ;; Navigation:
  (setq-local beginning-of-defun-function #'nael-beginning-of-defun)
  (setq-local end-of-defun-function #'nael-end-of-defun)
  (setq-local add-log-current-defun-function #'nael-current-defun-name)
  (setq-local imenu-generic-expression nael-imenu-generic-expression)
  (setq-local outline-regexp
              (concat "\\(?:" nael--modifiers-rx
                      (nael--symbols-rx (append '("namespace" "section")
                                                nael-declaration-keywords))
                      "\\|/-!\\)"))
  (setq-local outline-level #'nael-outline-level)
  ;; Projects and compilation:
  (add-hook 'project-find-functions #'nael-project-find nil t)
  (setq-local compile-command (concat nael-lake-program " build"))
  ;; Lean counts columns of messages from 0, in characters.
  (setq-local compilation-first-column 0)
  (setq-local compilation-error-screen-columns nil)
  ;; Errors:
  (setq-local next-error-function #'flymake-goto-next-error)
  ;; Unicode input:
  (require 'nael-input)
  (when nael-input-method
    (activate-input-method nael-input-method-name))
  (add-hook 'completion-at-point-functions #'nael-input-capf 90 t)
  ;; Mouse hover tooltips:
  (require 'nael-hover)
  (setq-local nael-hover-function #'nael-hover-lean)
  (when nael-hover-tooltips
    (nael-hover-mode 1))
  ;; Language server:
  (nael-prepare-eglot))

;; Lean language specification requires UTF-8 encoding.
;;;###autoload
(modify-coding-system-alist 'file "\\.lean\\'" 'utf-8)

;;;; Association:

;;;###autoload
(add-to-list 'auto-mode-alist (cons "\\.lean\\'" 'nael-mode))

;;;###autoload
(with-eval-after-load 'project
  (add-to-list 'project-vc-extra-root-markers "lakefile.lean")
  (add-to-list 'project-vc-extra-root-markers "lakefile.toml"))

(defvar org-src-lang-modes)

;;;###autoload
(with-eval-after-load 'org-src
  (add-to-list 'org-src-lang-modes (cons "lean" 'nael))
  (add-to-list 'org-src-lang-modes (cons "lean4" 'nael)))

(defvar markdown-code-lang-modes)

;;;###autoload
(with-eval-after-load 'markdown-mode
  (add-to-list 'markdown-code-lang-modes (cons "lean" 'nael-mode))
  (add-to-list 'markdown-code-lang-modes (cons "lean4" 'nael-mode)))

(provide 'nael)

;; Only after `provide', because these files require `nael'.
(with-eval-after-load 'eglot
  (require 'nael-eglot)
  (require 'nael-commands)
  (require 'nael-lake))

(with-eval-after-load 'tempel
  (require 'nael-tempel))

;;; nael.el ends here
