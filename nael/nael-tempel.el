;;; nael-tempel.el --- Tempel templates for Nael  -*- lexical-binding: t; -*-

;; Copyright © 2026 Mekeor Melire

;; SPDX-License-Identifier: GPL-3.0-only

;; This is licensed under GNU General Public License (version 3 only),
;; see LICENSE.GPL3.

;;; Commentary:

;; Templates for common Lean constructs, for the Tempel package
;; (https://github.com/minad/tempel).  They are offered in `nael-mode'
;; buffers by `tempel-complete', `tempel-expand' and `tempel-insert'.
;;
;; `nael-mode' loads this file once Tempel is loaded.  To disable these
;; templates, set `nael-tempel-templates' to nil.  To add your own, use
;; Tempel's usual template file with a `nael-mode' section; both are
;; offered.

;;; Code:

(require 'nael)

(defvar tempel-template-sources)

(defgroup nael-tempel nil
  "Tempel templates for `nael-mode'."
  :group 'nael
  :prefix "nael-tempel-")

(defcustom nael-tempel-templates
  '(;; Declarations:
    (thm "theorem " (p "name") " " p " : " p " := by" n> q)
    (lem "lemma " (p "name") " " p " : " p " := by" n> q)
    (def "def " (p "name") " " p " : " p " :=" n> q)
    (defm "def " (p "name") " : " p n "| " > p " => " p n "| " > p " => " q)
    (abbr "abbrev " (p "Name") " : " p " := " q)
    (ex "example : " p " := by" n> q)
    (str "structure " (p "Name") " where" n> p " : " p n> q)
    (cls "class " (p "Name") " " p " where" n> p " : " q)
    (ind "inductive " (p "Name") " where" n "| " > p n "| " > q)
    (inst "instance : " p " where" n> q)
    (der "deriving " (p "Repr") q)
    (main "def main : IO Unit := do" n> q)
    (doc "/-- " p " -/" n q)
    (mdoc "/-!" n "# " p n n p n "-/" n q)

    ;; Scopes:
    (ns "namespace " (p "Name" name) n n q n n "end " (s name))
    (sec "section" n n q n n "end")
    (secn "section " (p "Name" name) n n q n n "end " (s name))
    (mut "mutual" n n q n n "end")
    (var "variable " q)
    (open "open " p " in" n q)
    (opt "set_option " (p "maxHeartbeats 400000") " in" n q)

    ;; Terms:
    (fun "fun " p " => " q)
    (match "match " p " with" n "| " > p " => " p n "| " > p " => " q)
    (ite "if " p " then" n> p n "else" > n> q)
    (let "let " p " := " p n> q)
    (do "do" n> q)
    (anon "⟨" p ", " p "⟩" q)

    ;; Tactics:
    (by "by" n> q)
    (have "have " (p "h") " : " p " := by" n> q)
    (haves "have " (p "h") " : " p " := " q)
    (show "show " p " from " q)
    (suff "suffices " (p "h") " : " p " by" n> q)
    (calc "calc " p " := by " p n "_ = " > p " := by " p n "_ = " > p " := by " q)
    (induct "induction " p " with" n "| zero => " > p
            n "| succ " > (p "n") " " (p "ih") " => " q)
    (cases "cases " p " with" n "| " > p " => " p n "| " > p " => " q)
    (rcases "rcases " p " with ⟨" p "⟩" q)
    (obt "obtain ⟨" p "⟩ := " q)
    (constr "constructor" n "· " > p n "· " > q)
    (conv "conv => " p q)
    (simp "simp only [" p "]" q)
    (rw "rw [" p "]" q)
    (term "termination_by " q)
    (decr "decreasing_by " q)

    ;; Commands:
    (check "#check " q)
    (eval "#eval " q)
    (print "#print " q)
    (axioms "#print axioms " q)
    (reduce "#reduce " q)
    (synth "#synth " q)
    (guard "/-- info: " p " -/" n "#guard_msgs in" n q))
  "Tempel templates for `nael-mode'.
See the documentation of Tempel for the template syntax.  Set to nil to
offer no built-in templates."
  :type '(repeat sexp)
  :group 'nael-tempel)

(defun nael-tempel-templates ()
  "Return `nael-tempel-templates' in `nael-mode' buffers.
For `tempel-template-sources'."
  (when (derived-mode-p 'nael-mode)
    nael-tempel-templates))

(with-eval-after-load 'tempel
  (add-to-list 'tempel-template-sources #'nael-tempel-templates t))

(defun nael-tempel--expand-first ()
  "Try `tempel-expand' before Eglot's completion in `nael-mode' buffers.
Eglot adds its completion function in front of the others, so that
TAB after a template's name would offer the server's completions
instead of expanding it.  `tempel-expand' only applies to exact names
of templates, so it can go first.  Only if it is used at all, i.e. in
the buffer's `completion-at-point-functions'.  For
`eglot-managed-mode-hook'."
  (when (and (derived-mode-p 'nael-mode)
             (local-variable-p 'completion-at-point-functions)
             (memq 'tempel-expand completion-at-point-functions))
    (setq-local completion-at-point-functions
                (cons 'tempel-expand
                      (remq 'tempel-expand completion-at-point-functions)))))

(add-hook 'eglot-managed-mode-hook #'nael-tempel--expand-first)

(provide 'nael-tempel)

;;; nael-tempel.el ends here
