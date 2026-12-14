;;; nael-step.el --- Step through tactic proofs in Nael  -*- lexical-binding: t; -*-

;; Copyright © 2026 Mekeor Melire

;; SPDX-License-Identifier: GPL-3.0-only

;; This is licensed under GNU General Public License (version 3 only),
;; see LICENSE.GPL3.

;;; Commentary:

;; Replay a tactic proof step by step: `nael-step-forward' (C-c C-n in
;; `nael-mode') moves point to the end of the next tactic, where the
;; infoview shows the goals after it, what it changed and which goals it
;; solved.  Afterwards, `n' and `p' step on forward and backward, and `<'
;; and `>' go to the start and end of the proof, until another key is
;; typed.  Stepping continues into the proofs of the following or
;; preceding declarations.
;;
;; Steps are found from the layout of the proof, like Lean reads it: a
;; step is a line that belongs to a tactic block, that is, whose parent
;; line (the closest line above it that is indented less) ends with `by',
;; is a focusing dot `·', or is a step ending with `=>' or `with'.  A line
;; that contains `by' is a step too, which covers `:= by simp' and the
;; position before the first tactic.  Deeper lines that are not steps
;; continue the step above them, like the arguments of a long `rw'.
;;
;; Within a step, stepping also stops after each lemma of `rw', `simp'
;; and similar tactics, right after the comma that follows it, as long
;; as `nael-step-lemmas' is non-nil: the infoview shows the goals after
;; that lemma, Lean's own for `rw' and those of `nael-simp-steps' for
;; `simp'.

;;; Code:

(require 'nael)

(declare-function nael-infoview "nael-infoview" ())
(declare-function nael-infoview--visible-p "nael-infoview" ())
(declare-function eglot-managed-p "eglot" ())
(declare-function nael-simp-steps-arguments "nael-simp-steps" (start name-end name))

(defgroup nael-step nil
  "Stepping through tactic proofs in `nael-mode'."
  :group 'nael
  :prefix "nael-step-")

(defcustom nael-step-lemmas t
  "Whether stepping also stops after each lemma of `rw' and `simp'.
That is right after the comma that follows each lemma but the last of
their list, where the infoview shows the goals after that lemma: for
`simp', as worked out by `nael-simp-steps'."
  :type 'boolean
  :group 'nael-step)

(defcustom nael-step-show-infoview t
  "Whether stepping displays the infoview if it is not displayed yet."
  :type 'boolean
  :group 'nael-step)

;;;; Lines:

(defconst nael-step--by-rx "\\_<\\(?:by\\|decreasing_by\\)\\_>"
  "Regexp for a keyword that starts a tactic block.")

(defun nael-step--code-line-p ()
  "Return non-nil if the current line contains code, not only a comment."
  (save-excursion
    (back-to-indentation)
    (and (not (eolp))
         (not (looking-at-p "--\\|/-"))
         (not (nth 8 (syntax-ppss))))))

(defun nael-step--code-end ()
  "Return the end of the code on the current line, before a comment."
  (save-excursion
    (let ((eol (line-end-position))
          (end nil))
      (beginning-of-line)
      (while (and (not end) (search-forward "--" eol t))
        (unless (nth 3 (syntax-ppss (match-beginning 0)))
          (setq end (match-beginning 0))))
      (goto-char (or end eol))
      (skip-chars-backward " \t")
      (point))))

(defun nael-step--code-text ()
  "Return the code of the current line, without indentation and comment."
  (save-excursion
    (back-to-indentation)
    (buffer-substring-no-properties (point) (max (point) (nael-step--code-end)))))

(defun nael-step--has-by-p ()
  "Return non-nil if the current line contains `by' outside comments."
  (save-excursion
    (let ((end (nael-step--code-end))
          (found nil))
      (beginning-of-line)
      (while (and (not found) (re-search-forward nael-step--by-rx end t))
        (unless (nth 8 (syntax-ppss (match-beginning 0)))
          (setq found t)))
      found)))

(defun nael-step--parent ()
  "Return the start of the parent of the current line, or nil.
That is the closest code line above it that is indented less."
  (let ((indentation (current-indentation)))
    (save-excursion
      (catch 'found
        (while (zerop (forward-line -1))
          (when (and (nael-step--code-line-p)
                     (< (current-indentation) indentation))
            (throw 'found (point))))
        nil))))

(defun nael-step--opens-block-p ()
  "Return non-nil if the current line opens a tactic block below it."
  (let ((text (nael-step--code-text))
        (case-fold-search nil))
    (or (string-match-p (concat nael-step--by-rx "\\'") text)
        (string-match-p "\\`[·.][ \t]" text)
        (and (string-match-p "\\(?:=>\\|\\_<with\\)\\'" text)
             (nael-step--step-p)))))

(defun nael-step--step-p ()
  "Return non-nil if the current line is a tactic step."
  (and (nael-step--code-line-p)
       (or (nael-step--has-by-p)
           (when-let* ((parent (nael-step--parent)))
             (save-excursion
               (goto-char parent)
               (nael-step--opens-block-p))))))

(defun nael-step--end ()
  "Return the end of the step on the current line.
The step includes the deeper lines below it that are not steps."
  (let ((indentation (current-indentation))
        (end (nael-step--code-end)))
    (save-excursion
      (while (and (zerop (forward-line 1))
                  (not (eobp))
                  (or (not (nael-step--code-line-p))
                      (and (> (current-indentation) indentation)
                           (not (nael-step--step-p)))))
        (when (nael-step--code-line-p)
          (setq end (nael-step--code-end)))))
    end))

(defconst nael-step--lemma-tactic-rx
  (rx symbol-start
      (group (or "rw" "rewrite" "rwa" "erw" "nth_rw" "nth_rewrite" "simp_rw"
                 "simp" "dsimp" "simp_all"))
      symbol-end (not (any "?" "!" "_")))
  "Regexp for a tactic whose lemmas are steps, with its name in group 1.")

(defun nael-step--lemma-positions (beg end)
  "Return the positions after the lemmas of tactics between BEG and END.
That is right after the comma that follows each lemma but the last, in
the lists of the tactics of `nael-step--lemma-tactic-rx'."
  (require 'nael-simp-steps)
  (save-excursion
    (goto-char beg)
    (let (positions)
      (while (re-search-forward nael-step--lemma-tactic-rx end t)
        (let ((start (match-beginning 1))
              (name-end (match-end 1))
              (name (match-string-no-properties 1)))
          (unless (nth 8 (syntax-ppss start))
            (let ((elements (plist-get (nael-simp-steps-arguments start name-end name)
                                       :elements)))
              (dolist (e (butlast elements))
                (save-excursion
                  (goto-char (cdr e))
                  (skip-chars-forward " \t\n")
                  (when (eql (char-after) ?,)
                    (push (1+ (point)) positions))))))
          (goto-char name-end)))
      (nreverse positions))))

(defun nael-step-positions (beg end)
  "Return the ends of the steps that start between BEG and END, in order.
With `nael-step-lemmas', also the positions after their lemmas."
  (save-excursion
    (save-restriction
      (widen)
      (goto-char beg)
      (beginning-of-line)
      (let (positions)
        (while (and (< (point) end) (not (eobp)))
          (when (nael-step--step-p)
            (let ((step-end (nael-step--end)))
              (when nael-step-lemmas
                (dolist (p (nael-step--lemma-positions (point) step-end))
                  (push p positions)))
              (push step-end positions)))
          (forward-line 1))
        (sort (delete-dups (nreverse positions)) #'<)))))

;;;; Declarations:

(defun nael-step--declaration-bounds (pos)
  "Return (BEG . END) of the declaration at or after POS."
  (save-excursion
    (goto-char pos)
    (end-of-line)
    (let ((beg (if (nael-beginning-of-defun) (point) (point-min))))
      (goto-char beg)
      (nael-end-of-defun)
      (cons beg (max (point) (min (point-max) (1+ beg)))))))

(defun nael-step--proof-steps (pos)
  "Return the steps of the declaration at POS."
  (pcase-let ((`(,beg . ,end) (nael-step--declaration-bounds pos)))
    (nael-step-positions beg end)))

(defun nael-step--next (pos)
  "Return the end of the first step after POS, or nil."
  (save-excursion
    (let ((beg (car (nael-step--declaration-bounds pos)))
          found)
      (while (and (not found) beg (< beg (point-max)))
        (let ((end (cdr (nael-step--declaration-bounds beg))))
          (setq found (seq-find (lambda (p) (> p pos))
                                (nael-step-positions beg end)))
          ;; The next declaration.
          (goto-char (max end (1+ beg)))
          (setq beg (and (not found)
                         (not (eobp))
                         (progn (end-of-line)
                                (nael-beginning-of-defun -1))
                         (point)))))
      found)))

(defun nael-step--previous (pos)
  "Return the end of the last step before POS, or nil."
  (save-excursion
    (let ((limit pos)
          (beg (car (nael-step--declaration-bounds pos)))
          found)
      (while (and (not found) beg)
        (setq found (car (last (seq-filter (lambda (p) (< p pos))
                                           (nael-step-positions beg limit)))))
        (goto-char beg)
        (setq limit beg
              beg (and (not found) (not (bobp))
                       (nael-beginning-of-defun)
                       (point))))
      found)))

;;;; Commands:

(defvar-keymap nael-step-repeat-map
  :doc "Keymap for stepping on after a stepping command."
  "n" #'nael-step-forward
  "p" #'nael-step-backward
  "<" #'nael-step-first
  ">" #'nael-step-last)

(defvar nael-step--repeat t
  "Whether stepping commands keep the stepping keys active afterwards.
The infoview binds this to nil, as its own keys step already.")

(defun nael-step--go (pos)
  "Move to the step at POS and keep the stepping keys active."
  (unless pos (user-error "No more tactic steps"))
  (push-mark nil t)
  (goto-char pos)
  (when (and nael-step-show-infoview
             (fboundp 'eglot-managed-p) (eglot-managed-p))
    (require 'nael-infoview)
    (unless (nael-infoview--visible-p)
      (nael-infoview)))
  (when nael-step--repeat
    (unless (memq last-command '(nael-step-forward nael-step-backward
                                 nael-step-first nael-step-last))
      (message "%s"
               (substitute-command-keys
                "\\<nael-step-repeat-map>Step on with \\[nael-step-forward] and \\[nael-step-backward], go to the start or end of the proof with \\[nael-step-first] and \\[nael-step-last]")))
    (set-transient-map nael-step-repeat-map t)))

;;;###autoload
(defun nael-step-forward (&optional n)
  "Move to the end of the next tactic, or N tactics forward.
The infoview then shows the goals after that tactic."
  (interactive "p")
  (let ((pos (point)))
    (dotimes (_ (abs (or n 1)))
      (setq pos (if (< (or n 1) 0) (nael-step--previous pos) (nael-step--next pos)))
      (unless pos (user-error "No more tactic steps")))
    (nael-step--go pos)))

;;;###autoload
(defun nael-step-backward (&optional n)
  "Move to the end of the previous tactic, or N tactics backward."
  (interactive "p")
  (nael-step-forward (- (or n 1))))

;;;###autoload
(defun nael-step-first ()
  "Move to the start of the current proof, before its first tactic."
  (interactive)
  (nael-step--go (car (nael-step--proof-steps (point)))))

;;;###autoload
(defun nael-step-last ()
  "Move to the end of the last tactic of the current proof."
  (interactive)
  (nael-step--go (car (last (nael-step--proof-steps (point))))))

(provide 'nael-step)

;;; nael-step.el ends here
