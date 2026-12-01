;;; nael-input.el --- Lean input method for Nael  -*- lexical-binding: t; -*-

;; Copyright © 2026 Mekeor Melire

;; SPDX-License-Identifier: GPL-3.0-only

;; This is licensed under GNU General Public License (version 3 only),
;; see LICENSE.GPL3.

;;; Commentary:

;; This file defines the "Lean" Quail input method.  With it, typing
;; \a inserts α, \forall inserts ∀, \N inserts ℕ, and so on.  The
;; abbreviations are those of the official Lean extension for VS Code,
;; see `nael-input-data'.
;;
;; Some abbreviations insert a pair of delimiters, such as \<> which
;; inserts ⟨⟩.  For these, point is placed between the delimiters.
;;
;; `nael-mode' activates this input method by default, see the user
;; option `nael-input-method'.  Toggle it with C-\ as usual.
;;
;; Additionally, this file provides
;;
;; - `nael-input-describe-at-point', which tells how to type the
;;   character at point,
;; - `nael-input-insert', which lets you search all symbols by name
;;   using `completing-read', and
;; - `nael-input-capf', a completion-at-point function that completes
;;   \-abbreviations which are already in the buffer, e.g. when the
;;   input method is off.  With Corfu, the candidates are shown with
;;   their Unicode symbol.

;;; Code:

(require 'quail)
(require 'subr-x)
(require 'nael-input-data)

(defgroup nael-input nil
  "The Lean input method for `nael-mode'."
  :group 'nael
  :group 'leim
  :prefix "nael-input-")

(defconst nael-input-method-name "Lean"
  "Name of the Lean input method.")

(defun nael-input--set-and-setup (symbol value)
  "Set SYMBOL to VALUE and rebuild the input method, if already defined."
  (set-default symbol value)
  (when (fboundp 'nael-input-setup)
    (nael-input-setup)))

(defcustom nael-input-leader "\\"
  "String that starts an abbreviation."
  :type 'string
  :initialize #'custom-initialize-default
  :set #'nael-input--set-and-setup
  :group 'nael-input)

(defcustom nael-input-user-abbreviations nil
  "Additional abbreviations for the Lean input method.
Each element is a pair (ABBREVIATION . EXPANSION), where ABBREVIATION
is typed after `nael-input-leader'.  If EXPANSION contains \"$CURSOR\",
point is placed there after expansion.  These take precedence over the
built-in abbreviations in `nael-input-abbreviations'."
  :type '(alist :key-type (string :tag "Abbreviation")
                :value-type (string :tag "Expansion"))
  :initialize #'custom-initialize-default
  :set #'nael-input--set-and-setup
  :group 'nael-input)

(defun nael-input-abbreviations ()
  "Return the effective alist of abbreviations."
  (append nael-input-user-abbreviations nael-input-abbreviations))

;;;; Placing point inside delimiter pairs:

;; Quail can only insert strings.  To place point between ⟨ and ⟩
;; after \<>, the translation ends with a character from a Unicode
;; private use area, whose offset from `nael-input--cursor-base'
;; encodes how far point has to move back.  A `post-self-insert-hook'
;; removes that character and moves point.

(defconst nael-input--cursor-base #xF0000
  "First character used to encode cursor offsets in translations.")

(defconst nael-input--cursor-limit 64
  "Number of characters used to encode cursor offsets.")

(defun nael-input--expansion-parts (expansion)
  "Split EXPANSION at \"$CURSOR\" into (LEFT . RIGHT).
If it does not contain \"$CURSOR\", RIGHT is the empty string."
  (if (string-match (regexp-quote "$CURSOR") expansion)
      (cons (substring expansion 0 (match-beginning 0))
            (substring expansion (match-end 0)))
    (cons expansion "")))

(defun nael-input--translation (expansion)
  "Return the Quail translation string for EXPANSION."
  (pcase-let ((`(,left . ,right) (nael-input--expansion-parts expansion)))
    (if (string-empty-p right)
        left
      (concat left right
              (string (+ nael-input--cursor-base
                         (min (length right)
                              (1- nael-input--cursor-limit))))))))

(defun nael-input--post-self-insert ()
  "Remove a cursor marker before point and move point accordingly."
  (let ((c (char-before)))
    (when (and c
               (>= c nael-input--cursor-base)
               (< c (+ nael-input--cursor-base nael-input--cursor-limit)))
      (delete-char -1)
      (backward-char (- c nael-input--cursor-base)))))

(defun nael-input--activate ()
  "Set up the current buffer for the Lean input method."
  (when (equal current-input-method nael-input-method-name)
    (add-hook 'post-self-insert-hook #'nael-input--post-self-insert nil t)))

;; `input-method-activate-hook' runs after `current-input-method' is set.
(add-hook 'input-method-activate-hook #'nael-input--activate)

;;;; Input method:

(defun nael-input-setup ()
  "Define (or redefine) the Lean input method."
  (interactive)
  (with-temp-buffer
    (quail-define-package
     nael-input-method-name "UTF-8" "∀" t
     "Lean input method.

Type a backslash followed by an abbreviation, such as \\a for α,
\\forall for ∀, \\N for ℕ, or \\<> for ⟨⟩.  The abbreviations are
those of the official Lean extension for VS Code.

To find out how to type the character at point, use
\\[nael-input-describe-at-point].  To search for a symbol by name,
use \\[nael-input-insert]."
     nil nil nil nil nil nil t)
    ;; Rules defined later win, so define user abbreviations last.
    (dolist (pair (reverse (nael-input-abbreviations)))
      (quail-defrule (concat nael-input-leader (car pair))
                     (vector (nael-input--translation (cdr pair)))
                     nael-input-method-name))))

(nael-input-setup)

;;;; Describing and inserting symbols:

(defun nael-input--abbreviations-for (string)
  "Return the abbreviations whose expansion is STRING, shortest first."
  (let (result)
    (dolist (pair (nael-input-abbreviations))
      (pcase-let ((`(,left . ,right) (nael-input--expansion-parts (cdr pair))))
        (when (or (equal (concat left right) string)
                  (and (not (string-empty-p right)) (equal left string)))
          (push (car pair) result))))
    (sort (delete-dups result)
          (lambda (a b) (or (< (length a) (length b))
                            (and (= (length a) (length b))
                                 (string< a b)))))))

;;;###autoload
(defun nael-input-describe-at-point (&optional pos)
  "Display how to type the character at POS with the Lean input method.
If the region is active, describe the text in the region instead."
  (interactive)
  (let* ((text (if (use-region-p)
                   (buffer-substring-no-properties (region-beginning)
                                                   (region-end))
                 (let ((pos (or pos (point))))
                   (when (< pos (point-max))
                     (buffer-substring-no-properties pos (1+ pos))))))
         (abbrevs (and text (nael-input--abbreviations-for text))))
    (cond
     ((null text) (message "End of buffer"))
     ((null abbrevs)
      (message "No abbreviation for %s (%s)" text
               (or (get-char-code-property (aref text 0) 'name) "?")))
     (t
      (message "Type %s with %s" text
               (mapconcat (lambda (a)
                            (propertize (concat nael-input-leader a)
                                        'face 'help-key-binding))
                          abbrevs " or "))))))

(defun nael-input--candidates ()
  "Return an alist of completion candidates for `nael-input-insert'."
  (mapcar (lambda (pair)
            (cons (concat nael-input-leader (car pair)) (cdr pair)))
          (nael-input-abbreviations)))

(defun nael-input--display (expansion)
  "Return EXPANSION as displayed to the user."
  (pcase-let ((`(,left . ,right) (nael-input--expansion-parts expansion)))
    (if (string-empty-p right) left (concat left "…" right))))

(defun nael-input--insert-expansion (expansion)
  "Insert EXPANSION at point, placing point at its $CURSOR, if any."
  (pcase-let ((`(,left . ,right) (nael-input--expansion-parts expansion)))
    (insert left)
    (save-excursion (insert right))))

;;;###autoload
(defun nael-input-insert (abbreviation)
  "Insert the symbol for ABBREVIATION, chosen with completion.
The candidates are annotated with the symbols they insert, so that you
can search for a symbol by its name, e.g. \"forall\" or \"le\"."
  (interactive
   (let* ((cands (nael-input--candidates))
          (completion-extra-properties
           (list :annotation-function
                 (lambda (c)
                   (concat " " (nael-input--display
                                (cdr (assoc c cands))))))))
     (list (completing-read "Lean symbol: " cands nil t))))
  (when-let* ((pair (assoc abbreviation (nael-input--candidates))))
    (nael-input--insert-expansion (cdr pair))))

;;;; Completion at point:

(defvar nael-input--capf-table nil
  "Cached completion table for `nael-input-capf'.")

(defun nael-input--capf-table ()
  "Return the completion table for `nael-input-capf'."
  (let ((abbrevs (nael-input-abbreviations)))
    (unless (eq (car nael-input--capf-table) abbrevs)
      (setq nael-input--capf-table
            (cons abbrevs
                  (let ((table (make-hash-table :test #'equal)))
                    (dolist (pair abbrevs)
                      (unless (gethash (concat nael-input-leader (car pair))
                                       table)
                        (puthash (concat nael-input-leader (car pair))
                                 (cdr pair) table)))
                    table))))
    (cdr nael-input--capf-table)))

;;;###autoload
(defun nael-input-capf ()
  "Complete a \\-abbreviation before point to its Unicode symbol.
For `completion-at-point-functions'.  Inactive while the Lean input
method is on, because Quail converts abbreviations as you type."
  (when (and (not (equal current-input-method nael-input-method-name))
             (not (nth 3 (syntax-ppss))))
    (let ((end (point))
          (start (save-excursion
                   (skip-chars-backward "^ \t\n\\\\")
                   (point))))
      (when (and (> start (point-min))
                 (equal (buffer-substring-no-properties
                         (- start (length nael-input-leader)) start)
                        nael-input-leader))
        (let ((table (nael-input--capf-table))
              (start (- start (length nael-input-leader))))
          (list start end table
                :exclusive 'no
                :annotation-function
                (lambda (c) (concat " " (nael-input--display
                                         (gethash c table ""))))
                :company-kind (lambda (_) 'text)
                :exit-function
                (lambda (c status)
                  (when (memq status '(finished sole))
                    (when-let* ((expansion (gethash c table)))
                      (delete-region (- (point) (length c)) (point))
                      (nael-input--insert-expansion expansion))))))))))

(provide 'nael-input)

;;; nael-input.el ends here
