;;; nael-infoview.el --- Goal and message view for Nael  -*- lexical-binding: t; -*-

;; Copyright © 2026 Mekeor Melire

;; SPDX-License-Identifier: GPL-3.0-only

;; This is licensed under GNU General Public License (version 3 only),
;; see LICENSE.GPL3.

;;; Commentary:

;; The infoview is a window that follows point in Lean buffers and
;; shows, like the infoview of VS Code:
;;
;; - the tactic state (all goals) at point,
;; - the expected type at point,
;; - the messages at point, e.g. the output of #eval, and
;; - all messages of the file, which you can visit with RET.
;;
;; Toggle it with `nael-infoview' (C-c C-i in `nael-mode').  In the
;; infoview, `n' and `p' move between sections, TAB folds them, RET
;; visits a message, `P' pins the view to the current position, and `g'
;; refreshes.
;;
;; Goals are interactive, like in VS Code (see `nael-infoview-interactive'):
;; with point on a sub-term of a goal, ElDoc shows its type and
;; documentation; `u' and `d' select the enclosing or enclosed term, `.'
;; or M-. visits its definition, `t' the definition of its type, and `w'
;; copies it.  The parts of the goals that the tactic at point changes
;; are highlighted (see `nael-infoview-goal-diffs').
;;
;; `f' toggles filters of the hypotheses: `f i' hides instances, `f t'
;; types, `f a' inaccessible hypotheses, `f l' let values, and `f c'
;; shows everything.  `s' searches Loogle, by default for the
;; selected sub-term, and `o' opens the online documentation of the
;; sub-term's head constant.
;;
;; The infoview needs Eglot to manage the Lean buffer.

;;; Code:

(require 'cl-lib)
(require 'outline)
(require 'nael)
(require 'nael-eglot)
(require 'nael-rpc)
(require 'nael-hover)

(defvar nael-loogle-history)
(declare-function nael-simp-steps "nael-simp-steps" (buffer pos done))
(declare-function nael-simp-steps-insert "nael-simp-steps"
                  (steps pos indent &optional goal-string))
(declare-function nael-simp-steps-goals-at "nael-simp-steps" (steps pos))
(declare-function nael-simp-steps-neighbour "nael-simp-steps" (steps k))
(declare-function nael-simp-steps-arguments "nael-simp-steps" (start name-end name))
(declare-function nael-simp-steps--diff "nael-simp-steps" (before steps))
(defvar nael-simp-steps)
(declare-function nael-loogle--read-query "nael-loogle" (prompt))
(declare-function nael-loogle "nael-loogle" (query))
(declare-function nael-apply-edits "nael-commands" (edits))
(declare-function nael-browse-docs-at-location "nael-commands" (file range))

(defgroup nael-infoview nil
  "Window showing goals and messages at point."
  :group 'nael
  :prefix "nael-infoview-")

(defcustom nael-infoview-delay 0.15
  "Seconds of idle time before the infoview follows point."
  :type 'number
  :group 'nael-infoview)

(defcustom nael-infoview-side 'auto
  "Side of the frame where the infoview appears.
The symbol `auto' means on the right when the frame is wide enough to
leave `nael-infoview-min-code-width' columns of code beside it, and at
the bottom otherwise."
  :type '(choice (const :tag "Right if the frame is wide, else bottom" auto)
                 (const right) (const bottom) (const left) (const top))
  :group 'nael-infoview)

(defcustom nael-infoview-min-code-width 100
  "Columns of code to keep beside the infoview when it is on the right.
Used when `nael-infoview-side' is `auto'.  Mathlib's lines are at most
100 columns."
  :type 'natnum
  :group 'nael-infoview)

(defcustom nael-infoview-size 0.4
  "Width or height of the infoview, as a fraction of the frame."
  :type 'number
  :group 'nael-infoview)

(defcustom nael-infoview-display-action
  '((display-buffer-reuse-window nael-infoview-display-in-side-window))
  "Action for `display-buffer' when showing the infoview.
The default shows it in a side window placed by `nael-infoview-side'."
  :type 'sexp
  :group 'nael-infoview)

(defun nael-infoview--side (&optional frame)
  "Return the side of FRAME where the infoview goes."
  (if (eq nael-infoview-side 'auto)
      (if (>= (* (frame-width frame) (- 1 nael-infoview-size))
              nael-infoview-min-code-width)
          'right
        'bottom)
    nael-infoview-side))

(defun nael-infoview-display-in-side-window (buffer alist)
  "Display BUFFER in a side window on the side of `nael-infoview-side'.
Its size is `nael-infoview-size'.  ALIST is passed on to
`display-buffer-in-side-window', where it can override these."
  (let* ((side (nael-infoview--side))
         (size (if (memq side '(left right)) 'window-width 'window-height)))
    (display-buffer-in-side-window
     buffer (append alist `((side . ,side) (slot . 0)
                            (,size . ,nael-infoview-size))))))

(defcustom nael-infoview-interactive t
  "Whether the infoview shows interactive goals.
Interactive goals come from Lean's RPC protocol, like in VS Code: you
can ask for the type and documentation of each sub-term, visit its
definition, and see what the tactic at point changed.  If nil, or if
the server does not respond, show the plain goals instead."
  :type 'boolean
  :group 'nael-infoview)

(defcustom nael-infoview-goal-diffs t
  "Whether the infoview highlights what the tactic at point changes.
With point after a tactic, the parts of the goals that it inserted or
changed are highlighted by `nael-rpc-diff-inserted'.  With point at the
start of a tactic, the parts that it will change or remove are
highlighted by `nael-rpc-diff-removed'.  Needs
`nael-infoview-interactive'."
  :type 'boolean
  :group 'nael-infoview)

(defcustom nael-infoview-goal-markers t
  "Whether the infoview marks goals that the tactic line creates or solves.
With point after a tactic, goals it creates are marked \"new\" and the
goals it solves are counted.  With point at the start of a tactic, the
goals it will solve or split are marked.  Lean's own goal diffs only
mark changes within goals.  This compares the goals at the start and at
the end of the line, which costs one more request to the server."
  :type 'boolean
  :group 'nael-infoview)

(defcustom nael-infoview-hide-instances nil
  "Whether to hide type class instances among the hypotheses of goals.
For example `inst✝ : Ring R'.  Toggle with `f i' in the infoview.
Applies to interactive goals only."
  :type 'boolean
  :group 'nael-infoview)

(defcustom nael-infoview-hide-types nil
  "Whether to hide hypotheses that are types among the hypotheses of goals.
For example `α : Type u_1'.  Toggle with `f t' in the infoview.
Applies to interactive goals only."
  :type 'boolean
  :group 'nael-infoview)

(defcustom nael-infoview-hide-inaccessible nil
  "Whether to hide inaccessible hypotheses, whose names are marked by ✝.
Toggle with `f a' in the infoview.  Applies to interactive goals only.
The heading of each goal counts the hypotheses hidden."
  :type 'boolean
  :group 'nael-infoview)

(defcustom nael-infoview-hide-let-values nil
  "Whether to hide the values of let-bound hypotheses, showing `x : T'.
Toggle with `f l' in the infoview.  Applies to interactive goals only."
  :type 'boolean
  :group 'nael-infoview)

(defcustom nael-infoview-show-all-messages t
  "Whether the infoview lists all messages of the file."
  :type 'boolean
  :group 'nael-infoview)

(defcustom nael-infoview-fold-all-messages t
  "Whether the section of all messages of the file starts folded.
Its heading still counts the errors, warnings and other messages.  Once
you unfold or fold it, with `outline-cycle' on its heading, it stays
that way."
  :type 'boolean
  :group 'nael-infoview)

(defvar nael-infoview--all-messages-open 'default
  "Whether the section of all messages is unfolded: t, nil or `default'.
`default' means that the user did not fold or unfold it yet, so that
`nael-infoview-fold-all-messages' decides.")

(defcustom nael-infoview-message-order 'proximity
  "Order of the messages in the infoview's \"All messages\" section.
`proximity' puts the messages nearest to point first, like the VS Code
infoview by default; `location' sorts them by their position."
  :type '(choice (const :tag "Nearest to point first" proximity)
                 (const :tag "By position" location))
  :group 'nael-infoview)

(defcustom nael-infoview-history-size 50
  "Number of goal states that the infoview's history keeps."
  :type 'natnum
  :group 'nael-infoview)

(defcustom nael-infoview-history-min-time 1.5
  "Seconds that a goal state must be shown to join the history.
The history keeps the goal states that edits replace.  Those shown for
less time, e.g. while typing, are left out."
  :type 'number
  :group 'nael-infoview)

(defface nael-infoview-heading
  '((t :inherit (outline-1 bold) :extend t))
  "Face for section headings in the infoview."
  :group 'nael-infoview)

(defface nael-infoview-goal-solved
  '((((class color) (background light)) :background "#d8f0d8")
    (((class color) (background dark)) :background "#2a4a2a")
    (t :inherit success))
  "Face for the label of a goal that the tactic at point solves."
  :group 'nael-infoview)

(defface nael-infoview-goal-admitted
  '((((class color) (background light)) :background "#f6ecc4")
    (((class color) (background dark)) :background "#4a4020")
    (t :inherit warning))
  "Face for the label of a goal that `sorry' at point admits."
  :group 'nael-infoview)

(defface nael-infoview-goal-new
  '((t :inherit nael-rpc-diff-inserted))
  "Face for the label of a goal that the tactic at point created."
  :group 'nael-infoview)

(defface nael-infoview-goal-split
  '((((class color) (background light)) :background "#e6e6e6")
    (((class color) (background dark)) :background "#3a3a3a")
    (t :inherit shadow))
  "Face for the label of a goal that the tactic at point splits."
  :group 'nael-infoview)

(defface nael-infoview-goal-heading
  '((t :inherit font-lock-constant-face :weight bold))
  "Face for the heading of each goal in the infoview."
  :group 'nael-infoview)

(defface nael-infoview-subexpr
  '((t :inherit highlight))
  "Face for the sub-term at point in the infoview."
  :group 'nael-infoview)

(defface nael-infoview-trace-class
  '((t :inherit font-lock-comment-face))
  "Face for the class of a trace message, such as [Meta.synthInstance]."
  :group 'nael-infoview)

(defface nael-infoview-location
  '((t :inherit link))
  "Face for message locations in the infoview."
  :group 'nael-infoview)

(defconst nael-infoview-buffer-name "*Lean Goals*"
  "Name of the infoview buffer.")

;;;; State:

(defvar nael-infoview--source nil
  "Marker of the position whose information is shown.")

(defvar nael-infoview--pinned nil
  "Non-nil if the infoview is pinned to `nael-infoview--source'.")

(defvar nael-infoview--generation 0
  "Counter that invalidates responses to outdated requests.")

(defvar nael-infoview--timer nil
  "Idle timer for following point.")

(defvar nael-infoview--last-key nil
  "Buffer, position and buffer tick of the last refresh.")

(defvar nael-infoview--refs nil
  "Cons of the Lean buffer and the server references displayed.")

(defvar nael-infoview--last-render nil
  "Arguments of the last call of `nael-infoview--render'.")

(defvar nael-infoview--all-messages nil
  "Cache of the interactive messages of a whole file.
A list (BUFFER TICK DIAGNOSTICS MESSAGES REFS): MESSAGES were fetched
when BUFFER had the modification TICK and the plain DIAGNOSTICS, and
hold the server references REFS.")

(defvar nael-infoview--solved-goals nil
  "Interactive goals before the line shown that it solved, when none are left.
They show what the last tactic of a proof did.")

(defvar nael-infoview--history nil
  "Goal states that edits replaced in the infoview, newest first.
Each is a plist with :text, the rendered goals, :plain, the text
without properties, :buffer, :source, its name, :line, :code, the code
of the line, :decl, the declaration, :count, :tick and :time.")

(defvar nael-infoview--pending nil
  "The live goal state, which joins the history when an edit replaces it.
A plist like the states of `nael-infoview--history', or nil.")

(defvar nael-infoview--history-index nil
  "Index in `nael-infoview--history' of the state shown, or nil if live.")

(defvar nael-infoview--history-key nil
  "Value of `nael-infoview--last-key' when browsing the history began.")

(defvar nael-infoview--solved 0
  "Number of goals that the tactic line before point solved.")

(defvar nael-infoview--unparsed nil
  "Whether the goals shown are before a line that does not parse yet.")

(defvar nael-infoview--admitted nil
  "Whether the tactic line at point closes goals with `sorry' or `admit'.")

(defun nael-infoview--admits-p (buffer pos)
  "Return non-nil if the line at POS in BUFFER uses `sorry' or `admit'.
Goals that such a line closes are admitted, not solved."
  (with-current-buffer buffer
    (save-excursion
      (save-restriction
        (widen)
        (goto-char pos)
        (let ((end (line-end-position)) found)
          (goto-char (line-beginning-position))
          (while (and (not found)
                      (re-search-forward "\\_<\\(?:sorry\\|admit\\)\\_>" end t))
            (unless (nth 8 (syntax-ppss))
              (setq found t)))
          found)))))

(defvar nael-infoview--change-unit nil
  "What the goal markers are about: nil for the tactic line at point.
While showing a step of `simp', whose markers compare it with the
previous step, \"this lemma\", or \"the first lemma\" before them.")

(defun nael-infoview--closed-label ()
  "Return the label of a goal that the tactic at point closes."
  (if nael-infoview--admitted
      (nael-infoview--status-label "admitted with sorry" 'nael-infoview-goal-admitted)
    (nael-infoview--status-label
     (concat "solved by " (or nael-infoview--change-unit "this tactic"))
     'nael-infoview-goal-solved)))

(defun nael-infoview--status-label (text face)
  "Return TEXT as a tag in FACE, to follow the heading of a goal.
Only the text itself is highlighted, not the space before it."
  (concat "  " (propertize text 'face face)))

(defvar nael-infoview--trace-states (make-hash-table :test #'equal)
  "Whether traces are expanded, by message position and path in the trace.")

(defvar nael-infoview--lazy-traces (make-hash-table :test #'equal)
  "Children of lazily expanded traces that were fetched, or `pending'.")

(defvar-local nael-infoview--subexpr-overlay nil
  "Overlay highlighting the sub-term at point.")

(defvar-local nael-infoview--level 0
  "How many levels the selected sub-term is above the innermost one.")

(defvar-local nael-infoview--level-pos nil
  "Position at which `nael-infoview--level' was set.")

;;;; Mode:

(defvar-keymap nael-infoview-mode-map
  :doc "Keymap for `nael-infoview-mode'."
  :parent special-mode-map
  "g" #'nael-infoview-refresh
  "P" #'nael-infoview-pin
  "n" #'nael-infoview-step-forward
  "p" #'nael-infoview-step-backward
  "<" #'nael-infoview-step-first
  ">" #'nael-infoview-step-last
  "M-n" #'outline-next-heading
  "M-p" #'outline-previous-heading
  "TAB" #'outline-cycle
  "<backtab>" #'outline-cycle-buffer
  "RET" #'nael-infoview-visit
  "u" #'nael-infoview-select-parent
  "d" #'nael-infoview-select-child
  "w" #'nael-infoview-copy-subexpr
  "M-." #'nael-infoview-goto-definition
  "." #'nael-infoview-goto-definition
  "t" #'nael-infoview-goto-type-definition
  "i" #'nael-infoview-toggle-interactive
  "s" #'nael-infoview-loogle
  "o" #'nael-infoview-browse-docs
  "l" #'nael-infoview-history-back
  "r" #'nael-infoview-history-forward
  "h" #'nael-infoview-history-choose
  "f" 'nael-infoview-filter-map)

(defvar-keymap nael-infoview-filter-map
  :doc "Keymap for toggling the filters of hypotheses in the infoview."
  :prefix 'nael-infoview-filter-map
  "i" #'nael-infoview-toggle-instances
  "t" #'nael-infoview-toggle-types
  "a" #'nael-infoview-toggle-inaccessible
  "l" #'nael-infoview-toggle-let-values
  "c" #'nael-infoview-clear-filters)

(define-derived-mode nael-infoview-mode special-mode "Lean-Goals"
  "Major mode of the Lean infoview buffer.

\\{nael-infoview-mode-map}"
  :group 'nael-infoview
  (setq-local outline-regexp "[^ \t\n]")
  (setq-local outline-level (lambda () 1))
  (setq-local truncate-lines nil)
  (setq-local word-wrap t)
  (setq-local buffer-undo-list t)
  (outline-minor-mode 1)
  (add-hook 'eldoc-documentation-functions #'nael-infoview--eldoc nil t)
  (add-hook 'post-command-hook #'nael-infoview--highlight-subexpr nil t)
  (setq-local nael-hover-function #'nael-infoview--hover)
  (when nael-hover-tooltips
    (nael-hover-mode 1))
  (eldoc-mode 1))

(defun nael-infoview--buffer ()
  "Return the infoview buffer, creating it if necessary."
  (or (get-buffer nael-infoview-buffer-name)
      (with-current-buffer (get-buffer-create nael-infoview-buffer-name)
        (nael-infoview-mode)
        (current-buffer))))

(defun nael-infoview--visible-p ()
  "Return non-nil if the infoview is displayed in some window."
  (when-let* ((buffer (get-buffer nael-infoview-buffer-name)))
    (get-buffer-window buffer t)))

;;;; Rendering:

(defun nael-infoview--heading (text &optional count)
  "Insert a section heading TEXT, with COUNT items if non-nil.
COUNT is a number or a string describing the items."
  (insert (propertize (if count (format "%s (%s)" text count) text)
                      'face 'nael-infoview-heading)
          "\n"))

(defun nael-infoview--severity-summary (diagnostics)
  "Return a description of DIAGNOSTICS by severity, e.g. \"1 error, 2 info\"."
  (let ((counts (list 0 0 0)))
    (dolist (d diagnostics)
      (cl-incf (nth (pcase (plist-get d :severity) (1 0) (2 1) (_ 2)) counts)))
    (string-join
     (delq nil
           (cl-mapcar (lambda (n singular plural)
                        (and (> n 0) (format "%d %s" n (if (= n 1) singular plural))))
                      counts '("error" "warning" "info") '("errors" "warnings" "info")))
     ", ")))

(defun nael-infoview--insert-indented (string &optional indent)
  "Insert STRING with each line indented by INDENT (default 2) columns."
  (let ((prefix (make-string (or indent 2) ?\s)))
    (insert prefix
            (replace-regexp-in-string "\n" (concat "\n" prefix) string)
            "\n")))

(defvar nael-infoview--simp-note nil
  "A note on the goals shown within the lemmas of a `simp', or nil.")

(defun nael-infoview--insert-simp-note ()
  "Say which lemmas of a `simp' the goals are after, if they are."
  (when nael-infoview--simp-note
    (insert "  " (propertize nael-infoview--simp-note 'face 'shadow) "\n")))

(defun nael-infoview--insert-unparsed ()
  "Say that the goals are before the line, if it does not parse yet."
  (when nael-infoview--unparsed
    (insert "  " (propertize "Before this line, which does not parse yet"
                             'face 'shadow)
            "\n")))

(defun nael-infoview--insert-solved ()
  "Insert how many goals the tactic line before point solved, if any."
  (when (> nael-infoview--solved 0)
    (insert "  "
            (if nael-infoview--admitted
                (propertize (format "%d goal%s admitted with sorry by %s"
                                    nael-infoview--solved
                                    (if (= nael-infoview--solved 1) "" "s")
                                    (or nael-infoview--change-unit "this line"))
                            'face 'warning)
              (propertize (format "✓ %d goal%s solved by %s"
                                  nael-infoview--solved
                                  (if (= nael-infoview--solved 1) "" "s")
                                  (or nael-infoview--change-unit "this line"))
                          'face 'success))
            "\n")))

(defun nael-infoview--insert-goals (goals)
  "Insert the section for the plain GOALS."
  (nael-infoview--heading "Tactic state"
                          (and (not (seq-empty-p goals)) (length goals)))
  (nael-infoview--insert-unparsed)
  (nael-infoview--insert-simp-note)
  (nael-infoview--insert-solved)
  (if (seq-empty-p goals)
      (insert "  " (propertize "No goals" 'face 'success) "\n")
    (let ((n (length goals)) (i 0))
      (seq-doseq (goal goals)
        (setq i (1+ i))
        (let ((case-name (and (string-match "\\`case \\([^\n]*\\)\n" goal)
                              (match-string 1 goal)))
              (body (if (string-prefix-p "case " goal)
                        (substring goal (1+ (or (string-search "\n" goal)
                                                (1- (length goal)))))
                      goal)))
          (insert "  "
                  (propertize (concat (if (> n 1) (format "Goal %d/%d" i n) "Goal")
                                      (if case-name (concat "  case " case-name) ""))
                              'face 'nael-infoview-goal-heading)
                  "\n")
          (nael-infoview--insert-indented (nael-fontify-string body t) 4)
          (when (< i n) (insert "\n"))))))
  (insert "\n"))

(defun nael-infoview--filter-hyps (hyps)
  "Return HYPS without the ones hidden by the filters, and their number.
The result is a cons (VISIBLE . HIDDEN), where HIDDEN counts names."
  (let ((hidden 0) visible)
    (seq-doseq (hyp hyps)
      (let ((names (append (plist-get hyp :names) nil)))
        (cond
         ((or (and nael-infoview-hide-instances
                   (eq (plist-get hyp :isInstance) t))
              (and nael-infoview-hide-types
                   (eq (plist-get hyp :isType) t)))
          (cl-incf hidden (length names)))
         (nael-infoview-hide-inaccessible
          (let ((accessible (seq-remove (lambda (n) (string-search "✝" n))
                                        names)))
            (cl-incf hidden (- (length names) (length accessible)))
            (when accessible
              (push (if (= (length accessible) (length names))
                        hyp
                      (plist-put (copy-sequence hyp) :names
                                 (vconcat accessible)))
                    visible))))
         (t (push hyp visible)))))
    (cons (nreverse visible) hidden)))

(defconst nael-infoview--filters
  '((nael-infoview-hide-instances . "instances")
    (nael-infoview-hide-types . "types")
    (nael-infoview-hide-inaccessible . "inaccessible")
    (nael-infoview-hide-let-values . "let values"))
  "The filters of hypotheses and their descriptions.")

(defun nael-infoview--filter-default (variable)
  "Return the saved or standard value of the filter VARIABLE."
  (ignore-errors
    (eval (car (or (get variable 'saved-value)
                   (get variable 'standard-value)))
          t)))

(defun nael-infoview--filters-description ()
  "Return a short description of the filters toggled in this session, or nil.
Filters that are as configured are not mentioned."
  (let (hiding showing)
    (pcase-dolist (`(,variable . ,description) nael-infoview--filters)
      (let ((value (symbol-value variable)))
        (unless (eq (not value) (not (nael-infoview--filter-default variable)))
          (if value
              (push description hiding)
            (push description showing)))))
    (let ((parts (delq nil
                       (list (and hiding
                                  (concat "hiding "
                                          (string-join (nreverse hiding) ", ")))
                             (and showing
                                  (concat "showing "
                                          (string-join (nreverse showing) ", ")))))))
      (and parts (string-join parts "; ")))))

(defun nael-infoview--hyp-string (hyp)
  "Return the interactive hypothesis bundle HYP as a string."
  (let* ((names (string-join (plist-get hyp :names) " "))
         (type (nael-rpc-render-code (plist-get hyp :type)))
         (val (and (not nael-infoview-hide-let-values)
                   (plist-get hyp :val)
                   (nael-rpc-render-code (plist-get hyp :val))))
         (string (concat names " : " type
                         (if val (concat " := " val) "")))
         (face (cond ((eq (plist-get hyp :isInserted) t)
                      'nael-rpc-diff-inserted)
                     ((eq (plist-get hyp :isRemoved) t)
                      'nael-rpc-diff-removed))))
    (when face
      (put-text-property 0 (length names) 'nael-diff face string))
    string))

(defun nael-infoview--goal-string (goal &optional prefix)
  "Return the interactive GOAL as a string, without its case name.
PREFIX defaults to the goal's prefix, which is usually \"⊢ \"."
  (let ((lines (append (mapcar #'nael-infoview--hyp-string
                               (car (nael-infoview--filter-hyps
                                     (plist-get goal :hyps))))
                       (list (concat (or prefix
                                         (plist-get goal :goalPrefix)
                                         "⊢ ")
                                     (nael-rpc-render-code
                                      (plist-get goal :type)))))))
    (nael-fontify-string
     ;; Indent continuation lines of long hypotheses and targets.
     (mapconcat (lambda (line)
                  (replace-regexp-in-string "\n" "\n  " line))
                lines "\n")
     t)))

(defun nael-infoview--insert-solved-goals ()
  "Insert the goals that the line before point solved, with nothing left."
  (unless (seq-empty-p nael-infoview--solved-goals)
    (insert "\n")
    (let ((n (length nael-infoview--solved-goals)) (i 0))
      (seq-doseq (goal nael-infoview--solved-goals)
        (setq i (1+ i))
        (insert "  "
                (propertize (concat "Before "
                                    (or nael-infoview--change-unit "this line")
                                    ", "
                                    (if (> n 1) (format "goal %d/%d" i n) "goal")
                                    (if-let* ((c (plist-get goal :userName)))
                                        (concat "  case " c) ""))
                            'face 'nael-infoview-goal-heading)
                "\n")
        (nael-infoview--insert-indented (nael-infoview--goal-string goal) 4)
        (when (< i n) (insert "\n")))))
  nil)

(defun nael-infoview--insert-interactive-goals (goals)
  "Insert the section for the interactive GOALS."
  (nael-infoview--heading "Tactic state"
                          (and (not (seq-empty-p goals)) (length goals)))
  (nael-infoview--insert-unparsed)
  (nael-infoview--insert-simp-note)
  (nael-infoview--insert-solved)
  (if (seq-empty-p goals)
      (progn
        (insert "  " (propertize "No goals" 'face 'success) "\n")
        (nael-infoview--insert-solved-goals))
    (let ((n (length goals)) (i 0))
      (seq-doseq (goal goals)
        (setq i (1+ i))
        (let ((case-name (plist-get goal :userName))
              (status (pcase (plist-get goal :nael-change)
                        ('new (nael-infoview--status-label
                               "new" 'nael-infoview-goal-new))
                        ('none "")
                        ('solved (nael-infoview--closed-label))
                        (`(split . ,k)
                         (nael-infoview--status-label
                          (format "split into %d goals" k)
                          'nael-infoview-goal-split))
                        (_ (cond ((eq (plist-get goal :isInserted) t)
                                  (nael-infoview--status-label
                                   "new" 'nael-infoview-goal-new))
                                 ((eq (plist-get goal :isRemoved) t)
                                  (nael-infoview--closed-label))
                                 (t "")))))
              (hidden (cdr (nael-infoview--filter-hyps (plist-get goal :hyps)))))
          (unless (zerop hidden)
            (setq status (concat status
                                 (propertize (format "  · %d hidden" hidden)
                                             'face 'shadow))))
          (insert "  "
                  (propertize (concat (if (> n 1) (format "Goal %d/%d" i n) "Goal")
                                      (if case-name (concat "  case " case-name) ""))
                              'face 'nael-infoview-goal-heading)
                  status
                  "\n")
          (nael-infoview--insert-indented (nael-infoview--goal-string goal) 4)
          (when (< i n) (insert "\n"))))))
  (insert "\n"))

(defun nael-infoview--insert-term-goal (goal)
  "Insert the section for the expected type GOAL."
  (nael-infoview--heading "Expected type")
  (nael-infoview--insert-indented
   (if (stringp goal)
       (nael-fontify-string goal t)
     (nael-infoview--goal-string goal "⊢ ")))
  (insert "\n"))

(defun nael-infoview--apply-diffs ()
  "Highlight the parts of the goals that have the `nael-diff' property."
  (remove-overlays (point-min) (point-max) 'nael-diff t)
  (when nael-infoview-goal-diffs
    (let ((pos (point-min)))
      (while (< pos (point-max))
        (let ((next (next-single-property-change pos 'nael-diff nil (point-max)))
              (face (get-text-property pos 'nael-diff)))
          (when face
            (let ((ov (make-overlay pos next)))
              (overlay-put ov 'nael-diff t)
              (overlay-put ov 'face face)))
          (setq pos next))))))

(defun nael-infoview--diagnostic-key (diagnostic)
  "Return a key that identifies DIAGNOSTIC across refreshes."
  (let ((start (plist-get (or (plist-get diagnostic :fullRange)
                              (plist-get diagnostic :range))
                          :start)))
    (list (plist-get start :line) (plist-get start :character)
          (plist-get diagnostic :severity))))

(defun nael-infoview--trace-expanded-p (key trace)
  "Return non-nil if the TRACE identified by KEY is expanded."
  (pcase (gethash key nael-infoview--trace-states 'default)
    ('default (not (eq (plist-get trace :collapsed) t)))
    (state state)))

(defvar-keymap nael-infoview-trace-map
  :doc "Keymap for the headers of trace messages."
  "<mouse-1>" #'nael-infoview-toggle-trace
  "RET" #'nael-infoview-toggle-trace)

(defun nael-infoview--message-string (message key)
  "Return the interactive MESSAGE as a string.
KEY identifies the message; traces are identified by KEY and their
path.  Sub-terms have the `nael-subexprs' property, see
`nael-rpc-render-code'."
  (cl-labels
      ((join (pieces)
         ;; Traces are blocks: each starts on a line of its own.
         (let ((acc ""))
           (dolist (piece pieces acc)
             (when (and (get-text-property 0 'nael-trace-block piece)
                        (not (string-empty-p acc))
                        (not (string-suffix-p "\n" acc)))
               (setq acc (concat acc "\n")))
             (setq acc (concat acc piece)))))
       (render (tt path counter depth)
         (cond
          ((plist-member tt :text) (copy-sequence (plist-get tt :text)))
          ((plist-member tt :append)
           (join (mapcar (lambda (x) (render x path counter depth))
                         (plist-get tt :append))))
          ((plist-member tt :tag)
           (let* ((tag (plist-get tt :tag))
                  (embed (aref tag 0)))
             (cond
              ((plist-member embed :expr)
               (let ((code (nael-rpc-render-code (plist-get embed :expr))))
                 (if (string-blank-p code) code (nael-fontify-string code))))
              ((plist-member embed :goal)
               (let ((goal (plist-get embed :goal)))
                 (concat (if-let* ((name (plist-get goal :userName)))
                             (concat "case " name "\n")
                           "")
                         (nael-infoview--goal-string goal))))
              ((plist-member embed :widget)
               (let* ((widget (plist-get embed :widget))
                      (props (plist-get (plist-get widget :wi) :props)))
                 (if (and (plist-get props :suggestion) (plist-get props :range))
                     (nael-infoview--suggestion-button props)
                   (render (plist-get widget :alt) path counter depth))))
              ((plist-member embed :trace)
               (trace (plist-get embed :trace)
                      (cons (cl-incf (car counter)) path)
                      depth))
              (t (render (aref tag 1) path counter depth)))))
          (t "")))
       (children (trace key)
         (let ((children (plist-get trace :children)))
           (if (plist-member children :strict)
               (plist-get children :strict)
             (pcase (gethash key nael-infoview--lazy-traces)
               ('pending 'pending)
               ('nil (nael-infoview--fetch-lazy-trace
                      key (plist-get children :lazy))
                     'pending)
               (fetched fetched)))))
       (trace (trace path depth)
         (let* ((key (list key (reverse path)))
                (children (plist-get trace :children))
                (expandable (or (plist-member children :lazy)
                                (not (seq-empty-p (plist-get children :strict)))))
                (expanded (and expandable
                               (nael-infoview--trace-expanded-p key trace)))
                (header (concat (make-string (* 2 depth) ?\s)
                                (cond ((not expandable) "  ")
                                      (expanded "▼ ")
                                      (t "▶ "))
                                (propertize (format "[%s]"
                                                    (plist-get trace :cls))
                                            'face 'nael-infoview-trace-class)))
                (body (render (plist-get trace :msg) path (list 0) depth))
                (string (concat header " " (string-trim-left body))))
           (when expandable
             (add-text-properties 0 (length header)
                                  (list 'nael-trace key
                                        'nael-trace-expanded expanded
                                        'mouse-face 'highlight
                                        'keymap nael-infoview-trace-map
                                        'help-echo "mouse-1 or RET: expand or collapse")
                                  string))
           (when expanded
             (let ((kids (children trace key)))
               (setq string
                     (concat string "\n"
                             (if (eq kids 'pending)
                                 (concat (make-string (* 2 (1+ depth)) ?\s)
                                         (propertize "Loading…" 'face 'shadow))
                               (let ((counter (list 0)))
                                 (mapconcat
                                  (lambda (child)
                                    (string-trim-right
                                     (render child path counter (1+ depth))))
                                  kids "\n")))))))
           (setq string (concat string "\n"))
           (put-text-property 0 1 'nael-trace-block t string)
           string)))
    (string-trim-right (render message nil (list 0) 0))))

(defvar-keymap nael-infoview-suggestion-map
  :doc "Keymap for the links that apply suggestions."
  "<mouse-1>" #'nael-infoview-apply-suggestion
  "RET" #'nael-infoview-apply-suggestion)

(defun nael-infoview--suggestion-button (props)
  "Return a link that applies the suggestion of widget PROPS."
  (propertize (or (plist-get (plist-get props :acceptSuggestionProps) :linkText)
                  "[apply]")
              'face 'link
              'mouse-face 'highlight
              'nael-suggestion props
              'keymap nael-infoview-suggestion-map
              'help-echo "mouse-1 or RET: apply this suggestion"))

(defun nael-infoview-apply-suggestion (&optional event)
  "Apply the suggestion whose link is at point, or at EVENT."
  (interactive (list last-nonmenu-event))
  (when (mouse-event-p event)
    (mouse-set-point event))
  (let* ((props (or (get-text-property (point) 'nael-suggestion)
                    (user-error "No suggestion here")))
         (buffer (car nael-infoview--last-key))
         (tick (nth 2 nael-infoview--last-key)))
    (unless (buffer-live-p buffer)
      (user-error "The Lean buffer is gone"))
    (with-current-buffer buffer
      (unless (eql tick (buffer-chars-modified-tick))
        (setq nael-infoview--last-key nil)
        (user-error "The file changed since; try again once the infoview refreshed"))
      (nael-apply-edits (list (cons (plist-get props :range)
                                    (plist-get props :suggestion)))))
    (message "Applied %s" (plist-get props :suggestion))))

(defun nael-infoview--fetch-lazy-trace (key ref)
  "Fetch the children of the trace identified by KEY, with server REF."
  (puthash key 'pending nael-infoview--lazy-traces)
  (let ((source nael-infoview--source))
    (unless (and (markerp source)
                 (nael-rpc-call
                  (marker-buffer source) (marker-position source)
                  "Lean.Widget.lazyTraceChildrenToInteractive" ref
                  (lambda (children)
                    (puthash key (or children []) nael-infoview--lazy-traces)
                    (when (and children nael-infoview--refs)
                      (setcdr nael-infoview--refs
                              (append (nael-rpc-collect-refs children)
                                      (cdr nael-infoview--refs))))
                    (nael-infoview--rerender))))
      (puthash key [] nael-infoview--lazy-traces))))

(defun nael-infoview--rerender ()
  "Render the infoview again from the last data, keeping point."
  (when-let* ((args nael-infoview--last-render)
              (buffer (get-buffer nael-infoview-buffer-name)))
    (let* ((window (get-buffer-window buffer t))
           (point (with-current-buffer buffer (point)))
           (start (and window (window-start window))))
      (apply #'nael-infoview--render args)
      (with-current-buffer buffer
        (goto-char (min point (point-max)))
        (when window
          (set-window-start window (min start (point-max)) t)
          (set-window-point window (point)))))))

(defun nael-infoview-toggle-trace (&optional event)
  "Expand or collapse the trace message at point, or at EVENT."
  (interactive (list last-nonmenu-event))
  (when (mouse-event-p event)
    (mouse-set-point event))
  (let ((pos (if (get-text-property (point) 'nael-trace)
                 (point)
               (next-single-property-change
                (line-beginning-position) 'nael-trace nil (line-end-position)))))
    (unless (get-text-property pos 'nael-trace)
      (user-error "No trace here"))
    (puthash (get-text-property pos 'nael-trace)
             (not (get-text-property pos 'nael-trace-expanded))
             nael-infoview--trace-states)
    (nael-infoview--rerender)))

(defun nael-infoview--severity (diagnostic)
  "Return the name and face for the severity of DIAGNOSTIC."
  (pcase (plist-get diagnostic :severity)
    (1 '("error" . error))
    (2 '("warning" . warning))
    (3 '("info" . success))
    (_ '("hint" . shadow))))

(defun nael-infoview--insert-diagnostic (buffer diagnostic)
  "Insert DIAGNOSTIC of BUFFER with a button that visits its location."
  (pcase-let* ((`(,beg . ,_) (with-current-buffer buffer
                               (nael-eglot-diagnostic-region diagnostic)))
               (`(,name . ,face) (nael-infoview--severity diagnostic))
               (line (with-current-buffer buffer
                       (save-restriction (widen) (line-number-at-pos beg))))
               (column (with-current-buffer buffer
                         (save-excursion (goto-char beg) (current-column))))
               (message (plist-get diagnostic :message)))
    (insert "  ")
    (insert-text-button (format "%d:%d" line (1+ column))
                        'face 'nael-infoview-location
                        'nael-location (cons buffer beg)
                        'action (lambda (button)
                                  (nael-infoview--visit-location
                                   (button-get button 'nael-location)))
                        'help-echo "RET or mouse-1: visit this location")
    (insert " " (propertize name 'face face) "\n")
    (let ((start (point)))
      (nael-infoview--insert-message buffer diagnostic message)
      (when (string-match-p "Docstring on `#guard_msgs` does not match"
                            (buffer-substring-no-properties
                             start (min (point) (+ start 120))))
        (nael-infoview--fontify-diff start (point))))))

(defun nael-infoview--fontify-diff (beg end)
  "Highlight the lines of a diff between BEG and END.
`#guard_msgs' reports the expected output with - and the actual output
with +."
  (require 'diff-mode)
  (save-excursion
    (goto-char beg)
    (while (re-search-forward "^ *\\([-+]\\)\\(?: .*\\)?$" end t)
      (add-face-text-property (match-beginning 0) (match-end 0)
                              (if (equal (match-string 1) "-")
                                  'diff-removed
                                'diff-added)))))

(defun nael-infoview--insert-message (_buffer diagnostic message)
  "Insert MESSAGE of DIAGNOSTIC, indented."
  (nael-infoview--insert-indented
   (cond ((not (stringp message))
          (nael-infoview--message-string
           message (nael-infoview--diagnostic-key diagnostic)))
         ((string-match-p "⊢" message)
          (nael-fontify-string message t))
         (t message))
   4))

(defun nael-infoview--diagnostics-at (buffer pos)
  "Return the diagnostics of BUFFER whose full range includes POS's line."
  (with-current-buffer buffer
    (save-restriction
      (widen)
      (let ((line (line-number-at-pos pos)))
        (seq-filter
         (lambda (d)
           (and (not (nael-eglot-diagnostic-silent-p d))
                (pcase-let ((`(,beg . ,end) (nael-eglot-diagnostic-region d t)))
                  (<= (line-number-at-pos beg) line (line-number-at-pos end)))))
         nael-eglot-diagnostics)))))

(defun nael-infoview--compare-positions (a b)
  "Compare the LSP positions A and B: negative, zero or positive."
  (let ((lines (- (plist-get a :line) (plist-get b :line))))
    (if (/= lines 0)
        lines
      (- (plist-get a :character) (plist-get b :character)))))

(defun nael-infoview--proximity (range position)
  "Return the proximity of RANGE to POSITION, as the VS Code infoview.
A list (LINES RELATION OFFSET) that sorts lexicographically: RELATION is
0 if RANGE contains POSITION, 1 if it is before, and 2 if after."
  (let ((start (plist-get range :start))
        (end (plist-get range :end)))
    (cond
     ((<= (nael-infoview--compare-positions end position) 0)
      ;; Before: the closer its end to the cursor, the earlier.
      (list (- (plist-get position :line) (plist-get end :line))
            1 (- (plist-get end :character))))
     ((< (nael-infoview--compare-positions position start) 0)
      (list (- (plist-get start :line) (plist-get position :line))
            2 (plist-get start :character)))
     (t (list (- (plist-get position :line) (plist-get start :line))
              0 (- (plist-get start :character)))))))

(defun nael-infoview--sort-messages (messages position)
  "Return MESSAGES sorted by `nael-infoview-message-order'.
POSITION is the LSP position of point in the source."
  (let ((key (lambda (d)
               (let ((range (or (plist-get d :fullRange) (plist-get d :range))))
                 (if (eq nael-infoview-message-order 'location)
                     (let ((start (plist-get range :start)))
                       (list (plist-get start :line) (plist-get start :character)))
                   (nael-infoview--proximity (plist-get d :range) position))))))
    (mapcar #'cdr
            (sort (mapcar (lambda (d) (cons (funcall key d) d)) messages)
                  (lambda (a b)
                    (cl-loop for x in (car a) for y in (car b)
                             unless (= x y) return (< x y)))))))

(defun nael-infoview--simp-steps (buffer pos)
  "Return the steps of the `simp' at POS in BUFFER, see `nael-simp-steps'.
When they are worked out later, refresh the infoview if it still shows
BUFFER."
  (when (and (require 'nael-simp-steps nil t) nael-simp-steps)
    (nael-simp-steps
     buffer pos
     (lambda ()
       (when (and (markerp nael-infoview--source)
                  (eq (marker-buffer nael-infoview--source) buffer)
                  (not nael-infoview--history-index))
         (nael-infoview-refresh nael-infoview--source))))))

(defun nael-infoview--render (buffer pos goals term-goal &optional messages all)
  "Render the infoview for POS in BUFFER, unless it shows the history.
See `nael-infoview--draw' for GOALS, TERM-GOAL, MESSAGES and ALL."
  (setq nael-infoview--last-render
        (list buffer pos goals term-goal messages all))
  (unless nael-infoview--history-index
    (nael-infoview--draw buffer pos goals term-goal messages all)))

(defun nael-infoview--draw (buffer pos goals term-goal &optional messages all)
  "Render the infoview for POS in BUFFER, with GOALS and TERM-GOAL.
GOALS is nil outside tactic blocks, and otherwise a sequence of plain
goals (strings) or interactive goals (plists).  TERM-GOAL is nil, a
string or an interactive goal.  MESSAGES is nil or a vector of the
interactive messages at POS, which replace the plain ones, and ALL is
nil or a vector of all interactive messages of BUFFER."
  (with-current-buffer (nael-infoview--buffer)
    (let* ((inhibit-read-only t)
           (folded (save-excursion
                     (goto-char (point-min))
                     (let (result)
                       (while (re-search-forward "^[^ \t\n].*" nil t)
                         (let ((heading (replace-regexp-in-string
                                         " (.*)\\'" "" (match-string 0)))
                               (invisible (outline-invisible-p (line-end-position))))
                           (if (equal heading "All messages")
                               (setq nael-infoview--all-messages-open
                                     (not invisible))
                             (when invisible
                               (push heading result)))))
                       result)))
           (here (if messages
                     (seq-remove #'nael-eglot-diagnostic-silent-p
                                 (append messages nil))
                   (nael-infoview--diagnostics-at buffer pos)))
           (all (seq-remove #'nael-eglot-diagnostic-silent-p
                            (if all
                                (append all nil)
                              (buffer-local-value 'nael-eglot-diagnostics
                                                  buffer))))
           (line (with-current-buffer buffer
                   (save-restriction (widen) (line-number-at-pos pos)))))
      (erase-buffer)
      (setq nael-infoview--level 0
            nael-infoview--level-pos nil)
      (setq header-line-format
            (concat (if nael-infoview--pinned "📌 " "")
                    (propertize (buffer-name buffer) 'face 'bold)
                    (format ":%d" line)
                    (with-current-buffer buffer
                      (or (nael-eglot-mode-line) ""))
                    (if-let* ((filters (nael-infoview--filters-description)))
                        (propertize (concat "  [" filters "]") 'face 'shadow)
                      "")))
      (when goals
        (let* ((steps (nael-infoview--simp-steps buffer pos))
               (step (and steps (nael-simp-steps-goals-at steps pos)))
               (nael-infoview--simp-note nil)
               (nael-infoview--change-unit nil))
          ;; Within the lemmas of a `simp', the goals after those up to
          ;; point, as Lean shows them within those of `rw'.
          (pcase step
            (`(,k ,n ,lemma ,step-goals)
             (setq nael-infoview--simp-note
                   (pcase step-goals
                     ('pending "Working out the goals after this lemma…")
                     ('failed "Could not work out the goals after this lemma")
                     (_ (if (= k 0)
                            "Before the lemmas of this simp"
                          (format "After %s, lemma %d of %d of this simp"
                                  lemma k n)))))
             (unless (memq step-goals '(pending failed))
               (setq goals (vconcat step-goals)
                     nael-infoview--solved 0
                     nael-infoview--solved-goals nil
                     nael-infoview--admitted nil)
               ;; Mark the goals that the lemma at point solved, or
               ;; that the first lemma will solve or split.
               (when-let* (((and nael-infoview-goal-markers
                                 (plist-get steps :scratch)))
                           (other (nael-simp-steps-neighbour steps k)))
                 (pcase-let ((`(,marked . ,solved)
                              (nael-infoview-goal-changes
                               goals other (if (= k 0) 'before 'after))))
                   (setq goals marked
                         nael-infoview--change-unit (if (= k 0)
                                                        "the first lemma"
                                                      "this lemma")
                         nael-infoview--solved solved)
                   (when (and (seq-empty-p goals) (> solved 0))
                     (setq nael-infoview--solved-goals other)))))))
          ;; Plain goals are strings.  No goals are interactive too, so
          ;; that the goals the line solved are shown.
          (let ((start (point)))
            (if (if (seq-empty-p goals)
                    (not (seq-empty-p nael-infoview--solved-goals))
                  (not (stringp (elt goals 0))))
                (nael-infoview--insert-interactive-goals goals)
              (nael-infoview--insert-goals goals))
            ;; The goals of a step come from the scratch buffer's
            ;; session: so do the calls on their sub-terms.
            (when-let* (((consp step))
                        (scratch (plist-get steps :scratch)))
              (put-text-property start (point) 'nael-rpc-buffer scratch)))
          ;; Without a list of lemmas, there are no positions to show the
          ;; steps at: list them.
          (when (and steps
                     (not (plist-get (plist-get steps :tactic) :list)))
            (nael-simp-steps-insert steps pos #'nael-infoview--insert-indented
                                    #'nael-infoview--goal-string))))
      (when (and term-goal (not (equal term-goal "")))
        (nael-infoview--insert-term-goal term-goal))
      (when here
        (nael-infoview--heading "Messages here" (length here))
        (dolist (d here) (nael-infoview--insert-diagnostic buffer d))
        (insert "\n"))
      (when (and nael-infoview-show-all-messages all)
        (nael-infoview--heading "All messages"
                                (nael-infoview--severity-summary all))
        (dolist (d (nael-infoview--sort-messages
                    all (with-current-buffer buffer
                          (save-restriction
                            (widen)
                            (eglot--pos-to-lsp-position pos)))))
          (nael-infoview--insert-diagnostic buffer d)))
      (when (= (point-min) (point-max))
        (insert (propertize "No information at point" 'face 'shadow) "\n"))
      ;; Restore folded sections.
      (goto-char (point-min))
      (while (re-search-forward "^[^ \t\n].*" nil t)
        (let ((heading (replace-regexp-in-string " (.*)\\'" "" (match-string 0))))
          (when (if (equal heading "All messages")
                    (if (eq nael-infoview--all-messages-open 'default)
                        nael-infoview-fold-all-messages
                      (not nael-infoview--all-messages-open))
                  (member heading folded))
            (outline-hide-subtree))))
      (nael-infoview--apply-diffs)
      (nael-infoview--add-mouse-faces)
      (if (not (or goals (and term-goal (not (equal term-goal "")))))
          (nael-infoview--record-history buffer pos line 'none)
        (nael-infoview--record-history buffer pos line (and goals (length goals))))
      (goto-char (point-min)))))

;;;; History:

(defconst nael-infoview--stale-properties
  '(nael-subexprs keymap mouse-face help-echo nael-trace
    nael-trace-expanded nael-trace-block nael-suggestion)
  "Text properties that refer to the server or to live state.
They are removed from the goal states kept in the history.")

(defun nael-infoview--live-text ()
  "Return the goals and messages at point rendered in the infoview.
That is the text before \"All messages\", without live properties."
  (let* ((end (save-excursion
                (goto-char (point-min))
                (if (re-search-forward "^All messages" nil t)
                    (match-beginning 0)
                  (point-max))))
         (text (buffer-substring (point-min) end)))
    (remove-list-of-text-properties 0 (length text)
                                    nael-infoview--stale-properties text)
    (string-trim-right text)))

(defun nael-infoview--source-context (buffer pos)
  "Return the code of the line at POS in BUFFER and its declaration.
The declaration is its name, or the first line of an `example'."
  (with-current-buffer buffer
    (save-excursion
      (save-restriction
        (widen)
        (goto-char pos)
        (cons (string-trim (buffer-substring-no-properties
                            (line-beginning-position) (line-end-position)))
              (or (ignore-errors (nael-current-defun-name))
                  (ignore-errors
                    (end-of-line)
                    (when (nael-beginning-of-defun)
                      (string-trim
                       (buffer-substring-no-properties
                        (line-beginning-position) (line-end-position)))))))))))

(defun nael-infoview--record-history (buffer pos line count)
  "Note the goal state now rendered for POS, on LINE, of BUFFER.
COUNT is the number of goals, nil outside tactic proofs, or `none' if
nothing is shown.  The state that was shown before is added to the
history if an edit of BUFFER replaced it, and if it was shown for at
least `nael-infoview-history-min-time' seconds."
  (let* ((text (and (not (eq count 'none)) (nael-infoview--live-text)))
         (plain (and text (substring-no-properties text)))
         (pending nael-infoview--pending)
         (tick (buffer-chars-modified-tick buffer)))
    (unless (and pending (equal plain (plist-get pending :plain))
                 (eq buffer (plist-get pending :buffer)))
      (when (and pending
                 (eq buffer (plist-get pending :buffer))
                 (/= tick (plist-get pending :tick))
                 (>= (float-time (time-since (plist-get pending :time)))
                     nael-infoview-history-min-time)
                 (not (and nael-infoview--history
                           (equal (plist-get pending :plain)
                                  (plist-get (car nael-infoview--history)
                                             :plain)))))
        (push pending nael-infoview--history)
        (when (> (length nael-infoview--history) nael-infoview-history-size)
          (setcdr (nthcdr (1- nael-infoview-history-size) nael-infoview--history)
                  nil)))
      (setq nael-infoview--pending
            (and text
                 (pcase-let ((`(,code . ,decl)
                              (nael-infoview--source-context buffer pos)))
                   (list :text text :plain plain :buffer buffer
                         :source (buffer-name buffer) :line line :count count
                         :code code :decl decl :tick tick
                         :time (current-time))))))))

(defun nael-infoview--history-label (state &optional aligned)
  "Return a short description of the goal STATE.
If ALIGNED, pad its source line, to align the labels of a list."
  (format (if aligned "%-40s  %s  %s:%d  %s" "%s  %s  %s:%d  %s")
          (truncate-string-to-width (or (plist-get state :code) "") 40 nil nil "…")
          (pcase (plist-get state :count)
            ('nil "expected type")
            (0 "no goals")
            (1 "1 goal")
            (n (format "%d goals" n)))
          (plist-get state :source) (plist-get state :line)
          (format-time-string "%H:%M:%S" (plist-get state :time))))

(defun nael-infoview--history-indices ()
  "Return the indices of the history states of the current declaration.
That is the declaration of the live goal state, or, if there is none,
of the state shown."
  (let ((key (or nael-infoview--pending
                 (and nael-infoview--history-index
                      (nth nael-infoview--history-index
                           nael-infoview--history)))))
    (cl-loop for state in nael-infoview--history
             for i from 0
             when (or (null key)
                      (and (equal (plist-get state :source)
                                  (plist-get key :source))
                           (equal (plist-get state :decl)
                                  (plist-get key :decl))))
             collect i)))

(defun nael-infoview--show-history (index)
  "Show the goal state at INDEX of the history."
  (let ((state (or (nth index nael-infoview--history)
                   (user-error "No such goal state"))))
    (unless nael-infoview--history-index
      (setq nael-infoview--history-key nael-infoview--last-key))
    (setq nael-infoview--history-index index)
    (with-current-buffer (nael-infoview--buffer)
      (let ((inhibit-read-only t))
        (erase-buffer)
        (insert (plist-get state :text) "\n")
        (nael-infoview--apply-diffs)
        (goto-char (point-min))
        (setq header-line-format
              (concat (propertize (format "History %d/%d: "
                                          (- (length nael-infoview--history) index)
                                          (length nael-infoview--history))
                                  'face 'warning)
                      (nael-infoview--history-label state)
                      (propertize
                       (substitute-command-keys
                        "  \\<nael-infoview-mode-map>\\[nael-infoview-history-back] back, \\[nael-infoview-history-forward] forward, \\[nael-infoview-refresh] live")
                       'face 'shadow)))))))

(defun nael-infoview--leave-history ()
  "Show the live goal state again."
  (setq nael-infoview--history-index nil
        nael-infoview--history-key nil)
  (nael-infoview--rerender))

(defun nael-infoview--maybe-leave-history ()
  "Stop showing the history if the source position or text changed."
  (when (and nael-infoview--history-index
             (not (equal nael-infoview--last-key nael-infoview--history-key)))
    (setq nael-infoview--history-index nil
          nael-infoview--history-key nil)))

(defvar-keymap nael-infoview-history-repeat-map
  :doc "Keymap for moving on in the history after a history command."
  "l" #'nael-infoview-history-back
  "r" #'nael-infoview-history-forward
  "h" #'nael-infoview-history-choose
  "g" #'nael-infoview-refresh)

(defvar nael-step--repeat)
(declare-function nael-step-forward "nael-step" (&optional n))
(declare-function nael-step-backward "nael-step" (&optional n))
(declare-function nael-step-first "nael-step" ())
(declare-function nael-step-last "nael-step" ())

(defun nael-infoview--step (command)
  "Call the stepping COMMAND in the Lean buffer the infoview shows.
Start at the position shown, and show the goals at the new one."
  (require 'nael-step)
  (let* ((source (if (and (markerp nael-infoview--source)
                          (buffer-live-p (marker-buffer nael-infoview--source)))
                     nael-infoview--source
                   (user-error "The infoview shows no Lean buffer")))
         (buffer (marker-buffer source))
         (window (get-buffer-window buffer))
         (nael-step--repeat nil))
    (when nael-infoview--history-index
      (nael-infoview--leave-history))
    (if window
        (with-selected-window window
          (goto-char source)
          (funcall command)
          (nael-infoview-refresh (point-marker)))
      (with-current-buffer buffer
        (goto-char source)
        (funcall command)
        (nael-infoview-refresh (point-marker))))))

(defun nael-infoview-step-forward ()
  "Show the goals after the next tactic of the Lean buffer."
  (interactive)
  (nael-infoview--step #'nael-step-forward))

(defun nael-infoview-step-backward ()
  "Show the goals after the previous tactic of the Lean buffer."
  (interactive)
  (nael-infoview--step #'nael-step-backward))

(defun nael-infoview-step-first ()
  "Show the goals at the start of the current proof."
  (interactive)
  (nael-infoview--step #'nael-step-first))

(defun nael-infoview-step-last ()
  "Show the goals after the last tactic of the current proof."
  (interactive)
  (nael-infoview--step #'nael-step-last))

(defun nael-infoview--from-source ()
  "Prepare a command of the infoview called from a Lean buffer.
Show the infoview if it is hidden.  Return non-nil if called from a
Lean buffer."
  (when (derived-mode-p 'nael-mode)
    (unless (nael-infoview--visible-p)
      (unless (eglot-managed-p)
        (user-error "The infoview needs Eglot; start it with M-x eglot"))
      (display-buffer (nael-infoview--buffer) nael-infoview-display-action)
      (setq nael-infoview--last-key nil)
      (nael-infoview-refresh))
    t))

(defun nael-infoview--history-repeat ()
  "Keep the history keys active after a history command from a Lean buffer."
  (unless (memq last-command '(nael-infoview-history-back
                               nael-infoview-history-forward))
    (message "%s"
             (substitute-command-keys
              "\\<nael-infoview-history-repeat-map>Go on with \\[nael-infoview-history-back] (back) and \\[nael-infoview-history-forward] (forward), \\[nael-infoview-refresh] for live")))
  (set-transient-map nael-infoview-history-repeat-map t))

(defun nael-infoview-history-back (&optional n)
  "Show the goal state N (default 1) steps back in the history.
The history keeps the goal states that edits replaced, so that this
shows the goals before the last edit.  Only the states of the current
declaration are visited; `nael-infoview-history-choose' offers all.
Moving point or editing in the Lean buffer shows the live state again."
  (interactive "p")
  (when (nael-infoview--from-source)
    (nael-infoview--history-repeat))
  (let* ((indices (nael-infoview--history-indices))
         (current (and nael-infoview--history-index
                       (cl-position nael-infoview--history-index indices)))
         (index (+ (or current -1) (or n 1))))
    (cond
     ((< index 0) (nael-infoview--leave-history))
     ((>= index (length indices))
      (user-error (if indices
                      "No older goal states of this declaration"
                    "No earlier goal states of this declaration; edit a proof to record some")))
     (t (nael-infoview--show-history (nth index indices))))))

(defun nael-infoview-history-forward (&optional n)
  "Show the goal state N (default 1) steps forward in the history.
Forward from the newest state is the live state."
  (interactive "p")
  (when (nael-infoview--from-source)
    (nael-infoview--history-repeat))
  (unless nael-infoview--history-index
    (user-error "This is the live goal state"))
  (let* ((indices (nael-infoview--history-indices))
         (index (- (or (cl-position nael-infoview--history-index indices) 0)
                   (or n 1))))
    (if (< index 0)
        (nael-infoview--leave-history)
      (nael-infoview--show-history (nth index indices)))))

(defun nael-infoview-history-choose ()
  "Choose a goal state of the history to show."
  (interactive)
  (nael-infoview--from-source)
  (unless nael-infoview--history
    (user-error "No goal states yet"))
  (let* ((table (cl-loop for state in nael-infoview--history
                         for i from 0
                         collect (cons (format "%2d  %s" (1+ i)
                                               (nael-infoview--history-label state t))
                                       i)))
         (choice (completing-read
                  "Goal state: "
                  (lambda (string pred action)
                    (if (eq action 'metadata)
                        '(metadata (display-sort-function . identity))
                      (complete-with-action action table string pred)))
                  nil t)))
    (nael-infoview--show-history (cdr (assoc choice table)))))

;;;; Case skeletons:

(defun nael-infoview--hyp-pairs (goal)
  "Return the hypotheses of the interactive GOAL as (NAME . FVAR-ID) pairs."
  (cl-loop for hyp across (or (plist-get goal :hyps) [])
           append (cl-mapcar #'cons
                             (append (plist-get hyp :names) nil)
                             (append (plist-get hyp :fvarIds) nil))))

(defun nael-infoview--case-names (goal old)
  "Return names for the new inaccessible hypotheses of GOAL.
OLD is the list of the fvar ids of the goals before the tactic.  The
names are for `next', which names the last inaccessible hypotheses: those
from the first new one on, e.g. (\"b\" \"n\" \"h\") for b✝ n✝ heq✝."
  (let* ((inaccessible (seq-filter (lambda (pair) (string-search "✝" (car pair)))
                                   (nael-infoview--hyp-pairs goal)))
         (new (seq-drop-while (lambda (pair) (member (cdr pair) old))
                              inaccessible))
         (accessible (seq-remove (lambda (name) (string-search "✝" name))
                                 (mapcar #'car (nael-infoview--hyp-pairs goal))))
         names)
    (dolist (pair new)
      (let* ((base (replace-regexp-in-string "✝.*\\'" "" (car pair)))
             (base (if (equal base "heq") "h" base))
             (name base))
        (while (or (member name names) (member name accessible))
          (setq name (concat name "'")))
        (push name names)))
    (nreverse names)))

(defun nael-infoview--case-skeleton (before after indent)
  "Return the case skeleton for the goals AFTER a tactic, as a string.
BEFORE are the goals before it.  Each case starts at column INDENT."
  (let ((old (cl-loop for goal across before
                      append (mapcar #'cdr (nael-infoview--hyp-pairs goal))))
        (prefix (make-string indent ?\s)))
    (mapconcat
     (lambda (goal)
       (let ((names (nael-infoview--case-names goal old)))
         (if names
             (concat prefix "next " (string-join names " ") " =>\n"
                     prefix "  sorry")
           (concat prefix "· sorry"))))
     after "\n")))

;;;###autoload
(defun nael-insert-case-skeleton ()
  "Insert a case for each goal that the tactic on this line leaves.
For example, after `split', `cases h' or `induction n', insert
\"next b n h => sorry\" for each goal, naming the hypotheses that the
tactic introduced as inaccessible (b✝ n✝ heq✝), or \"· sorry\" if it
introduced none.  The cases go below the line, at its indentation."
  (interactive)
  (unless (and (derived-mode-p 'nael-mode) (eglot-managed-p)
               (nael-rpc--live-p))
    (user-error "Case skeletons need interactive goals; start Eglot with M-x eglot"))
  (let* ((buffer (current-buffer))
         (tick (buffer-chars-modified-tick))
         (before-pos (save-excursion (back-to-indentation) (point)))
         (after-pos (line-end-position))
         (end (copy-marker after-pos))
         (indent (current-indentation))
         (results (list nil nil))
         (pending 2)
         (finish
          (lambda ()
            (when (and (zerop (cl-decf pending)) (buffer-live-p buffer))
              (with-current-buffer buffer
                (let ((before (plist-get (nth 0 results) :goals))
                      (after (plist-get (nth 1 results) :goals)))
                  (dolist (r results)
                    (nael-rpc-release buffer (nael-rpc-collect-refs r)))
                  (cond
                   ((/= tick (buffer-chars-modified-tick))
                    (message "The buffer changed; no cases inserted"))
                   ((seq-empty-p after)
                    (message "The tactic on this line leaves no goals"))
                   (t
                    (save-excursion
                      (goto-char end)
                      (insert "\n" (nael-infoview--case-skeleton
                                    (or before []) after indent)))
                    (message "Inserted %d case%s" (length after)
                             (if (= (length after) 1) "" "s"))))
                  (set-marker end nil)))))))
    (dolist (spec (list (cons 0 before-pos) (cons 1 after-pos)))
      (let ((index (car spec)))
        (nael-rpc-call buffer (cdr spec) "Lean.Widget.getInteractiveGoals" nil
                       (lambda (r) (setf (nth index results) r) (funcall finish))
                       finish)))))

;;;; Refreshing:

(defun nael-infoview--current-source ()
  "Return the marker whose information the infoview should show."
  (cond
   ((and nael-infoview--pinned (markerp nael-infoview--source)
         (buffer-live-p (marker-buffer nael-infoview--source)))
    nael-infoview--source)
   ((and (derived-mode-p 'nael-mode) (eglot-managed-p))
    (copy-marker (point)))
   (t nil)))

(defun nael-infoview--fetch-plain (buffer pos callback)
  "Request the plain goals at POS in BUFFER.
Call CALLBACK with the goals and the expected type."
  (setq nael-infoview--solved 0
        nael-infoview--admitted nil
        nael-infoview--solved-goals nil)
  (let ((pending 2) goals term-goal)
    (cl-flet ((done ()
                (when (zerop (cl-decf pending))
                  (funcall callback goals term-goal))))
      (unless (nael-eglot-request-at
               buffer pos :$/lean/plainGoal
               (lambda (r) (setq goals (plist-get r :goals)) (done)))
        (done))
      (unless (nael-eglot-request-at
               buffer pos :$/lean/plainTermGoal
               (lambda (r) (setq term-goal (plist-get r :goal)) (done)))
        (done)))))

(defconst nael-infoview--rewrite-rx
  (rx symbol-start
      (group (or "rw" "rewrite" "rwa" "erw" "nth_rw" "nth_rewrite" "simp_rw"))
      symbol-end (not (any "?" "!" "_")))
  "Regexp for a tactic that rewrites with a list of lemmas, its name in group 1.
Lean records the goals after each of their lemmas, but after the list it
marks all that the tactic changed, not what the last lemma changed.")

(defun nael-infoview--after-rewrite (buffer pos)
  "Return the start of the last lemma of the `rw' that POS is after, or nil.
That is when POS is right after a `rw' and its list of lemmas, which
may span lines."
  (require 'nael-simp-steps)
  (with-current-buffer buffer
    (save-excursion
      (save-restriction
        (widen)
        (goto-char pos)
        (let ((limit (line-beginning-position -20))
              found)
          (while (and (not found)
                      (re-search-backward nael-infoview--rewrite-rx limit t))
            (unless (nth 8 (syntax-ppss (match-beginning 1)))
              (let ((tactic (nael-simp-steps-arguments
                             (match-beginning 1) (match-end 1)
                             (match-string-no-properties 1))))
                (when-let* ((list (plist-get tactic :list))
                            (last (car (last (plist-get tactic :elements))))
                            ((< (cdr list) pos))
                            ((<= pos (max (plist-get tactic :end)
                                          (1+ (cdr list))))))
                  (setq found (car last))))))
          found)))))

(defun nael-infoview--rewrite-diffs (buffer pos goals callback)
  "Call CALLBACK with GOALS at POS in BUFFER, marked with the last rewrite.
After the lemmas of a `rw', Lean's goals are those after the `rfl' that
it tries last, which marks no changes, and after those of `simp_rw', they
mark all that it changed.  Instead, mark what the last lemma changed:
compare GOALS with those at its start, before it, as `nael-simp-steps'
compares its steps."
  (let ((last (and nael-infoview-goal-diffs
                   (not nael-infoview--unparsed)
                   (not (seq-empty-p goals))
                   (nael-infoview--after-rewrite buffer pos))))
    (unless (and last
                 (nael-rpc-call
                  buffer last "Lean.Widget.getInteractiveGoals" nil
                  (lambda (r)
                    (let ((before (plist-get r :goals)))
                      (nael-rpc-release buffer (nael-rpc-collect-refs r))
                      (funcall callback
                               (if (seq-empty-p before)
                                   goals
                                 (cadr (nael-simp-steps--diff
                                        before (list goals)))))))
                  (lambda () (funcall callback goals))))
      (funcall callback goals))))

(defun nael-infoview--fetch-interactive (buffer pos callback)
  "Request the interactive goals and messages at POS in BUFFER.
Call CALLBACK with the goals, the expected type and the messages.  If
the server does not respond to the remote procedure calls, fall back to
the plain goals and messages."
  (let* ((all (and nael-eglot-interactive-messages
                   nael-infoview-show-all-messages
                   (nael-infoview--cached-all-messages buffer)))
         (fetch-all (and nael-eglot-interactive-messages
                         nael-infoview-show-all-messages
                         (not all)))
         (pending (if fetch-all 4 3))
         failed goals term-goal messages)
    (setq nael-infoview--solved-goals nil)
    (cl-flet ((done ()
                (when (zerop (cl-decf pending))
                  (let ((all (and all (if (eq all 'none) nil all))))
                    (cond
                     (failed (nael-infoview--fetch-plain buffer pos callback))
                     ((and nael-infoview-goal-markers
                           ;; Lean fills in what an unparsed line lacks,
                           ;; so it seems to solve the goals.
                           (not nael-infoview--unparsed))
                      (nael-infoview--mark-goal-changes
                       buffer pos goals
                       (lambda (goals solved)
                         (setq nael-infoview--solved solved
                               nael-infoview--admitted
                               (nael-infoview--admits-p buffer pos))
                         (funcall callback goals term-goal messages all))))
                     (t (setq nael-infoview--solved 0
                              nael-infoview--admitted
                              (nael-infoview--admits-p buffer pos))
                        (funcall callback goals term-goal messages all))))))
              (fail () (setq failed t)))
      (nael-rpc-call buffer pos "Lean.Widget.getInteractiveGoals" nil
                     (lambda (r)
                       (nael-infoview--rewrite-diffs
                        buffer pos (plist-get r :goals)
                        (lambda (g) (setq goals g) (done))))
                     (lambda () (fail) (done)))
      (nael-rpc-call buffer pos "Lean.Widget.getInteractiveTermGoal" nil
                     (lambda (r) (setq term-goal r) (done))
                     (lambda () (fail) (done)))
      (if (not nael-eglot-interactive-messages)
          (done)
        (let ((line (with-current-buffer buffer
                      (save-restriction
                        (widen)
                        (1- (line-number-at-pos pos))))))
          (nael-rpc-call buffer pos "Lean.Widget.getInteractiveDiagnostics"
                         (list :lineRange (list :start line :end (1+ line)))
                         (lambda (r) (setq messages (or r [])) (done))
                         ;; Plain messages are a fine fallback.
                         #'done)))
      (when fetch-all
        (let ((key (nael-infoview--all-messages-key buffer)))
          (nael-rpc-call buffer pos "Lean.Widget.getInteractiveDiagnostics"
                         ;; Without a line range: all of them.
                         (make-hash-table)
                         (lambda (r)
                           (setq all (nael-infoview--cache-all-messages
                                      key (or r [])))
                           (done))
                         (lambda () (setq all 'none) (done))))))))

(defun nael-infoview--all-messages-key (buffer)
  "Return the state of BUFFER that its messages depend on."
  (list buffer
        (buffer-chars-modified-tick buffer)
        (buffer-local-value 'nael-eglot-diagnostics buffer)))

(defun nael-infoview--cached-all-messages (buffer)
  "Return the cached interactive messages of BUFFER, if still current."
  (pcase nael-infoview--all-messages
    (`(,b ,tick ,diagnostics ,messages ,_refs)
     (and (eq b buffer)
          (= tick (buffer-chars-modified-tick buffer))
          (eq diagnostics (buffer-local-value 'nael-eglot-diagnostics buffer))
          messages))))

(defun nael-infoview--cache-all-messages (key messages)
  "Cache MESSAGES for KEY, see `nael-infoview--all-messages-key'.
Release the references of the messages cached before.  Return MESSAGES."
  (nael-infoview-forget-all-messages)
  (pcase-let ((`(,buffer ,tick ,diagnostics) key))
    (setq nael-infoview--all-messages
          (list buffer tick diagnostics messages
                (nael-rpc-collect-refs messages))))
  messages)

(defun nael-infoview-forget-all-messages ()
  "Forget the cached messages of a file and release their references."
  (pcase nael-infoview--all-messages
    (`(,buffer ,_ ,_ ,_ ,refs)
     (nael-rpc-release buffer refs)))
  (setq nael-infoview--all-messages nil))

(defun nael-infoview--other-side (buffer pos)
  "Return the other side of the tactic line at POS in BUFFER.
The result is (POSITION . SIDE), where SIDE is `before' if POS is at
the start of the tactic, so that POSITION is at its end, and `after'
otherwise, so that POSITION is at its start.  Return nil on lines
without code.  A leading focus dot belongs to neither side: the goals
before `· exact h' are those in focus."
  (with-current-buffer buffer
    (save-excursion
      (save-restriction
        (widen)
        (goto-char pos)
        (let ((start (save-excursion
                       (back-to-indentation)
                       (when (looking-at "[·.][ \t]+")
                         (goto-char (match-end 0)))
                       (point)))
              (end (save-excursion
                     (end-of-line)
                     (skip-chars-backward " \t")
                     (point))))
          (cond
           ((>= start end) nil)
           ((<= pos start) (cons end 'before))
           (t (cons start 'after))))))))

(defun nael-infoview-goal-changes (goals other side)
  "Return GOALS marked by how they relate to the OTHER goals, and a count.
SIDE is `after' if GOALS are after the tactic line and OTHER before
it, or `before' if GOALS are before it and OTHER after it.  Goals are
identified by their :mvarId; a tactic that changes a goal replaces it
by a new one.  Return (MARKED . SOLVED), where MARKED is a vector of
copies of GOALS with a :nael-change of `new', `solved' or (split . N),
and SOLVED is the number of goals that the line solved."
  (let* ((id (lambda (g) (plist-get g :mvarId)))
         (ids (mapcar id goals))
         (other-ids (mapcar id other))
         (gone (seq-remove (lambda (g) (member (funcall id g) other-ids))
                           (append goals nil)))
         (added (seq-remove (lambda (i) (member i ids)) other-ids))
         (solved 0)
         (change (make-hash-table :test #'eq)))
    (pcase side
      ('after
       ;; GONE are the goals that the line created or changed, ADDED the
       ;; goals that it replaced or solved.
       (when (> (length gone) (length added))
         (dolist (g gone) (puthash g 'new change)))
       (setq solved (max 0 (- (length added) (length gone)))))
      ('before
       ;; GONE are the goals that the line will replace or solve, ADDED
       ;; those that will replace them.
       (cond
        ((null added)
         (dolist (g gone) (puthash g 'solved change)))
        ((and (= (length gone) 1) (> (length added) 1))
         (puthash (car gone) (cons 'split (length added)) change)))))
    (cons (vconcat (mapcar (lambda (g)
                             (if-let* ((c (gethash g change)))
                                 (append (list :nael-change c) g)
                               g))
                           goals))
          solved)))

(defun nael-infoview--mark-goal-changes (buffer pos goals callback)
  "Mark which of GOALS at POS in BUFFER the tactic line creates or solves.
Call CALLBACK with the marked goals and the number of solved goals.  If
no goals are left, set `nael-infoview--solved-goals' to those the line
solved."
  (let ((other (nael-infoview--other-side buffer pos)))
    (unless (and other
                 (or goals (eq (cdr other) 'after))
                 (nael-rpc-call
                  buffer (car other) "Lean.Widget.getInteractiveGoals" nil
                  (lambda (r)
                    (let ((other-goals (plist-get r :goals)))
                      (cond
                       ((seq-empty-p goals)
                        ;; The line solved the last goals: keep them to
                        ;; show what it did.
                        (if (seq-empty-p other-goals)
                            (nael-rpc-release buffer (nael-rpc-collect-refs r))
                          (setq nael-infoview--solved-goals other-goals))
                        (funcall callback goals (length other-goals)))
                       (t
                        (nael-rpc-release buffer (nael-rpc-collect-refs r))
                        (cond
                         ((and (null r) (eq (cdr other) 'after))
                          ;; The line opens the tactic block, e.g. ends
                          ;; with `by': these are the goals to prove.
                          (funcall callback
                                   (vconcat (mapcar (lambda (g)
                                                      (append (list :nael-change 'none) g))
                                                    goals))
                                   0))
                         ((null other-goals)
                          (funcall callback goals 0))
                         (t
                          (pcase-let ((`(,marked . ,solved)
                                       (nael-infoview-goal-changes
                                        goals other-goals (cdr other))))
                            (funcall callback marked solved))))))))))
      (funcall callback goals 0))))

(defun nael-infoview--release-refs (&optional buffer refs)
  "Release the displayed server references, and record REFS of BUFFER."
  (when nael-infoview--refs
    (nael-rpc-release (car nael-infoview--refs) (cdr nael-infoview--refs)))
  (setq nael-infoview--refs (and refs (cons buffer refs))))

(defun nael-infoview-refresh (&optional source)
  "Refresh the infoview for SOURCE, a marker; default to point.
Interactively, also stop showing the history, and show the infoview
if it is hidden."
  (interactive)
  (when (called-interactively-p 'any)
    (nael-infoview--from-source)
    (when nael-infoview--history-index
      (nael-infoview--leave-history)))
  (let ((source (or source (nael-infoview--current-source))))
    (when (and (markerp source) (buffer-live-p (marker-buffer source)))
      (setq nael-infoview--source source
            nael-infoview--last-key
            (list (marker-buffer source) (marker-position source)
                  (buffer-chars-modified-tick (marker-buffer source))))
      (let* ((generation (cl-incf nael-infoview--generation))
             (buffer (marker-buffer source))
             (pos (marker-position source))
             (goal-pos (with-current-buffer buffer
                         (nael-eglot-goal-position pos)))
             (interactive (and nael-infoview-interactive
                               (with-current-buffer buffer
                                 (nael-rpc--live-p)))))
        (setq nael-infoview--unparsed (/= goal-pos pos))
        (funcall (if interactive
                     #'nael-infoview--fetch-interactive
                   #'nael-infoview--fetch-plain)
                 buffer goal-pos
                 (lambda (goals term-goal &optional messages all)
                   ;; The references of ALL are cached and released
                   ;; separately.
                   (let ((refs (nael-rpc-collect-refs
                                (list :g goals :t term-goal :m messages
                                      :s nael-infoview--solved-goals))))
                     (if (and (= generation nael-infoview--generation)
                              (buffer-live-p buffer))
                         (progn
                           (nael-infoview--maybe-leave-history)
                           (nael-infoview--release-refs buffer refs)
                           (clrhash nael-infoview--lazy-traces)
                           (nael-infoview--render buffer pos goals term-goal
                                                  messages all))
                       (nael-rpc-release buffer refs)))))))))

(defun nael-infoview--schedule ()
  "Refresh the infoview soon, if it is visible and follows point."
  (when (and (nael-infoview--visible-p)
             (not nael-infoview--pinned)
             (derived-mode-p 'nael-mode))
    (let ((key (list (current-buffer) (point) (buffer-chars-modified-tick))))
      (unless (equal key nael-infoview--last-key)
        (when (timerp nael-infoview--timer)
          (cancel-timer nael-infoview--timer))
        (setq nael-infoview--timer
              (run-with-idle-timer
               nael-infoview-delay nil
               (lambda (buffer)
                 (setq nael-infoview--timer nil)
                 (when (and (buffer-live-p buffer)
                            (eq buffer (window-buffer (selected-window))))
                   (with-current-buffer buffer
                     (nael-infoview-refresh))))
               (current-buffer)))))))

(defun nael-infoview--on-diagnostics (buffer)
  "Refresh the infoview when the diagnostics of BUFFER change."
  (when (and (nael-infoview--visible-p)
             (markerp nael-infoview--source)
             (eq (marker-buffer nael-infoview--source) buffer))
    (setq nael-infoview--last-key nil)
    (if nael-infoview--pinned
        (nael-infoview-refresh nael-infoview--source)
      (with-current-buffer buffer
        (when (eq buffer (window-buffer (selected-window)))
          (nael-infoview--schedule))))))

;;;; Commands:

;;;###autoload
(defun nael-infoview ()
  "Toggle the Lean infoview, which shows goals and messages at point."
  (interactive)
  (if-let* ((window (nael-infoview--visible-p)))
      (quit-window nil window)
    (unless (and (derived-mode-p 'nael-mode) (eglot-managed-p))
      (user-error "The infoview needs Eglot; start it with M-x eglot"))
    (display-buffer (nael-infoview--buffer) nael-infoview-display-action)
    (setq nael-infoview--last-key nil)
    (nael-infoview-refresh)))

(defun nael-infoview-pin ()
  "Toggle pinning the infoview to the position it currently shows.
While pinned, the infoview keeps showing that position, even as you
edit elsewhere, and updates when the server's results change."
  (interactive)
  (nael-infoview--from-source)
  (setq nael-infoview--pinned (not nael-infoview--pinned))
  (when (and nael-infoview--pinned
             (derived-mode-p 'nael-mode))
    (setq nael-infoview--source (copy-marker (point))))
  (message (if nael-infoview--pinned "Infoview pinned" "Infoview follows point"))
  (setq nael-infoview--last-key nil)
  (if (and nael-infoview--pinned (markerp nael-infoview--source))
      (nael-infoview-refresh nael-infoview--source)
    (when-let* ((window (get-mru-window nil nil t))
                (buffer (window-buffer window)))
      (with-current-buffer buffer
        (when (derived-mode-p 'nael-mode)
          (save-excursion
            (goto-char (window-point window))
            (nael-infoview-refresh)))))))

(defun nael-infoview--visit-location (location)
  "Visit LOCATION, a cons (BUFFER . POSITION)."
  (pcase-let ((`(,buffer . ,pos) location))
    (when (buffer-live-p buffer)
      (pop-to-buffer buffer '(display-buffer-reuse-window
                              display-buffer-use-some-window))
      (goto-char pos))))

(defun nael-infoview-visit ()
  "Visit the location of the message at point, or toggle the trace at point."
  (interactive)
  (if (text-property-not-all (line-beginning-position) (line-end-position)
                             'nael-trace nil)
      (nael-infoview-toggle-trace)
    (nael-infoview--visit-message)))

(defun nael-infoview--visit-message ()
  "Visit the location of the message at point."
  (let ((pos (point)) location)
    (save-excursion
      (beginning-of-line)
      (while (and (not location) (not (bobp)))
        (setq location (get-text-property
                        (next-single-property-change
                         (point) 'nael-location nil (line-end-position))
                        'nael-location))
        (unless location (forward-line -1))))
    (if location
        (nael-infoview--visit-location location)
      (goto-char pos)
      (user-error "No message here"))))

;;;; Sub-terms:

(defun nael-infoview--subexpr ()
  "Return the selected sub-term at point, a plist with an :info reference.
That is the innermost sub-term at point, or one of its ancestors after
`nael-infoview-select-parent'."
  (let ((subexprs (nael-rpc-subexprs-at (point))))
    (unless (eql nael-infoview--level-pos (point))
      (setq nael-infoview--level 0
            nael-infoview--level-pos (point)))
    (when subexprs
      (nth (min nael-infoview--level (1- (length subexprs))) subexprs))))

(defun nael-infoview--highlight-subexpr ()
  "Highlight the selected sub-term at point."
  (let ((subexpr (nael-infoview--subexpr)))
    (if (not subexpr)
        (when nael-infoview--subexpr-overlay
          (delete-overlay nael-infoview--subexpr-overlay))
      (pcase-let ((`(,beg . ,end) (nael-rpc-subexpr-bounds subexpr (point))))
        (if nael-infoview--subexpr-overlay
            (move-overlay nael-infoview--subexpr-overlay beg end)
          (setq nael-infoview--subexpr-overlay (make-overlay beg end))
          (overlay-put nael-infoview--subexpr-overlay 'priority 10)
          (overlay-put nael-infoview--subexpr-overlay
                       'face 'nael-infoview-subexpr))))))

(defun nael-infoview--rpc-target (&optional pos)
  "Return (BUFFER . POSITION) for RPC calls on the text at POS, or nil.
POS defaults to point in the infoview.  That is the displayed position,
unless the text came from another buffer's session, as the goals of a
step of `simp' do from the scratch buffer."
  (let ((other (and (equal (buffer-name) nael-infoview-buffer-name)
                    (get-text-property (or pos (point)) 'nael-rpc-buffer)))
        (source nael-infoview--source))
    (cond
     ((buffer-live-p other)
      (cons other (with-current-buffer other (point-max))))
     ((and (markerp source) (buffer-live-p (marker-buffer source)))
      (cons (marker-buffer source) (marker-position source))))))

(defun nael-infoview--rpc-at-source (method params callback)
  "Call the RPC METHOD with PARAMS for the text at point.
Call CALLBACK with the result, or with nil on failure.  See
`nael-infoview--rpc-target' for where the call goes."
  (let ((target (or (nael-infoview--rpc-target)
                    (user-error "The infoview shows no Lean buffer"))))
    (nael-rpc-call (car target) (cdr target) method params callback)))

(defun nael-infoview--popup-string (popup &optional text)
  "Return the string to display for the hover POPUP of a sub-term.
TEXT is the sub-term as displayed in the goal."
  (let* ((explicit (and (plist-get popup :exprExplicit)
                        (substring-no-properties
                         (nael-rpc-render-code (plist-get popup :exprExplicit)))))
         (type (and (plist-get popup :type)
                    (substring-no-properties
                     (nael-rpc-render-code (plist-get popup :type)))))
         (doc (plist-get popup :doc))
         (term (or text explicit))
         (lines (delq nil
                      (list (and (or term type)
                                 (concat (or term "") (if (and term type) " : " "")
                                         (or type "")))
                            (and explicit term
                                 (not (equal explicit term))
                                 (concat "explicit: " explicit))))))
    (string-trim
     (concat (if lines (nael-fontify-string (string-join lines "\n")) "")
             (if (and doc (not (string-empty-p doc)))
                 (concat "\n\n" (string-trim doc))
               "")))))

(defun nael-infoview--describe-subexpr (subexpr pos callback)
  "Call CALLBACK with the description of SUBEXPR around POS.
CALLBACK takes the string and the bounds of SUBEXPR.  Return non-nil if
it will be called."
  (when-let* ((bounds (nael-rpc-subexpr-bounds subexpr pos))
              (text (replace-regexp-in-string
                     "[ \t\n]+" " "
                     (buffer-substring-no-properties (car bounds) (cdr bounds))))
              (target (nael-infoview--rpc-target pos))
              (buffer (car target)))
    (nael-rpc-call
     buffer (cdr target)
     "Lean.Widget.InteractiveDiagnostics.infoToInteractive"
     (plist-get subexpr :info)
     (lambda (popup)
       (when popup
         (let ((string (nael-infoview--popup-string popup text)))
           (nael-rpc-release buffer (nael-rpc-collect-refs popup))
           (unless (string-empty-p string)
             (funcall callback string (car bounds) (cdr bounds)))))))))

(defun nael-infoview--eldoc (callback &rest _)
  "Show the type and documentation of the sub-term at point.
For `eldoc-documentation-functions'.  Call CALLBACK with the result."
  (when-let* ((subexpr (nael-infoview--subexpr)))
    (nael-infoview--describe-subexpr
     subexpr (point)
     (lambda (string &rest _) (funcall callback string)))
    t))

(defun nael-infoview--hover (pos callback)
  "Describe the innermost sub-term at POS for CALLBACK.
For `nael-hover-function'."
  (when-let* ((subexpr (car (nael-rpc-subexprs-at pos))))
    (nael-infoview--describe-subexpr subexpr pos callback)))

(defun nael-infoview--add-mouse-faces ()
  "Give each sub-term in the buffer an overlay highlighting it under the mouse.
Deeper sub-terms get a higher priority, so Emacs highlights the
innermost one under the mouse."
  (remove-overlays (point-min) (point-max) 'nael-infoview-subexpr t)
  (let ((pos (point-min))
        (done (make-hash-table :test #'eq)))
    (while (setq pos (text-property-not-all pos (point-max) 'nael-subexprs nil))
      (let ((subexprs (get-text-property pos 'nael-subexprs)))
        (seq-do-indexed
         (lambda (subexpr i)
           (unless (< pos (gethash subexpr done 0))
             (pcase-let* ((`(,beg . ,end) (nael-rpc-subexpr-bounds subexpr pos))
                          (ov (make-overlay beg end nil t nil)))
               (puthash subexpr end done)
               (overlay-put ov 'nael-infoview-subexpr t)
               (overlay-put ov 'mouse-face 'highlight)
               (overlay-put ov 'priority (- (length subexprs) i)))))
         subexprs)
        (setq pos (next-single-property-change pos 'nael-subexprs nil (point-max)))))))

(defun nael-infoview-select-parent (&optional n)
  "Select the sub-term N levels (default 1) above the one at point."
  (interactive "p")
  (let ((subexprs (nael-rpc-subexprs-at (point))))
    (unless subexprs (user-error "No term at point"))
    (nael-infoview--subexpr)
    (setq nael-infoview--level
          (max 0 (min (+ nael-infoview--level (or n 1))
                      (1- (length subexprs)))))))

(defun nael-infoview-select-child (&optional n)
  "Select the sub-term N levels (default 1) below the selected one."
  (interactive "p")
  (nael-infoview-select-parent (- (or n 1))))

(defun nael-infoview-copy-subexpr ()
  "Copy the text of the selected sub-term at point to the kill ring."
  (interactive)
  (let ((subexpr (or (nael-infoview--subexpr) (user-error "No term at point"))))
    (pcase-let ((`(,beg . ,end) (nael-rpc-subexpr-bounds subexpr (point))))
      (kill-new (buffer-substring-no-properties beg end))
      (message "Copied %s" (current-kill 0)))))

(defun nael-infoview--goto (kind)
  "Visit the location of KIND of the selected sub-term at point.
KIND is \"definition\" or \"type\"."
  (let ((subexpr (or (nael-infoview--subexpr) (user-error "No term at point"))))
    (nael-infoview--rpc-at-source
     "Lean.Widget.getGoToLocation"
     (list :kind kind :info (plist-get subexpr :info))
     (lambda (locations)
       (if (seq-empty-p locations)
           (message "No %s found" kind)
         (let* ((location (elt locations 0))
                (file (eglot-uri-to-path (plist-get location :targetUri)))
                (range (or (plist-get location :targetSelectionRange)
                           (plist-get location :targetRange))))
           (when (fboundp 'xref-push-marker-stack)
             (xref-push-marker-stack
              (with-current-buffer (marker-buffer nael-infoview--source)
                (copy-marker nael-infoview--source))))
           (pop-to-buffer (find-file-noselect file)
                          '(display-buffer-reuse-window
                            display-buffer-use-some-window))
           (goto-char (car (eglot-range-region range)))))))))

(defun nael-infoview-goto-definition ()
  "Visit the definition of the selected sub-term at point."
  (interactive)
  (nael-infoview--goto "definition"))

(defun nael-infoview-goto-type-definition ()
  "Visit the definition of the type of the selected sub-term at point."
  (interactive)
  (nael-infoview--goto "type"))

(defun nael-infoview-browse-docs ()
  "Open the online documentation of the selected sub-term at point.
That is the documentation of the constant at the head of the sub-term,
e.g. of `Nat.add_comm' in `Nat.add_comm a b'; see `nael-browse-docs'.
From a Lean buffer, use the sub-term at point in the infoview's window,
e.g. one you selected there, or else the declaration at point in the
Lean buffer, like `nael-browse-docs'."
  (interactive)
  (if (derived-mode-p 'nael-mode)
      (let ((window (nael-infoview--visible-p)))
        (if (and window
                 (with-current-buffer (window-buffer window)
                   (save-excursion
                     (goto-char (window-point window))
                     (nael-infoview--subexpr))))
            (with-selected-window window
              (nael-infoview--browse-docs-at-point))
          (require 'nael-commands)
          (call-interactively #'nael-browse-docs)))
    (nael-infoview--browse-docs-at-point)))

(defun nael-infoview--browse-docs-at-point ()
  "Open the documentation of the selected sub-term at point in the infoview."
  (let ((subexpr (or (nael-infoview--subexpr) (user-error "No term at point"))))
    (require 'nael-commands)
    (nael-infoview--rpc-at-source
     "Lean.Widget.getGoToLocation"
     (list :kind "definition" :info (plist-get subexpr :info))
     (lambda (locations)
       (if (seq-empty-p locations)
           (message "No declaration found for this term")
         (let ((location (elt locations 0)))
           ;; This runs from the process filter, so report rather than signal.
           (condition-case err
               (nael-browse-docs-at-location
                (eglot-uri-to-path (plist-get location :targetUri))
                (or (plist-get location :targetSelectionRange)
                    (plist-get location :targetRange)))
             (user-error (message "%s" (error-message-string err))))))))))

(defun nael-infoview--subexpr-text ()
  "Return the text of the selected sub-term at point, on one line, or nil."
  (when-let* ((subexpr (nael-infoview--subexpr)))
    (pcase-let ((`(,beg . ,end) (nael-rpc-subexpr-bounds subexpr (point))))
      (replace-regexp-in-string
       "[ \t\n]+" " " (buffer-substring-no-properties beg end)))))

(defun nael-infoview-loogle (query)
  "Search Loogle for QUERY, defaulting to the selected sub-term at point.
Names found are inserted at the position the infoview shows.  From a
Lean buffer, the default is the sub-term at point in the infoview's
window, e.g. one you selected there, or else as for `nael-loogle'."
  (interactive
   (list (let ((default
                (if (derived-mode-p 'nael-mode)
                    (when-let* ((window (nael-infoview--visible-p)))
                      (with-current-buffer (window-buffer window)
                        (save-excursion
                          (goto-char (window-point window))
                          (nael-infoview--subexpr-text))))
                  (nael-infoview--subexpr-text))))
           (if (and (not default) (derived-mode-p 'nael-mode))
               (progn (require 'nael-loogle)
                      (nael-loogle--read-query "Loogle"))
             (read-string (if default
                              (format "Loogle (default %s): " default)
                            "Loogle: ")
                          nil 'nael-loogle-history default)))))
  (nael-loogle query))

(defun nael-infoview-toggle-interactive ()
  "Toggle between interactive and plain goals in the infoview."
  (interactive)
  (setq nael-infoview-interactive (not nael-infoview-interactive))
  (message "Interactive goals %s" (if nael-infoview-interactive "on" "off"))
  (setq nael-infoview--last-key nil)
  (when (markerp nael-infoview--source)
    (nael-infoview-refresh nael-infoview--source)))

(defmacro nael-infoview--define-filter-toggle (name variable description)
  "Define the command NAME that toggles VARIABLE, hiding DESCRIPTION."
  `(defun ,name ()
     ,(format "Toggle hiding %s in the goals of the infoview.\nSee `%s'."
              description variable)
     (interactive)
     (nael-infoview--from-source)
     (setq ,variable (not ,variable))
     (message "%s %s" ,(capitalize description)
              (if ,variable "hidden" "shown"))
     (nael-infoview--rerender)))

(nael-infoview--define-filter-toggle nael-infoview-toggle-instances
  nael-infoview-hide-instances "instance hypotheses")
(nael-infoview--define-filter-toggle nael-infoview-toggle-types
  nael-infoview-hide-types "type hypotheses")
(nael-infoview--define-filter-toggle nael-infoview-toggle-inaccessible
  nael-infoview-hide-inaccessible "inaccessible hypotheses")
(nael-infoview--define-filter-toggle nael-infoview-toggle-let-values
  nael-infoview-hide-let-values "let values")

(defun nael-infoview-clear-filters ()
  "Show all hypotheses and let values in the infoview."
  (interactive)
  (nael-infoview--from-source)
  (setq nael-infoview-hide-instances nil
        nael-infoview-hide-types nil
        nael-infoview-hide-inaccessible nil
        nael-infoview-hide-let-values nil)
  (message "Showing all hypotheses")
  (nael-infoview--rerender))

(with-eval-after-load 'eldoc
  (eldoc-add-command 'nael-infoview-select-parent
                     'nael-infoview-select-child
                     'mouse-set-point))

;;;; Setup:

(add-hook 'post-command-hook #'nael-infoview--schedule)
(add-hook 'nael-eglot-diagnostics-functions #'nael-infoview--on-diagnostics)

(provide 'nael-infoview)

;;; nael-infoview.el ends here
