;;; nael-simp-steps.el --- The goals between the lemmas of simp  -*- lexical-binding: t; -*-

;; SPDX-License-Identifier: GPL-3.0-only

;; This is licensed under GNU General Public License (version 3 only),
;; see LICENSE.GPL3.

;;; Commentary:

;; Lean records the goals before and after a `simp', but none in between,
;; unlike after each rewrite of `rw [a, b, c]'.  When `simp' closes the
;; goal, the server reports "no goals" everywhere on its line.  This
;; library works the steps out instead, for the infoview's "Simp steps"
;; section: on a line with `simp', `dsimp' or `simp_all', it lists the
;; goals after the first lemma, after the first two, and so on, and marks
;; the lemma at point.
;;
;; It runs the variants in the hidden scratch file of `nael-commands', a
;; copy of the file up to the tactic, so that nothing is edited.  For
;; `simp only [l₁, …, lₙ]' step k is `simp only [l₁, …, lₖ]'.  A `simp'
;; without `only' first runs as `simp?', whose suggestion lists the lemmas
;; it used.  Each step shows what its lemmas do together, which shows how
;; the goal develops, though not the order in which `simp' rewrote.  The
;; first run in a file elaborates the copy afresh; later steps are quick.

;;; Code:

(require 'cl-lib)
(require 'nael)
(require 'nael-commands)
(require 'nael-rpc)
(require 'map)

(defgroup nael-simp-steps nil
  "The goals between the lemmas of `simp' in `nael-mode'."
  :group 'nael
  :prefix "nael-simp-steps-")

(defcustom nael-simp-steps t
  "Whether the infoview shows the goals after each lemma of a `simp'."
  :type 'boolean
  :group 'nael-simp-steps)

(defcustom nael-simp-steps-max 30
  "The most lemmas of a `simp' to show steps for."
  :type 'natnum
  :group 'nael-simp-steps)

(defface nael-simp-steps-current
  '((t :inherit highlight :extend t))
  "Face for the step of the lemma at point."
  :group 'nael-simp-steps)

;;;; Finding the tactic:

(defconst nael-simp-steps--tactic-rx
  (rx symbol-start (group (or "simp" "dsimp" "simp_all")) symbol-end
      (or eol (not (any "?" "!"))))
  "Regexp for a tactic whose steps can be shown, with its name in group 1.")

(defun nael-simp-steps--code-p (pos)
  "Return non-nil if POS is in code, not in a comment or string."
  (not (nth 8 (save-excursion (syntax-ppss pos)))))

(defun nael-simp-steps--list-elements (open close)
  "Return the elements of the list from OPEN to CLOSE, as (START . END).
OPEN is the position of `[' and CLOSE that of `]'."
  (save-excursion
    (goto-char (1+ open))
    (let (elements)
      (while (progn (skip-chars-forward " \t\n") (< (point) close))
        (let ((start (point)))
          ;; Skip to the next comma outside brackets.
          (while (and (< (point) close)
                      (not (eql (char-after) ?,)))
            (if (memq (char-syntax (char-after)) '(?\( ?\"))
                (forward-sexp)
              (forward-char)))
          (let ((end (save-excursion (skip-chars-backward " \t\n") (point))))
            (when (< start end)
              (push (cons start end) elements)))
          (when (< (point) close) (forward-char))))
      (nreverse elements))))

(defun nael-simp-steps--tactic-end (from)
  "Return the end of the tactic whose arguments end at FROM.
That is the end of the code on the line, before a comment, `;' or `<;>'."
  (save-excursion
    (goto-char from)
    (let ((eol (line-end-position))
          end)
      (while (and (not end) (re-search-forward "--\\|<;>\\|;" eol t))
        (when (nael-simp-steps--code-p (match-beginning 0))
          (setq end (match-beginning 0))))
      (goto-char (or end eol))
      (skip-chars-backward " \t")
      (max from (point)))))

(defun nael-simp-steps-arguments (start name-end name)
  "Return the tactic NAME from START to NAME-END with its arguments.
The result is a plist with :start and :end, the tactic's extent, :name,
:only, the end of `only' or nil, :list, the positions of its `[' and
`]' or nil, and :elements, the extents of the list's elements."
  (save-excursion
    (goto-char name-end)
    (let ((only (when (looking-at "[ \t]+only\\_>")
                  (goto-char (match-end 0))
                  (point)))
          list)
      ;; Skip the configuration, flags and occurrences before the lemmas.
      (while (progn (skip-chars-forward " \t")
                    (cond ((looking-at-p "(") (forward-sexp) t)
                          ((looking-at "[+-][[:alnum:]_.]+\\|[0-9]+")
                           (goto-char (match-end 0)) t))))
      (when (looking-at-p "\\[")
        (let ((open (point)))
          (when (ignore-errors (forward-sexp) t)
            (setq list (cons open (1- (point)))))))
      (list :start start
            :end (nael-simp-steps--tactic-end
                  (if list (1+ (cdr list)) (point)))
            :name name
            :only only
            :list list
            :elements (and list (nael-simp-steps--list-elements
                                 (car list) (cdr list)))))))

(defun nael-simp-steps-tactic-at (pos)
  "Return the `simp' on the line of POS, or nil.
See `nael-simp-steps-arguments' for the result."
  (save-excursion
    (goto-char pos)
    (let ((eol (line-end-position))
          found)
      (beginning-of-line)
      (while (and (not found)
                  (re-search-forward nael-simp-steps--tactic-rx eol t))
        (when (nael-simp-steps--code-p (match-beginning 1))
          (setq found (list (match-beginning 1) (match-end 1)
                            (match-string-no-properties 1)))))
      (when found
        (apply #'nael-simp-steps-arguments found)))))

(defun nael-simp-steps-variant (tactic lemmas)
  "Return the text of TACTIC with LEMMAS, a list of strings, as its list.
A TACTIC with a list keeps whether it is `only'; one without becomes
`only', since LEMMAS are then those that `simp?' suggested.  TACTIC is
from `nael-simp-steps-tactic-at', in the current buffer."
  (let* ((start (plist-get tactic :start))
         (end (plist-get tactic :end))
         (name-end (+ start (length (plist-get tactic :name))))
         (list (plist-get tactic :list))
         (lemmas (concat "[" (string-join lemmas ", ") "]")))
    (if list
        (concat (buffer-substring-no-properties start (car list))
                lemmas
                (buffer-substring-no-properties (1+ (cdr list)) end))
      (concat (plist-get tactic :name) " only " lemmas
              (buffer-substring-no-properties
               (or (plist-get tactic :only) name-end) end)))))

(defun nael-simp-steps-suggestion-variant (tactic)
  "Return the text of TACTIC with `?', so that Lean suggests its lemmas."
  (let ((start (plist-get tactic :start))
        (name (plist-get tactic :name)))
    (concat name "?"
            (buffer-substring-no-properties (+ start (length name))
                                            (plist-get tactic :end)))))

(defun nael-simp-steps-suggested-lemmas (message)
  "Return the lemmas of the `simp only' that MESSAGE suggests, or nil."
  (when (string-match "Try this:[ \t\n]*\\(?:\\[apply\\] \\)?" message)
    (with-temp-buffer
      (insert (substring message (match-end 0)))
      (set-syntax-table nael-mode-syntax-table)
      (goto-char (point-min))
      (let ((tactic (nael-simp-steps-tactic-at (point))))
        (when-let* ((list (plist-get tactic :list)))
          (mapcar (lambda (e) (buffer-substring-no-properties (car e) (cdr e)))
                  (plist-get tactic :elements)))))))

;;;; Diffs:

;; Lean marks what changed since the goals before the tactic, which for a
;; step is the whole `simp' so far.  Instead, each step marks what changed
;; since the previous one, as Lean does within the rewrites of `rw'.

(defun nael-simp-steps--text (code)
  "Return the tagged text CODE as a plain string."
  (substring-no-properties (nael-rpc-render-code code)))

(defun nael-simp-steps--strip (code)
  "Return a copy of the tagged text CODE without diff statuses."
  (cond
   ((plist-member code :tag)
    (let ((tag (plist-get code :tag)))
      (list :tag (vector (map-delete (copy-sequence (aref tag 0)) :diffStatus)
                         (nael-simp-steps--strip (aref tag 1))))))
   ((plist-member code :append)
    (list :append (vconcat (mapcar #'nael-simp-steps--strip
                                   (plist-get code :append)))))
   (t code)))

(defun nael-simp-steps--same-shape-p (new old)
  "Return non-nil if the parts NEW and OLD of two appends match up.
They do if they have as many parts and the same plain text between
their sub-terms, like the operator of `a + b' and `c + d', unlike that of
`b * 2' and `b * 2 + 0'."
  (and (= (length new) (length old))
       (cl-every (lambda (n o)
                   (let ((n-text (plist-member n :text))
                         (o-text (plist-member o :text)))
                     (if (or n-text o-text)
                         (and n-text o-text
                              (equal (plist-get n :text) (plist-get o :text)))
                       t)))
                 new old)))

(defun nael-simp-steps--sub-term-p (text code)
  "Return non-nil if TEXT is that of a sub-term within the tagged text CODE."
  (cond
   ((plist-member code :tag)
    (let ((child (aref (plist-get code :tag) 1)))
      (or (equal text (nael-simp-steps--text child))
          (nael-simp-steps--sub-term-p text child))))
   ((plist-member code :append)
    (seq-some (lambda (part) (nael-simp-steps--sub-term-p text part))
              (plist-get code :append)))))

(defun nael-simp-steps--diff-code (new old status)
  "Mark the sub-terms of the tagged text NEW that differ from OLD.
Both have no diff statuses.  Return (CODE . UNMARKED): CODE is NEW
whose changed sub-terms have the diff STATUS, and UNMARKED is non-nil
if a change was found that an enclosing sub-term has to mark."
  (cond
   ((equal (nael-simp-steps--text new) (nael-simp-steps--text old))
    (cons new nil))
   ((and (plist-member new :tag) (plist-member old :tag))
    (let* ((tag (plist-get new :tag))
           (child (nael-simp-steps--diff-code
                   (aref tag 1) (aref (plist-get old :tag) 1) status)))
      (cons (list :tag (vector (if (cdr child)
                                   (plist-put (copy-sequence (aref tag 0))
                                              :diffStatus status)
                                 (aref tag 0))
                               (car child)))
            nil)))
   ;; One term became a part of the other, as `a + b + 0' becomes `a + b':
   ;; their parts don't correspond, even if both are sums.
   ((and (plist-member new :append) (plist-member old :append)
         (or (nael-simp-steps--sub-term-p (nael-simp-steps--text new) old)
             (nael-simp-steps--sub-term-p (nael-simp-steps--text old) new)))
    (cons new t))
   ((and (plist-member new :append) (plist-member old :append)
         (nael-simp-steps--same-shape-p (plist-get new :append)
                                        (plist-get old :append)))
    (let* ((parts (cl-mapcar (lambda (n o)
                               (nael-simp-steps--diff-code n o status))
                             (plist-get new :append) (plist-get old :append))))
      (cons (list :append (vconcat (mapcar #'car parts)))
            (seq-some #'cdr parts))))
   (t (cons new t))))

(defun nael-simp-steps--mark (code old status)
  "Return CODE with what differs from OLD marked by STATUS.
If no sub-term encloses a change, mark CODE as a whole, if it is one."
  (pcase-let ((`(,marked . ,unmarked)
               (nael-simp-steps--diff-code code old status)))
    (if (and unmarked (plist-member marked :tag))
        (let ((tag (plist-get marked :tag)))
          (list :tag (vector (plist-put (copy-sequence (aref tag 0))
                                        :diffStatus status)
                             (aref tag 1))))
      marked)))

(defun nael-simp-steps--clean-goal (goal)
  "Return a copy of the interactive GOAL without diff markings."
  (let ((goal (map-delete (map-delete (copy-sequence goal) :isInserted)
                          :isRemoved)))
    (plist-put goal :type (nael-simp-steps--strip (plist-get goal :type)))
    (plist-put goal :hyps
               (vconcat
                (mapcar (lambda (hyp)
                          (let ((hyp (map-delete (map-delete (copy-sequence hyp)
                                                             :isInserted)
                                                 :isRemoved)))
                            (plist-put hyp :type (nael-simp-steps--strip
                                                  (plist-get hyp :type)))))
                        (plist-get goal :hyps))))))

(defun nael-simp-steps--diff-goal (goal old status)
  "Return the clean GOAL with what differs from the clean OLD goal marked.
STATUS is \"wasChanged\" for what a step changed, or \"willChange\" for
what the next step will change."
  (let ((old-hyps (mapcar (lambda (hyp)
                            (cons (string-join (plist-get hyp :names) " ") hyp))
                          (plist-get old :hyps)))
        (goal (copy-sequence goal)))
    (plist-put goal :type (nael-simp-steps--mark (plist-get goal :type)
                                                 (plist-get old :type) status))
    (plist-put goal :hyps
               (vconcat
                (mapcar
                 (lambda (hyp)
                   (let ((other (cdr (assoc (string-join (plist-get hyp :names) " ")
                                            old-hyps)))
                         (hyp (copy-sequence hyp)))
                     (cond
                      ((null other)
                       (plist-put hyp (if (equal status "willChange")
                                          :isRemoved
                                        :isInserted)
                                  t))
                      (t (plist-put hyp :type
                                    (nael-simp-steps--mark
                                     (plist-get hyp :type)
                                     (plist-get other :type) status))))))
                 (plist-get goal :hyps))))))

(defun nael-simp-steps--diff (before steps)
  "Mark the changes between the interactive goals BEFORE and STEPS.
STEPS is a list of the goals after each step.  Return (BEFORE . STEPS)
cleaned of Lean's markings: each step marks what changed since the
previous one, and BEFORE what the first step will change.  Goals are
paired by their order."
  (let* ((clean (lambda (goals) (vconcat (mapcar #'nael-simp-steps--clean-goal goals))))
         (before (funcall clean before))
         (steps (mapcar clean steps))
         (diff (lambda (goals old status)
                 (vconcat (cl-loop for goal across goals
                                   for i from 0
                                   collect (if (< i (length old))
                                               (nael-simp-steps--diff-goal
                                                goal (aref old i) status)
                                             goal))))))
    (cons (if steps (funcall diff before (car steps) "willChange") before)
          (cl-loop for goals in steps
                   for old = before then previous
                   for previous = goals
                   collect (funcall diff goals old "wasChanged")))))

;;;; Running the steps:

(defvar-local nael-simp-steps--cache nil
  "The steps last worked out in this buffer, or nil.
A plist with :key, see `nael-simp-steps--key', :lemmas, the lemmas as
strings, :before, the goals before the tactic, :goals, a list of the
goals after each step, and :error, a description of a failure.  While
the steps are being worked out, :pending is non-nil.  The goals are
interactive, from the RPC session of the scratch buffer :scratch, or
else plain strings.")

(defun nael-simp-steps--release (cache)
  "Release the server references of the goals in CACHE."
  (when-let* ((scratch (plist-get cache :scratch)))
    (nael-rpc-release scratch (nael-rpc-collect-refs
                               (list :b (plist-get cache :before)
                                     :g (vconcat (plist-get cache :goals)))))))

(defun nael-simp-steps--key (tactic)
  "Return the key of TACTIC in the current buffer's present state."
  (list (buffer-chars-modified-tick)
        (plist-get tactic :start) (plist-get tactic :end)))

(defun nael-simp-steps--job (scratch text goals-pos callback)
  "Run TEXT in the SCRATCH buffer; call CALLBACK with a result.
If GOALS-POS is non-nil, the result is the goals at that position of
TEXT, counting from 1, interactive if it is (interactive . POS), see
`nael--command-queue'; otherwise the diagnostics of the last line.
The result is `failed' if the server did not answer."
  (let ((line (with-temp-buffer
                (insert text)
                (goto-char (point-max))
                (skip-chars-backward "\n")
                (1- (line-number-at-pos)))))
    (nael--queue-job scratch (list nil text line callback goals-pos))))

(defun nael-simp-steps--run (buffer tactic done)
  "Work out the steps of TACTIC in BUFFER, then call DONE.
Store them in `nael-simp-steps--cache' of BUFFER."
  (with-current-buffer buffer
    (let* ((key (nael-simp-steps--key tactic))
           (prefix (save-restriction
                     (widen)
                     (buffer-substring-no-properties (point-min)
                                                     (plist-get tactic :start))))
           (current (lambda () (and (buffer-live-p buffer)
                                    (equal (plist-get (buffer-local-value
                                                       'nael-simp-steps--cache
                                                       buffer)
                                                      :key)
                                           key))))
           (state (list :key key :pending t))
           (scratch (nael--scratch-buffer))
           (interactive (with-current-buffer scratch (nael-rpc--live-p)))
           steps)
      (nael-simp-steps--release nael-simp-steps--cache)
      (setq nael-simp-steps--cache state)
      (cl-labels
          ((finish (&rest props)
             (if (funcall current)
                 (with-current-buffer buffer
                   (setq nael-simp-steps--cache
                         (append (list :key key
                                       :scratch (and interactive scratch))
                                 props)))
               (when interactive
                 (nael-simp-steps--release
                  (append (list :scratch scratch) props))))
             (funcall done))
           (goals-of (text callback)
             (nael-simp-steps--job scratch (concat prefix text "\n")
                                   (goals-at (+ 1 (length prefix) (length text)))
                                   callback))
           (goals-at (pos)
             (if interactive (cons 'interactive pos) pos))
           (step (lemmas before k)
             (if (not (funcall current))
                 (funcall done)
               (if (> k (length lemmas))
                   (let ((goals (nreverse steps)))
                     (if interactive
                         (pcase-let ((`(,before . ,goals)
                                      (nael-simp-steps--diff before goals)))
                           (finish :lemmas lemmas :before before :goals goals))
                       (finish :lemmas lemmas :before before :goals goals)))
                 (goals-of
                  (with-current-buffer buffer
                    (nael-simp-steps-variant tactic (seq-take lemmas k)))
                  (lambda (goals)
                    (if (eq goals 'failed)
                        (finish :error "the server did not answer")
                      (push goals steps)
                      (step lemmas before (1+ k))))))))
           (start (lemmas)
             (cond
              ((null lemmas)
               (finish :error "it uses no lemmas"))
              ((> (length lemmas) nael-simp-steps-max)
               (finish :error (format "it uses %d lemmas, more than %d"
                                      (length lemmas) nael-simp-steps-max)))
              (t
               ;; The goals before the tactic.
               (nael-simp-steps--job scratch (concat prefix "\n")
                                     (goals-at (1+ (length prefix)))
                                     (lambda (before)
                                       (if (eq before 'failed)
                                           (finish :error "the server did not answer")
                                         (step lemmas before 1))))))))
        (if (plist-get tactic :list)
            (start (mapcar (lambda (e)
                             (buffer-substring-no-properties (car e) (cdr e)))
                           (plist-get tactic :elements)))
          (nael-simp-steps--job
           scratch
           (concat prefix (nael-simp-steps-suggestion-variant tactic) "\n")
           nil
           (lambda (diagnostics)
             (when (eq diagnostics 'failed) (setq diagnostics nil))
             (if (not (funcall current))
                 (funcall done)
               (let ((lemmas (seq-some (lambda (d)
                                         (nael-simp-steps-suggested-lemmas
                                          (plist-get d :message)))
                                       diagnostics)))
                 (if lemmas
                     (start lemmas)
                   (finish :error "Lean suggested no lemmas for it")))))))))))

(defun nael-simp-steps (buffer pos done)
  "Return the steps of the `simp' at POS in BUFFER, or nil.
If they are not worked out yet, start doing so, call DONE when they
are, and return a plist with :pending.  See `nael-simp-steps--cache'
for the result, which also has :tactic, the tactic at POS, and :buffer."
  (when (and nael-simp-steps (buffer-live-p buffer))
    (with-current-buffer buffer
      (when (eglot-managed-p)
        (when-let* ((tactic (save-restriction
                              (widen)
                              (nael-simp-steps-tactic-at pos))))
          (unless (equal (plist-get nael-simp-steps--cache :key)
                         (nael-simp-steps--key tactic))
            (nael-simp-steps--run buffer tactic done))
          (append (list :tactic tactic :buffer buffer)
                  nael-simp-steps--cache))))))

;;;; Display:

(defun nael-simp-steps-index (tactic pos)
  "Return the number of the step of the lemma at POS in TACTIC, or nil.
That is the number of lemmas of its list that POS is in or after, 0
before the first one.  Outside the list, return nil."
  (when-let* ((list (plist-get tactic :list))
              ((< (car list) pos))
              ((<= pos (1+ (cdr list)))))
    (cl-count-if (lambda (e) (< (car e) pos))
                 (plist-get tactic :elements))))

(defun nael-simp-steps-goals-at (steps pos)
  "Return the goals of STEPS, from `nael-simp-steps', at POS, or nil.
That is when POS is in the list of the tactic, before its last lemma:
the result is (K N LEMMA GOALS), with GOALS after the first K of its N
lemmas, the plain goals that the server would show at POS if the
tactic were cut off there.  LEMMA is the Kth lemma, nil if K is 0.
After the last lemma, the server's own goals apply.  While STEPS are
pending, GOALS is `pending', and if they failed, `failed'."
  (let* ((tactic (plist-get steps :tactic))
         (n (length (plist-get tactic :elements)))
         (k (nael-simp-steps-index tactic pos)))
    (when (and k (< k n))
      (list k n
            (and (> k 0)
                 (let ((e (nth (1- k) (plist-get tactic :elements))))
                   (with-current-buffer (plist-get steps :buffer)
                     (buffer-substring-no-properties (car e) (cdr e)))))
            (cond
             ((plist-get steps :pending) 'pending)
             ((plist-get steps :error) 'failed)
             ((= k 0) (plist-get steps :before))
             (t (nth (1- k) (plist-get steps :goals))))))))

(defun nael-simp-steps-neighbour (steps k)
  "Return the goals of STEPS to compare those after K lemmas with.
That is the goals after the lemmas before, or for K = 0, the goals
after the first lemma."
  (let ((goals (plist-get steps :goals)))
    (cond ((= k 0) (car goals))
          ((= k 1) (plist-get steps :before))
          (t (nth (- k 2) goals)))))

(defun nael-simp-steps--entries (goal)
  "Return the hypotheses and target of the GOAL text, one string each.
A line indented by two columns continues the entry above it."
  (let (entries)
    (dolist (line (split-string goal "\n"))
      (if (and entries (string-prefix-p "  " line))
          (setcar entries (concat (car entries) "\n" line))
        (push line entries)))
    (nreverse entries)))

(defun nael-simp-steps--changed-lines (goal previous)
  "Return the entries of GOAL to show, given the PREVIOUS goal or nil.
They are the hypotheses that changed and the target.  Text properties
of GOAL, such as the sub-terms of an interactive goal, are kept."
  (let* ((lines (nael-simp-steps--entries goal))
         (old (and previous (nael-simp-steps--entries previous)))
         (target (cl-position-if (lambda (l) (string-prefix-p "⊢" l)) lines)))
    (cl-loop for line in lines
             for i from 0
             when (or (null previous)
                      (and target (>= i target))
                      (not (member line old)))
             collect line)))

(defun nael-simp-steps-insert (steps pos indent &optional goal-string)
  "Insert the section for STEPS, from `nael-simp-steps', with point at POS.
INDENT inserts a string indented, as `nael-infoview--insert-indented'.
GOAL-STRING returns the fontified text of an interactive goal, with its
sub-terms; plain goals are strings, fontified here.  The section's text
records the scratch buffer whose session the sub-terms belong to, see
`nael-infoview--rpc-target'."
  (let* ((tactic (plist-get steps :tactic))
         (text (lambda (goals)
                 (mapcar (lambda (goal)
                           (if (stringp goal)
                               (nael-fontify-string goal t)
                             (funcall goal-string goal)))
                         goals)))
         (section-start (point))
         (lemmas (plist-get steps :lemmas))
         (current (nael-simp-steps-index tactic pos)))
    (insert (propertize (format "Simp steps%s"
                                (if lemmas (format " (%d)" (length lemmas)) ""))
                        'face 'nael-infoview-heading)
            "\n")
    (cond
     ((plist-get steps :pending)
      (insert "  " (propertize "Working them out…" 'face 'shadow) "\n"))
     ((plist-get steps :error)
      (insert "  " (propertize (concat "None, since " (plist-get steps :error))
                               'face 'shadow)
              "\n"))
     (t
      (let ((previous (funcall text (plist-get steps :before)))
            (k 0))
        (cl-loop
         for lemma in lemmas
         for goals in (plist-get steps :goals)
         do
         (setq k (1+ k))
         (let ((goals (funcall text goals))
               (start (point)))
           (insert "  " (propertize (if (= k 1) lemma (concat "+ " lemma))
                                    'face 'nael-infoview-goal-heading)
                   "\n")
           (when (eql k current)
             (add-face-text-property start (point) 'nael-simp-steps-current))
           (cond
            ((equal goals previous)
             (insert "    " (propertize "No change" 'face 'shadow) "\n"))
            ((null goals)
             (insert "    " (propertize "No goals" 'face 'success) "\n"))
            (t
             (cl-loop for goal in goals
                      for i from 0
                      do (funcall indent
                                  (string-join
                                   (nael-simp-steps--changed-lines
                                    goal (nth i previous))
                                   "\n")
                                  4))))
           (setq previous goals))))))
    (when-let* ((scratch (plist-get steps :scratch)))
      (put-text-property section-start (point) 'nael-rpc-buffer scratch))
    (insert "\n")))

(provide 'nael-simp-steps)
;;; nael-simp-steps.el ends here
