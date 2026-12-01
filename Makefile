EMACS ?= emacs

# Optional packages (eglot is built in; tempel is only needed for its
# tests) are picked up from the user's package directory if present.
BATCH = $(EMACS) -Q --batch \
	--eval '(progn (require (quote package)) (package-initialize))' \
	-L nael -L test

SRCS = nael/nael-input-data.el nael/nael.el nael/nael-input.el \
       nael/nael-eglot.el nael/nael-tempel.el nael/nael-rpc.el \
       nael/nael-infoview.el nael/nael-commands.el \
       nael/nael-loogle.el nael/nael-lake.el \
       nael/nael-hover.el nael/nael-step.el \
       nael/nael-problems.el

.PHONY: check compile test clean

check: compile test

compile:
	$(BATCH) --eval '(setq byte-compile-error-on-warn t)' \
		-f batch-byte-compile $(SRCS)

test:
	$(BATCH) -l nael-test -f ert-run-tests-batch-and-exit

clean:
	rm -f nael/*.elc test/*.elc
