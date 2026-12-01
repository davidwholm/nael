EMACS ?= emacs

# Run `make check' from the repository root.  Optional packages, such
# as Tempel for its tests, are taken from your package directory; set
# NAEL_PACKAGE_DIR to another one, or to "none" to use no packages.
# `make test SELECTOR=REGEXP' runs only the tests matching REGEXP.
BATCH = $(EMACS) -Q --batch -l test/nael-batch.el

.PHONY: check compile test clean

check: compile test

compile:
	$(BATCH) -f nael-batch-compile

test:
	NAEL_TEST_SELECTOR='$(SELECTOR)' $(BATCH) -f nael-batch-test

clean:
	rm -f nael/*.elc test/*.elc
