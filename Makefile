EMACS ?= emacs

# Run `make check' from the repository root.  Optional packages, such
# as Tempel for its tests, are taken from your package directory; set
# NAEL_PACKAGE_DIR to another one, or to "none" to use no packages.
# `make test SELECTOR=REGEXP' runs only the tests matching REGEXP, and
# `make integration' runs the tests that start a real Lean server.
# `make indent-corpus' compares the indentation with real Lean code, by
# default the Init and Std libraries of the toolchain of `lean' in PATH;
# set CORPUS to other directories, separated by colons, and
# SIGNATURE_OFFSET and BRACKET_OFFSET to the corpus's style of
# continuing signatures and bracketed lists (default 4 and 2, as in
# Lean's code, or align).
BATCH = $(EMACS) -Q --batch -l test/nael-batch.el

.PHONY: check compile test integration indent-corpus clean

check: compile test

compile:
	$(BATCH) -f nael-batch-compile

test:
	NAEL_TEST_SELECTOR='$(SELECTOR)' $(BATCH) -f nael-batch-test

# Tests with a real Lean server; they need `lean' in PATH.
integration:
	NAEL_TEST_SELECTOR='$(SELECTOR)' $(BATCH) -f nael-batch-integration

# How Nael's indentation compares with real Lean code; see
# test/nael-indent-corpus.el.  The lines that differ go to
# indent-corpus.txt.
indent-corpus:
	NAEL_CORPUS='$(CORPUS)' NAEL_SIGNATURE_OFFSET='$(SIGNATURE_OFFSET)' NAEL_BRACKET_OFFSET='$(BRACKET_OFFSET)' $(BATCH) -l test/nael-indent-corpus.el -f nael-indent-corpus-batch

clean:
	rm -f nael/*.elc test/*.elc
