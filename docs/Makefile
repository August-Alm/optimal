MDBOOK ?= mdbook
MERMAID = src/mermaid.min.js
MERMAID_SHA256 = d0830a6c05546e9edb8fe20a8f545f3e0dc7c4c3134d584bad9c13a99d7a71e0

.PHONY: build serve reference
build: reference $(MERMAID)
	$(MDBOOK) build

serve: reference $(MERMAID)
	$(MDBOOK) serve --hostname 127.0.0.1 --port 3000

reference:
	cd .. && opam exec -- dune exec bin/reference.exe

$(MERMAID): Makefile
	curl -fsSL https://cdn.jsdelivr.net/npm/mermaid@11.12.2/dist/mermaid.min.js -o $@.tmp
	printf '%s  %s\n' $(MERMAID_SHA256) $@.tmp | shasum -a 256 -c -
	mv $@.tmp $@