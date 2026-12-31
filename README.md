# OptML

OptML (pronounced "optimal") is an experimental functional language that
uses static rank analysis to explore optimal reduction. The OCaml compiler,
`optimal`, targets PINE (Polarized Interaction Net Engine).

[The OptML Book](docs/src/index.md) covers [programming in OptML](docs/src/first-program.md),
the [standard library](docs/src/library.md) and the
[compiler pipeline](docs/src/architecture.md). See the [chapter list](docs/contents.md).

## Prerequisites

- **Compiler and language server:** opam 2 and OCaml 5. The documentation
  workflow uses OCaml 5.4.1. The opam command below installs Dune 3.25 or
  later, Menhir and `menhirLib`, Sedlex, `yojson` and `ppx_deriving_yojson`.
- **PINE and native builds:** a POSIX environment with Make, a GNU C11
  compiler available as `cc` (Clang or GCC), pthreads and the math library.
- **Tests:** Perl for the compiler integration tests. The VS Code client
  and LSP protocol tests use Node.js 22 or later and npm. The standalone
  language server does not need Node.js.
- **Book (optional):** mdBook 0.4.52, `curl` and `shasum`. The first build
  downloads Mermaid. See [building and publishing the book](docs/README.md).

## Build and run

Run commands from the repository root. If you do not already have a suitable
opam switch, initialize opam once and create a local switch:

```sh
opam init
opam switch create . 5.4.1 --no-install
```

Install the dependencies and build the compiler, language server, standard
library and runtime:

```sh
opam install . --deps-only
opam exec -- dune build bin/main.exe bin/lsp.exe @stdlib
make -C PINE pine
```

Compile and run [the first example](examples/first.opt). It prints `42`:

```sh
opam exec -- dune exec optimal -- \
  -l _build/default/stdlib/compiled/stdlib.olib \
  examples/first.opt _build/first.pine
./PINE/pine _build/first.pine
```

Run the compiler tests with `opam exec -- dune runtest`. After a library
format change, rebuild `@stdlib`, recompile local libraries and their clients,
and repackage the editor extension if you use its bundled server.

## Editor setup

For VS Code, install the `code` CLI and run:

```sh
npm --prefix editors/vscode ci
npm --prefix editors/vscode test
opam exec -- npm --prefix editors/vscode run package
code --install-extension editors/vscode/optml.vsix --force
```

Reload VS Code and open a `.opt` or `.opti` file in a trusted workspace.
The extension bundles the server and standard library for the build platform.
Other editors can run `opam exec -- dune exec optml-lsp` over stdio. See
[Tools and diagnostics](docs/src/tools.md) for configuration and import paths.

## Repository map

| Directory | Contents |
| --- | --- |
| [bin](bin/) | Compiler CLI, native C generation, language server and book reference generator |
| [lib](lib/) | OCaml compiler passes, including the [dependent Core](lib/core/spec.md) and [erased language](lib/erased/spec.md) |
| [PINE](PINE/) | C interaction-net reducer, scheduler and standalone runner |
| [formalization](formalization/) | Lean proofs of shared readback and demand-driven completeness for erased Core. Run `lake build` from this directory. |
| [runtime](runtime/) | OptML-specific primitive operators and I/O handlers for PINE |
| [stdlib](stdlib/) | Standard library implementations (`.opt`) and public interfaces (`.opti`) |
| [examples](examples/) | Example programs, libraries and benchmark scripts |
| [benchmarks](benchmarks/) | Paired OptML and Haskell programs, shared inputs and [benchmark runner](benchmarks/README.md) |
| [test](test/) | Compiler, native code and runtime integration tests |
| [editors/vscode](editors/vscode/) | VS Code extension, packaging and LSP protocol tests |
| [docs](docs/) | Book chapters, theme, reference generation and publishing instructions |