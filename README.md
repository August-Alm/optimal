# Optimal

This is an experimental compiler for a functional programming language,
based on optimal reduction.

Install the build dependencies with `opam install . --deps-only`.
The library codec uses `yojson` and `ppx_deriving_yojson`. The
frontend uses Menhir and Sedlex.

## Usage

Build the runtime with
```bash
make -C SINE sine
```

Compile and run an executable (a source file with a 'main' function) with
```bash
opam exec -- dune exec optimal -- examples/sharing.opt examples/sharing.sine
./SINE/sine examples/sharing.sine -s
```

The compiler emits direct sharing graphs. Set `SINE_PROFILE=1`
to see definition expansions and fan commutations grouped by compilation site.
Run `opam exec -- dune runtest` for the compiler and native readback tests.

## Separate compilation

A library contains ordinary type declarations and definition groups, without `main`. For example, `math.opt`:

```ocaml
def twice : int -> int = fun (x:int) -> x + x
```

A client `client.opt` imports the compiled module by name:

```ocaml
import Math
def main : int = Math.twice 21
```

```sh
opam exec -- dune exec optimal -- math.opt math.olib
opam exec -- dune exec optimal -- client.opt
./SINE/sine client.sine -s
```

An `.olib` output selects a library build and derives `Math` from `math.opt`.
`import Math` looks for `math.olib` beside the source. Add `open Math` after
the import to write `twice 21`. Qualified types and constructors work too:
`Boxes.box<int>`, `Boxes.Box<int>(21)` or `Boxes.box.Box<int>(21)`.
The client needs no library source and produces a standalone SINE image.
Use `--library NAME` to set the module name and `-l FILE` to supply artifacts
in other locations. These flags do not put names into scope:

```sh
opam exec -- dune exec optimal -- --library stats -l math.olib stats.opt
opam exec -- dune exec optimal -- -l stats.olib -l math.olib report.opt
```

Dependencies are resolved beside the importing artifact or from `-l` files in
any order. Only imported libraries and their dependencies are recorded.
Rebuild dependents when a required artifact changes. Imports and opens are
lexical, not re-exported. `module Alias = Math` explicitly exports an alias.

## Signatures and functors

```ocaml
signature Op = sig
	val step : int -> int
end

module Inc : Op = struct
	def one : int = 1
	def step : int -> int = fun (x:int) -> x + one
end

module Twice = functor (X : Op) => struct
	def run : int -> int = fun (x:int) -> X.step (X.step x)
end

module AddTwo = Twice(Inc)
def main : int = AddTwo.run 40
```

`Inc.one` is private. Signatures can specify abstract families (`type t`),
constructor declarations, polymorphic values and nested modules. Abstract
families hide constructors. Functors take structures and can return another
functor. A library can export signatures and functors: omit `main` above,
compile as `ops.olib` from `ops.opt`, then use `import Ops` and
`module AddTwo = Ops.Twice(Ops.Inc)` in another file. Application relocates
compiled references and checks the argument's rank constraints. Same-group
recursion remains monomorphic. Rebuild older artifacts for format v3.

The versioned JSON artifact contains named data declarations, dependency
fingerprints, signatures, one symbolic rank scheme per group, and graph
templates with leading parameter kinds, local fan labels and symbolic reference tables. It contains
no expression bodies. Fan paths are represented by the graph wiring itself.
The checksum detects accidental changes; it does not authenticate code. Use
only trusted artifacts and images.

## Compiler stages

The directories under `lib` own the representations. The top-level modules
transform between them:

| Module | Transformation |
| --- | --- |
| `Elaborate` | Scoped module syntax to `modules` interfaces and compilation plans |
| `Desugar` | `lang` syntax to `core` terms and relative references |
| `Analyze` | Local let elimination and checking to `analysis` rank schemes |
| `Lower` | Core expressions to `templates` with local references and fans |
| `Package` | Checked groups and templates to a `library` artifact |
| `Compile` | Client source and `linker` imports to an admitted graph entry point |
| `Link` | Reachable templates to `instances` with reference and fan relocations |
| `Emit` | Relocated instances to a `sine` image |

Each imported use gets fresh rank variables and layout rows. The client solves
the combined constraints, but never rechecks or lowers imported bodies.
SINE still assigns fresh fan identities at expansion.

## Static arguments

After rank checking, the linker specializes direct recursive calls such as
`map<day, day> increase ds`. It checks the compiled wiring: a function
parameter must be forwarded unchanged at the same position on every self-call
and otherwise used only as a function. Its actual argument must be a direct
reference to a definition with a leading lambda. Captured closures, shared
arguments reached through a fan, and changing parameters stay dynamic.

The linker removes the static binder, its fan tree and the corresponding
applications, and wires the callback's named reference into each use. This
shares code, not a single runtime evaluation of the callback. Calls with the
same callee, positions and callback targets reuse one graph instance across
erased types. Distinct callbacks can produce distinct instances, including
when the callee and callback come from separate libraries. The linker creates
at most 64 specialized variants per image and retries without specialization
if the image runs out of static fan labels.