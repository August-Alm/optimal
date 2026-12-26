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

A client `client.opt` can use the exported names directly:

```ocaml
def main : int = twice 21
```

```sh
opam exec -- dune exec optimal -- --library math math.opt
opam exec -- dune exec optimal -- -l math.olib client.opt
./SINE/sine client.sine -s
```

Both commands accept an optional output path after the source. The second
command needs only `math.olib`, not `math.opt`. The result is an ordinary
standalone SINE image. Libraries can themselves import compiled libraries:

```sh
opam exec -- dune exec optimal -- --library stats -l math.olib stats.opt
opam exec -- dune exec optimal -- -l stats.olib -l math.olib report.opt
```

Pass the complete dependency set explicitly, in any order. Every supplied
library becomes a recorded dependency of a library build. Rebuild dependents
when a required artifact changes. Names are unqualified: library names,
exported member names and data family names must each be unique among the
imports. A library exports all its definitions, so even unused exports must
check with abstract type parameters. Same-group recursion remains monomorphic.

The versioned JSON artifact contains named data declarations, dependency
fingerprints, signatures, one symbolic rank scheme per group, and graph
templates with local fan labels and symbolic reference tables. It contains
no expression bodies. Fan paths are represented by the graph wiring itself.
The checksum detects accidental changes; it does not authenticate code. Use
only trusted artifacts and images.

## Compiler stages

The directories under `lib` own the representations. The top-level modules
transform between them:

| Module | Transformation |
| --- | --- |
| `Desugar` | `lang` syntax to `core` terms and relative references |
| `Analyze` | Local let elimination and checking to `analysis` rank schemes |
| `Lower` | Core expressions to `templates` with local references and fans |
| `Package` | Checked groups and templates to a `library` artifact |
| `Compile` | Client source and `linker` imports to an admitted graph entry point |
| `Link` | Reachable templates to `instances` with reference and fan relocations |
| `Emit` | Relocated instances to a `sine` image |

Each imported use gets fresh rank variables and layout rows. The client solves
the combined constraints, but never rechecks or lowers imported bodies. The
linker shares one erased code template per reachable definition, not one
per type instance. SINE still assigns fresh fan identities at expansion.
No static argument specialization is applied.