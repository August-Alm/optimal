# Running your first program

Here is `examples/first.opt`. It uses the standard library to sum a list
of integers:

```optml
{{#include ../../examples/first.opt}}
```

`import Stdlib` makes the standard library available as a module.
`open Stdlib` brings its exports into scope, so we can write `List.foldl`,
`Cons` and `Nil` without the `Stdlib.` prefix.

The program's entry point is `main`. Starting with `0`, `List.foldl`
applies `add` to the accumulator and each element in turn. The result is
`add (add 0 10) 32`.

## Build the tools and library

Run the following commands from the repository root with an active OCaml
switch, opam, Make and a C compiler:

```sh
opam install . --deps-only
make -C SINE sine
opam exec -- dune build @stdlib
```

The first command installs the compiler's dependencies. The second builds
SINE, the runtime that executes OptML programs. The third compiles the
standard library, including the `stdlib.olib` file we need below.

## Compile and run

```sh
opam exec -- dune exec optimal -- \
	-l _build/default/stdlib/compiled/stdlib.olib \
	examples/first.opt _build/first.sine
```

`dune exec optimal` builds and runs the OptML compiler. Everything after
the second `--` is passed to `optimal`. The `-l` option supplies the compiled
library for `import Stdlib`. The two remaining arguments name the source
file and the output graph image.

Run the image with SINE:

```sh
./SINE/sine _build/first.sine
```

SINE evaluates `main` and prints `42`. Try changing `32` to `7` in
`examples/first.opt`. Repeat just the compile and run commands to get `17`.