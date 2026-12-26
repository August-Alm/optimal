# Optimal

This is an experimental compiler for a functional programming language,
based on optimal reduction.

## Usage

```bash
make -C SINE sine
opam exec -- dune exec optimal -- examples/sharing.opt examples/sharing.sine
./SINE/sine examples/sharing.sine -s
```

The compiler emits direct sharing graphs. Rebuild SINE before running these
images: the old eager runner may expand discarded recursion. Set `SINE_PROFILE=1`
to see definition expansions and fan commutations grouped by compilation site.
Run `opam exec -- dune runtest` for the compiler and native readback tests.