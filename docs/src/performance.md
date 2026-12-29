# Performance

Two questions matter when estimating the cost of an OptML program. Which
computations does the result actually require? Of those, which can run as
fast native loops instead of individual graph interactions?

## From source to a sharing graph

Consider `examples/sharing.opt`. How many times will `triangular 100` run?

```optml
{{#include ../../examples/sharing.opt}}
```

Start at `main` and follow the demand for its result. To choose a branch,
`again` needs `k`. While `k` is positive, it passes a new `sweep` expression
as `last` and discards the old one. Passing that expression does **not**
require computing its sum. Only at `k = 0` does `again` return `last`,
so only the final sweep is demanded. The countdown still takes 10,000
recursive steps.

Now look inside that sweep. It applies the same function to `100`, `99`,
and so on down to `1`. Each application needs a different `x`, but
`triangular 100` does not depend on `x`. The graph lets all 100 applications
share that computation. This is a different saving: the earlier sweeps
were **unused**, whereas this sum is **used many times but computed once**.

The shared value is `5050`, and the arguments themselves sum to `5050`:

\\[
\\sum_{x=1}^{100} (5050 + x) = 100 \\cdot 5050 + 5050 = 510050.
\\]

## Observe the work

First disable static folding so that work done by the compiler does not
obscure what happens at runtime:

```sh
opam exec -- dune exec optimal -- --fold off examples/sharing.opt _build/unfolded.sine
SINE_PROFILE=1 ./SINE/sine _build/unfolded.sine -s
```

The answer is `510050`. `-s` reports interactions, elapsed time and
throughput. Interactions include graph bookkeeping, so they are not a
count of source-level calls. `SINE_PROFILE=1` also reports how often SINE
expands each numbered definition. In this build the counts are:

| Definition | Expansions | Why |
| --- | ---: | --- |
| `main` | 1 | Enter the program. |
| `again` | 10,001 | Count down from 10,000 through zero. |
| `sweep` | 101 | Traverse 100 arguments and reach the base case once. |
| `triangular` | 101 | Compute one triangular number, including its base case. |

Try changing `again 10000 0` to `again 1 0` and recompiling. The countdown
shrinks, but the final sweep and its shared sum require the same work.
Then restore the original program and compare with default folding:

```sh
opam exec -- dune exec optimal -- examples/sharing.opt _build/sharing.sine
SINE_PROFILE=1 ./SINE/sine _build/sharing.sine -s
```

Folding can move work to compile time or change the graph that gets copied.
Keep the folding mode fixed when comparing execution strategies.

## Native integer loops

By default the compiler emits a graph image. With `--native` it compiles
eligible scalar functions to C and links them with the graph and SINE into
a standalone executable. Ask the compiler which functions it selected:

```sh
opam exec -- dune exec optimal -- --native --report examples/sharing.opt _build/sharing-native
_build/sharing-native -s
```

Here only `triangular` becomes native. `sweep` takes a function argument,
and `again` builds a call to `sweep` that may never be needed. SINE still
decides when the shared sum is demanded. Once demanded, the native code
computes it without returning to the graph for each addition. Since the
addition follows the recursive call, `triangular` uses an explicit stack
for the pending additions.

For a direct loop, look at `examples/map_parallel.opt`. It maps an integer
function over a list and consumes the result with a strict right fold:

```optml
def iterate (count: int) (value: int): int =
  if count <= 0 then value
  else iterate (count - 1) ((value * 3 + 1) % 100003)

def transform (value: int): int = iterate 500 value
```

```sh
opam exec -- dune exec optimal -- examples/map_parallel.opt _build/map.sine
opam exec -- dune exec optimal -- --native --report examples/map_parallel.opt _build/map-native
./SINE/sine _build/map.sine -s
_build/map-native -s
```

`iterate` and `transform` run as native code while polymorphic `map`
stays in the graph. When a mapped value is demanded, SINE enters `transform`,
which calls `iterate` directly. Each tail call updates `count` and `value`
and jumps back to the loop test. All 500 iterations run before the result
returns to the graph. `--report` explains
whole-function choices before folding. The build summary counts distinct
[region kernels](native.md#extracting-a-region-without-losing-sharing) extracted
after folding. Neither count measures runtime calls.
Compare the answer and elapsed time, not just interaction counts: an entire
native loop can run without incrementing SINE's counter for its iterations.

## Make the hot path visible

Use a named, monomorphic helper with fully applied `int`, `float` or `bool`
arguments and a scalar result. Keep list traversal and IO outside the loop.
Prefer tail calls when possible. A parameter needed only in one branch can
prevent extraction: eager evaluation might force a diverging argument.
The compiler examines reachable linked graphs, including functions from
separately compiled libraries. Use `--native --report` on the client to see
which imported functions and specialized instances were selected.

## Measure the graph separately

```sh
SINE_PROFILE=1 ./SINE/sine _build/map.sine -s
SINE_WORKERS=8 SINE_PROFILE=1 ./SINE/sine _build/map.sine -s
```

Look for actual handoffs. Two expensive operands may still share a producer
that prevents separation. Conversely, a list fold can expose independent
work even without a balanced tree. Faster native kernels may leave too little
work per task to justify parallelism. Time repeated runs without profiling
on the same machine and keep the input and folding mode fixed.

For a graph-heavy program, compare default folding with `--fold off`.
Passing a named callback unchanged through recursion can enable linker
specialization even with folding disabled.

## Reproducing the benchmarks

The default is one worker. Set `SINE_WORKERS` at execution time without
recompiling. `SINE_PROFILE=1` includes fan commutations by compilation site.
The repository includes three comparisons to run from its root:

- `opam exec -- perl examples/bench_iterate.pl` compares the graph, a
  handwritten C operator, automatic native extraction and OCaml.
- `opam exec -- perl examples/bench_percent.pl` compares graph, native and
  OCaml execution on binary input. Byte classification can run in native
  code even though string operations still use SINE operators.
- `opam exec -- perl examples/bench_fold_map.pl` compares `foldr` with
  `fold_map` using one and eight workers. Timings include construction;
  the script checks answers and profiles worker tasks separately.