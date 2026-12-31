# OptML and Haskell benchmarks

Run `python3 benchmarks/run.py` from the repository root. Requires macOS or
Linux, Python 3.9+, the project's opam switch and native toolchain, and 64-bit
GHC with `bytestring` (on `PATH` or in `~/.ghcup/bin`).

The runner builds native OptML and GHC `-O2` binaries in `_build/benchmarks`.
It runs both from `benchmarks/inputs` and checks that stdout matches byte for
byte across implementations and worker counts.

| Program | Input | Work measured |
| --- | --- | --- |
| `binary_trees` | Depth `21` | Build and check lazy trees, print checks by depth |
| `sudoku` | `inputs/sudoku.txt` | Read the file and count solvable puzzles without rendering the solutions |
| `matrix_mult` | Size `128` | Transpose the second matrix, multiply two square lists of rows and print every entry |

Both matrix programs default to size `410` when invoked without arguments.
The runner uses `128` to stay within its time limit. Each input row is
`[1..n]`, so column `j` (one-based) of every output row is `j * n * (n + 1) / 2`.

All programs use ordinary lazy source code. Optimizers may share or eliminate
work. These are end-to-end program
times, not measurements of a fixed number of tree allocations.

OptML uses `PINE_WORKERS=1`, `4` and `8`. These are worker counts, not CPU
affinity settings. GHC runs sequentially: `-threaded` and `+RTS -N` alone do
not split pure computations into parallel tasks. No explicit parallelism is
added to either implementation.

## Paired measurements

After one warm-up per distinct configuration, each program gets **4, 6 or
8 measured rounds**. Each round runs GHC once and groups three OptML runs
at each worker count: `default`, `unpacked` (`PINE_PACK=0`) and `repeat`
(identical to `default`). A seeded shuffle orders the groups and the runs
within each group. The next round reverses that order to balance which
variant runs first. Each invocation has a 30-second limit.

The terminal reports default medians and two changes. Within each round,
divide default wall time by unpacked time for **packing**, or by repeat
time for **A/A**. Take the median log ratio across rounds, exponentiate and
subtract one. Negative means faster. A/A measures apparent changes when
nothing changed. Treat a packing change comparable to A/A noise, or an
interval spanning zero, as inconclusive.

The runner uses 4,000 seeded bootstrap resamples of the per-round values
for nominal 95% percentile intervals. After each complete block from round
4 onward, all default wall-time intervals must lie within 3% of their
medians, packing intervals within 3 percentage points of their estimates,
and A/A intervals within 3 percentage points of zero. Otherwise the program
continues to the next block, stopping at 8 even if still noisy. With few
samples and adaptive stopping these intervals describe observed variation,
not a guarantee of statistical significance.

Each successful run replaces `benchmarks/results.csv`. Filter `variant` to
`default` for the standard language comparison. `position` records execution
order within a round. Wall time includes startup and IO, not compilation.
Peak RSS is maximum resident memory in MiB. `cpu_seconds` sums user and
system CPU time; `cpu_per_wall` estimates average CPUs used, not affinity.

Separate untimed OptML runs write `PINE_PROFILE` diagnostics to
`_build/benchmarks/<program>-<workers>-<variant>.profile` for both layouts.
These runs also check stdout but never enter the timing samples.