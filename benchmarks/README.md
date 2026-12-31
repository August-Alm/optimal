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

After one warm-up per configuration, the runner rotates the order over three
measured rounds. Each invocation has a 30-second limit. Wall time includes
process startup and IO, not compilation. Peak RSS is the maximum resident set
size for that process, in MiB, not cumulative allocation or virtual memory.
The terminal shows medians of both metrics. Each successful run replaces
`benchmarks/results.csv` with the individual measurements.