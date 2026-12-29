# The OptML Book

*Functional programming, dependent types and optimal reduction*

The central innovation in OptML (pronounced *optimal*) is a **static rank
analysis** that eliminates the need for the expensive runtime bookkeeping
in Lamping's algorithm for optimal reduction.

Consider applying the same function to two different arguments. Some
reductions inside the function body can be shared across both applications.
The difficulty is keeping track of which copies belong together as reduction
proceeds. Lamping's algorithm uses bookkeeping agents to maintain that
information as the graph changes.

OptML instead restricts which programs it accepts. The intuition is similar
to that of sized types: the compiler infers and checks ordering constraints
before execution. Where sized types can establish that recursive calls
consume smaller inputs, OptML's ranks constrain how duplication can be
nested. For programs that pass the check, the compiler can label the fans
in the interaction net so that the runtime needs no bookkeeping agents to
decide how two fans interact.

This is the performance argument behind OptML. Fan interactions still cost
time, but they no longer entail a separate, input-dependent sequence of
bookkeeping reductions. By removing that source of overhead and variability,
OptML aims for **faster, more predictable execution** than earlier prototype
languages based on optimal reduction.

The OptML project explores this trade-off from two perspectives.

**For the programmer**, how restrictive do the rank rules feel in practice?
Can we still pass a function to a recursive traversal, build a closure over
local state, or factor out a common pattern without having to think about
the graph the compiler will produce? The question is whether we can keep
the ergonomics of functional programming, and what we have to change when
a familiar idiom runs up against a rank restriction.

**For the compiler writer**, moving bookkeeping out of the runtime opens up
a different set of questions. How do we infer ranks for a higher-order
function whose callers we haven't seen? What must a separately compiled
library tell the linker? Which optimizations become possible when the
compiler can reduce an interaction net before execution? And when two
computations share a graph, how much of their work can proceed in parallel?

The two parts of this book follow those perspectives. **Programming in OptML**
assumes familiarity with ADTs, polymorphism and higher-order functions. It
starts with [running your first program](first-program.md). **Compiler
architecture** follows [the compilation pipeline](architecture.md) from
source declarations through linking and optimization to reduction in PINE.