# I/O effects

An `Io.t<'a>` is a description of an action that can produce an `'a`.
**Constructing an action does not perform it.** For example, binding
`Io.write "hello"` to a local name with `let` prints nothing. If the
program never runs that action, nothing is written. If it runs the same
action twice, it writes `hello` twice. Sharing the description does not
share the result of performing it.

## Sequencing effects

```optml
{{#include ../../examples/hello.opt}}
```

**Once execution starts, `Io.bind` guarantees order.** SINE runs
`main: Io.t<unit>` by supplying a single, private *world token*. Each
operation needs that token and passes it on when it finishes. The read
therefore completes before the write starts. Even if the write used a
constant string instead of `bytes`, it would still wait for the read.
Ignoring the write's result does not skip the write.

This guarantee concerns effects, not the evaluation order of every pure
expression. Pure work can still be evaluated on demand. If the read fails,
`Io.bind` propagates the error without running the write. `Io.catch` can
run a recovery action instead.

This program copies **one chunk**, not necessarily all of stdin. `Io.read`
returns at most 4096 bytes, and a short read need not be EOF. Use
`Io.with_file` for scoped handles and `Io.catch` for recovery. See
[Io](reference/io.md) for line endings and cleanup error precedence.