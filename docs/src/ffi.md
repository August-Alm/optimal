# The C interface

OptML has two routes to C. A pure operator participates in graph reduction.
An effectful operation requires a world token. The distinction determines
when a call may run, which thread may run it, and what the compiler can fold.

## A pure operator: byte comparison

`stdlib/string.opt` names a registered operation, not an arbitrary C symbol:

```optml
external compare : string -> string -> int = "STRCMP"
```

`runtime/operators.def` connects this name to both implementations:

```c
CUSTOM(STRCMP, 64, String, String, Int, string_compare)
```

The C preprocessor generates the OCaml registry from `operators.ml.in` and
the runtime dispatch from the same list. The compiler checks the declared
signature. `runtime/operators.h` implements `string_compare` as a function
of two `port` arguments returning a `port`. It compares the common prefix,
breaks ties by length, drops both input references and returns a tagged number.

For a new operator, reserve a stable custom code in `64` through `2047`.
Use `Ignored` for the right input of a unary operation. Consume each buffer
reference exactly once, either returning it or dropping it. The function
must be pure and thread-safe. Add matching reference and folding semantics
in `lib/erased/primitive.ml` if the compiler should evaluate known operands.
Rebuild the compiler and runtime together: an image contains opcodes, not
the source-level names or C implementations.

## An effect: reading a handle

The private implementation of `Io` declares:

```optml
external native_read: int -> int -> world -> world * (int * string) = "READ"
```

`world_operators` in `lib/lang/ast.ml` assigns `READ` slot 8. The runtime
extension table in `runtime/io.h` maps that slot to `handle_read`. The
ordinary arguments identify a handle and a byte limit. `PUSH` stages the
arguments and `CALL` invokes the registered `port (*)(port *)` function,
clears the argument stack and pairs the result with the threaded token.
The handler returns a status and buffer. The OptML wrapper turns a failing
status into an `Io.error`, leaving the token private.

The runtime has 64 call slots and a 16-entry argument array. A new effect
requires agreement on slot, argument order, ownership and result layout
on both sides. The handler owns incoming buffer references. Effects cannot
be implemented as shortcuts in the pure operator table: the scheduler
relies on the distinction when deciding which work can leave the caller.