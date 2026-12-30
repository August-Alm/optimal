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

**Once execution starts, `Io.bind` guarantees order.** PINE runs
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

The public signature hides the token, action constructor and native
transitions. To try the example, build `@stdlib` first. It places `Io`
and its dependencies in the same directory:

```sh
opam exec -- dune exec optimal -- -l _build/default/stdlib/compiled/io.olib examples/hello.opt _build/hello.pine
printf hello | ./PINE/pine _build/hello.pine
```

`Io.write` and `Io.write_error` return byte counts. `Io.put_str` and
`Io.put_line` return `unit`; only the latter appends a newline. `Io.get_line`
removes the terminating LF and fails with `Io.EndOfFile` when no bytes remain.

## Command-line arguments

`Io.get_args: Io.t<List.t<string>>` returns the program arguments in order,
without the executable name or graph image path. Each read returns the same
list. No arguments gives `List.Nil`; an empty argument is still one string.

```optml
import Io
import List

def first (args: List.t<string>): string =
  match args with
  | List.Nil => "No arguments"
  | List.Cons value _ => value

def main: Io.t<unit> =
  do Io
    let! args = Io.get_args
    return! Io.put_line (first args)
```

Both invocations print `two words`:

```sh
./PINE/pine first.pine 'two words' 42
./first 'two words' 42
```

Both runners reserve a leading `-s` for timing. An optional `--` ends
runtime options: `./first -- -s` prints `-s`, and `./first -s -- -s`
also reports timing on standard error. After the first program argument,
neither `-s` nor `--` has any special meaning.

## Files and errors

Use `Io.with_file` when several operations share a handle. It opens once
and closes on both success and I/O failure:

```optml
import Io

def write_lines (file: Io.handle): Io.t<unit> =
  do Io
    let! _ = Io.write_handle file "First\n"
    return! Io.write_handle file "Second\n"

def main: Io.t<unit> = Io.with_file "output.txt" Io.Write write_lines
```

For a single operation, `Io.read_file`, `Io.write_file` and `Io.append_file`
manage the handle themselves. Writes are not atomic: failure can leave a
prefix on disk. For manual control use `Io.open_file` and `Io.close_handle`.
The runtime reserves three slots for standard streams and allows 253 other
open handles. Reusing a slot never makes an old handle valid again.

`Io.catch` receives an error with `kind`, `operation`, `message` and `code`
(the OS error number, or `-1` for end of file). Recover only from the errors
you expect and propagate the rest:

```optml
import Io

def recover (err: Io.error): Io.t<string> =
  match err.kind with
  | Io.NotFound => Io.return "missing"
  | _ => Io.fail err

def main: Io.t<unit> =
  do Io
    let! bytes = Io.catch (Io.read_file "input.txt") recover
    return! Io.put_line bytes
```

`Io.finally action cleanup` runs cleanup after the action returns a result.
`Io.bracket acquire release body` runs release only if acquisition succeeded.
If the body and cleanup both fail, the body's error wins. These guarantees
cover synchronous I/O errors, not process termination. An uncaught error
is printed to standard error and the program exits with status 1.