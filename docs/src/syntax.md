# Syntax and inference

An executable is a sequence of declarations followed by `def main`. A library
has a separate [public signature](modules.md). Names of types and values start
with a lowercase letter or underscore; constructors and modules start with
an uppercase letter. Type parameters start with an apostrophe.

```optml
type tree<'a> =
  | Leaf: 'a -> tree<'a>
  | Fork: tree<'a> -> tree<'a> -> tree<'a>

def map<'a, 'b> (f: 'a -> 'b) (tree: tree<'a>): tree<'b> =
  match tree with
  | Leaf value => Leaf (f value)
  | Fork l r => Fork (map f l) (map f r)

def main: tree<int> =
  let inc = fun x => x + 1
  map inc (Fork (Leaf 20) (Leaf 21))
```

## Binders and layout

`def f (x: A) (y: B): C = body` is shorthand for a definition of type
`A -> B -> C` with body `fun (x: A) (y: B) => body`. Arrows associate right,
application left. `f ()` passes the sole inhabitant of `unit`. Definitions
can refer to themselves. Use `and` for other members of a recursive group.

Indent multiline bodies and align sibling arms or steps. A local `let`
continues on the next aligned line without `in`. `//` comments run to the
end of a line. Blank lines and comments don't open layout blocks.

Top-level definitions must be fully annotated. A local lambda can mix typed and
untyped parameters. The checker uses the expected type and supplied arguments
to infer type arguments for functions and constructors; `map<int, int> inc`
makes the instantiation explicit. Local bindings are monomorphic: move a
helper to a `def` with explicit type parameters to use it at several types.

## Patterns and products

`Fork l r` above takes two fields. A constructor declared with domain
`tree<'a> * tree<'a>` takes **one** field, matched as `Fork (l, r)`.
Constructors can be partially applied. Tuple patterns can nest, but use a
second `match` to inspect a constructor inside a constructor. `_` ignores
a field without demanding it. A final wildcard arm covers remaining cases.
The result type of a match comes from context or the first reachable arm.

Products are flat: `int * bool * string` differs from `int * (bool * string)`.
Records are nominal. Supply every field exactly once, in any order. Without
an expected type, the labels must determine a unique visible nongeneric record.

```optml
type box<'a> = { value: 'a; tag: int }

def main: int =
  let box: box<int> = { tag = 0; value = 42 }
  box.value
```

## Expressions

From tightest to loosest: field projection, application, unary `-`,
`* / %`, then `+ - ++`, then one comparison (`=`, `==`, `!=`, `<`, `<=`,
`>`, `>=`). Parenthesize a negative argument: `f (-1)`. Use `if ... then ... else ...`
for conditional evaluation. Equality is not generic structural equality.

`int` is signed and wraps at 60 bits. `float` keeps the upper 60 bits of an
IEEE double after each operation. Write `2.0` or `6.02e23`; integers don't
implicitly convert. `bool` literals are `true` and `false`. A `string` holds
bytes: literal text is UTF-8, `\xFF` inserts one byte, `\u{03BB}` encodes a
Unicode scalar and `++` concatenates. Use `String.equal` for byte equality.

## Do syntax

`do M` is syntactic sugar for calls to `M.bind` and `M.return`. The module
`M` determines what those calls mean. For example, this block uses `Io`
to read a chunk of input and write it back:

```optml
import Io

def main: Io.t<unit> =
  do Io
    let! bytes: string = Io.read
    let! _ = Io.write bytes
    return ()
```

The same definition without the sugar is:

```optml
def main: Io.t<unit> =
  Io.bind Io.read (fun bytes => Io.bind (Io.write bytes) (fun _ => Io.return ()))
```

Put the first step on a new line, indented beyond `do`. Align subsequent
steps with it. A dedent ends the block.

- `let! x = e` becomes `M.bind e (fun x => rest)`. An annotation on `x`
  describes the value passed to the continuation: `bytes` is a `string`,
  while `Io.read` has type `Io.t<string>`.
- `match! e with` binds the result of `e` to a fresh name, then matches
  that value. Ordinary `let` and `match` do not call `M.bind`.
- End each path with `return v` to produce `M.return v`, or `return! e`
  to use an existing computation unchanged. Here `let! _` discards the
  byte count returned by `Io.write`. The last line could equally be written
  `return! Io.return ()`.

The generated lambdas obey the usual rank and capture rules. For when
I/O actions run and what determines their order, see
[I/O effects](io-effects.md#sequencing-effects).