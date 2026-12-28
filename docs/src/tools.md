# Tools and diagnostics

Run commands from the repository root with the compiler dependencies installed.
`opam exec -- dune exec optimal --` runs the checkout's compiler; the
remaining arguments have this shape:

```text
optimal [--native [--report] | --library NAME] [--fold MODE] [-l FILE]... SOURCE [OUTPUT]
```

The default output is a `.sine` image. An `.olib` output selects library
compilation; `--library NAME` sets an explicit module name. `--native`
produces a standalone executable, by default `SOURCE.exe` in place of
`SOURCE.opt`. `-l` supplies an artifact, while the source `import` selects
the module. `--report` requires `--native`.

## Read the first failing stage

```text
error[E0301]: expected `int`, found `bool`
 --> example.opt:1:21, in main
  |
1 | def main: int = 1 + true
  |                     ^^^^
```

Here the annotation is consistent with the left operand. The highlighted
right operand violates the expected type. For an interface mismatch, inspect
both locations: changing a private implementation may be preferable to
changing the public contract.

| Code | First check |
| --- | --- |
| `E01xx` | Input, tokens and layout. Inspect the line before an unexpected dedent. |
| `E02xx` | Resolution. Check the module path, exports, imports and sibling signature. |
| `E03xx` | Types and signatures. Try an explicit type argument or a local annotation. |
| `E04xx` | Ranks and layouts. Read the notes for the whole definition group; see [Working with ranks](ranks.md). |

## VS Code and other clients

With Node.js 22 or later and the VS Code CLI:

```sh
npm --prefix editors/vscode ci
opam exec -- npm --prefix editors/vscode run package
code --install-extension editors/vscode/optml.vsix --force
```

Reload the window and open a saved `.opt` or `.opti` in a trusted workspace.
The server checks unsaved edits in both halves of a library. Completion uses
the current scope; hover prefers local documentation over embedded text.
Imports still use compiled interfaces. Rebuild a changed dependency before
investigating a stale type in its client.

Set `optml.libraryPaths` for additional artifact directories and
`optml.serverPath` to override the bundled binary. Run **OptML: Restart
Language Server** after changing either. Other editors can launch
`opam exec -- dune exec optml-lsp` over stdio with full-document sync.