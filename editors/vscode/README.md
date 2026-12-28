# OptML

OptML (pronounced “optimal”) language support for VS Code. Open a saved `.opt`
or `.opti` file in a trusted workspace for syntax highlighting and compiler
diagnostics, including unsaved edits. Check the Problems panel for details.

Type a prefix or a module name followed by `.` for completions. Hover over a
name to see its signature and Markdown documentation. Place `(** ... *)`
immediately above a declaration in an `.opti` file:

```optml
(** Opens a file handle at the supplied path using the given `mode`. *)
val open_file: string -> mode -> t<handle>
```

Blank lines inside a block separate paragraphs. A blank line after the block
detaches it. Preceding and trailing `//` comments still work. Rebuild older
libraries with the v11 `.olib` format to include the public signature text.
Local `.opti` files and unsaved edits override the embedded documentation.

The extension includes the compiler's language server and compiled standard
library for the packaging machine's platform. Set `optml.libraryPaths` for
additional directories of `.olib` files. Use `optml.serverPath` to select a
different server. Run **OptML: Restart Language Server** after changing settings.