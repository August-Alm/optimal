# OptML

OptML (pronounced “optimal”) language support for VS Code. Open a saved `.opt`
or `.opti` file in a trusted workspace for syntax highlighting and compiler
diagnostics, including unsaved edits. Check the Problems panel for details.

The extension includes the compiler's language server and compiled standard
library for the packaging machine's platform. Set `optml.libraryPaths` for
additional directories of `.olib` files. Use `optml.serverPath` to select a
different server. Run **OptML: Restart Language Server** after changing settings.