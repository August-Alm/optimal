# Building The OptML Book

Install the compiler dependencies (`opam install . --deps-only`) and
[mdBook 0.4.52](https://github.com/rust-lang/mdBook/releases/tag/v0.4.52).
From the repository root:

```sh
make -C docs build
make -C docs serve
```

Open `docs/book/index.html` directly or visit <http://127.0.0.1:3000> while
serving. Use `MDBOOK=/absolute/path/to/mdbook` to select a local binary.
The first build downloads and verifies Mermaid. Equations use mdBook's
MathJax integration, which requires network access when reading.

Edit [contents.md](contents.md) and the Markdown chapters in `src/`.
Use `optml` for code fences and `mermaid` for diagrams. The build creates
`src/SUMMARY.md` and `src/reference/` from `stdlib/*.opti` using the compiler
parser and the language server's documentation extractor. Edit the signatures,
not the generated pages. Run `make -C docs reference` after changing signatures
or the chapter list during live preview.

## GitHub Pages

In the repository's **Settings > Pages**, choose **GitHub Actions** as the
source. The [workflow](../.github/workflows/documentation.yml) checks pull
requests and publishes the static book on pushes to `main`. To publish after
enabling Pages, run **The OptML Book** manually on `main` in the Actions tab.
The deployment job reports the published URL. No output branch is needed.