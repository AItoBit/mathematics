# Linear Algebra with Lean 4

An original companion textbook to the selected formalizations of Axler's *Linear Algebra Done Right* (4th ed.). The pilot covers chapter 1, sections 1A–1C, with all 22 declarations in the three source files (20 theorems, one abbreviation, one construction). It includes natural-language proofs and original Lean snippets.

## Build locally

Install TeX Live (LuaLaTeX, latexmk, fontspec, fvextra, ams packages, hyperref) and the DejaVu Sans Mono font. From this directory:

```sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error main.tex
```

The expected output is `main.pdf`. Alternatively upload `main.tex` to Overleaf, select LuaLaTeX and compile. Font availability may require adjustment.

## Source and verification

- `main.tex`: first chapter with prose, mathematics and Lean excerpts.
- `theorem-map.json`: declaration-to-source map.
- `../01_Vector_Spaces/`: authoritative existing Lean source files.

The chapter is an editorial draft, not a verified release. The Lean files were copied from the repository, not recompiled, and the LaTeX build was not executed. Confirm each proof against the project's pinned Lean/Mathlib environment, check the PDF (especially Unicode glyphs), and review the mathematical exposition before publishing.

The separate directory named `Linear Agebra Done Right` (with a spelling error) has not yet been reconciled with this directory. Future chapters must be inventoried and checked before inclusion. No existing formalization is modified.

## Next steps

Complete the other formalized chapters in dependency order; generate an audited coverage manifest; add automated Lean and LaTeX builds; publish PDFs and an HTML reading edition via the central Mathematics Degree website. The book is independently written rather than a reproduction of Axler's text. Verify licensing and attribution before public releases.
