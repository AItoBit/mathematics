# Mathematics · Year 3

This collection covers seven courses in eight volumes. General topology leads to a second volume on loops, surfaces and coverings. The 61 chapters include 319 named results. Each chapter pairs mathematical arguments with Lean code and includes worked practice and scope notes.

| Semester | Volume | Chapters | Named results |
| --- | --- | ---: | ---: |
| 1 | [Probability and Measure](MathBooks/Probability.lean) | 7 | 53 |
| 1 | [General Topology](MathBooks/Topology.lean) | 8 | 50 |
| 1 | [Loops, Surfaces and Coverings](MathBooks/Loops.lean) | 6 | 33 |
| 1 | [Differential Equations and Boundary Data](MathBooks/Equations.lean) | 11 | 45 |
| 2 | [Differential Geometry of Curves and Surfaces](MathBooks/Curves.lean) | 5 | 26 |
| 2 | [Fourier Analysis](MathBooks/Fourier.lean) | 8 | 40 |
| 2 | [Numerical Analysis](MathBooks/Numerical.lean) | 6 | 39 |
| 2 | [Operations Research](MathBooks/Operations.lean) | 10 | 33 |

## Reading and checking the books

[Open the index of all 319 formal results](Verification.md) for links to the statements, proofs and axiom dependencies.

Open [the entry point](MathBooks.lean) or one of the files above in a Lean editor. Choose a reading route, try the exercises before reading the hints, then compare the proof with its formal version. The [companion library](https://github.com/AItoBit/math-books/tree/main/Year%203) contains the print edition and shared reader.

Use Python 3.10 or later and the pinned Lean toolchain. From this directory run

~~~sh
lake exe cache get
lake build
python tools/third_year.py
lake build :literateHtml
python -m http.server 8000 --bind 127.0.0.1 --directory .lake/build/literate-html
~~~

Open [the local reader](http://127.0.0.1:8000/). The last two commands are optional for proof checking. The axiom report in .lake/build/third-year.json lists each declaration by chapter. The script rejects unexpected dependencies outside the standard propext, Classical.choice and Quot.sound. Lean checks the formal statements. The diagrams, prose and scope of each interpretation require separate review.

## Scope of the edition

The modules are new teaching sequences with adapted proofs from the third-year collection at revision 18864285e68a6fa27bd9a294659cf79518f14324, distributed under Apache-2.0. The counts apply to the named declarations in this project. The existing chapter directories remain independent.
