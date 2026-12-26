# Mathematics · Year 3

This collection covers eight courses in nine volumes. General topology leads to a second volume on loops, surfaces and coverings. The 122 chapters include 927 named results. Each chapter pairs mathematical arguments with Lean code and includes worked practice and scope notes.

| Semester | Read in Verso | Lean | Chapters | Named results |
| --- | --- | --- | ---: | ---: |
| 1 | [Probability and Measure](https://aitobit.github.io/math-books/MathBooks/Probability/) | [Source](MathBooks/Probability.lean) | 14 | 120 |
| 1 | [General Topology](https://aitobit.github.io/math-books/MathBooks/Topology/) | [Source](MathBooks/Topology.lean) | 15 | 155 |
| 1 | [Loops, Surfaces and Coverings](https://aitobit.github.io/math-books/MathBooks/Loops/) | [Source](MathBooks/Loops.lean) | 12 | 85 |
| 1 | [Differential Equations and Boundary Data](https://aitobit.github.io/math-books/MathBooks/Equations/) | [Source](MathBooks/Equations.lean) | 16 | 97 |
| 2 | [Differential Geometry of Curves and Surfaces](https://aitobit.github.io/math-books/MathBooks/Curves/) | [Source](MathBooks/Curves.lean) | 13 | 106 |
| 2 | [Fourier Analysis](https://aitobit.github.io/math-books/MathBooks/Fourier/) | [Source](MathBooks/Fourier.lean) | 15 | 101 |
| 2 | [Numerical Analysis](https://aitobit.github.io/math-books/MathBooks/Numerical/) | [Source](MathBooks/Numerical.lean) | 11 | 117 |
| 2 | [Operations Research](https://aitobit.github.io/math-books/MathBooks/Operations/) | [Source](MathBooks/Operations.lean) | 14 | 86 |
| 2 | [Statistical Inference](https://aitobit.github.io/math-books/MathBooks/Inference/) | [Source](MathBooks/Inference.lean) | 12 | 60 |

## Reading and checking the books

[Browse the proof index](Verification.md) · [Study with hints](https://aitobit.github.io/math-books/study/Year3/) · [Open the online verification page](https://aitobit.github.io/math-books/verification/)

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
