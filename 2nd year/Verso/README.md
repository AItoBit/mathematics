# Second-year mathematics in Lean 4

The [six courses](../readme.md) contain 89 lessons and 274 named proofs. Start with the introduction to any module for a reading route. The courses assume familiarity with elementary algebra and use Lean's standard library. The rational and finite models have explicit scope notes. A discrete Stokes identity, for example, has an oriented sum on a fan of triangles as its conclusion.

## Checking the proofs

Use Lean and Lake from the pinned toolchain and Python 3.10 or later. Run these commands in this directory.

~~~sh
lake build
python tools/year2.py
~~~

The [proof index](Verification.md) links to every theorem and records its foundational dependencies. After editing a course, run `python tools/year2.py --update` and review the new entries and source hashes. A successful build checks the formal statements. The interpretation of the prose and the scope of each model still require mathematical review.

## Reading in Verso

~~~sh
lake build :literateHtml
python -m http.server 8000 --bind 127.0.0.1 --directory .lake/build/literate-html
~~~

Open the [local edition](http://127.0.0.1:8000/). The [book collection](https://github.com/AItoBit/math-books/tree/main/Year%202) also provides typeset PDFs and a page reader. This directory is a self-contained Lean project. The other second-year chapter files are independent of its build.
