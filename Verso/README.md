# Mathematics in Lean 4

Each course below is a literate Lean module. English exposition, statements, hints, worked arguments and scope notes use native Verso documentation. Ordinary Lean definitions and proofs appear between the passages. In an editor with the Lean extension, place the cursor inside a proof to inspect its local context.

## Read a course

| Text | Chapters | Numbered entries | Exercises | Workshops | Proof record |
| --- | ---: | ---: | ---: | ---: | --- |
| [Algebraic Topology](AlgebraicTopology.lean) | 23 | 186 | 46 | 23 | [Register](Checks/AlgebraicTopology/register.csv) |
| [Functional Analysis](FunctionalAnalysis.lean) | 16 | 123 | 32 | 16 | [Register](Checks/FunctionalAnalysis/register.csv) |
| [Nonlinear Dynamics and Chaos](NonlinearDynamics.lean) | 15 | 119 | 30 | 15 | [Register](Checks/NonlinearDynamics/register.csv) |
| [Sampling Techniques](SamplingTechniques.lean) | 12 | 90 | 24 | 12 | [Register](Checks/SamplingTechniques/register.csv) |
| [Probability](Probability.lean) | 27 | 230 | 54 | 27 | [Register](Checks/Probability/register.csv) |

The [Year 4 semester directory](https://github.com/AItoBit/math-books/tree/main/Year%204/Semester%202) contains the first four PDFs and their independent projects, including LaTeX, vector figures and offline readers. Probability is an additional course. Each exercise and workshop already counts toward its course total.

## Reproduce the checks

Use a checkout with the repository history, Lean through elan, and Python 3.10 or later. Run the following in `Verso/`.

```sh
lake update
lake exe cache get
python3 verify.py
```

The default build includes the five literate texts and the 27 reading guides. Each course has a separate audit with `#check` and `#print axioms` for every named result. Only the standard foundations `propext`, `Quot.sound` and `Classical.choice` are accepted. Existing Mathlib theorems are used throughout.

To inspect the stored evidence offline, run `python3 verify.py --recorded`. This compares source and transcript hashes, declaration names, code ranges and axiom lists. It does not invoke Lean. The transcripts were produced with the pinned Lean 4.28.0 toolchain and Mathlib using Lean directly.

## Verso output

Open a module directly for interactive proof states. This project targets Verso v4.28.0. In that release the optional literate facet exports JSON in `.lake/build/literate/`. For a single volume run

```sh
lake build AlgebraicTopology:literate
```

The offline HTML study readers in the semester archives have their own presentation. They contain chapter figures, collapsible hints, solutions and the executable source for download.

## Earlier books

The [collection index](COLLECTION.md) covers 434 Lean files across 28 folders at commit `18864285e68a6fa27bd9a294659cf79518f14324`. The two spellings of the linear algebra folder share a guide. Each entry links to the original source and names representative declarations.

```sh
python3 sync.py --check
lake build Legacy.AlgebraicTopology.Unit378
```

The script verifies the Git identity of each input and writes a separate literate module under the ignored `Legacy/` directory. No original file is edited. It resolves three local imports, preserves older declaration documentation in its original mode and adapts two topology proofs to the 4.28 API. All five generated topology modules were checked individually. The other historical modules can require different Mathlib versions and remain outside the default build and the five course audits.

Counts refer only to the numbered results in these editions. Figures, mathematical interpretations and the correspondence of prose with types require human review.
