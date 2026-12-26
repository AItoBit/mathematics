# Year 4 · Semester 2

The [five end-of-semester problems](YearFour.lean) each use a theorem from a different course. Start with the problem, try the hint and compare your argument with the solution and its Lean term. The files in this directory form a standalone Lake project.

| Course | Problem | Interactive edition | Lean source |
| --- | --- | --- | --- |
| [Algebraic Topology](../Algebraic%20Topology) | Interchange and mixed symmetry | [Verso page](https://aitobit.github.io/math-books/MathBooks/TopologySeminar/) | [Lean](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean) |
| [Complex Analysis](../Complex%20Analysis) | Exponential translation ratios | [Verso page](https://aitobit.github.io/math-books/MathBooks/ComplexAnalysis/) | [Lean](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean) |
| [Measure and Integration](../Measure%2C%20Integration%20%26%20Real%20Analysis%20Axler) | Comparing two increasing unions | [Verso page](https://aitobit.github.io/math-books/MathBooks/MeasureIntegration/) | [Lean](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean) |
| [Smooth Manifolds](../Introduction%20to%20Smooth%20Manifolds) | Changing an observation on an overlap | [Verso page](https://aitobit.github.io/math-books/MathBooks/SmoothManifolds/) | [Lean](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean) |
| [Stochastic Processes](../Stochastic%20Processes) | Switching transition kernels | [Verso page](https://aitobit.github.io/math-books/MathBooks/StochasticProcesses/) | [Lean](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean) |

## Reproduce the proofs

The [verification register](Verification.md) links each declaration to its source line and records the axioms reported by Lean. To rebuild and compare the register, run `python verify.py` with Python 3.10 or later. After intentionally changing a statement or dependency, use `python verify.py --write` and review the resulting diff.

From this directory, with Lean and Lake installed, run

```sh
lake exe cache get
lake build YearFour
lake env lean YearFour.lean
```

The last command prints the axiom dependencies of all five solutions. The package pins the [course sources and printable books](https://github.com/AItoBit/math-books/tree/76268f404892643f3cfdb9737ffb6bccee4f56de/Year%204/Semester%202) by commit so later changes to the reader do not silently change the proof environment. The Verso links point to the deployed edition. New pages appear after the corresponding books are published.

The historical course folders remain available independently. Only the imported course modules and these five problems are targets of this build.
