# Second-year mathematics

Each course pairs a written argument with its complete Lean declaration. Read the scope note for the assumptions in each lesson. Try the exercise before opening its hint and comparing the solution with the proof term.

[Build the six courses](Verso/README.md) · [Lean entry point](Verso/MathBooks.lean) · [Proof index](Verso/Verification.md)

## Semester 1

- **Analysis on Manifolds** ([Verso page](https://aitobit.github.io/math-books/MathBooks/Manifolds/)) ([Lean source](Verso/MathBooks/Manifolds.lean)) · 14 lessons, 43 proofs
- **Abstract Algebra** ([Verso page](https://aitobit.github.io/math-books/MathBooks/AbstractAlgebra/)) ([Lean source](Verso/MathBooks/AbstractAlgebra.lean)) · 18 lessons, 54 proofs
- **Probability** ([Verso page](https://aitobit.github.io/math-books/MathBooks/FiniteProbability/)) ([Lean source](Verso/MathBooks/FiniteProbability.lean)) · 15 lessons, 49 proofs

## Semester 2

- **Complex Analysis** ([Verso page](https://aitobit.github.io/math-books/MathBooks/ComplexPlane/)) ([Lean source](Verso/MathBooks/ComplexPlane.lean)) · 14 lessons, 42 proofs
- **Numerical Linear Algebra** ([Verso page](https://aitobit.github.io/math-books/MathBooks/NumericalLinearAlgebra/)) ([Lean source](Verso/MathBooks/NumericalLinearAlgebra.lean)) · 15 lessons, 47 proofs
- **Linear Optimization** ([Verso page](https://aitobit.github.io/math-books/MathBooks/LinearOptimization/)) ([Lean source](Verso/MathBooks/LinearOptimization.lean)) · 13 lessons, 39 proofs

## Further formalizations

The following links lead to the existing Mathlib chapter files. These modules sometimes work with more general spaces or number systems. They have separate dependencies and fall outside the counts and checks for the six courses above.

### Analysis on Manifolds

- 1. The Algebra and Topology of Rn · [Lean source](Analysis%20on%20Manifolds%20Munkres/1.%20The%20Algebra%20and%20Topology%20of%20Rn/MunkresChapter01.lean)
- 2. Differentiation · [Lean source](Analysis%20on%20Manifolds%20Munkres/2.%20Differentiation/MunkresChapter02.lean)
- 3. Integration · [Lean source](Analysis%20on%20Manifolds%20Munkres/3.%20Integration/MunkresChapter03.lean)
- 4. Change of Variables · [Lean source](Analysis%20on%20Manifolds%20Munkres/4.%20Change%20of%20Variables/MunkresChapter04.lean)
- 5. Manifolds · [Lean source](Analysis%20on%20Manifolds%20Munkres/5.%20Manifolds/MunkresChapter05.lean)
- 6. Differential Forms · [Lean source](Analysis%20on%20Manifolds%20Munkres/6.%20Differential%20Forms/MunkresChapter06.lean)
- 7. Stokes' Theorem · [Lean source](Analysis%20on%20Manifolds%20Munkres/7.%20Stokes%27%20Theorem/MunkresChapter07.lean)
- 8. Closed Forms and Exact Forms · [Lean source](Analysis%20on%20Manifolds%20Munkres/8.%20Closed%20Forms%20and%20Exact%20Forms/MunkresChapter08.lean)

### Abstract Algebra

- 01. Introduction to Groups · [Lean source](Dummit%20Abstract%20Algebra/01.%20Introduction%20to%20Groups/DummitFooteChapter01.lean)
- 02. Subgroups · [Lean source](Dummit%20Abstract%20Algebra/02.%20Subgroups/DummitFooteChapter02.lean)
- 03. Quotient Groups and Homomorphisms · [Lean source](Dummit%20Abstract%20Algebra/03.%20Quotient%20Groups%20and%20Homomorphisms/DummitFooteChapter03.lean)
- 04. Group Actions · [Lean source](Dummit%20Abstract%20Algebra/04.%20Group%20Actions/DummitFooteChapter04.lean)
- 05. Direct and Semidirect Products and Abelian Groups · [Lean source](Dummit%20Abstract%20Algebra/05.%20Direct%20and%20Semidirect%20Products%20and%20Abelian%20Groups/DummitFooteChapter05.lean)
- 06. Further Topics in Group Theory · [Lean source](Dummit%20Abstract%20Algebra/06.%20Further%20Topics%20in%20Group%20Theory/DummitFooteChapter06.lean)
- 07. Introduction to Rings · [Lean source](Dummit%20Abstract%20Algebra/07.%20Introduction%20to%20Rings/DummitFooteChapter07.lean)
- 08. Euclidean Domains, Principal Ideal Domains and Unique Factorization Domains · [Lean source](Dummit%20Abstract%20Algebra/08.%20Euclidean%20Domains%2C%20Principal%20Ideal%20Domains%20and%20Unique%20Factorization%20Domains/DummitFooteChapter08.lean)
- 10. Introduction to Module Theory · [Lean source](Dummit%20Abstract%20Algebra/10.%20Introduction%20to%20Module%20Theory/DummitFooteChapter10.lean)
- 11. Vector Spaces · [Lean source](Dummit%20Abstract%20Algebra/11.%20Vector%20Spaces/DummitFooteChapter11.lean)
- 12. Modules over Principal Ideal Domains · [Lean source](Dummit%20Abstract%20Algebra/12.%20Modules%20over%20Principal%20Ideal%20Domains/DummitFooteChapter12.lean)
- 13. Field Theory · [Lean source](Dummit%20Abstract%20Algebra/13.%20Field%20Theory/DummitFooteChapter13.lean)
- 14. Galois Theory · [Lean source](Dummit%20Abstract%20Algebra/14.%20Galois%20Theory/DummitFooteChapter14.lean)
- 15. Commutative Rings and Algebraic Geometry · [Lean source](Dummit%20Abstract%20Algebra/15.%20Commutative%20Rings%20and%20Algebraic%20Geometry/DummitFooteChapter15.lean)
- 16. Artinian Rings, Discrete Valuation Rings, and Dedekind Domains · [Lean source](Dummit%20Abstract%20Algebra/16.%20Artinian%20Rings%2C%20Discrete%20Valuation%20Rings%2C%20and%20Dedekind%20Domains/DummitFooteChapter16.lean)
- 17. Introduction to Homological Algebra and Group Cohomology · [Lean source](Dummit%20Abstract%20Algebra/17.%20Introduction%20to%20Homological%20Algebra%20and%20Group%20Cohomology/DummitFooteChapter17.lean)
- 18. Representation Theory and Character Theory · [Lean source](Dummit%20Abstract%20Algebra/18.%20Representation%20Theory%20and%20Character%20Theory/DummitFooteChapter18.lean)
- 19. Examples and Applications of Character Theory · [Lean source](Dummit%20Abstract%20Algebra/19.%20Examples%20and%20Applications%20of%20Character%20Theory/DummitFooteChapter19.lean)

### Probability

- 01. Probability and Counting · [Lean source](Introduction%20to%20Probability%20Blitzstein/01.%20Probability%20and%20Counting/BlitzsteinHwangChapter01.lean)
- 02. Conditional Probability · [Lean source](Introduction%20to%20Probability%20Blitzstein/02.%20Conditional%20Probability/BlitzsteinHwangChapter02.lean)
- 03. Random Variables and Their Distributions · [Lean source](Introduction%20to%20Probability%20Blitzstein/03.%20Random%20Variables%20and%20Their%20Distributions/BlitzsteinHwangChapter03.lean)
- 04. Expectation · [Lean source](Introduction%20to%20Probability%20Blitzstein/04.%20Expectation/BlitzsteinHwangChapter04.lean)
- 05. Continuous Random Variables · [Lean source](Introduction%20to%20Probability%20Blitzstein/05.%20Continuous%20Random%20Variables/BlitzsteinHwangChapter05.lean)
- 06. Moments · [Lean source](Introduction%20to%20Probability%20Blitzstein/06.%20Moments/BlitzsteinHwangChapter06.lean)
- 07. Joint Distributions · [Lean source](Introduction%20to%20Probability%20Blitzstein/07.%20Joint%20Distributions/BlitzsteinHwangChapter07.lean)
- 08. Transformations · [Lean source](Introduction%20to%20Probability%20Blitzstein/08.%20Transformations/BlitzsteinHwangChapter08.lean)
- 09. Conditional Expectation · [Lean source](Introduction%20to%20Probability%20Blitzstein/09.%20Conditional%20Expectation/BlitzsteinHwangChapter09.lean)
- 10. Inequalities and Limit Theorems · [Lean source](Introduction%20to%20Probability%20Blitzstein/10.%20Inequalities%20and%20Limit%20Theorems/BlitzsteinHwangChapter10.lean)
- 11. Markov Chains · [Lean source](Introduction%20to%20Probability%20Blitzstein/11.%20Markov%20Chains/BlitzsteinHwangChapter11.lean)
- 12. Markov Chain Monte Carlo · [Lean source](Introduction%20to%20Probability%20Blitzstein/12.%20Markov%20Chain%20Monte%20Carlo/BlitzsteinHwangChapter12.lean)

### Complex Analysis

- 01. Preliminaries to Complex Analysis · [Lean source](Complex%20Analysis%20Shakarchi%20%20%20/01.%20Preliminaries%20to%20Complex%20Analysis/SteinShakarchiChapter01.lean)
- 02. Cauchy’s Theorem and Its Applications · [Lean source](Complex%20Analysis%20Shakarchi%20%20%20/02.%20Cauchy%E2%80%99s%20Theorem%20and%20Its%20Applications/SteinShakarchiChapter02.lean)
- 03. Meromorphic Functions and the Logarithm · [Lean source](Complex%20Analysis%20Shakarchi%20%20%20/03.%20Meromorphic%20Functions%20and%20the%20Logarithm/SteinShakarchiChapter03.lean)
- 04. The Fourier Transform · [Lean source](Complex%20Analysis%20Shakarchi%20%20%20/04.%20The%20Fourier%20Transform/SteinShakarchiChapter04.lean)
- 05. Entire Functions · [Lean source](Complex%20Analysis%20Shakarchi%20%20%20/05.%20Entire%20Functions/SteinShakarchiChapter05.lean)
- 06. The Gamma and Zeta Functions · [Lean source](Complex%20Analysis%20Shakarchi%20%20%20/06.%20The%20Gamma%20and%20Zeta%20Functions/SteinShakarchiChapter06.lean)
- 07. The Zeta Function and Prime Number Theorem · [Lean source](Complex%20Analysis%20Shakarchi%20%20%20/07.%20The%20Zeta%20Function%20and%20Prime%20Number%20Theorem/SteinShakarchiChapter07.lean)
- 08. Conformal Mappings · [Chapter](Complex%20Analysis%20Shakarchi%20%20%20/08.%20Conformal%20Mappings/SteinShakarchiChapter08.lean) · [Supporting results](Complex%20Analysis%20Shakarchi%20%20%20/08.%20Conformal%20Mappings/SS08RiemannMapping.lean)
- 09. An Introduction to Elliptic Functions · [Lean source](Complex%20Analysis%20Shakarchi%20%20%20/09.%20An%20Introduction%20to%20Elliptic%20Functions/SteinShakarchiChapter09.lean)
- 10. Applications of Theta Functions · [Chapter](Complex%20Analysis%20Shakarchi%20%20%20/10.%20Applications%20of%20Theta%20Functions/SteinShakarchiChapter10.lean) · [Supporting results](Complex%20Analysis%20Shakarchi%20%20%20/10.%20Applications%20of%20Theta%20Functions/AnalyticTripleProduct.lean)

### Numerical Linear Algebra

- I. Fundamentals · [Lean source](Numerical%20Linear%20Algebra%20Lloyd/I.%20Fundamentals/TrefethenBauFundamentals.lean)
- II. QR Factorization and Least Squares · [Lean source](Numerical%20Linear%20Algebra%20Lloyd/II.%20QR%20Factorization%20and%20Least%20Squares/TrefethenBauQRLeastSquares.lean)
- III. Conditioning and Stability · [Lean source](Numerical%20Linear%20Algebra%20Lloyd/III.%20Conditioning%20and%20Stability/TrefethenBauConditioningStability.lean)
- IV. Systems of Equations · [Lean source](Numerical%20Linear%20Algebra%20Lloyd/IV.%20Systems%20of%20Equations/TrefethenBauSystemsOfEquations.lean)
- V. Eigenvalues · [Lean source](Numerical%20Linear%20Algebra%20Lloyd/V.%20Eigenvalues/TrefethenBauEigenvalues.lean)
- VI. Iterative Methods · [Lean source](Numerical%20Linear%20Algebra%20Lloyd/VI.%20Iterative%20Methods/TrefethenBauIterativeMethods.lean)
