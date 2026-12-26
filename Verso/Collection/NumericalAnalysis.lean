set_option doc.verso true

/-!
# Numerical Analysis

Compare an exact recurrence with a rounded one. Record local error at each step and see how later steps propagate it.

Each link opens the original source at the recorded revision. The names below are reading landmarks. Source inclusion does not certify successful compilation.

## Unit 1

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Numerical%20Analysis/01.%20Mathematical%20Preliminaries/BurdenFairesChapter01.lean) · {lit}`Legacy.NumericalAnalysis.Unit335`

Read {lit}`zero_of_opposite_signs` then {lit}`cubic_unique_zero` then {lit}`reverse_sum_exact`.

## Unit 2

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Numerical%20Analysis/02.%20Solutions%20of%20Equations%20of%20One%20Variable/BurdenFairesChapter02.lean) · {lit}`Legacy.NumericalAnalysis.Unit336`

Read {lit}`bisect` then {lit}`bisect_preserves_bracket` then {lit}`synthetic_division_identity`.

## Unit 3

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Numerical%20Analysis/03.%20Interpolation%20and%20Polynomial%20Approximation/BurdenFairesChapter03.lean) · {lit}`Legacy.NumericalAnalysis.Unit337`

Read {lit}`lagrangeBasis` then {lit}`lagrangeValue` then {lit}`newton_quadratic_at_nodes`.

## Unit 4

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Numerical%20Analysis/04.%20Numerical%20Differentiation%20and%20Integration/BurdenFairesChapter04.lean) · {lit}`Legacy.NumericalAnalysis.Unit338`

Read {lit}`forwardDifference` then {lit}`centeredDifference` then {lit}`gauss_three_monomials`.

## Unit 5

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Numerical%20Analysis/05.%20Initial-Value%20Problems%20for%20Ordinary%20Differential%20Equations/BurdenFairesChapter05.lean) · {lit}`Legacy.NumericalAnalysis.Unit339`

Read {lit}`quartic_ivp_solution` then {lit}`euler` then {lit}`rk4_table_first_step`.

## Unit 6

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Numerical%20Analysis/06.%20Direct%20Methods%20for%20Solving%20Linear%20Systems/BurdenFairesChapter06.lean) · {lit}`Legacy.NumericalAnalysis.Unit340`

Read {lit}`elimination_preserves_solutions` then {lit}`eliminate_first_variable` then {lit}`determinant_row_replacement`.

## Unit 7

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Numerical%20Analysis/07.%20Iterative%20Techniques%20in%20Matrix%20Algebra/BurdenFairesChapter07.lean) · {lit}`Legacy.NumericalAnalysis.Unit341`

Read {lit}`row_sum_bound` then {lit}`stationary_iteration_error` then {lit}`sor_energy_factor_positive`.

## Unit 8

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Numerical%20Analysis/08.%20Approximation%20Theory/BurdenFairesChapter08.lean) · {lit}`Legacy.NumericalAnalysis.Unit342`

Read {lit}`leastSquaresError` then {lit}`normal_equations_minimize` then {lit}`dft_polynomial_evaluation`.

## Unit 9

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Numerical%20Analysis/09.%20Approximating%20Eigenvalues/BurdenFairesChapter09.lean) · {lit}`Legacy.NumericalAnalysis.Unit343`

Read {lit}`gershgorin_at_max` then {lit}`intertwining_eigenvector` then {lit}`exercise_eigenpairs`.

## Unit 10

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Numerical%20Analysis/10.%20Numerical%20Solutions%20of%20Nonlinear%20Systems%20of%20Equations/BurdenFairesChapter10.lean) · {lit}`Legacy.NumericalAnalysis.Unit344`

Read {lit}`exerciseMap` then {lit}`exercise_fixed_point` then {lit}`newton_affine_solves`.

## Unit 11

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Numerical%20Analysis/11.%20Boundary-Value%20Problems%20for%20Ordinary%20Differential%20Equations/BurdenFairesChapter11.lean) · {lit}`Legacy.NumericalAnalysis.Unit345`

Read {lit}`linearShot` then {lit}`linear_shooting_endpoints` then {lit}`exponential_solution_derivatives`.

## Unit 12

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Numerical%20Analysis/12.%20Numerical%20Solutions%20to%20Partial%20Differential%20Equations/BurdenFairesChapter12.lean) · {lit}`Legacy.NumericalAnalysis.Unit346`

Read {lit}`poissonStencil` then {lit}`poisson_quadratic` then {lit}`fem_partition_of_unity`.
-/
