set_option doc.verso true

/-!
# Numerical Linear Algebra

Separate the sensitivity of the problem from the stability of its algorithm. Measure both the residual and the forward error.

Each link opens the original source at the recorded revision. The names below are reading landmarks. Source inclusion does not certify successful compilation.

## Unit 1

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Numerical%20Linear%20Algebra%20Lloyd/I.%20Fundamentals/TrefethenBauFundamentals.lean) · {lit}`Legacy.NumericalLinearAlgebra.Unit285`

Read {lit}`mulVec_eq_columnCombination` then {lit}`mulVec_composition` then {lit}`singularValue_antitone`.

## Unit 2

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Numerical%20Linear%20Algebra%20Lloyd/II.%20QR%20Factorization%20and%20Least%20Squares/TrefethenBauQRLeastSquares.lean) · {lit}`Legacy.NumericalLinearAlgebra.Unit286`

Read {lit}`starProjection_characterization` then {lit}`projection_idempotent` then {lit}`leastSquares_unique_iff_injective`.

## Unit 3

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Numerical%20Linear%20Algebra%20Lloyd/III.%20Conditioning%20and%20Stability/TrefethenBauConditioningStability.lean) · {lit}`Legacy.NumericalLinearAlgebra.Unit287`

Read {lit}`conditionNumber` then {lit}`solve_relative_rhs_bound` then {lit}`fittedResponse_bound_sharp_along_range`.

## Unit 4

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Numerical%20Linear%20Algebra%20Lloyd/IV.%20Systems%20of%20Equations/TrefethenBauSystemsOfEquations.lean) · {lit}`Legacy.NumericalLinearAlgebra.Unit288`

Read {lit}`eliminationMatrix` then {lit}`eliminationMatrix_row` then {lit}`choleskyTwo_of_posDef`.

## Unit 5

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Numerical%20Linear%20Algebra%20Lloyd/V.%20Eigenvalues/TrefethenBauEigenvalues.lean) · {lit}`Legacy.NumericalLinearAlgebra.Unit289`

Read {lit}`similarity_charpoly` then {lit}`eigenvalue_iff_charpoly_root` then {lit}`singularValue_sq_is_gramEigenvalue`.

## Unit 6

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Numerical%20Linear%20Algebra%20Lloyd/VI.%20Iterative%20Methods/TrefethenBauIterativeMethods.lean) · {lit}`Legacy.NumericalLinearAlgebra.Unit290`

Read {lit}`krylov` then {lit}`power_mem_krylov` then {lit}`symmetric_preconditioning`.
-/
