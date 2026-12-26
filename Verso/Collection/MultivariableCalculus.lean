set_option doc.verso true

/-!
# Multivariable Calculus

Compare the directional derivative with the linear map that works for every direction. Then trace the change of variables from a rectangle to its image.

Each link opens the original source at the recorded revision. The names below are reading landmarks. Source inclusion does not certify successful compilation.

## Unit 1

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Calculus%20Vol2%20Tom%20Apostol/01_Linear_Spaces/ApostolChapter01EuclideanSpaces.lean) · {lit}`Legacy.MultivariableCalculus.Unit001`

Read {lit}`cauchy_schwarz` then {lit}`orthogonal_nonzero_family_independent` then {lit}`best_approximation`.

## Unit 2

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Calculus%20Vol2%20Tom%20Apostol/01_Linear_Spaces/ApostolChapter01LinearSpaces.lean) · {lit}`Legacy.MultivariableCalculus.Unit002`

Read {lit}`zero_unique` then {lit}`inverse_unique` then {lit}`independent_family_of_full_length_spans`.

## Unit 3

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Calculus%20Vol2%20Tom%20Apostol/02_Linear_Transformations_and_Matrices/ApostolChapter02LinearTransformations.lean) · {lit}`Legacy.MultivariableCalculus.Unit003`

Read {lit}`nullity_plus_rank` then {lit}`range_of_composition_le` then {lit}`solution_iff_kernel_translate`.

## Unit 4

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Calculus%20Vol2%20Tom%20Apostol/02_Linear_Transformations_and_Matrices/ApostolChapter02Matrices.lean) · {lit}`Legacy.MultivariableCalculus.Unit004`

Read {lit}`representation_entry` then {lit}`representation_acts_on_coordinates` then {lit}`nonsingular_iff_bijective_mulVec`.

## Unit 5

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Calculus%20Vol2%20Tom%20Apostol/03_Determinants/ApostolChapter03Determinants.lean) · {lit}`Legacy.MultivariableCalculus.Unit005`

Read {lit}`normalized_alternating_form_unique` then {lit}`row_addition` then {lit}`cramer_rule`.

## Unit 6

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Calculus%20Vol2%20Tom%20Apostol/04_Eigenvalues_and_Eigenvectors/ApostolChapter04Eigenvalues.lean) · {lit}`Legacy.MultivariableCalculus.Unit006`

Read {lit}`eigenvector_equation` then {lit}`distinct_eigenvectors_independent` then {lit}`diagonalization_from_distinct_roots`.

## Unit 7

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Calculus%20Vol2%20Tom%20Apostol/04_Eigenvalues_and_Eigenvectors/ApostolChapter04Matrices.lean) · {lit}`Legacy.MultivariableCalculus.Unit007`

Read {lit}`characteristic_monic_degree` then {lit}`characteristic_constant_term` then {lit}`change_of_basis`.

## Unit 8

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Calculus%20Vol2%20Tom%20Apostol/05_Eigenvalues_of_Operators_Acting_on_Euclidean_Spaces/ApostolChapter05QuadraticForms.lean) · {lit}`Legacy.MultivariableCalculus.Unit008`

Read {lit}`eigenvalue_is_unit_quadratic_value` then {lit}`quadratic_form_in_eigenbasis` then {lit}`quadratic_form_bounds`.

## Unit 9

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Calculus%20Vol2%20Tom%20Apostol/05_Eigenvalues_of_Operators_Acting_on_Euclidean_Spaces/ApostolChapter05Spectral.lean) · {lit}`Legacy.MultivariableCalculus.Unit009`

Read {lit}`eigenvalue_from_inner_product` then {lit}`symmetric_eigenvalues_real` then {lit}`skew_hermitian_eigenvalue_real_part_zero`.

## Unit 10

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Calculus%20Vol2%20Tom%20Apostol/06_Linear_Differential_Equations/ApostolChapter06ConstantCoefficients.lean) · {lit}`Legacy.MultivariableCalculus.Unit010`

Read {lit}`applyOperator` then {lit}`polynomial_operator_on_exponential` then {lit}`forced_solution_iff_homogeneous_difference`.

## Unit 11

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Calculus%20Vol2%20Tom%20Apostol/06_Linear_Differential_Equations/ApostolChapter06LinearTheory.lean) · {lit}`Legacy.MultivariableCalculus.Unit011`

Read {lit}`integrating_factor_identity` then {lit}`integrating_factor_solution` then {lit}`solution_of_factor_is_solution_of_product`.

## Unit 12

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Calculus%20Vol2%20Tom%20Apostol/07_Systems_of_Differential_Equations/ApostolChapter07MatrixExponential.lean) · {lit}`Legacy.MultivariableCalculus.Unit012`

Read {lit}`flow` then {lit}`flow_zero` then {lit}`variation_of_constants`.

## Unit 13

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Calculus%20Vol2%20Tom%20Apostol/07_Systems_of_Differential_Equations/ApostolChapter07Systems.lean) · {lit}`Legacy.MultivariableCalculus.Unit013`

Read {lit}`cayley_hamilton` then {lit}`difference_of_forced_solutions` then {lit}`contraction_unique_fixed_point`.

## Unit 14

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Calculus%20Vol2%20Tom%20Apostol/08_Differential_Calculus_of_Scalar_and_Vector_Fields/ApostolChapter08ScalarFields.lean) · {lit}`Legacy.MultivariableCalculus.Unit014`

Read {lit}`hasDerivAt_along_line` then {lit}`directional_deriv_add` then {lit}`inner_gradient_velocity_eq_zero`.

## Unit 15

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Calculus%20Vol2%20Tom%20Apostol/08_Differential_Calculus_of_Scalar_and_Vector_Fields/ApostolChapter08VectorFields.lean) · {lit}`Legacy.MultivariableCalculus.Unit015`

Read {lit}`total_derivative_unique` then {lit}`continuousAt_of_total_derivative` then {lit}`jacobian_comp`.

## Unit 16

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Calculus%20Vol2%20Tom%20Apostol/09_Applications_of_Differential_Calculus/ApostolChapter09Extrema.lean) · {lit}`Legacy.MultivariableCalculus.Unit016`

Read {lit}`implicit_directional_derivative` then {lit}`total_derivative_eq_zero_at_extremum` then {lit}`small_oscillation_on_compact`.

## Unit 17

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Calculus%20Vol2%20Tom%20Apostol/09_Applications_of_Differential_Calculus/ApostolChapter09PDE.lean) · {lit}`Legacy.MultivariableCalculus.Unit017`

Read {lit}`characteristic` then {lit}`characteristic_apply` then {lit}`transport_iff_profile`.

## Unit 18

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Calculus%20Vol2%20Tom%20Apostol/10_Line_Integrals/ApostolChapter10LineIntegrals.lean) · {lit}`Legacy.MultivariableCalculus.Unit018`

Read {lit}`integral_reverse` then {lit}`constant_work_on_segment` then {lit}`segment_potential_hasFDerivAt`.

## Unit 19

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Calculus%20Vol2%20Tom%20Apostol/11_Multiple_Integrals/ApostolChapter11MultipleIntegrals.lean) · {lit}`Legacy.MultivariableCalculus.Unit019`

Read {lit}`continuousOn_integrableOn_rectangle` then {lit}`integral_rectangle_eq_iterated` then {lit}`integral_change_of_variables`.

## Unit 20

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Calculus%20Vol2%20Tom%20Apostol/12_Surface_Integrals/ApostolChapter12SurfaceIntegrals.lean) · {lit}`Legacy.MultivariableCalculus.Unit020`

Read {lit}`areaVector` then {lit}`areaVector_orthogonal` then {lit}`divergence_eq_box_flux`.

## Unit 21

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Calculus%20Vol2%20Tom%20Apostol/13_Set_Functions_and_Elementary_Probability/ApostolChapter13ElementaryProbability.lean) · {lit}`Legacy.MultivariableCalculus.Unit021`

Read {lit}`prob_union_eq` then {lit}`prob_compl_eq` then {lit}`bernoulli_exact_successes`.

## Unit 22

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Calculus%20Vol2%20Tom%20Apostol/14_Calculus_of_Probabilities/ApostolChapter14CalculusOfProbabilities.lean) · {lit}`Legacy.MultivariableCalculus.Unit022`

Read {lit}`cdf_bounds_and_monotone` then {lit}`interval_probability_eq_cdf_sub` then {lit}`sample_mean_tendsto_ae`.

## Unit 23

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Calculus%20Vol2%20Tom%20Apostol/15_Introduction_to_Numerical_Analysis/ApostolChapter15NumericalAnalysis.lean) · {lit}`Legacy.MultivariableCalculus.Unit023`

Read {lit}`existsUnique_interpolating_polynomial` then {lit}`chebyshev_eval_cos` then {lit}`factorial_asymptotic`.
-/
