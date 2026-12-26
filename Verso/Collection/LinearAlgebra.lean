set_option doc.verso true

/-!
# Linear Algebra

Find a basis adapted to the kernel and extend it to the whole space. Follow what happens to the new vectors under the map.

Each link opens the original source at the recorded revision. The names below are reading landmarks. Source inclusion does not certify successful compilation.

## Unit 1

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/01_Vector_Spaces/AxlerSection1A.lean) · {lit}`Legacy.LinearAlgebra.Unit103`

Read {lit}`Coordinates` then {lit}`complex_multiplication_coordinates` then {lit}`coordinate_smul_distrib`.

## Unit 2

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/01_Vector_Spaces/AxlerSection1B.lean) · {lit}`Legacy.LinearAlgebra.Unit104`

Read {lit}`additive_identity_unique` then {lit}`additive_inverse_unique` then {lit}`function_space_scalar_apply`.

## Unit 3

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/01_Vector_Spaces/AxlerSection1C.lean) · {lit}`Legacy.LinearAlgebra.Unit105`

Read {lit}`subspaceOfClosedSet` then {lit}`sum_membership` then {lit}`exercise12_union`.

## Unit 4

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/02_Finite_Dimensional_Vector_Spaces/AxlerSection2A.lean) · {lit}`Legacy.LinearAlgebra.Unit106`

Read {lit}`span_is_least` then {lit}`length_le_of_independent_of_spanning` then {lit}`exercise4a_singleton_independent`.

## Unit 5

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/02_Finite_Dimensional_Vector_Spaces/AxlerSection2B.lean) · {lit}`Legacy.LinearAlgebra.Unit107`

Read {lit}`unique_basis_coordinates` then {lit}`basis_criterion` then {lit}`exercise5_basis_in_union`.

## Unit 6

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/02_Finite_Dimensional_Vector_Spaces/AxlerSection2C.lean) · {lit}`Legacy.LinearAlgebra.Unit108`

Read {lit}`basis_lengths_agree` then {lit}`subspace_dimension_le` then {lit}`exercise15_triple_intersection`.

## Unit 7

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/03_Linear_Maps/AxlerSection3A.lean) · {lit}`Legacy.LinearAlgebra.Unit109`

Read {lit}`linear_map_lemma` then {lit}`addition_pointwise` then {lit}`maps_zero`.

## Unit 8

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/03_Linear_Maps/AxlerSection3B.lean) · {lit}`Legacy.LinearAlgebra.Unit110`

Read {lit}`injective_iff_null_space_zero` then {lit}`surjective_iff_range_full` then {lit}`not_surjective_of_higher_target_dimension`.

## Unit 9

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/03_Linear_Maps/AxlerSection3C.lean) · {lit}`Legacy.LinearAlgebra.Unit111`

Read {lit}`matrix_entry` then {lit}`matrix_of_sum` then {lit}`product_entry`.

## Unit 10

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/03_Linear_Maps/AxlerSection3D.lean) · {lit}`Legacy.LinearAlgebra.Unit112`

Read {lit}`inverse_unique` then {lit}`invertible_iff_bijective` then {lit}`change_of_basis`.

## Unit 11

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/03_Linear_Maps/AxlerSection3E.lean) · {lit}`Legacy.LinearAlgebra.Unit113`

Read {lit}`dimension_of_product` then {lit}`direct_sum_iff_dimensions_add` then {lit}`fiber_is_translate_of_kernel`.

## Unit 12

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/03_Linear_Maps/AxlerSection3F.lean) · {lit}`Legacy.LinearAlgebra.Unit114`

Read {lit}`dimension_of_dual` then {lit}`annihilator_dimension` then {lit}`column_rank_equals_row_rank`.

## Unit 13

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/04_Polynomials/AxlerSection4ComplexFactorization.lean) · {lit}`Legacy.LinearAlgebra.Unit115`

Read {lit}`nonconstant_has_root` then {lit}`factorization_by_roots` then {lit}`factorization_unique`.

## Unit 14

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/04_Polynomials/AxlerSection4Division.lean) · {lit}`Legacy.LinearAlgebra.Unit116`

Read {lit}`division_algorithm` then {lit}`division_unique`.

## Unit 15

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/04_Polynomials/AxlerSection4Exercises.lean) · {lit}`Legacy.LinearAlgebra.Unit117`

Read {lit}`exercise1a` then {lit}`exercise1h` then {lit}`exercise7_interpolation`.

## Unit 16

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/04_Polynomials/AxlerSection4RealFactorization.lean) · {lit}`Legacy.LinearAlgebra.Unit118`

Read {lit}`conjugate_of_root` then {lit}`nonreal_root_gives_quadratic_factor` then {lit}`real_normalized_factorization`.

## Unit 17

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/04_Polynomials/AxlerSection4Zeros.lean) · {lit}`Legacy.LinearAlgebra.Unit119`

Read {lit}`root_iff_linear_factor` then {lit}`root_count_with_multiplicity_le_degree` then {lit}`distinct_root_count_le_degree`.

## Unit 18

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/05_Eigenvalues_and_Eigenvectors/AxlerSection5A.lean) · {lit}`Legacy.LinearAlgebra.Unit120`

Read {lit}`eigenvector_iff` then {lit}`eigenvectors_at_distinct_values_independent` then {lit}`range_invariant_of_commute`.

## Unit 19

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/05_Eigenvalues_and_Eigenvectors/AxlerSection5B.lean) · {lit}`Legacy.LinearAlgebra.Unit121`

Read {lit}`complex_operator_has_eigenvalue` then {lit}`eigenvalue_iff_root_of_minimal_polynomial` then {lit}`minimal_polynomial_monic`.

## Unit 20

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/05_Eigenvalues_and_Eigenvectors/AxlerSection5C.lean) · {lit}`Legacy.LinearAlgebra.Unit122`

Read {lit}`upper_triangular_characteristic_polynomial` then {lit}`diagonal_product_annihilates_upper_triangular` then {lit}`upper_triangular_eigenvalues`.

## Unit 21

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/05_Eigenvalues_and_Eigenvectors/AxlerSection5D.lean) · {lit}`Legacy.LinearAlgebra.Unit123`

Read {lit}`eigenspaces_independent` then {lit}`eigenbasis_of_enough_distinct_eigenvalues` then {lit}`gershgorin`.

## Unit 22

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/05_Eigenvalues_and_Eigenvectors/AxlerSection5E.lean) · {lit}`Legacy.LinearAlgebra.Unit124`

Read {lit}`commuting_map_preserves_eigenspace` then {lit}`common_eigenbasis_implies_commute` then {lit}`commuting_operators_have_common_eigenvector`.

## Unit 23

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/06_Inner_Product_Spaces/AxlerSection6A.lean) · {lit}`Legacy.LinearAlgebra.Unit125`

Read {lit}`pythagoras` then {lit}`cauchy_schwarz` then {lit}`orthogonal_to_self_iff_zero`.

## Unit 24

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/06_Inner_Product_Spaces/AxlerSection6B.lean) · {lit}`Legacy.LinearAlgebra.Unit126`

Read {lit}`orthonormal_independent` then {lit}`bessel` then {lit}`riesz_representation`.

## Unit 25

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Done%20Right/06_Inner_Product_Spaces/AxlerSection6C.lean) · {lit}`Legacy.LinearAlgebra.Unit127`

Read {lit}`orthogonal_direct_sum` then {lit}`orthogonal_dimension` then {lit}`projection_unique_minimizer`.

## Unit 26

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Agebra%20Done%20Right/07_Operators_on_Inner_Product_Spaces/AxlerSection7A.lean) · {lit}`Legacy.LinearAlgebra.Unit089`

Read {lit}`adjoint_identity` then {lit}`adjoint_involution` then {lit}`normal_iff_equal_action_norms`.

## Unit 27

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Agebra%20Done%20Right/07_Operators_on_Inner_Product_Spaces/AxlerSection7B.lean) · {lit}`Legacy.LinearAlgebra.Unit090`

Read {lit}`self_adjoint_orthonormal_eigenbasis` then {lit}`symmetric_eigenvalue_is_fixed_by_conjugation`.

## Unit 28

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Agebra%20Done%20Right/07_Operators_on_Inner_Product_Spaces/AxlerSection7C.lean) · {lit}`Legacy.LinearAlgebra.Unit091`

Read {lit}`positive_iff_symmetric_and_nonnegative` then {lit}`positive_eigenvalues_nonnegative` then {lit}`adjoint_times_self_positive`.

## Unit 29

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Agebra%20Done%20Right/07_Operators_on_Inner_Product_Spaces/AxlerSection7D.lean) · {lit}`Legacy.LinearAlgebra.Unit092`

Read {lit}`isometry_iff_adjoint_left_inverse` then {lit}`unitary_adjoint_is_inverse` then {lit}`norm_of_isometry_eigenvalue`.

## Unit 30

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Agebra%20Done%20Right/07_Operators_on_Inner_Product_Spaces/AxlerSection7E.lean) · {lit}`Legacy.LinearAlgebra.Unit093`

Read {lit}`gram_kernel` then {lit}`orthogonal_images_of_gram_eigenvectors` then {lit}`gram_orthonormal_eigenbasis`.

## Unit 31

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Agebra%20Done%20Right/07_Operators_on_Inner_Product_Spaces/AxlerSection7F.lean) · {lit}`Legacy.LinearAlgebra.Unit094`

Read {lit}`operator_norm_bound` then {lit}`operator_norm_of_adjoint` then {lit}`operator_norm_squared_via_gram`.

## Unit 32

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Agebra%20Done%20Right/08_Operators_on_Complex_Vector_Spaces/AxlerSection8A.lean) · {lit}`Legacy.LinearAlgebra.Unit095`

Read {lit}`iterated_kernels_increasing` then {lit}`stabilized_generalized_eigenspace` then {lit}`nilpotent_eigenvalue_eq_zero`.

## Unit 33

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Agebra%20Done%20Right/08_Operators_on_Complex_Vector_Spaces/AxlerSection8B.lean) · {lit}`Legacy.LinearAlgebra.Unit096`

Read {lit}`generalized_eigenspaces_direct_and_spanning` then {lit}`multiplicity_is_generalized_eigenspace_dimension` then {lit}`characteristic_multiple_of_minimal`.

## Unit 34

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Agebra%20Done%20Right/08_Operators_on_Complex_Vector_Spaces/AxlerSection8C.lean) · {lit}`Legacy.LinearAlgebra.Unit097`

Read {lit}`square_root_of_one_add_square_zero` then {lit}`square_zero_jordan_chain`.

## Unit 35

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Agebra%20Done%20Right/08_Operators_on_Complex_Vector_Spaces/AxlerSection8D.lean) · {lit}`Legacy.LinearAlgebra.Unit098`

Read {lit}`trace_is_cyclic` then {lit}`trace_additive` then {lit}`identity_is_not_commutator`.

## Unit 36

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Agebra%20Done%20Right/09_Multilinear_Algebra_and_Determinants/AxlerSection9A.lean) · {lit}`Legacy.LinearAlgebra.Unit099`

Read {lit}`quadratic_form_of_bilinear_form` then {lit}`quadratic_homogeneity` then {lit}`alternating_implies_skew`.

## Unit 37

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Agebra%20Done%20Right/09_Multilinear_Algebra_and_Determinants/AxlerSection9B.lean) · {lit}`Legacy.LinearAlgebra.Unit100`

Read {lit}`vanishes_on_dependent_family` then {lit}`repeated_argument_vanishes` then {lit}`top_degree_form_is_multiple_of_determinant`.

## Unit 38

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Agebra%20Done%20Right/09_Multilinear_Algebra_and_Determinants/AxlerSection9C.lean) · {lit}`Legacy.LinearAlgebra.Unit101`

Read {lit}`determinant_multiplicative` then {lit}`determinant_transpose` then {lit}`determinant_is_product_of_eigenvalues`.

## Unit 39

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Agebra%20Done%20Right/09_Multilinear_Algebra_and_Determinants/AxlerSection9D.lean) · {lit}`Legacy.LinearAlgebra.Unit102`

Read {lit}`tensor_dimension` then {lit}`tensor_basis` then {lit}`tensor_universal_property`.
-/
