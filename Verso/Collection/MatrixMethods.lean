set_option doc.verso true

/-!
# Matrix Methods

Work one rectangular system by elimination. Keep its solution space, column space and row space in separate drawings.

Each link opens the original source at the recorded revision. The names below are reading landmarks. Source inclusion does not certify successful compilation.

## Unit 1

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/00_Preliminaries/StrangPreliminaries.lean) · {lit}`Legacy.MatrixMethods.Unit128`

Read {lit}`two_column_combination` then {lit}`columnExample` then {lit}`exercise_null_vector`.

## Unit 2

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/01_Matrices_and_Gaussian_Elimination/StrangChapter01.lean) · {lit}`Legacy.MatrixMethods.Unit129`

Read {lit}`two_lines` then {lit}`mulVec_as_column_sum` then {lit}`review_1_12_symmetric_counterexample`.

## Unit 3

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/01_Matrices_and_Gaussian_Elimination/StrangChapter01Review.lean) · {lit}`Legacy.MatrixMethods.Unit130`

Read {lit}`Mat2` then {lit}`Mat3` then {lit}`review13`.

## Unit 4

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/01_Matrices_and_Gaussian_Elimination/StrangSection01_01.lean) · {lit}`Legacy.MatrixMethods.Unit131`

Read {lit}`elimination` then {lit}`cramer_coordinates` then {lit}`singular_consistency`.

## Unit 5

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/01_Matrices_and_Gaussian_Elimination/StrangSection01_02.lean) · {lit}`Legacy.MatrixMethods.Unit132`

Read {lit}`two_line_intersection` then {lit}`first_two_planes` then {lit}`exercise23`.

## Unit 6

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/01_Matrices_and_Gaussian_Elimination/StrangSection01_03.lean) · {lit}`Legacy.MatrixMethods.Unit133`

Read {lit}`Aug3` then {lit}`Mat3` then {lit}`exercise18`.

## Unit 7

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/01_Matrices_and_Gaussian_Elimination/StrangSection01_04.lean) · {lit}`Legacy.MatrixMethods.Unit134`

Read {lit}`column_combination` then {lit}`product_column` then {lit}`exercise05`.

## Unit 8

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/01_Matrices_and_Gaussian_Elimination/StrangSection01_05.lean) · {lit}`Legacy.MatrixMethods.Unit135`

Read {lit}`Mat2` then {lit}`Mat3` then {lit}`exercise05`.

## Unit 9

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/01_Matrices_and_Gaussian_Elimination/StrangSection01_06.lean) · {lit}`Legacy.MatrixMethods.Unit136`

Read {lit}`inverse_unique` then {lit}`exercise04_cancel` then {lit}`exercise06`.

## Unit 10

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/01_Matrices_and_Gaussian_Elimination/StrangSection01_07.lean) · {lit}`Legacy.MatrixMethods.Unit137`

Read {lit}`Mat3` then {lit}`Mat4` then {lit}`exercise07`.

## Unit 11

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/02_Vector_Spaces/StrangChapter02Review.lean) · {lit}`Legacy.MatrixMethods.Unit138`

Read {lit}`review01a` then {lit}`review01b` then {lit}`review05_B`.

## Unit 12

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/02_Vector_Spaces/StrangSection02_01.lean) · {lit}`Legacy.MatrixMethods.Unit139`

Read {lit}`column_space_eq_span` then {lit}`mem_nullspace` then {lit}`two_generator_plane`.

## Unit 13

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/02_Vector_Spaces/StrangSection02_02.lean) · {lit}`Legacy.MatrixMethods.Unit140`

Read {lit}`solution_family` then {lit}`exercise01` then {lit}`exercise02_echelon`.

## Unit 14

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/02_Vector_Spaces/StrangSection02_03.lean) · {lit}`Legacy.MatrixMethods.Unit141`

Read {lit}`independent_columns_iff_unique_coefficients` then {lit}`column_span_coordinates` then {lit}`exercise04`.

## Unit 15

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/02_Vector_Spaces/StrangSection02_04.lean) · {lit}`Legacy.MatrixMethods.Unit142`

Read {lit}`columnSpace` then {lit}`rowSpace` then {lit}`exercise02_left_null`.

## Unit 16

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/02_Vector_Spaces/StrangSection02_05.lean) · {lit}`Legacy.MatrixMethods.Unit143`

Read {lit}`triangle` then {lit}`exercise01_potentials` then {lit}`exercise04_Laplacian`.

## Unit 17

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/02_Vector_Spaces/StrangSection02_06.lean) · {lit}`Legacy.MatrixMethods.Unit144`

Read {lit}`composition_matrix` then {lit}`Mat2` then {lit}`exercise04_midpoint`.

## Unit 18

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/03_Orthogonality/StrangChapter03Review.lean) · {lit}`Legacy.MatrixMethods.Unit145`

Read {lit}`review01_03_04` then {lit}`review02` then {lit}`review13`.

## Unit 19

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/03_Orthogonality/StrangSection03_01.lean) · {lit}`Legacy.MatrixMethods.Unit146`

Read {lit}`pythagoras` then {lit}`null_orthogonal_to_row_combinations` then {lit}`exercise06`.

## Unit 20

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/03_Orthogonality/StrangSection03_02.lean) · {lit}`Legacy.MatrixMethods.Unit147`

Read {lit}`lineProjection` then {lit}`residual_orthogonal` then {lit}`exercise03`.

## Unit 21

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/03_Orthogonality/StrangSection03_03.lean) · {lit}`Legacy.MatrixMethods.Unit148`

Read {lit}`squaredLength` then {lit}`squaredLength_nonnegative` then {lit}`exercise03`.

## Unit 22

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/03_Orthogonality/StrangSection03_04.lean) · {lit}`Legacy.MatrixMethods.Unit149`

Read {lit}`gram_schmidt_step` then {lit}`gram_schmidt_third` then {lit}`example_orthogonal_factorization`.

## Unit 23

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/03_Orthogonality/StrangSection03_05.lean) · {lit}`Legacy.MatrixMethods.Unit150`

Read {lit}`butterfly` then {lit}`G` then {lit}`exercises07_08_09a`.

## Unit 24

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/04_Determinants/StrangChapter04Review.lean) · {lit}`Legacy.MatrixMethods.Unit151`

Read {lit}`review01` then {lit}`review03` then {lit}`review07`.

## Unit 25

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/04_Determinants/StrangSection04_01.lean) · {lit}`Legacy.MatrixMethods.Unit152`

Read {lit}`invertible_iff_det_nonzero` then {lit}`transpose_volume_factor` then {lit}`visa_to_avis_orientation`.

## Unit 26

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/04_Determinants/StrangSection04_02.lean) · {lit}`Legacy.MatrixMethods.Unit153`

Read {lit}`row_additivity` then {lit}`row_scaling` then {lit}`exercise02`.

## Unit 27

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/04_Determinants/StrangSection04_03.lean) · {lit}`Legacy.MatrixMethods.Unit154`

Read {lit}`leibniz_formula` then {lit}`cofactor_expansion` then {lit}`exercise04b`.

## Unit 28

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/04_Determinants/StrangSection04_04.lean) · {lit}`Legacy.MatrixMethods.Unit155`

Read {lit}`adjugate_identity` then {lit}`cramer_solves` then {lit}`exercise28_volume`.

## Unit 29

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/05_Eigenvalues_and_Eigenvectors/StrangChapter05Review.lean) · {lit}`Legacy.MatrixMethods.Unit156`

Read {lit}`Mat2` then {lit}`review01` then {lit}`review08b`.

## Unit 30

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/05_Eigenvalues_and_Eigenvectors/StrangSection05_01.lean) · {lit}`Legacy.MatrixMethods.Unit157`

Read {lit}`shifted_eigenvector` then {lit}`characteristic_two` then {lit}`exercise03`.

## Unit 31

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/05_Eigenvalues_and_Eigenvectors/StrangSection05_02.lean) · {lit}`Legacy.MatrixMethods.Unit158`

Read {lit}`diagonalization_of_eigenvector_matrix` then {lit}`eigenvector_matrix_iff` then {lit}`exercise03`.

## Unit 32

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/05_Eigenvalues_and_Eigenvectors/StrangSection05_03.lean) · {lit}`Legacy.MatrixMethods.Unit159`

Read {lit}`recurrence_solution` then {lit}`powers_of_diagonalization` then {lit}`exercise03`.

## Unit 33

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/05_Eigenvalues_and_Eigenvectors/StrangSection05_04.lean) · {lit}`Legacy.MatrixMethods.Unit160`

Read {lit}`exponential_mode` then {lit}`diffusionX` then {lit}`diffusion_general_solution`.

## Unit 34

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/05_Eigenvalues_and_Eigenvectors/StrangSection05_05.lean) · {lit}`Legacy.MatrixMethods.Unit161`

Read {lit}`unitary_product` then {lit}`hermitian_product_iff_commute` then {lit}`rotation_complex_eigenvectors`.

## Unit 35

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/05_Eigenvalues_and_Eigenvectors/StrangSection05_06.lean) · {lit}`Legacy.MatrixMethods.Unit162`

Read {lit}`shifted_determinant` then {lit}`eigenvector_transport` then {lit}`exercise06`.

## Unit 36

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/06_Positive_Definite_Matrices/StrangSection06_01.lean) · {lit}`Legacy.MatrixMethods.Unit163`

Read {lit}`exercise01` then {lit}`exercise01_completed_square` then {lit}`exercise05d`.

## Unit 37

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/06_Positive_Definite_Matrices/StrangSection06_02.lean) · {lit}`Legacy.MatrixMethods.Unit164`

Read {lit}`quadratic_two` then {lit}`sylvester_two` then {lit}`exercise04_square`.

## Unit 38

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/06_Positive_Definite_Matrices/StrangSection06_03.lean) · {lit}`Legacy.MatrixMethods.Unit165`

Read {lit}`gram_eigenvector` then {lit}`Mat2` then {lit}`exercise02_orthogonal_factors`.

## Unit 39

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/06_Positive_Definite_Matrices/StrangSection06_04.lean) · {lit}`Legacy.MatrixMethods.Unit166`

Read {lit}`energy` then {lit}`energy_difference` then {lit}`exercise03`.

## Unit 40

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/06_Positive_Definite_Matrices/StrangSection06_05.lean) · {lit}`Legacy.MatrixMethods.Unit167`

Read {lit}`element_energy` then {lit}`Mat3` then {lit}`exercise08`.

## Unit 41

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/07_Matrix_Calculus/StrangSection07_01.lean) · {lit}`Legacy.MatrixMethods.Unit168`

Read {lit}`residual_is_image_of_error` then {lit}`Mat2` then {lit}`sensitive_direction`.

## Unit 42

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/07_Matrix_Calculus/StrangSection07_02.lean) · {lit}`Legacy.MatrixMethods.Unit169`

Read {lit}`act` then {lit}`action_norm_le` then {lit}`exercise04_modes`.

## Unit 43

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/07_Matrix_Calculus/StrangSection07_03.lean) · {lit}`Legacy.MatrixMethods.Unit170`

Read {lit}`power_on_mode` then {lit}`qr_step_similarity` then {lit}`exercise07`.

## Unit 44

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/07_Matrix_Calculus/StrangSection07_04.lean) · {lit}`Legacy.MatrixMethods.Unit171`

Read {lit}`split_fixed_point` then {lit}`stationary_error` then {lit}`sine_mode_stencil`.

## Unit 45

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/08_Linear_Programming_and_Game_Theory/StrangSection08_01.lean) · {lit}`Legacy.MatrixMethods.Unit172`

Read {lit}`halfspace_combination` then {lit}`feasible` then {lit}`exercise06`.

## Unit 46

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/08_Linear_Programming_and_Game_Theory/StrangSection08_02.lean) · {lit}`Legacy.MatrixMethods.Unit173`

Read {lit}`reduced_cost_certificate` then {lit}`ratio_test` then {lit}`exercise08`.

## Unit 47

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/08_Linear_Programming_and_Game_Theory/StrangSection08_03.lean) · {lit}`Legacy.MatrixMethods.Unit174`

Read {lit}`duality_gap` then {lit}`weak_duality` then {lit}`exercises07_08`.

## Unit 48

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/08_Linear_Programming_and_Game_Theory/StrangSection08_04.lean) · {lit}`Legacy.MatrixMethods.Unit175`

Read {lit}`sink_cut_bound` then {lit}`cut_bound` then {lit}`exercise04_certificate`.

## Unit 49

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/08_Linear_Programming_and_Game_Theory/StrangSection08_05.lean) · {lit}`Legacy.MatrixMethods.Unit176`

Read {lit}`probability` then {lit}`saddle_certificate` then {lit}`exercise08`.

## Unit 50

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/09_Appendices/StrangAppendixA.lean) · {lit}`Legacy.MatrixMethods.Unit177`

Read {lit}`dimension_identity` then {lit}`exercise01` then {lit}`exercise10`.

## Unit 51

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/09_Appendices/StrangAppendixB.lean) · {lit}`Legacy.MatrixMethods.Unit178`

Read {lit}`Mat2` then {lit}`Mat3` then {lit}`exercise07`.

## Unit 52

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/09_Appendices/StrangAppendixC.lean) · {lit}`Legacy.MatrixMethods.Unit179`

Read {lit}`lu_determinant` then {lit}`qr_gram` then {lit}`exercise_pseudoinverse`.

## Unit 53

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/09_Appendices/StrangAppendixD.lean) · {lit}`Legacy.MatrixMethods.Unit180`

Read {lit}`columnSpace` then {lit}`nullSpace` then {lit}`exercise_adjacency`.

## Unit 54

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/09_Appendices/StrangAppendixE.lean) · {lit}`Legacy.MatrixMethods.Unit181`

Read {lit}`cramerSolve` then {lit}`cramerSolve_sound` then {lit}`exercise_exact_examples`.

## Unit 55

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/1st%20year/Linear%20Algebra%20Strang/09_Appendices/StrangAppendixF.lean) · {lit}`Legacy.MatrixMethods.Unit182`

Read {lit}`invertible_iff_det` then {lit}`invertible_iff_independent_columns` then {lit}`exercise_singular_consistent`.
-/
