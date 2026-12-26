# Verification register

Lean 4.36.0 checked 342 named declarations. Select a name to inspect its exact type, hypotheses and proof. The first table uses problem numbers. The other tables use chapter numbers from the linked course. Each course PDF includes a page index.

The final column lists the transitive dependencies reported by Lean. P means `propext`, C means `Classical.choice` and Q means `Quot.sound`. A dash means that Lean reported no axioms. Definitions and structures do not count as proofs. Checking the code does not establish that the prose captures every hypothesis.

Run `python verify.py` from the project directory to compare this register with a fresh build.

## Five workshop solutions

| No. | Kind | Declaration | Axioms |
| ---: | --- | --- | --- |
| 1 | theorem | [`mixedSymmetry`](YearFour.lean#L33) | — |
| 2 | theorem | [`translationRatio`](YearFour.lean#L53) | P C Q |
| 3 | theorem | [`compareUnions`](YearFour.lean#L74) | P C Q |
| 4 | theorem | [`changeOfObservation`](YearFour.lean#L96) | P C Q |
| 5 | theorem | [`switchKernels`](YearFour.lean#L116) | P C Q |

## Algebraic Topology · proof seminar

[Print edition](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/Year%204/Semester%202/TopologySeminar.pdf)

| No. | Kind | Declaration | Axioms |
| ---: | --- | --- | --- |
| 1 | theorem | [`homotopic_equivalence`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L70) | P C Q |
| 1 | def | [`replaceByHomotopic`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L73) | P C Q |
| 1 | def | [`weakDeformationEquiv`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L90) | P C Q |
| 1 | theorem | [`retract_contractible`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L126) | P C Q |
| 1 | theorem | [`contractible_iff_outgoing_null`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L131) | P C Q |
| 1 | theorem | [`contractible_iff_incoming_null`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L139) | P C Q |
| 1 | def | [`equivOfTwoInverses`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L163) | P C Q |
| 1 | def | [`equivOfEquivComposites`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L174) | P C Q |
| 2 | theorem | [`path_cancel_right`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L214) | P C Q |
| 2 | theorem | [`path_cancel_left`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L230) | P C Q |
| 2 | theorem | [`basepoint_change_homotopic`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L257) | P C Q |
| 2 | def | [`changeBasepoint`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L263) | P C Q |
| 2 | theorem | [`loop_homotopic_constant`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L293) | P C Q |
| 2 | theorem | [`simply_connected_of_based_loops`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L297) | P C Q |
| 3 | theorem | [`parachute_boundary_injective`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L338) | — |
| 3 | theorem | [`parachute_one_class`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L342) | P C Q |
| 3 | theorem | [`parachute_invariants_surjective`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L368) | P |
| 3 | def | [`parachuteBoundaries`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L373) | P C Q |
| 3 | def | [`parachuteOneCoordinates`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L385) | P C Q |
| 3 | theorem | [`face_example`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L401) | P C Q |
| 3 | theorem | [`exact_five_middle_zero`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L420) | P C Q |
| 3 | theorem | [`chain_homotopy_equivalence`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L471) | P C Q |
| 3 | theorem | [`chain_homotopy_induces_equal`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L476) | P C Q |
| 3 | theorem | [`singular_retract_split`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L483) | P C Q |
| 4 | def | [`coboundary`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L517) | P Q |
| 4 | theorem | [`coboundary_squared`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L519) | P Q |
| 4 | theorem | [`pullback_comp`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L526) | P Q |
| 4 | theorem | [`pullback_coboundary`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L529) | P Q |
| 4 | def | [`splitting`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L546) | P C Q |
| 4 | theorem | [`zmod_four_periodic_exact`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L581) | P C Q |
| 4 | theorem | [`zmod_four_resolution_dual_zero`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L586) | P C Q |
| 4 | theorem | [`zmod_four_dual_not_exact`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L592) | P C Q |
| 4 | theorem | [`endpoint_cochain_is_coboundary`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L625) | P C Q |
| 5 | theorem | [`interchange`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L662) | P C Q |
| 5 | theorem | [`two_products`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L679) | — |
| 5 | theorem | [`axes_homotopic`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L703) | P C Q |
| 5 | theorem | [`higher_homotopy_comm`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L707) | P C Q |
| 5 | def | [`postcomposeLoop`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L730) | P C Q |
| 5 | def | [`induced`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L733) | P C Q |
| 5 | theorem | [`induced_comp`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L736) | P C Q |
| 5 | theorem | [`induced_id`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L741) | P C Q |
| 5 | def | [`pathComponents`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/TopologySeminar.lean#L745) | P C Q |

## Complex Analysis

[Print edition](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/Year%204/Semester%202/ComplexAnalysis.pdf)

| No. | Kind | Declaration | Axioms |
| ---: | --- | --- | --- |
| 1 | theorem | [`squared_modulus_product`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L75) | P C Q |
| 1 | theorem | [`squared_modulus_parallelogram`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L79) | P C Q |
| 1 | theorem | [`reciprocal_components`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L91) | P C Q |
| 1 | theorem | [`conjugate_cayley`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L95) | P C Q |
| 1 | theorem | [`solve_conjugate_linear`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L113) | P C Q |
| 1 | theorem | [`stereographic_inverse_on_sphere`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L149) | P C Q |
| 1 | theorem | [`cosine_triple`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L158) | P C Q |
| 2 | theorem | [`convergent_sequence_bounded`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L187) | P C Q |
| 2 | theorem | [`analytic_composition`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L191) | P C Q |
| 2 | theorem | [`powers_converge_inside_unit_disc`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L208) | P C Q |
| 2 | theorem | [`geometric_series`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L212) | P C Q |
| 2 | theorem | [`exp_analytic`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L227) | P C Q |
| 2 | theorem | [`exp_add`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L230) | P C Q |
| 2 | theorem | [`exp_nonzero`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L234) | P C Q |
| 2 | theorem | [`sine_components`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L255) | P C Q |
| 2 | theorem | [`cosine_components`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L263) | P C Q |
| 3 | theorem | [`connected_closure`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L290) | P C Q |
| 3 | def | [`compact_embedding_homeomorph`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L294) | P C Q |
| 3 | theorem | [`analytic_conformal`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L309) | P C Q |
| 3 | def | [`crossRatio`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L325) | P C Q |
| 3 | def | [`mobius`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L328) | P C Q |
| 3 | theorem | [`mobius_sub`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L331) | P C Q |
| 3 | theorem | [`crossRatio_mobius`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L340) | P C Q |
| 3 | theorem | [`normalize_three_points`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L364) | P C Q |
| 4 | theorem | [`circle_integral_zero`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L412) | P C Q |
| 4 | theorem | [`cauchy_disc`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L419) | P C Q |
| 4 | theorem | [`unit_circle_integral_reciprocal`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L436) | P C Q |
| 4 | theorem | [`circle_integral_laurent_monomial`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L440) | P C Q |
| 4 | theorem | [`cauchy_first_derivative_bound`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L458) | P C Q |
| 4 | theorem | [`liouville`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L474) | P C Q |
| 4 | theorem | [`schwarz_disc`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L490) | P C Q |
| 5 | theorem | [`analytic_locally_uniform_limit`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L517) | P C Q |
| 5 | theorem | [`binary_product`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L535) | P C Q |
| 5 | theorem | [`binary_product_limit`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L543) | P C Q |
| 5 | theorem | [`product_reindex`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L575) | P C Q |
| 5 | theorem | [`zeta_dirichlet_series`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L599) | P C Q |
| 5 | theorem | [`zeta_residue`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L603) | P C Q |
| 6 | theorem | [`cayley_mem_unit_disc`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L625) | P C Q |
| 6 | theorem | [`disk_inverse_preserves_norm`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L638) | P C Q |
| 6 | def | [`SubmeanOn`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L662) | P C Q |
| 6 | theorem | [`submean_add`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L666) | P C Q |
| 6 | theorem | [`submean_max`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L677) | P C Q |
| 6 | theorem | [`submean_uniform_limit`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L712) | P C Q |
| 7 | theorem | [`factors_through_exponential`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L778) | P C Q |
| 7 | theorem | [`period_int_combination`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L783) | P C Q |
| 7 | theorem | [`entire_doubly_periodic_constant`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L802) | P C Q |
| 7 | theorem | [`addition_determinant_of_secants`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L843) | P C Q |
| 8 | theorem | [`analytic_continuation_unique`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L873) | P C Q |
| 8 | def | [`AiryRecurrence`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L892) | P C Q |
| 8 | def | [`airyCoefficients`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L895) | P C Q |
| 8 | theorem | [`airy_coefficients_recurrence`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L901) | P C Q |
| 8 | theorem | [`airy_coefficients_unique`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L927) | P C Q |
| 8 | theorem | [`airy_standard_independent`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/ComplexAnalysis.lean#L943) | P C Q |

## Measure and Integration

[Print edition](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/Year%204/Semester%202/MeasureIntegration.pdf)

| No. | Kind | Declaration | Axioms |
| ---: | --- | --- | --- |
| 1 | def | [`intervalBox`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L80) | P C Q |
| 1 | abbrev | [`RiemannIntegrable`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L83) | P C Q |
| 1 | def | [`riemannIntegral`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L86) | P C Q |
| 1 | theorem | [`continuous_integrable`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L98) | P C Q |
| 1 | theorem | [`integral_constant`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L109) | P C Q |
| 1 | theorem | [`integral_add`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L125) | P C Q |
| 1 | theorem | [`integral_neg`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L138) | P C Q |
| 1 | theorem | [`bounded_ae_continuous_integrable`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L157) | P C Q |
| 2 | theorem | [`measure_increasing_union`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L197) | P C Q |
| 2 | theorem | [`measure_decreasing_intersection`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L211) | P C Q |
| 2 | theorem | [`borel_translate`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L226) | P C Q |
| 2 | theorem | [`infinite_measure_continuity_counterexample`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L246) | P C Q |
| 2 | theorem | [`egorov`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L273) | P C Q |
| 3 | theorem | [`monotone_convergence`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L320) | P C Q |
| 3 | theorem | [`dirac_evaluation`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L334) | P C Q |
| 3 | theorem | [`integral_pos_iff_positive_set`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L348) | P C Q |
| 3 | theorem | [`counting_integral`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L362) | P C Q |
| 3 | theorem | [`fatou`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L374) | P C Q |
| 3 | theorem | [`dominated_convergence`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L391) | P C Q |
| 3 | theorem | [`moving_singleton`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L408) | P C Q |
| 4 | theorem | [`markov_power`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L456) | P C Q |
| 4 | theorem | [`differentiation_average`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L484) | P C Q |
| 4 | theorem | [`density`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L500) | P C Q |
| 5 | theorem | [`measurable_rectangle_factors`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L541) | P C Q |
| 5 | theorem | [`measurable_diagonal_preimage`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L560) | P C Q |
| 5 | theorem | [`measurable_separated_product`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L572) | P C Q |
| 5 | theorem | [`measurable_graph`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L584) | P C Q |
| 5 | theorem | [`rectangle_measure`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L602) | P C Q |
| 5 | theorem | [`tonelli`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L615) | P C Q |
| 5 | theorem | [`fubini`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L631) | P C Q |
| 6 | theorem | [`hahn_banach`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L671) | P C Q |
| 6 | theorem | [`open_mapping`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L687) | P C Q |
| 6 | theorem | [`bounded_inverse`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L702) | P C Q |
| 6 | theorem | [`closed_graph`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L718) | P C Q |
| 6 | theorem | [`uniform_boundedness`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L731) | P C Q |
| 6 | theorem | [`finite_closed`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L742) | P C Q |
| 6 | theorem | [`dense_iff_meets_open`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L753) | P C Q |
| 6 | theorem | [`empty_interior_iff`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L766) | P C Q |
| 6 | theorem | [`interior_intersection`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L777) | P C Q |
| 7 | theorem | [`holder_product`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L818) | P C Q |
| 7 | theorem | [`holder_one_top`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L834) | P C Q |
| 7 | theorem | [`minkowski`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L849) | P C Q |
| 7 | theorem | [`probability_norm_mono`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L864) | P C Q |
| 7 | theorem | [`lp_complete`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L882) | P C Q |
| 8 | theorem | [`cauchy_schwarz`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L917) | P C Q |
| 8 | theorem | [`real_pythagoras_converse`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L930) | P C Q |
| 8 | theorem | [`complex_pythagoras_counterexample`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L942) | P C Q |
| 8 | theorem | [`projection_residual`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L957) | P C Q |
| 8 | theorem | [`riesz_representation`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L972) | P C Q |
| 8 | theorem | [`bessel`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L994) | P C Q |
| 9 | theorem | [`hahn_decomposition`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L1034) | P C Q |
| 9 | theorem | [`hahn_symmDiff_zero`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L1048) | P C Q |
| 9 | theorem | [`jordan_reconstruction`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L1062) | P C Q |
| 9 | theorem | [`complex_lebesgue_decomposition`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L1076) | P C Q |
| 9 | theorem | [`signed_radon_nikodym`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L1090) | P C Q |
| 9 | theorem | [`integral_with_density`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L1108) | P C Q |
| 10 | theorem | [`adjoint_involution`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L1149) | P C Q |
| 10 | theorem | [`adjoint_composition`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L1159) | P C Q |
| 10 | theorem | [`inclusion_adjoint`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L1171) | P C Q |
| 10 | theorem | [`adjoint_norm_squared`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L1184) | P C Q |
| 10 | theorem | [`left_inverse_iff_adjoint_right_inverse`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L1196) | P C Q |
| 10 | theorem | [`symmetric_continuous`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L1218) | P C Q |
| 11 | theorem | [`fourier_series_L2`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L1264) | P C Q |
| 11 | theorem | [`riemann_lebesgue`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L1279) | P C Q |
| 11 | theorem | [`inversion_at`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L1294) | P C Q |
| 11 | theorem | [`fourier_translation`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L1310) | P C Q |
| 11 | theorem | [`fourier_modulation`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L1326) | P C Q |
| 12 | theorem | [`independent_complement_iff`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L1371) | P C Q |
| 12 | theorem | [`independent_increasing_union`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L1394) | P C Q |
| 12 | theorem | [`chebyshev`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L1410) | P C Q |
| 12 | theorem | [`variance_sum_independent`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L1423) | P C Q |
| 12 | theorem | [`strong_law`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/MeasureIntegration.lean#L1450) | P C Q |

## Smooth Manifolds

[Print edition](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/Year%204/Semester%202/SmoothManifolds.pdf)

| No. | Kind | Declaration | Axioms |
| ---: | --- | --- | --- |
| 1 | theorem | [`chart_round_trip`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L79) | P C Q |
| 1 | theorem | [`coordinates_determine_point`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L84) | P C Q |
| 2 | theorem | [`smooth_composition`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L128) | P C Q |
| 2 | theorem | [`continuous_reading`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L133) | P C Q |
| 3 | theorem | [`differential_chain`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L164) | P C Q |
| 3 | theorem | [`killed_velocity`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L170) | P C Q |
| 4 | theorem | [`split_differentials`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L211) | P C Q |
| 4 | theorem | [`horizontal_splitting`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L219) | P C Q |
| 4 | theorem | [`compact_manifold_embedding`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L229) | P C Q |
| 5 | theorem | [`graph_coordinates`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L259) | P C Q |
| 5 | theorem | [`graph_coordinates_smooth`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L263) | P C Q |
| 6 | theorem | [`dense_complement_of_smooth_range`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L311) | P C Q |
| 6 | theorem | [`hausdorffMeasure_range_eq_zero`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L316) | P C Q |
| 6 | theorem | [`volume_range_eq_zero`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L322) | P C Q |
| 7 | theorem | [`translations_smooth`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L358) | P C Q |
| 7 | theorem | [`unique_translation`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L367) | P |
| 8 | def | [`bracket`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L403) | P C Q |
| 8 | theorem | [`bracket_leibniz`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L406) | P C Q |
| 8 | theorem | [`bracket_swap`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L415) | P C Q |
| 8 | theorem | [`bracket_self`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L419) | P C Q |
| 9 | theorem | [`global_integral_curve_of_uniform_time`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L465) | P C Q |
| 9 | theorem | [`global_integral_curve_periodic_xor_injective`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L472) | P C Q |
| 9 | def | [`shearFlow`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L482) | P C Q |
| 9 | theorem | [`shearFlow_zero`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L485) | P C Q |
| 9 | theorem | [`shearFlow_add`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L488) | P C Q |
| 9 | theorem | [`shearFlow_hasDerivAt`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L492) | P C Q |
| 10 | theorem | [`frame_cocycle`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L529) | P C Q |
| 10 | theorem | [`zero_coordinates`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L533) | P C Q |
| 11 | abbrev | [`CovectorField`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L578) | P C Q |
| 11 | def | [`pullCovector`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L582) | P C Q |
| 11 | theorem | [`pullCovector_differential`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L585) | P C Q |
| 11 | theorem | [`pullCovector_comp`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L591) | P C Q |
| 11 | theorem | [`dual_comp`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L602) | P C Q |
| 12 | theorem | [`polarize`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L635) | P C Q |
| 12 | theorem | [`tensor_determined_by_diagonal`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L641) | P C Q |
| 13 | theorem | [`pullback_positive_iff_injective`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L685) | P C Q |
| 13 | theorem | [`manifold_pullback_positive_iff`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L709) | P C Q |
| 13 | theorem | [`gradient_maximizes_unit_direction`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L720) | P C Q |
| 14 | abbrev | [`FormField`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L779) | P C Q |
| 14 | def | [`pullForm`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L783) | P C Q |
| 14 | theorem | [`pullForm_id`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L786) | P C Q |
| 14 | theorem | [`pullForm_comp`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L792) | P C Q |
| 14 | def | [`pullFormLinear`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L803) | P C Q |
| 14 | theorem | [`pullForm_injective`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L815) | P C Q |
| 15 | def | [`signedArea`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L853) | P C Q |
| 15 | def | [`planeMap`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L855) | P C Q |
| 15 | theorem | [`signed_area_transform`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L858) | P C Q |
| 15 | theorem | [`swap_area`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L864) | P C Q |
| 15 | theorem | [`positive_orientation`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L869) | P C Q |
| 16 | def | [`unitVelocity`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L906) | P C Q |
| 16 | theorem | [`integral_exact_covector`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L909) | P C Q |
| 16 | theorem | [`exact_loop_integral`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L922) | P C Q |
| 17 | def | [`boundaries`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L968) | P C Q |
| 17 | abbrev | [`Cohomology`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L971) | P C Q |
| 17 | theorem | [`class_eq_zero_iff_exact`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L974) | P C Q |
| 17 | def | [`induced`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L979) | P C Q |
| 17 | theorem | [`induced_eq_of_exact_difference`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L985) | P C Q |
| 18 | theorem | [`closed_vanishes_on_boundaries`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1035) | P C Q |
| 18 | def | [`homologyEvaluation`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1045) | P C Q |
| 18 | theorem | [`homologyEvaluation_mk`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1049) | P C Q |
| 18 | theorem | [`class_eq_zero_iff_periods_eq_zero`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1056) | P C Q |
| 19 | def | [`leafLabel`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1104) | P C Q |
| 19 | theorem | [`flow_preserves_label`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1106) | P C Q |
| 19 | theorem | [`same_leaf_iff`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1111) | P C Q |
| 19 | def | [`leafChart`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1121) | P C Q |
| 19 | def | [`leafInverse`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1123) | P C Q |
| 19 | theorem | [`straighten_leaves`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1125) | P C Q |
| 19 | theorem | [`leaf_charts_smooth`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1129) | P C Q |
| 20 | theorem | [`exp_add_commuting`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1166) | P C Q |
| 20 | theorem | [`exp_diagonal_generator`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1171) | P C Q |
| 20 | theorem | [`exp_square_root`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1178) | P C Q |
| 20 | theorem | [`diagonal_no_square_root`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1185) | P C Q |
| 20 | theorem | [`diagonal_not_exponential`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1197) | P C Q |
| 21 | theorem | [`orbit_projection_open_quotient`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1233) | P C Q |
| 21 | theorem | [`orbit_second_countable`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1238) | P C Q |
| 21 | theorem | [`discrete_normal_commutes`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1243) | P C Q |
| 22 | theorem | [`isotropic_iff_restriction_zero`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1296) | P C Q |
| 22 | theorem | [`injective_of_nondegenerate_pullback`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1306) | P C Q |
| 22 | theorem | [`mem_symplectic_group_iff`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1317) | P C Q |
| 22 | theorem | [`manifold_differential_injective`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1330) | P C Q |
| 22 | theorem | [`area_preserved_of_det_one`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/SmoothManifolds.lean#L1342) | P C Q |

## Stochastic Processes

[Print edition](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/Year%204/Semester%202/StochasticProcesses.pdf)

| No. | Kind | Declaration | Axioms |
| ---: | --- | --- | --- |
| 1 | theorem | [`boole`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L71) | P C Q |
| 1 | theorem | [`total_probability`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L82) | P C Q |
| 1 | theorem | [`bayes`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L97) | P C Q |
| 1 | theorem | [`mean_from_tail`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L110) | P C Q |
| 1 | theorem | [`exponential_memoryless`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L123) | P C Q |
| 1 | theorem | [`neg_log_le_iff`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L134) | P C Q |
| 1 | theorem | [`bounded_variance_from_moments`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L146) | P C Q |
| 1 | theorem | [`bounded_variance`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L158) | P C Q |
| 1 | theorem | [`hitting_equation_roots`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L178) | P C Q |
| 1 | theorem | [`fair_ruin_time_recurrence`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L195) | P C Q |
| 1 | theorem | [`strong_law`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L216) | P C Q |
| 2 | def | [`poissonPMFReal`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L246) | P C Q |
| 2 | theorem | [`poisson_mass_eq`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L255) | P C Q |
| 2 | theorem | [`poisson_normalized`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L266) | P C Q |
| 2 | theorem | [`no_arrival`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L275) | P C Q |
| 2 | theorem | [`no_arrival_add`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L288) | P C Q |
| 2 | theorem | [`interarrival_survival_ratio`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L301) | P C Q |
| 2 | theorem | [`poisson_product`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L314) | P C Q |
| 2 | theorem | [`poisson_superposition_mass`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L334) | P C Q |
| 2 | theorem | [`poisson_conditioned_count`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L357) | P C Q |
| 2 | theorem | [`poisson_pgf`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L378) | P C Q |
| 2 | theorem | [`independent_counts`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L397) | P C Q |
| 3 | def | [`epoch`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L426) | P C Q |
| 3 | theorem | [`epoch_succ`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L434) | P C Q |
| 3 | theorem | [`epoch_monotone`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L444) | P C Q |
| 3 | theorem | [`count_epoch_equivalences`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L462) | P C Q |
| 3 | theorem | [`defective_renewal_tail_mean`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L485) | P C Q |
| 3 | theorem | [`uniform_renewal_sum`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L497) | P C Q |
| 3 | theorem | [`renewal_reward_ratio`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L515) | P C Q |
| 3 | theorem | [`renewal_rate_from_epoch_limit`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L532) | P C Q |
| 4 | def | [`RowStochastic`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L584) | P C Q |
| 4 | theorem | [`stochastic_mul`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L595) | P C Q |
| 4 | theorem | [`stochastic_pow`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L613) | P C Q |
| 4 | theorem | [`chapman_kolmogorov`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L631) | P C Q |
| 4 | theorem | [`detailed_balance_stationary`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L646) | P C Q |
| 4 | def | [`stockAfterDemand`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L660) | — |
| 4 | theorem | [`inventory_zero_iff`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L667) | P |
| 4 | theorem | [`inventory_positive_state_iff`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L676) | P C Q |
| 4 | def | [`inventoryTransition`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L687) | P C Q |
| 4 | theorem | [`inventory_transition_zero`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L697) | P C Q |
| 4 | theorem | [`inventory_transition_positive`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L710) | P C Q |
| 5 | def | [`IsGenerator`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L744) | P C Q |
| 5 | def | [`uniformized`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L747) | P C Q |
| 5 | theorem | [`uniformized_stochastic`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L758) | P C Q |
| 5 | theorem | [`detailed_balance_global_balance`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L780) | P C Q |
| 5 | theorem | [`uniformized_balance_iff`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L797) | P C Q |
| 5 | def | [`birthDeathWeight`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L811) | P C Q |
| 5 | theorem | [`birth_death_balance`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L822) | P C Q |
| 5 | theorem | [`capacity_two_balance`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L838) | P C Q |
| 5 | theorem | [`return_supermultiplicative`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L854) | P C Q |
| 5 | theorem | [`stationary_conditional_mass`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L873) | P C Q |
| 6 | theorem | [`martingale_of_one_step`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L915) | P C Q |
| 6 | theorem | [`bounded_optional_sampling`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L932) | P C Q |
| 6 | theorem | [`submartingale_convergence`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L952) | P C Q |
| 6 | theorem | [`variance_increment_sum`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L968) | P C Q |
| 6 | theorem | [`branching_normalized_step`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L982) | P C Q |
| 6 | theorem | [`random_walk_exponential_step`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L998) | P C Q |
| 6 | theorem | [`azuma_exponent`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1017) | P C Q |
| 7 | def | [`walk`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1047) | P C Q |
| 7 | theorem | [`walk_succ`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1056) | P C Q |
| 7 | theorem | [`reverse_increment_sum`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1068) | P C Q |
| 7 | theorem | [`walk_positive_drift`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1082) | P C Q |
| 7 | theorem | [`dam_reflecting_update`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1104) | P C Q |
| 7 | def | [`runningMin`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1117) | P C Q |
| 7 | def | [`delay`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1121) | P C Q |
| 7 | theorem | [`lindley_reflected_walk`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1136) | P C Q |
| 7 | theorem | [`adjustment_root_positive`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1154) | P C Q |
| 8 | theorem | [`transition_density_mass`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1193) | P C Q |
| 8 | theorem | [`scaled_marginal`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1206) | P C Q |
| 8 | theorem | [`inverted_marginal`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1226) | P C Q |
| 8 | theorem | [`time_inversion_covariance`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1243) | P C Q |
| 8 | theorem | [`scaling_covariance`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1258) | P C Q |
| 8 | theorem | [`bridge_covariance`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1275) | P C Q |
| 8 | theorem | [`bridge_to_motion_covariance`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1292) | P C Q |
| 8 | theorem | [`ou_covariance`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1317) | P C Q |
| 9 | def | [`StochLE`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1352) | P C Q |
| 9 | theorem | [`stochastic_trans`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1362) | P C Q |
| 9 | theorem | [`stochastic_of_coupling`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1373) | P C Q |
| 9 | theorem | [`increasing_test_of_coupling`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1390) | P C Q |
| 9 | theorem | [`mean_le_of_stochastic`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1405) | P C Q |
| 9 | theorem | [`marginal_order_does_not_order_sums`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1426) | P C Q |
| 9 | theorem | [`sum_hazards_monotone`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1447) | P C Q |
| 9 | def | [`successes`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1459) | P C Q |
| 9 | theorem | [`successes_mono_parameter`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1469) | P C Q |
| 9 | theorem | [`successes_mono_trials`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1485) | P C Q |
| 10 | theorem | [`poisson_size_bias_mass`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1523) | P C Q |
| 10 | theorem | [`poisson_size_bias`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1540) | P C Q |
| 10 | theorem | [`poisson_stein_identity`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1565) | P C Q |
| 10 | theorem | [`zero_count_error`](https://github.com/AItoBit/math-books/blob/76268f404892643f3cfdb9737ffb6bccee4f56de/MathBooks/StochasticProcesses.lean#L1586) | P C Q |
