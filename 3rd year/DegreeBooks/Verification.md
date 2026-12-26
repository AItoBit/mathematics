# Formal result index · Year 3

The eight volumes contain 319 named results. Every link opens the exact Lean statement and proof. The final column lists the transitive axiom dependencies returned by Lean 4.36.0. Eight results use no axioms. The others use a subset of the standard foundational principles.

The [integrated Verso check](https://github.com/AItoBit/math-books/actions/runs/51984826048) compiled the same course modules. Run the [local checks](README.md#reading-and-checking-the-books) to regenerate the machine-readable report. The SHA-256 digests below refer to UTF-8 files with LF line endings.

## Probability and Measure

Source digest · `50a14b06a9fbca79ed847c262b4ca0613d53d2a8affb947ba4898c16a08607c5`

### 1. Events and repeated trials

| Lean result | Axioms |
| --- | --- |
| [`complement_mass`](MathBooks/Probability.lean#L80) | Classical.choice, Quot.sound, propext |
| [`overlap_balance`](MathBooks/Probability.lean#L95) | Classical.choice, Quot.sound, propext |
| [`countable_subadditivity`](MathBooks/Probability.lean#L112) | Classical.choice, Quot.sound, propext |
| [`unit_interval_probability`](MathBooks/Probability.lean#L124) | Classical.choice, Quot.sound, propext |
| [`unit_interval_measure_of_subinterval`](MathBooks/Probability.lean#L138) | Classical.choice, Quot.sound, propext |
| [`continuity_from_above`](MathBooks/Probability.lean#L154) | Classical.choice, Quot.sound, propext |
| [`first_borel_cantelli`](MathBooks/Probability.lean#L174) | Classical.choice, Quot.sound, propext |

### 2. Measuring an observation

| Lean result | Axioms |
| --- | --- |
| [`measurable_on_generators`](MathBooks/Probability.lean#L209) | Classical.choice, Quot.sound, propext |
| [`composition_measurable`](MathBooks/Probability.lean#L221) | None |
| [`pushforward_on_events`](MathBooks/Probability.lean#L235) | Classical.choice, Quot.sound, propext |
| [`law_of_processing`](MathBooks/Probability.lean#L251) | Classical.choice, Quot.sound, propext |
| [`threshold_probability`](MathBooks/Probability.lean#L269) | Classical.choice, Quot.sound, propext |
| [`equal_on_tests`](MathBooks/Probability.lean#L289) | Classical.choice, Quot.sound, propext |
| [`identify_laws`](MathBooks/Probability.lean#L308) | Classical.choice, Quot.sound, propext |

### 3. Integrals and limits

| Lean result | Axioms |
| --- | --- |
| [`nonnegative_integral_monotone`](MathBooks/Probability.lean#L352) | Classical.choice, Quot.sound, propext |
| [`monotone_convergence`](MathBooks/Probability.lean#L371) | Classical.choice, Quot.sound, propext |
| [`nonnegative_integral_linear`](MathBooks/Probability.lean#L388) | Classical.choice, Quot.sound, propext |
| [`fatou`](MathBooks/Probability.lean#L403) | Classical.choice, Quot.sound, propext |
| [`integrate_nonnegative_against_pushforward`](MathBooks/Probability.lean#L419) | Classical.choice, Quot.sound, propext |
| [`integrate_nonnegative_series`](MathBooks/Probability.lean#L436) | Classical.choice, Quot.sound, propext |
| [`dominated_convergence`](MathBooks/Probability.lean#L456) | Classical.choice, Quot.sound, propext |
| [`tonelli`](MathBooks/Probability.lean#L486) | Classical.choice, Quot.sound, propext |
| [`fubini`](MathBooks/Probability.lean#L507) | Classical.choice, Quot.sound, propext |

### 4. Expectations and concentration

| Lean result | Axioms |
| --- | --- |
| [`expectation_indicator`](MathBooks/Probability.lean#L545) | Classical.choice, Quot.sound, propext |
| [`integral_linear`](MathBooks/Probability.lean#L561) | Classical.choice, Quot.sound, propext |
| [`two_alarm_cost`](MathBooks/Probability.lean#L576) | Classical.choice, Quot.sound, propext |
| [`independent_joint_law`](MathBooks/Probability.lean#L597) | Classical.choice, Quot.sound, propext |
| [`independent_joint_event`](MathBooks/Probability.lean#L615) | Classical.choice, Quot.sound, propext |
| [`markov`](MathBooks/Probability.lean#L634) | Classical.choice, Quot.sound, propext |
| [`chebyshev`](MathBooks/Probability.lean#L650) | Classical.choice, Quot.sound, propext |
| [`double_tolerance`](MathBooks/Probability.lean#L666) | Classical.choice, Quot.sound, propext |

### 5. Convergence of laws

| Lean result | Axioms |
| --- | --- |
| [`weak_iff_bounded_continuous_integrals`](MathBooks/Probability.lean#L707) | Classical.choice, Quot.sound, propext |
| [`weak_iff_closed_limsup`](MathBooks/Probability.lean#L735) | Classical.choice, Quot.sound, propext |
| [`weak_continuity_set`](MathBooks/Probability.lean#L750) | Classical.choice, Quot.sound, propext |
| [`weak_mapping`](MathBooks/Probability.lean#L767) | Classical.choice, Quot.sound, propext |
| [`cdf_continuous_iff_atom_free`](MathBooks/Probability.lean#L797) | Classical.choice, Quot.sound, propext |
| [`weak_implies_cdf_convergence`](MathBooks/Probability.lean#L820) | Classical.choice, Quot.sound, propext |
| [`cdf_convergence_implies_weak`](MathBooks/Probability.lean#L848) | Classical.choice, Quot.sound, propext |

### 6. Densities and conditional information

| Lean result | Axioms |
| --- | --- |
| [`radon_nikodym`](MathBooks/Probability.lean#L908) | Classical.choice, Quot.sound, propext |
| [`density_unique`](MathBooks/Probability.lean#L929) | Classical.choice, Quot.sound, propext |
| [`cond_exp_integral_identity`](MathBooks/Probability.lean#L957) | Classical.choice, Quot.sound, propext |
| [`cond_exp_unique`](MathBooks/Probability.lean#L973) | Classical.choice, Quot.sound, propext |
| [`cond_exp_constant`](MathBooks/Probability.lean#L989) | Classical.choice, Quot.sound, propext |
| [`cond_probability_bounds`](MathBooks/Probability.lean#L1007) | Classical.choice, Quot.sound, propext |
| [`tower`](MathBooks/Probability.lean#L1033) | Classical.choice, Quot.sound, propext |
| [`recover_probability`](MathBooks/Probability.lean#L1055) | Classical.choice, Quot.sound, propext |

### 7. Processes and sample paths

| Lean result | Axioms |
| --- | --- |
| [`process_laws_consistent`](MathBooks/Probability.lean#L1093) | Classical.choice, Quot.sound, propext |
| [`process_law_iff_finite_laws`](MathBooks/Probability.lean#L1108) | Classical.choice, Quot.sound, propext |
| [`modification_same_law`](MathBooks/Probability.lean#L1127) | Classical.choice, Quot.sound, propext |
| [`measurable_event_countable_coordinates`](MathBooks/Probability.lean#L1145) | Classical.choice, Quot.sound, propext |
| [`continuous_paths_not_cylinder_measurable`](MathBooks/Probability.lean#L1181) | Classical.choice, Quot.sound, propext |
| [`countable_modifications`](MathBooks/Probability.lean#L1213) | Classical.choice, Quot.sound, propext |
| [`continuous_modifications_indistinguishable`](MathBooks/Probability.lean#L1232) | Classical.choice, Quot.sound, propext |

## General Topology

Source digest · `0ee7a15d635d9bd91b2dc177cad63bc37a068c2d662ef4aa86fd878ac5ddaa7c`

### 1. Sets, witnesses and diagonal arguments

| Lean result | Axioms |
| --- | --- |
| [`complementOfUnion`](MathBooks/Topology.lean#L56) | Classical.choice, Quot.sound, propext |
| [`reachablePart`](MathBooks/Topology.lean#L75) | Quot.sound, propext |
| [`missedSingleton`](MathBooks/Topology.lean#L92) | Classical.choice, Quot.sound, propext |
| [`recoverInputs`](MathBooks/Topology.lean#L109) | Quot.sound, propext |
| [`classesPartition`](MathBooks/Topology.lean#L137) | Classical.choice, Quot.sound, propext |
| [`diagonalObstruction`](MathBooks/Topology.lean#L165) | None |

### 2. Open sets, closure and continuity

| Lean result | Axioms |
| --- | --- |
| [`localBasisTest`](MathBooks/Topology.lean#L192) | Classical.choice, Quot.sound, propext |
| [`closureByBasis`](MathBooks/Topology.lean#L213) | Classical.choice, Quot.sound, propext |
| [`discreteClosure`](MathBooks/Topology.lean#L232) | Classical.choice, Quot.sound, propext |
| [`closureContinuity`](MathBooks/Topology.lean#L251) | Classical.choice, Quot.sound, propext |
| [`closedConstraint`](MathBooks/Topology.lean#L266) | Classical.choice, Quot.sound, propext |
| [`pasteClosedPieces`](MathBooks/Topology.lean#L290) | Classical.choice, Quot.sound, propext |

### 3. Connected sets and compact sets

| Lean result | Axioms |
| --- | --- |
| [`onePointConnected`](MathBooks/Topology.lean#L312) | None |
| [`connectedStar`](MathBooks/Topology.lean#L331) | Classical.choice, Quot.sound, propext |
| [`fillBoundary`](MathBooks/Topology.lean#L347) | Classical.choice, Quot.sound, propext |
| [`connectedImage`](MathBooks/Topology.lean#L360) | Classical.choice, Quot.sound, propext |
| [`compactClosed`](MathBooks/Topology.lean#L379) | Classical.choice, Quot.sound, propext |
| [`compactImage`](MathBooks/Topology.lean#L397) | Classical.choice, Quot.sound, propext |
| [`closedImage`](MathBooks/Topology.lean#L401) | Classical.choice, Quot.sound, propext |
| [`openTube`](MathBooks/Topology.lean#L425) | Classical.choice, Quot.sound, propext |

### 4. Countability and separation

| Lean result | Axioms |
| --- | --- |
| [`pointwiseBasis`](MathBooks/Topology.lean#L455) | Classical.choice, Quot.sound, propext |
| [`sequentialClosure`](MathBooks/Topology.lean#L472) | Classical.choice, Quot.sound, propext |
| [`oneLimit`](MathBooks/Topology.lean#L485) | Classical.choice, Quot.sound, propext |
| [`countableSample`](MathBooks/Topology.lean#L501) | Classical.choice, Quot.sound, propext |
| [`countableSubcover`](MathBooks/Topology.lean#L518) | Classical.choice, Quot.sound, propext |
| [`shrinkAtPoint`](MathBooks/Topology.lean#L538) | Classical.choice, Quot.sound, propext |
| [`shrinkClosedSet`](MathBooks/Topology.lean#L560) | Classical.choice, Quot.sound, propext |

### 5. Compactness in arbitrary products

| Lean result | Axioms |
| --- | --- |
| [`coordinateTest`](MathBooks/Topology.lean#L589) | Classical.choice, Quot.sound, propext |
| [`ultrafilterTest`](MathBooks/Topology.lean#L609) | Classical.choice, Quot.sound, propext |
| [`compactProduct`](MathBooks/Topology.lean#L642) | Classical.choice, Quot.sound, propext |
| [`closedCoordinates`](MathBooks/Topology.lean#L663) | Classical.choice, Quot.sound, propext |
| [`simultaneousConstraints`](MathBooks/Topology.lean#L682) | Classical.choice, Quot.sound, propext |
| [`uniqueContinuation`](MathBooks/Topology.lean#L707) | Classical.choice, Quot.sound, propext |

### 6. Metrization and locally finite covers

| Lean result | Axioms |
| --- | --- |
| [`separateByFunction`](MathBooks/Topology.lean#L753) | Classical.choice, Quot.sound, propext |
| [`countableMetrization`](MathBooks/Topology.lean#L786) | Classical.choice, Quot.sound, propext |
| [`thinFamily`](MathBooks/Topology.lean#L802) | Classical.choice, Quot.sound, propext |
| [`closeFamily`](MathBooks/Topology.lean#L815) | Classical.choice, Quot.sound, propext |
| [`closeUnion`](MathBooks/Topology.lean#L833) | Classical.choice, Quot.sound, propext |
| [`metricRefinements`](MathBooks/Topology.lean#L874) | Classical.choice, Quot.sound, propext |

### 7. Completeness and spaces of functions

| Lean result | Axioms |
| --- | --- |
| [`closedComplete`](MathBooks/Topology.lean#L900) | Classical.choice, Quot.sound, propext |
| [`compactCriterion`](MathBooks/Topology.lean#L933) | Classical.choice, Quot.sound, propext |
| [`compactFromNets`](MathBooks/Topology.lean#L946) | Classical.choice, Quot.sound, propext |
| [`completionProperties`](MathBooks/Topology.lean#L975) | Classical.choice, Quot.sound, propext |
| [`extendToCompletion`](MathBooks/Topology.lean#L1001) | Classical.choice, Quot.sound, propext |
| [`uniformLimit`](MathBooks/Topology.lean#L1037) | Classical.choice, Quot.sound, propext |

### 8. Baire category and dimension zero

| Lean result | Axioms |
| --- | --- |
| [`completeBaire`](MathBooks/Topology.lean#L1063) | Classical.choice, Quot.sound, propext |
| [`denseInteriors`](MathBooks/Topology.lean#L1083) | Classical.choice, Quot.sound, propext |
| [`noCountablePerfectSpace`](MathBooks/Topology.lean#L1102) | Classical.choice, Quot.sound, propext |
| [`discreteDimension`](MathBooks/Topology.lean#L1136) | Classical.choice, Quot.sound, propext |
| [`clopenBasis`](MathBooks/Topology.lean#L1169) | Classical.choice, Quot.sound, propext |

## Loops, Surfaces and Coverings

Source digest · `330c0857b430ce3fdb7f80fe20b33ab0bf1025da07ab564af6ad7df19f7276cd`

### 1. Counting full turns

| Lean result | Axioms |
| --- | --- |
| [`turns_from_lift`](MathBooks/Loops.lean#L60) | Classical.choice, Quot.sound, propext |
| [`turns_classify`](MathBooks/Loops.lean#L76) | Classical.choice, Quot.sound, propext |
| [`turns_product`](MathBooks/Loops.lean#L96) | Classical.choice, Quot.sound, propext |
| [`affine_turns`](MathBooks/Loops.lean#L107) | Classical.choice, Quot.sound, propext |
| [`affine_homotopy`](MathBooks/Loops.lean#L121) | Classical.choice, Quot.sound, propext |
| [`unique_affine_representative`](MathBooks/Loops.lean#L138) | Classical.choice, Quot.sound, propext |

### 2. Two sides of a round circle

| Lean result | Axioms |
| --- | --- |
| [`radius_barrier`](MathBooks/Loops.lean#L169) | Classical.choice, Quot.sound, propext |
| [`inside_component`](MathBooks/Loops.lean#L186) | Classical.choice, Quot.sound, propext |
| [`outside_paths`](MathBooks/Loops.lean#L206) | Classical.choice, Quot.sound, propext |
| [`outside_component`](MathBooks/Loops.lean#L238) | Classical.choice, Quot.sound, propext |
| [`punctured_plane_paths`](MathBooks/Loops.lean#L263) | Classical.choice, Quot.sound, propext |

### 3. Gluing groups along a common part

| Lean result | Axioms |
| --- | --- |
| [`overlap_agrees`](MathBooks/Loops.lean#L289) | Quot.sound, propext |
| [`glue_hom`](MathBooks/Loops.lean#L304) | Classical.choice, Quot.sound, propext |
| [`killed_on_one_side`](MathBooks/Loops.lean#L321) | Quot.sound, propext |
| [`obstruct_gluing`](MathBooks/Loops.lean#L334) | Quot.sound, propext |
| [`common_part_survives`](MathBooks/Loops.lean#L356) | Quot.sound, propext |

### 4. A square with paired edges

| Lean result | Axioms |
| --- | --- |
| [`opposite_edges`](MathBooks/Loops.lean#L389) | Classical.choice, Quot.sound, propext |
| [`corner_diagonal`](MathBooks/Loops.lean#L400) | Classical.choice, Quot.sound, propext |
| [`descends_exactly`](MathBooks/Loops.lean#L415) | Classical.choice, Quot.sound, propext |
| [`first_coordinate_obstructed`](MathBooks/Loops.lean#L444) | Classical.choice, Quot.sound, propext |
| [`square_surface_properties`](MathBooks/Loops.lean#L467) | Classical.choice, Quot.sound, propext |

### 5. Which coverings are the same?

| Lean result | Axioms |
| --- | --- |
| [`agree_at_one_point`](MathBooks/Loops.lean#L500) | Classical.choice, Quot.sound, propext |
| [`deck_fixed_point`](MathBooks/Loops.lean#L513) | Classical.choice, Quot.sound, propext |
| [`subgroup_inclusion`](MathBooks/Loops.lean#L528) | Classical.choice, Quot.sound, propext |
| [`map_of_inclusion`](MathBooks/Loops.lean#L554) | Classical.choice, Quot.sound, propext |
| [`inverse_lifts`](MathBooks/Loops.lean#L581) | Classical.choice, Quot.sound, propext |
| [`pointed_classification`](MathBooks/Loops.lean#L612) | Classical.choice, Quot.sound, propext |

### 6. Trees and the count of independent loops

| Lean result | Axioms |
| --- | --- |
| [`extend_forest`](MathBooks/Loops.lean#L658) | Classical.choice, Quot.sound, propext |
| [`unique_tree_path`](MathBooks/Loops.lean#L671) | Classical.choice, Quot.sound, propext |
| [`tree_balance`](MathBooks/Loops.lean#L685) | Classical.choice, Quot.sound, propext |
| [`chord_balance`](MathBooks/Loops.lean#L698) | Classical.choice, Quot.sound, propext |
| [`choice_independent`](MathBooks/Loops.lean#L712) | Classical.choice, Quot.sound, propext |
| [`scaled_chords`](MathBooks/Loops.lean#L735) | Classical.choice, Quot.sound, propext |

## Differential Equations and Boundary Data

Source digest · `da672b227a0f6ae0eec47ea0c5ad95f25e39fbddb5b9565b08e6696983f48a08`

### 1. A slope field with one equilibrium

| Lean result | Axioms |
| --- | --- |
| [`affine_slope`](MathBooks/Equations.lean#L63) | Classical.choice, Quot.sound, propext |
| [`affine_equilibrium`](MathBooks/Equations.lean#L67) | Classical.choice, Quot.sound, propext |
| [`affine_initial_value`](MathBooks/Equations.lean#L85) | Classical.choice, Quot.sound, propext |
| [`affine_solution`](MathBooks/Equations.lean#L89) | Classical.choice, Quot.sound, propext |
| [`affine_solution_unique`](MathBooks/Equations.lean#L110) | Classical.choice, Quot.sound, propext |
| [`affine_ivp`](MathBooks/Equations.lean#L126) | Classical.choice, Quot.sound, propext |
| [`constant_slope_ivp`](MathBooks/Equations.lean#L143) | Classical.choice, Quot.sound, propext |

### 2. Integrating factors and population thresholds

| Lean result | Axioms |
| --- | --- |
| [`integrating_factor_identity`](MathBooks/Equations.lean#L161) | Classical.choice, Quot.sound, propext |
| [`logistic_equilibria`](MathBooks/Equations.lean#L175) | Classical.choice, Quot.sound, propext |
| [`logistic_positive_between`](MathBooks/Equations.lean#L195) | Classical.choice, Quot.sound, propext |
| [`logistic_negative_above`](MathBooks/Equations.lean#L199) | Classical.choice, Quot.sound, propext |

### 3. Linear oscillators and their forcing

| Lean result | Axioms |
| --- | --- |
| [`superposition`](MathBooks/Equations.lean#L223) | Classical.choice, Quot.sound, propext |
| [`difference_of_particular_solutions`](MathBooks/Equations.lean#L240) | Classical.choice, Quot.sound, propext |
| [`characteristic_root_solution`](MathBooks/Equations.lean#L257) | Classical.choice, Quot.sound, propext |

### 4. A derivative list of arbitrary order

| Lean result | Axioms |
| --- | --- |
| [`exponential_jet_derivative`](MathBooks/Equations.lean#L292) | Classical.choice, Quot.sound, propext |
| [`higher_characteristic_root`](MathBooks/Equations.lean#L308) | Classical.choice, Quot.sound, propext |
| [`exponential_forcing`](MathBooks/Equations.lean#L328) | Classical.choice, Quot.sound, propext |

### 5. Series without a convergence assumption

| Lean result | Axioms |
| --- | --- |
| [`formal_derivative_coeff`](MathBooks/Equations.lean#L364) | Classical.choice, Quot.sound, propext |
| [`formal_second_derivative_coeff`](MathBooks/Equations.lean#L368) | Classical.choice, Quot.sound, propext |
| [`harmonic_series_iff`](MathBooks/Equations.lean#L387) | Classical.choice, Quot.sound, propext |

### 6. A transform on the half-line

| Lean result | Axioms |
| --- | --- |
| [`laplace_add`](MathBooks/Equations.lean#L420) | Classical.choice, Quot.sound, propext |
| [`laplace_frequency_shift`](MathBooks/Equations.lean#L433) | Classical.choice, Quot.sound, propext |
| [`laplace_one`](MathBooks/Equations.lean#L453) | Classical.choice, Quot.sound, propext |
| [`laplace_exponential`](MathBooks/Equations.lean#L456) | Classical.choice, Quot.sound, propext |

### 7. Systems and eigenvectors

| Lean result | Axioms |
| --- | --- |
| [`system_superposition`](MathBooks/Equations.lean#L485) | Classical.choice, Quot.sound, propext |
| [`difference_of_solutions`](MathBooks/Equations.lean#L495) | Classical.choice, Quot.sound, propext |
| [`real_eigenmode`](MathBooks/Equations.lean#L513) | Classical.choice, Quot.sound, propext |

### 8. One step or a thousand

| Lean result | Axioms |
| --- | --- |
| [`euler_linear_iterates`](MathBooks/Equations.lean#L557) | Classical.choice, Quot.sound, propext |
| [`backward_euler_linear`](MathBooks/Equations.lean#L567) | Classical.choice, Quot.sound, propext |
| [`heun_linear`](MathBooks/Equations.lean#L574) | Classical.choice, Quot.sound, propext |
| [`euler_stability_interval`](MathBooks/Equations.lean#L590) | Classical.choice, Quot.sound, propext |
| [`alternating_steps`](MathBooks/Equations.lean#L607) | Classical.choice, Quot.sound, propext |

### 9. Energy estimates and nonlinear motion

| Lean result | Axioms |
| --- | --- |
| [`lyapunov_nonincrease`](MathBooks/Equations.lean#L627) | Classical.choice, Quot.sound, propext |
| [`lyapunov_quadratic_bound`](MathBooks/Equations.lean#L632) | Classical.choice, Quot.sound, propext |
| [`pendulum_energy_derivative`](MathBooks/Equations.lean#L647) | Classical.choice, Quot.sound, propext |
| [`radial_identity`](MathBooks/Equations.lean#L668) | Classical.choice, Quot.sound, propext |
| [`unit_circle_trajectory`](MathBooks/Equations.lean#L672) | Classical.choice, Quot.sound, propext |

### 10. The heat equation on a wire

| Lean result | Axioms |
| --- | --- |
| [`sine_mode_endpoints`](MathBooks/Equations.lean#L707) | Classical.choice, Quot.sound, propext |
| [`sine_derivatives`](MathBooks/Equations.lean#L711) | Classical.choice, Quot.sound, propext |
| [`heat_separated_sine`](MathBooks/Equations.lean#L731) | Classical.choice, Quot.sound, propext |
| [`heat_dirichlet_mode`](MathBooks/Equations.lean#L769) | Classical.choice, Quot.sound, propext |

### 11. Flux and orthogonality

| Lean result | Axioms |
| --- | --- |
| [`robin_boundary_pairing`](MathBooks/Equations.lean#L804) | Classical.choice, Quot.sound, propext |
| [`lagrange_identity`](MathBooks/Equations.lean#L822) | Classical.choice, Quot.sound, propext |
| [`weighted_eigenfunctions_orthogonal`](MathBooks/Equations.lean#L846) | Classical.choice, Quot.sound, propext |
| [`robin_eigenfunctions_orthogonal`](MathBooks/Equations.lean#L875) | Classical.choice, Quot.sound, propext |

## Differential Geometry of Curves and Surfaces

Source digest · `cb2356b0538323dd1b2c3f272d4b0d8066ba68501ea9c1accc78e6f30ed3b3b4`

### 1. Speed and bending

| Lean result | Axioms |
| --- | --- |
| [`constant_norm_iff`](MathBooks/Curves.lean#L58) | Classical.choice, Quot.sound, propext |
| [`acceleration_orthogonal`](MathBooks/Curves.lean#L81) | Classical.choice, Quot.sound, propext |
| [`fixed_height`](MathBooks/Curves.lean#L95) | Classical.choice, Quot.sound, propext |
| [`positive_radius`](MathBooks/Curves.lean#L113) | Classical.choice, Quot.sound, propext |
| [`zero_acceleration`](MathBooks/Curves.lean#L140) | Classical.choice, Quot.sound, propext |

### 2. Measuring a surface patch

| Lean result | Axioms |
| --- | --- |
| [`metric_value`](MathBooks/Curves.lean#L169) | Classical.choice, Quot.sound, propext |
| [`gram_cross`](MathBooks/Curves.lean#L187) | Classical.choice, Quot.sound, propext |
| [`regular_iff_positive`](MathBooks/Curves.lean#L202) | Classical.choice, Quot.sound, propext |
| [`graph_gram`](MathBooks/Curves.lean#L224) | Classical.choice, Quot.sound, propext |
| [`graph_regular`](MathBooks/Curves.lean#L242) | Classical.choice, Quot.sound, propext |

### 3. Reading curvature from the normal

| Lean result | Axioms |
| --- | --- |
| [`normal_tangent`](MathBooks/Curves.lean#L264) | Classical.choice, Quot.sound, propext |
| [`normal_pairing`](MathBooks/Curves.lean#L280) | Classical.choice, Quot.sound, propext |
| [`acceleration_pairing`](MathBooks/Curves.lean#L298) | Classical.choice, Quot.sound, propext |
| [`bending_bounds`](MathBooks/Curves.lean#L324) | Classical.choice, Quot.sound, propext |
| [`perpendicular_sum`](MathBooks/Curves.lean#L350) | Classical.choice, Quot.sound, propext |

### 4. Geometry measured within the surface

| Lean result | Axioms |
| --- | --- |
| [`lengths_and_angles`](MathBooks/Curves.lean#L379) | Classical.choice, Quot.sound, propext |
| [`tangent_product_rule`](MathBooks/Curves.lean#L402) | Classical.choice, Quot.sound, propext |
| [`parallel_pairing`](MathBooks/Curves.lean#L417) | Classical.choice, Quot.sound, propext |
| [`two_components_zero`](MathBooks/Curves.lean#L436) | Classical.choice, Quot.sound, propext |
| [`straight_geodesic`](MathBooks/Curves.lean#L458) | Classical.choice, Quot.sound, propext |

### 5. Focusing in the scalar Jacobi equation

| Lean result | Axioms |
| --- | --- |
| [`wronskian_constant`](MathBooks/Curves.lean#L488) | Classical.choice, Quot.sound, propext |
| [`flat_model`](MathBooks/Curves.lean#L508) | Classical.choice, Quot.sound, propext |
| [`spherical_derivative`](MathBooks/Curves.lean#L522) | Classical.choice, Quot.sound, propext |
| [`spherical_model`](MathBooks/Curves.lean#L537) | Classical.choice, Quot.sound, propext |
| [`spherical_first_zero`](MathBooks/Curves.lean#L566) | Classical.choice, Quot.sound, propext |
| [`hyperbolic_model`](MathBooks/Curves.lean#L594) | Classical.choice, Quot.sound, propext |

## Fourier Analysis

Source digest · `016b0cfc94a0189594235d5cb1fdc6ae3e472f643d7ea8a72658068d36a04faf`

### 1. Waves and reflection

| Lean result | Axioms |
| --- | --- |
| [`initial_displacement`](MathBooks/Fourier.lean#L71) | Classical.choice, Quot.sound, propext |
| [`odd_periodic_reflection`](MathBooks/Fourier.lean#L82) | Classical.choice, Quot.sound, propext |
| [`even_periodic_reflection`](MathBooks/Fourier.lean#L96) | Classical.choice, Quot.sound, propext |
| [`fixed_endpoints`](MathBooks/Fourier.lean#L110) | Classical.choice, Quot.sound, propext |
| [`traveling_time_derivative`](MathBooks/Fourier.lean#L128) | Classical.choice, Quot.sound, propext |
| [`traveling_space_derivative`](MathBooks/Fourier.lean#L144) | Classical.choice, Quot.sound, propext |
| [`traveling_wave_equation`](MathBooks/Fourier.lean#L165) | Classical.choice, Quot.sound, propext |

### 2. Periodic signals and kernels

| Lean result | Axioms |
| --- | --- |
| [`finite_partial_sum_convolution`](MathBooks/Fourier.lean#L216) | Classical.choice, Quot.sound, propext |
| [`dirichlet_geometric_form`](MathBooks/Fourier.lean#L259) | Classical.choice, Quot.sound, propext |
| [`dirichlet_value_at_one`](MathBooks/Fourier.lean#L271) | Classical.choice, Quot.sound, propext |
| [`fejer_closed_nonnegative`](MathBooks/Fourier.lean#L294) | Classical.choice, Quot.sound, propext |
| [`fejer_closed_bound`](MathBooks/Fourier.lean#L309) | Classical.choice, Quot.sound, propext |

### 3. Reconstruction in mean square

| Lean result | Axioms |
| --- | --- |
| [`frequencies_cofinal`](MathBooks/Fourier.lean#L354) | Classical.choice, Quot.sound, propext |
| [`inner_fourier`](MathBooks/Fourier.lean#L370) | Classical.choice, Quot.sound, propext |
| [`bessel`](MathBooks/Fourier.lean#L384) | Classical.choice, Quot.sound, propext |
| [`partialSum_tendsto`](MathBooks/Fourier.lean#L399) | Classical.choice, Quot.sound, propext |
| [`mean_square_error_tendsto_zero`](MathBooks/Fourier.lean#L414) | Classical.choice, Quot.sound, propext |
| [`parseval`](MathBooks/Fourier.lean#L431) | Classical.choice, Quot.sound, propext |

### 4. Irrational rotations

| Lean result | Axioms |
| --- | --- |
| [`norm_phase`](MathBooks/Fourier.lean#L461) | Classical.choice, Quot.sound, propext |
| [`phase_ne_one`](MathBooks/Fourier.lean#L475) | Classical.choice, Quot.sound, propext |
| [`geometric_average_tendsto_zero`](MathBooks/Fourier.lean#L496) | Classical.choice, Quot.sound, propext |
| [`irrational_rotation_mode_average`](MathBooks/Fourier.lean#L518) | Classical.choice, Quot.sound, propext |

### 5. From a line to a circle

| Lean result | Axioms |
| --- | --- |
| [`transform_formula`](MathBooks/Fourier.lean#L550) | Classical.choice, Quot.sound, propext |
| [`derivative_transform`](MathBooks/Fourier.lean#L565) | Classical.choice, Quot.sound, propext |
| [`gaussian_fixed`](MathBooks/Fourier.lean#L581) | Classical.choice, Quot.sound, propext |
| [`poisson_periodization`](MathBooks/Fourier.lean#L605) | Classical.choice, Quot.sound, propext |
| [`poisson_summation`](MathBooks/Fourier.lean#L621) | Classical.choice, Quot.sound, propext |

### 6. Directions and rotations

| Lean result | Axioms |
| --- | --- |
| [`euclidean_formula`](MathBooks/Fourier.lean#L655) | Classical.choice, Quot.sound, propext |
| [`modulation`](MathBooks/Fourier.lean#L668) | Classical.choice, Quot.sound, propext |
| [`transform_isometry`](MathBooks/Fourier.lean#L692) | Classical.choice, Quot.sound, propext |
| [`transform_preserves_orthogonal_invariance`](MathBooks/Fourier.lean#L707) | Classical.choice, Quot.sound, propext |

### 7. A finite record

| Lean result | Axioms |
| --- | --- |
| [`dc_coefficient`](MathBooks/Fourier.lean#L746) | Classical.choice, Quot.sound, propext |
| [`superpose`](MathBooks/Fourier.lean#L761) | Classical.choice, Quot.sound, propext |
| [`cyclic_inversion`](MathBooks/Fourier.lean#L776) | Classical.choice, Quot.sound, propext |
| [`same_record`](MathBooks/Fourier.lean#L794) | Classical.choice, Quot.sound, propext |

### 8. Characters and arithmetic progressions

| Lean result | Axioms |
| --- | --- |
| [`nontrivial_character_sum`](MathBooks/Fourier.lean#L834) | Classical.choice, Quot.sound, propext |
| [`character_orthogonality`](MathBooks/Fourier.lean#L850) | Classical.choice, Quot.sound, propext |
| [`dirichlet_primes`](MathBooks/Fourier.lean#L864) | Classical.choice, Quot.sound, propext |
| [`prime_above_in_progression`](MathBooks/Fourier.lean#L879) | Classical.choice, Quot.sound, propext |
| [`successive_classes`](MathBooks/Fourier.lean#L896) | Classical.choice, Quot.sound, propext |

## Numerical Analysis

Source digest · `793500c34de7350da2351f02266f1d48ccd75a31b7f947a091c3596df1e4546d`

### 1. Error budgets and scalar equations

| Lean result | Axioms |
| --- | --- |
| [`relative_error_interval`](MathBooks/Numerical.lean#L58) | Classical.choice, Quot.sound, propext |
| [`halfUnitBudget`](MathBooks/Numerical.lean#L72) | Classical.choice, Quot.sound, propext |
| [`midpoint_error_bound`](MathBooks/Numerical.lean#L89) | Classical.choice, Quot.sound, propext |
| [`bisect_preserves_bracket`](MathBooks/Numerical.lean#L116) | Classical.choice, Quot.sound, propext |
| [`bisect_contains_zero`](MathBooks/Numerical.lean#L146) | Classical.choice, Quot.sound, propext |
| [`newton_square_root_error`](MathBooks/Numerical.lean#L173) | Classical.choice, Quot.sound, propext |
| [`newton_double_root`](MathBooks/Numerical.lean#L195) | Classical.choice, Quot.sound, propext |

### 2. Interpolation, differences and quadrature

| Lean result | Axioms |
| --- | --- |
| [`neville_endpoints`](MathBooks/Numerical.lean#L223) | Classical.choice, Quot.sound, propext |
| [`lagrange_interpolates`](MathBooks/Numerical.lean#L255) | Classical.choice, Quot.sound, propext |
| [`centered_cubic_error`](MathBooks/Numerical.lean#L288) | Classical.choice, Quot.sound, propext |
| [`correctedCubic`](MathBooks/Numerical.lean#L305) | Classical.choice, Quot.sound, propext |
| [`richardson_fourth_order`](MathBooks/Numerical.lean#L331) | Classical.choice, Quot.sound, propext |
| [`romberg_one_panel`](MathBooks/Numerical.lean#L368) | Classical.choice, Quot.sound, propext |

### 3. Time steps and perturbations

| Lean result | Axioms |
| --- | --- |
| [`twoEulerSteps`](MathBooks/Numerical.lean#L399) | Classical.choice, Quot.sound, propext |
| [`correctedFirstStep`](MathBooks/Numerical.lean#L415) | Classical.choice, Quot.sound, propext |
| [`euler_step_perturbation`](MathBooks/Numerical.lean#L430) | Classical.choice, Quot.sound, propext |
| [`perturbation_iterated`](MathBooks/Numerical.lean#L450) | Classical.choice, Quot.sound, propext |
| [`heunFactor`](MathBooks/Numerical.lean#L473) | Classical.choice, Quot.sound, propext |
| [`rk4_linear_test`](MathBooks/Numerical.lean#L511) | Classical.choice, Quot.sound, propext |

### 4. Linear solves, iteration and fitting

| Lean result | Axioms |
| --- | --- |
| [`elimination_preserves_solutions`](MathBooks/Numerical.lean#L534) | None |
| [`eliminate_first_variable`](MathBooks/Numerical.lean#L555) | Classical.choice, Quot.sound, propext |
| [`smallSystem`](MathBooks/Numerical.lean#L577) | Classical.choice, Quot.sound, propext |
| [`residual_error_identity`](MathBooks/Numerical.lean#L604) | Classical.choice, Quot.sound, propext |
| [`row_sum_bound`](MathBooks/Numerical.lean#L620) | Classical.choice, Quot.sound, propext |
| [`residualBound`](MathBooks/Numerical.lean#L644) | Classical.choice, Quot.sound, propext |
| [`stationary_iteration_error`](MathBooks/Numerical.lean#L664) | Classical.choice, Quot.sound, propext |
| [`normal_equations_minimize`](MathBooks/Numerical.lean#L708) | Classical.choice, Quot.sound, propext |

### 5. Spectral estimates and nonlinear updates

| Lean result | Axioms |
| --- | --- |
| [`power_on_eigenvector`](MathBooks/Numerical.lean#L747) | Classical.choice, Quot.sound, propext |
| [`gershgorin_at_max`](MathBooks/Numerical.lean#L770) | Classical.choice, Quot.sound, propext |
| [`shifted_inverse_eigenvector`](MathBooks/Numerical.lean#L802) | Classical.choice, Quot.sound, propext |
| [`newton_affine_one_step`](MathBooks/Numerical.lean#L828) | Classical.choice, Quot.sound, propext |
| [`broyden_secant`](MathBooks/Numerical.lean#L854) | Classical.choice, Quot.sound, propext |
| [`untouchedDirection`](MathBooks/Numerical.lean#L876) | Classical.choice, Quot.sound, propext |

### 6. Boundary data and grid equations

| Lean result | Axioms |
| --- | --- |
| [`linear_shooting_endpoints`](MathBooks/Numerical.lean#L903) | Classical.choice, Quot.sound, propext |
| [`secant_shoots_affine`](MathBooks/Numerical.lean#L935) | Classical.choice, Quot.sound, propext |
| [`poisson_quadratic`](MathBooks/Numerical.lean#L966) | Classical.choice, Quot.sound, propext |
| [`harmonic_node_average`](MathBooks/Numerical.lean#L981) | Classical.choice, Quot.sound, propext |
| [`explicit_heat_bounds`](MathBooks/Numerical.lean#L1007) | Classical.choice, Quot.sound, propext |
| [`sharpHeatThreshold`](MathBooks/Numerical.lean#L1036) | Classical.choice, Quot.sound, propext |

## Operations Research

Source digest · `47a18f75efabb5040f1d86b3632cad05f5fcec3f4727322d103c132cf80c62d7`

### 1. Decisions under measurement error

| Lean result | Axioms |
| --- | --- |
| [`reward_error`](MathBooks/Operations.lean#L43) | Classical.choice, Quot.sound, propext |
| [`error_attained`](MathBooks/Operations.lean#L63) | Classical.choice, Quot.sound, propext |

### 2. A production bound and its price

| Lean result | Axioms |
| --- | --- |
| [`slack_equivalence`](MathBooks/Operations.lean#L81) | Classical.choice, Quot.sound, propext |
| [`kit_bound`](MathBooks/Operations.lean#L99) | Classical.choice, Quot.sound, propext |
| [`kit_plan`](MathBooks/Operations.lean#L106) | Classical.choice, Quot.sound, propext |
| [`kit_price`](MathBooks/Operations.lean#L123) | Classical.choice, Quot.sound, propext |

### 3. Following an edge

| Lean result | Axioms |
| --- | --- |
| [`minimum_ratio_step`](MathBooks/Operations.lean#L149) | Classical.choice, Quot.sound, propext |
| [`reduced_cost_bound`](MathBooks/Operations.lean#L172) | Classical.choice, Quot.sound, propext |
| [`dual_simplex_ratio_step`](MathBooks/Operations.lean#L192) | Classical.choice, Quot.sound, propext |

### 4. Shipments and networks

| Lean result | Axioms |
| --- | --- |
| [`transport_identity`](MathBooks/Operations.lean#L223) | Classical.choice, Quot.sound, propext |
| [`transport_optimum`](MathBooks/Operations.lean#L237) | Classical.choice, Quot.sound, propext |
| [`path_bound`](MathBooks/Operations.lean#L268) | Classical.choice, Quot.sound, propext |

### 5. Decisions in stages

| Lean result | Axioms |
| --- | --- |
| [`bellman_lower_bound`](MathBooks/Operations.lean#L301) | None |
| [`bellman_attainment`](MathBooks/Operations.lean#L323) | None |

### 6. Switches, exclusions and search

| Lean result | Axioms |
| --- | --- |
| [`contingent_iff`](MathBooks/Operations.lean#L349) | None |
| [`mutually_exclusive_iff`](MathBooks/Operations.lean#L353) | None |
| [`either_or_bigM`](MathBooks/Operations.lean#L369) | Classical.choice, Quot.sound, propext |
| [`bestSoFar_append`](MathBooks/Operations.lean#L397) | Quot.sound, propext |
| [`bestSoFar_never_worsens`](MathBooks/Operations.lean#L401) | Quot.sound, propext |

### 7. Games and the price of information

| Lean result | Axioms |
| --- | --- |
| [`gain_factor`](MathBooks/Operations.lean#L425) | Classical.choice, Quot.sound, propext |
| [`fair_pair`](MathBooks/Operations.lean#L429) | Classical.choice, Quot.sound, propext |
| [`invest_threshold`](MathBooks/Operations.lean#L449) | Classical.choice, Quot.sound, propext |
| [`information_value`](MathBooks/Operations.lean#L452) | Classical.choice, Quot.sound, propext |

### 8. Repeated decisions and state probabilities

| Lean result | Axioms |
| --- | --- |
| [`running_probability`](MathBooks/Operations.lean#L481) | Classical.choice, Quot.sound, propext |
| [`stationary`](MathBooks/Operations.lean#L486) | Classical.choice, Quot.sound, propext |
| [`mixing`](MathBooks/Operations.lean#L490) | Classical.choice, Quot.sound, propext |
| [`two_stage_bound`](MathBooks/Operations.lean#L515) | Classical.choice, Quot.sound, propext |

### 9. Inventory and nonlinear costs

| Lean result | Axioms |
| --- | --- |
| [`eoq_cost_gap`](MathBooks/Operations.lean#L544) | Classical.choice, Quot.sound, propext |
| [`eoq_unique_optimum`](MathBooks/Operations.lean#L572) | Classical.choice, Quot.sound, propext |

### 10. Simulating a single server

| Lean result | Axioms |
| --- | --- |
| [`interval_midpoint_bounds`](MathBooks/Operations.lean#L604) | Classical.choice, Quot.sound, propext |
| [`fcfs_start_constraints`](MathBooks/Operations.lean#L626) | Classical.choice, Quot.sound, propext |
| [`fcfs_wait_identity`](MathBooks/Operations.lean#L630) | Classical.choice, Quot.sound, propext |
| [`server_trace`](MathBooks/Operations.lean#L648) | Classical.choice, Quot.sound, propext |
