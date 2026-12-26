# Formal result index · Year 3

Lean 4.36.0 checked 927 named results in nine volumes. The links open their statements and proofs. Lean reports no axioms for 19 results. The remainder use only the foundational principles listed below.

[Read in Verso](https://aitobit.github.io/math-books/) · [Live report](https://aitobit.github.io/math-books/verification/) · [Reproduce the checks](README.md#reading-and-checking-the-books)

The SHA-256 digests identify the UTF-8 sources with LF line endings. Each chapter lists any extra hypotheses or restrictions on its model.

## Probability and Measure

Source digest · `e0e89177cceaf6eee3a0084d8fae96ba0c48562638483971044911bf7911649d`

### [1. Events and repeated trials](https://aitobit.github.io/math-books/MathBooks/Probability/?chapter=1)

| Lean result | Axioms |
| --- | --- |
| [`complement_mass`](MathBooks/Probability.lean#L93) | Classical.choice, Quot.sound, propext |
| [`overlap_balance`](MathBooks/Probability.lean#L108) | Classical.choice, Quot.sound, propext |
| [`countable_subadditivity`](MathBooks/Probability.lean#L125) | Classical.choice, Quot.sound, propext |
| [`unit_interval_probability`](MathBooks/Probability.lean#L137) | Classical.choice, Quot.sound, propext |
| [`unit_interval_measure_of_subinterval`](MathBooks/Probability.lean#L151) | Classical.choice, Quot.sound, propext |
| [`continuity_from_above`](MathBooks/Probability.lean#L167) | Classical.choice, Quot.sound, propext |
| [`first_borel_cantelli`](MathBooks/Probability.lean#L187) | Classical.choice, Quot.sound, propext |

### [2. Measuring an observation](https://aitobit.github.io/math-books/MathBooks/Probability/?chapter=2)

| Lean result | Axioms |
| --- | --- |
| [`measurable_on_generators`](MathBooks/Probability.lean#L222) | Classical.choice, Quot.sound, propext |
| [`composition_measurable`](MathBooks/Probability.lean#L234) | None |
| [`pushforward_on_events`](MathBooks/Probability.lean#L248) | Classical.choice, Quot.sound, propext |
| [`law_of_processing`](MathBooks/Probability.lean#L264) | Classical.choice, Quot.sound, propext |
| [`threshold_probability`](MathBooks/Probability.lean#L282) | Classical.choice, Quot.sound, propext |
| [`equal_on_tests`](MathBooks/Probability.lean#L302) | Classical.choice, Quot.sound, propext |
| [`identify_laws`](MathBooks/Probability.lean#L321) | Classical.choice, Quot.sound, propext |

### [3. Integrals and limits](https://aitobit.github.io/math-books/MathBooks/Probability/?chapter=3)

| Lean result | Axioms |
| --- | --- |
| [`nonnegative_integral_monotone`](MathBooks/Probability.lean#L365) | Classical.choice, Quot.sound, propext |
| [`monotone_convergence`](MathBooks/Probability.lean#L384) | Classical.choice, Quot.sound, propext |
| [`nonnegative_integral_linear`](MathBooks/Probability.lean#L401) | Classical.choice, Quot.sound, propext |
| [`fatou`](MathBooks/Probability.lean#L416) | Classical.choice, Quot.sound, propext |
| [`integrate_nonnegative_against_pushforward`](MathBooks/Probability.lean#L432) | Classical.choice, Quot.sound, propext |
| [`integrate_nonnegative_series`](MathBooks/Probability.lean#L449) | Classical.choice, Quot.sound, propext |
| [`dominated_convergence`](MathBooks/Probability.lean#L469) | Classical.choice, Quot.sound, propext |
| [`tonelli`](MathBooks/Probability.lean#L499) | Classical.choice, Quot.sound, propext |
| [`fubini`](MathBooks/Probability.lean#L520) | Classical.choice, Quot.sound, propext |

### [4. Expectations and concentration](https://aitobit.github.io/math-books/MathBooks/Probability/?chapter=4)

| Lean result | Axioms |
| --- | --- |
| [`expectation_indicator`](MathBooks/Probability.lean#L558) | Classical.choice, Quot.sound, propext |
| [`integral_linear`](MathBooks/Probability.lean#L574) | Classical.choice, Quot.sound, propext |
| [`two_alarm_cost`](MathBooks/Probability.lean#L589) | Classical.choice, Quot.sound, propext |
| [`independent_joint_law`](MathBooks/Probability.lean#L610) | Classical.choice, Quot.sound, propext |
| [`independent_joint_event`](MathBooks/Probability.lean#L628) | Classical.choice, Quot.sound, propext |
| [`markov`](MathBooks/Probability.lean#L647) | Classical.choice, Quot.sound, propext |
| [`chebyshev`](MathBooks/Probability.lean#L663) | Classical.choice, Quot.sound, propext |
| [`double_tolerance`](MathBooks/Probability.lean#L679) | Classical.choice, Quot.sound, propext |

### [5. Convergence of laws](https://aitobit.github.io/math-books/MathBooks/Probability/?chapter=5)

| Lean result | Axioms |
| --- | --- |
| [`weak_iff_bounded_continuous_integrals`](MathBooks/Probability.lean#L720) | Classical.choice, Quot.sound, propext |
| [`weak_iff_closed_limsup`](MathBooks/Probability.lean#L748) | Classical.choice, Quot.sound, propext |
| [`weak_continuity_set`](MathBooks/Probability.lean#L763) | Classical.choice, Quot.sound, propext |
| [`weak_mapping`](MathBooks/Probability.lean#L780) | Classical.choice, Quot.sound, propext |
| [`cdf_continuous_iff_atom_free`](MathBooks/Probability.lean#L810) | Classical.choice, Quot.sound, propext |
| [`weak_implies_cdf_convergence`](MathBooks/Probability.lean#L834) | Classical.choice, Quot.sound, propext |
| [`cdf_convergence_implies_weak`](MathBooks/Probability.lean#L862) | Classical.choice, Quot.sound, propext |

### [6. Densities and conditional information](https://aitobit.github.io/math-books/MathBooks/Probability/?chapter=6)

| Lean result | Axioms |
| --- | --- |
| [`radon_nikodym`](MathBooks/Probability.lean#L922) | Classical.choice, Quot.sound, propext |
| [`density_unique`](MathBooks/Probability.lean#L943) | Classical.choice, Quot.sound, propext |
| [`cond_exp_integral_identity`](MathBooks/Probability.lean#L971) | Classical.choice, Quot.sound, propext |
| [`cond_exp_unique`](MathBooks/Probability.lean#L987) | Classical.choice, Quot.sound, propext |
| [`cond_exp_constant`](MathBooks/Probability.lean#L1003) | Classical.choice, Quot.sound, propext |
| [`cond_probability_bounds`](MathBooks/Probability.lean#L1021) | Classical.choice, Quot.sound, propext |
| [`tower`](MathBooks/Probability.lean#L1047) | Classical.choice, Quot.sound, propext |
| [`recover_probability`](MathBooks/Probability.lean#L1069) | Classical.choice, Quot.sound, propext |

### [7. Processes and sample paths](https://aitobit.github.io/math-books/MathBooks/Probability/?chapter=7)

| Lean result | Axioms |
| --- | --- |
| [`process_laws_consistent`](MathBooks/Probability.lean#L1107) | Classical.choice, Quot.sound, propext |
| [`process_law_iff_finite_laws`](MathBooks/Probability.lean#L1122) | Classical.choice, Quot.sound, propext |
| [`modification_same_law`](MathBooks/Probability.lean#L1141) | Classical.choice, Quot.sound, propext |
| [`measurable_event_countable_coordinates`](MathBooks/Probability.lean#L1159) | Classical.choice, Quot.sound, propext |
| [`continuous_paths_not_cylinder_measurable`](MathBooks/Probability.lean#L1195) | Classical.choice, Quot.sound, propext |
| [`countable_modifications`](MathBooks/Probability.lean#L1227) | Classical.choice, Quot.sound, propext |
| [`continuous_modifications_indistinguishable`](MathBooks/Probability.lean#L1246) | Classical.choice, Quot.sound, propext |

### [8. Event algebra and countable evidence](https://aitobit.github.io/math-books/MathBooks/Probability/?chapter=8)

| Lean result | Axioms |
| --- | --- |
| [`flag_union`](MathBooks/Probability.lean#L1293) | Classical.choice, Quot.sound, propext |
| [`flag_inter`](MathBooks/Probability.lean#L1297) | Classical.choice, Quot.sound, propext |
| [`flag_compl`](MathBooks/Probability.lean#L1301) | Classical.choice, Quot.sound, propext |
| [`flag_disagreement`](MathBooks/Probability.lean#L1305) | Classical.choice, Quot.sound, propext |
| [`flag_order`](MathBooks/Probability.lean#L1318) | Classical.choice, Quot.sound, propext |
| [`clip_max`](MathBooks/Probability.lean#L1340) | Classical.choice, Quot.sound, propext |
| [`inter_distributes`](MathBooks/Probability.lean#L1346) | Classical.choice, Quot.sound, propext |
| [`union_distributes`](MathBooks/Probability.lean#L1353) | Quot.sound, propext |
| [`disagreement_triangle`](MathBooks/Probability.lean#L1366) | Classical.choice, Quot.sound, propext |
| [`countable_complements`](MathBooks/Probability.lean#L1379) | Classical.choice, Quot.sound, propext |
| [`countable_witness`](MathBooks/Probability.lean#L1397) | Classical.choice, Quot.sound, propext |

### [9. Removing the finite mass assumption](https://aitobit.github.io/math-books/MathBooks/Probability/?chapter=9)

| Lean result | Axioms |
| --- | --- |
| [`trace_events`](MathBooks/Probability.lean#L1444) | Classical.choice, Quot.sound, propext |
| [`trace_of_generated_sigma_algebra`](MathBooks/Probability.lean#L1449) | Classical.choice, Quot.sound, propext |
| [`continuity_from_below`](MathBooks/Probability.lean#L1471) | Classical.choice, Quot.sound, propext |
| [`one_finite_term`](MathBooks/Probability.lean#L1475) | Classical.choice, Quot.sound, propext |
| [`counting_tails`](MathBooks/Probability.lean#L1494) | Classical.choice, Quot.sound, propext |
| [`countable_positive_disjoint_sets`](MathBooks/Probability.lean#L1517) | Classical.choice, Quot.sound, propext |
| [`agreement_on_generating_pi_system`](MathBooks/Probability.lean#L1535) | Classical.choice, Quot.sound, propext |
| [`finite_measure_agreement_on_generators`](MathBooks/Probability.lean#L1549) | Classical.choice, Quot.sound, propext |
| [`complete_extension`](MathBooks/Probability.lean#L1571) | Classical.choice, Quot.sound, propext |

### [10. Building measurable observations](https://aitobit.github.io/math-books/MathBooks/Probability/?chapter=10)

| Lean result | Axioms |
| --- | --- |
| [`measurable_by_pieces`](MathBooks/Probability.lean#L1608) | Classical.choice, Quot.sound, propext |
| [`admissible_observation`](MathBooks/Probability.lean#L1649) | Classical.choice, Quot.sound, propext |
| [`vector_information`](MathBooks/Probability.lean#L1654) | Classical.choice, Quot.sound, propext |
| [`pullback_tests`](MathBooks/Probability.lean#L1659) | Classical.choice, Quot.sound, propext |
| [`recover_from_observation`](MathBooks/Probability.lean#L1676) | Classical.choice, Quot.sound, propext |
| [`continuous_euclidean_measurable`](MathBooks/Probability.lean#L1697) | Classical.choice, Quot.sound, propext |
| [`measurable_coordinates`](MathBooks/Probability.lean#L1701) | Classical.choice, Quot.sound, propext |
| [`process_vector`](MathBooks/Probability.lean#L1705) | Classical.choice, Quot.sound, propext |
| [`rational_margin`](MathBooks/Probability.lean#L1724) | Classical.choice, Quot.sound, propext |
| [`measurable_sum_by_rationals`](MathBooks/Probability.lean#L1734) | Classical.choice, Quot.sound, propext |
| [`continuous_test`](MathBooks/Probability.lean#L1764) | Classical.choice, Quot.sound, propext |
| [`upper_semi_measurable`](MathBooks/Probability.lean#L1772) | Classical.choice, Quot.sound, propext |

### [11. Measuring the set where a limit exists](https://aitobit.github.io/math-books/MathBooks/Probability/?chapter=11)

| Lean result | Axioms |
| --- | --- |
| [`measurable_extended_real_sup`](MathBooks/Probability.lean#L1803) | Classical.choice, Quot.sound, propext |
| [`measurable_extended_real_inf`](MathBooks/Probability.lean#L1807) | Classical.choice, Quot.sound, propext |
| [`measurable_extended_real_limsup`](MathBooks/Probability.lean#L1811) | Classical.choice, Quot.sound, propext |
| [`measurable_extended_real_liminf`](MathBooks/Probability.lean#L1815) | Classical.choice, Quot.sound, propext |
| [`measurable_pointwise_limit`](MathBooks/Probability.lean#L1832) | Classical.choice, Quot.sound, propext |
| [`measurable_convergence_locus`](MathBooks/Probability.lean#L1837) | Classical.choice, Quot.sound, propext |
| [`measurable_target_locus`](MathBooks/Probability.lean#L1841) | Classical.choice, Quot.sound, propext |
| [`signed_monotone_simple_approximation`](MathBooks/Probability.lean#L1859) | Classical.choice, Quot.sound, propext |
| [`uniform_after_removal`](MathBooks/Probability.lean#L1922) | Classical.choice, Quot.sound, propext |

### [12. Uniform accuracy and countable dependence](https://aitobit.github.io/math-books/MathBooks/Probability/?chapter=12)

| Lean result | Axioms |
| --- | --- |
| [`pulse_converges`](MathBooks/Probability.lean#L1960) | Classical.choice, Quot.sound, propext |
| [`pulse_defeats_uniformity`](MathBooks/Probability.lean#L1968) | Classical.choice, Quot.sound, propext |
| [`observable_countable_witness`](MathBooks/Probability.lean#L1999) | Classical.choice, Quot.sound, propext |

### [13. When can an integral detect a difference?](https://aitobit.github.io/math-books/MathBooks/Probability/?chapter=13)

| Lean result | Axioms |
| --- | --- |
| [`simple_integral`](MathBooks/Probability.lean#L2035) | Classical.choice, Quot.sound, propext |
| [`nonnegative_integral_zero_iff`](MathBooks/Probability.lean#L2057) | Classical.choice, Quot.sound, propext |
| [`nonnegative_integral_positive_iff`](MathBooks/Probability.lean#L2061) | Classical.choice, Quot.sound, propext |
| [`finite_integral_finite_ae`](MathBooks/Probability.lean#L2065) | Classical.choice, Quot.sound, propext |
| [`nonnegative_integral_congr`](MathBooks/Probability.lean#L2069) | Classical.choice, Quot.sound, propext |
| [`integral_monotone`](MathBooks/Probability.lean#L2086) | Classical.choice, Quot.sound, propext |
| [`integrable_combination`](MathBooks/Probability.lean#L2090) | Classical.choice, Quot.sound, propext |
| [`integrated_error`](MathBooks/Probability.lean#L2108) | Classical.choice, Quot.sound, propext |
| [`small_sets_small_integrals`](MathBooks/Probability.lean#L2131) | Classical.choice, Quot.sound, propext |

### [14. Sums, partitions and changing the space](https://aitobit.github.io/math-books/MathBooks/Probability/?chapter=14)

| Lean result | Axioms |
| --- | --- |
| [`counting_sum`](MathBooks/Probability.lean#L2156) | Classical.choice, Quot.sound, propext |
| [`counting_integrability`](MathBooks/Probability.lean#L2160) | Classical.choice, Quot.sound, propext |
| [`counting_signed_sum`](MathBooks/Probability.lean#L2164) | Classical.choice, Quot.sound, propext |
| [`increasing_rows`](MathBooks/Probability.lean#L2182) | Classical.choice, Quot.sound, propext |
| [`dominated_rows`](MathBooks/Probability.lean#L2204) | Classical.choice, Quot.sound, propext |
| [`bounded_convergence`](MathBooks/Probability.lean#L2233) | Classical.choice, Quot.sound, propext |
| [`integrate_with_less_information`](MathBooks/Probability.lean#L2251) | Classical.choice, Quot.sound, propext |
| [`integration_sum_measure`](MathBooks/Probability.lean#L2266) | Classical.choice, Quot.sound, propext |
| [`integrate_disjoint_union`](MathBooks/Probability.lean#L2282) | Classical.choice, Quot.sound, propext |
| [`integrate_disjoint_union_signed`](MathBooks/Probability.lean#L2287) | Classical.choice, Quot.sound, propext |
| [`integrate_against_pushforward`](MathBooks/Probability.lean#L2310) | Classical.choice, Quot.sound, propext |
| [`integrable_pushforward`](MathBooks/Probability.lean#L2315) | Classical.choice, Quot.sound, propext |
| [`localized_nonnegative_transport`](MathBooks/Probability.lean#L2320) | Classical.choice, Quot.sound, propext |
| [`localized_real_transport`](MathBooks/Probability.lean#L2326) | Classical.choice, Quot.sound, propext |

## General Topology

Source digest · `7d36a1267221779a1e21f3d9001484e6ec1b18f3b1c5971c4baaf02ca320a53c`

### [1. Sets, witnesses and diagonal arguments](https://aitobit.github.io/math-books/MathBooks/Topology/?chapter=1)

| Lean result | Axioms |
| --- | --- |
| [`complementOfUnion`](MathBooks/Topology.lean#L67) | Classical.choice, Quot.sound, propext |
| [`reachablePart`](MathBooks/Topology.lean#L86) | Quot.sound, propext |
| [`missedSingleton`](MathBooks/Topology.lean#L103) | Classical.choice, Quot.sound, propext |
| [`recoverInputs`](MathBooks/Topology.lean#L120) | Quot.sound, propext |
| [`classesPartition`](MathBooks/Topology.lean#L148) | Classical.choice, Quot.sound, propext |
| [`diagonalObstruction`](MathBooks/Topology.lean#L176) | None |

### [2. Open sets, closure and continuity](https://aitobit.github.io/math-books/MathBooks/Topology/?chapter=2)

| Lean result | Axioms |
| --- | --- |
| [`localBasisTest`](MathBooks/Topology.lean#L203) | Classical.choice, Quot.sound, propext |
| [`closureByBasis`](MathBooks/Topology.lean#L224) | Classical.choice, Quot.sound, propext |
| [`discreteClosure`](MathBooks/Topology.lean#L243) | Classical.choice, Quot.sound, propext |
| [`closureContinuity`](MathBooks/Topology.lean#L262) | Classical.choice, Quot.sound, propext |
| [`closedConstraint`](MathBooks/Topology.lean#L277) | Classical.choice, Quot.sound, propext |
| [`pasteClosedPieces`](MathBooks/Topology.lean#L301) | Classical.choice, Quot.sound, propext |

### [3. Connected sets and compact sets](https://aitobit.github.io/math-books/MathBooks/Topology/?chapter=3)

| Lean result | Axioms |
| --- | --- |
| [`onePointConnected`](MathBooks/Topology.lean#L323) | None |
| [`connectedStar`](MathBooks/Topology.lean#L342) | Classical.choice, Quot.sound, propext |
| [`fillBoundary`](MathBooks/Topology.lean#L358) | Classical.choice, Quot.sound, propext |
| [`connectedImage`](MathBooks/Topology.lean#L371) | Classical.choice, Quot.sound, propext |
| [`compactClosed`](MathBooks/Topology.lean#L390) | Classical.choice, Quot.sound, propext |
| [`compactImage`](MathBooks/Topology.lean#L408) | Classical.choice, Quot.sound, propext |
| [`closedImage`](MathBooks/Topology.lean#L412) | Classical.choice, Quot.sound, propext |
| [`openTube`](MathBooks/Topology.lean#L436) | Classical.choice, Quot.sound, propext |

### [4. Countability and separation](https://aitobit.github.io/math-books/MathBooks/Topology/?chapter=4)

| Lean result | Axioms |
| --- | --- |
| [`pointwiseBasis`](MathBooks/Topology.lean#L466) | Classical.choice, Quot.sound, propext |
| [`sequentialClosure`](MathBooks/Topology.lean#L483) | Classical.choice, Quot.sound, propext |
| [`oneLimit`](MathBooks/Topology.lean#L496) | Classical.choice, Quot.sound, propext |
| [`countableSample`](MathBooks/Topology.lean#L512) | Classical.choice, Quot.sound, propext |
| [`countableSubcover`](MathBooks/Topology.lean#L529) | Classical.choice, Quot.sound, propext |
| [`shrinkAtPoint`](MathBooks/Topology.lean#L549) | Classical.choice, Quot.sound, propext |
| [`shrinkClosedSet`](MathBooks/Topology.lean#L571) | Classical.choice, Quot.sound, propext |

### [5. Compactness in arbitrary products](https://aitobit.github.io/math-books/MathBooks/Topology/?chapter=5)

| Lean result | Axioms |
| --- | --- |
| [`coordinateTest`](MathBooks/Topology.lean#L600) | Classical.choice, Quot.sound, propext |
| [`ultrafilterTest`](MathBooks/Topology.lean#L620) | Classical.choice, Quot.sound, propext |
| [`compactProduct`](MathBooks/Topology.lean#L653) | Classical.choice, Quot.sound, propext |
| [`closedCoordinates`](MathBooks/Topology.lean#L674) | Classical.choice, Quot.sound, propext |
| [`simultaneousConstraints`](MathBooks/Topology.lean#L693) | Classical.choice, Quot.sound, propext |
| [`uniqueContinuation`](MathBooks/Topology.lean#L718) | Classical.choice, Quot.sound, propext |

### [6. Metrization and locally finite covers](https://aitobit.github.io/math-books/MathBooks/Topology/?chapter=6)

| Lean result | Axioms |
| --- | --- |
| [`separateByFunction`](MathBooks/Topology.lean#L764) | Classical.choice, Quot.sound, propext |
| [`countableMetrization`](MathBooks/Topology.lean#L797) | Classical.choice, Quot.sound, propext |
| [`thinFamily`](MathBooks/Topology.lean#L813) | Classical.choice, Quot.sound, propext |
| [`closeFamily`](MathBooks/Topology.lean#L826) | Classical.choice, Quot.sound, propext |
| [`closeUnion`](MathBooks/Topology.lean#L844) | Classical.choice, Quot.sound, propext |
| [`metricRefinements`](MathBooks/Topology.lean#L885) | Classical.choice, Quot.sound, propext |

### [7. Completeness and spaces of functions](https://aitobit.github.io/math-books/MathBooks/Topology/?chapter=7)

| Lean result | Axioms |
| --- | --- |
| [`closedComplete`](MathBooks/Topology.lean#L911) | Classical.choice, Quot.sound, propext |
| [`compactCriterion`](MathBooks/Topology.lean#L944) | Classical.choice, Quot.sound, propext |
| [`compactFromNets`](MathBooks/Topology.lean#L957) | Classical.choice, Quot.sound, propext |
| [`completionProperties`](MathBooks/Topology.lean#L986) | Classical.choice, Quot.sound, propext |
| [`extendToCompletion`](MathBooks/Topology.lean#L1012) | Classical.choice, Quot.sound, propext |
| [`uniformLimit`](MathBooks/Topology.lean#L1048) | Classical.choice, Quot.sound, propext |

### [8. Baire category and dimension zero](https://aitobit.github.io/math-books/MathBooks/Topology/?chapter=8)

| Lean result | Axioms |
| --- | --- |
| [`completeBaire`](MathBooks/Topology.lean#L1074) | Classical.choice, Quot.sound, propext |
| [`denseInteriors`](MathBooks/Topology.lean#L1094) | Classical.choice, Quot.sound, propext |
| [`noCountablePerfectSpace`](MathBooks/Topology.lean#L1113) | Classical.choice, Quot.sound, propext |
| [`discreteDimension`](MathBooks/Topology.lean#L1147) | Classical.choice, Quot.sound, propext |
| [`clopenBasis`](MathBooks/Topology.lean#L1180) | Classical.choice, Quot.sound, propext |

### [9. Calculus of images and inverse images](https://aitobit.github.io/math-books/MathBooks/Topology/?chapter=9)

| Lean result | Axioms |
| --- | --- |
| [`compositionOrder`](MathBooks/Topology.lean#L1233) | Classical.choice, Quot.sound, propext |
| [`twoInverses`](MathBooks/Topology.lean#L1258) | Quot.sound |
| [`quadraticFibers`](MathBooks/Topology.lean#L1280) | Classical.choice, Quot.sound, propext |
| [`roundTrips`](MathBooks/Topology.lean#L1332) | Classical.choice, Quot.sound, propext |
| [`inverseBooleanRules`](MathBooks/Topology.lean#L1357) | None |
| [`directBooleanRules`](MathBooks/Topology.lean#L1364) | Classical.choice, Quot.sound, propext |
| [`mergedWitnesses`](MathBooks/Topology.lean#L1383) | Classical.choice, Quot.sound, propext |
| [`indexedOperations`](MathBooks/Topology.lean#L1413) | Classical.choice, Quot.sound, propext |
| [`indexedInjective`](MathBooks/Topology.lean#L1418) | Classical.choice, Quot.sound, propext |
| [`emptyIntersectionTest`](MathBooks/Topology.lean#L1422) | Classical.choice, Quot.sound, propext |
| [`compositeTests`](MathBooks/Topology.lean#L1443) | None |
| [`missingConverses`](MathBooks/Topology.lean#L1465) | None |
| [`inverseConsequences`](MathBooks/Topology.lean#L1498) | None |
| [`oneSidedExamples`](MathBooks/Topology.lean#L1502) | None |
| [`nonuniqueSections`](MathBooks/Topology.lean#L1511) | None |
| [`nonuniqueRetractions`](MathBooks/Topology.lean#L1516) | None |

### [10. Detecting boundaries and separating points](https://aitobit.github.io/math-books/MathBooks/Topology/?chapter=10)

| Lean result | Axioms |
| --- | --- |
| [`closedTransitivity`](MathBooks/Topology.lean#L1545) | Classical.choice, Quot.sound, propext |
| [`closedRectangle`](MathBooks/Topology.lean#L1560) | Classical.choice, Quot.sound, propext |
| [`oppositeDifferences`](MathBooks/Topology.lean#L1574) | Classical.choice, Quot.sound, propext |
| [`closureLaws`](MathBooks/Topology.lean#L1589) | Classical.choice, Quot.sound, propext |
| [`missingLimit`](MathBooks/Topology.lean#L1608) | Classical.choice, Quot.sound, propext |
| [`rectangleClosure`](MathBooks/Topology.lean#L1644) | Classical.choice, Quot.sound, propext |
| [`orderSeparation`](MathBooks/Topology.lean#L1662) | Classical.choice, Quot.sound, propext |
| [`productSeparation`](MathBooks/Topology.lean#L1665) | Classical.choice, Quot.sound, propext |
| [`subspaceSeparation`](MathBooks/Topology.lean#L1667) | Classical.choice, Quot.sound, propext |
| [`diagonalTest`](MathBooks/Topology.lean#L1683) | Classical.choice, Quot.sound, propext |
| [`singlePointTest`](MathBooks/Topology.lean#L1698) | Classical.choice, Quot.sound, propext |
| [`boundaryRules`](MathBooks/Topology.lean#L1723) | Classical.choice, Quot.sound, propext |
| [`punctureRestored`](MathBooks/Topology.lean#L1744) | Classical.choice, Quot.sound, propext |

### [11. Assembling continuous maps](https://aitobit.github.io/math-books/MathBooks/Topology/?chapter=11)

| Lean result | Axioms |
| --- | --- |
| [`realContinuity`](MathBooks/Topology.lean#L1769) | Classical.choice, Quot.sound, propext |
| [`closedPreimages`](MathBooks/Topology.lean#L1791) | Classical.choice, Quot.sound, propext |
| [`neighborhoodImages`](MathBooks/Topology.lean#L1795) | Classical.choice, Quot.sound, propext |
| [`affineHomeomorphism`](MathBooks/Topology.lean#L1816) | Classical.choice, Quot.sound, propext |
| [`constantMap`](MathBooks/Topology.lean#L1844) | Classical.choice, Quot.sound, propext |
| [`includeSubspace`](MathBooks/Topology.lean#L1847) | Classical.choice, Quot.sound, propext |
| [`composeMaps`](MathBooks/Topology.lean#L1850) | None |
| [`restrictInput`](MathBooks/Topology.lean#L1854) | Classical.choice, Quot.sound, propext |
| [`changeTarget`](MathBooks/Topology.lean#L1858) | Classical.choice, Quot.sound, propext |
| [`openPasting`](MathBooks/Topology.lean#L1872) | Classical.choice, Quot.sound, propext |
| [`twoCoordinates`](MathBooks/Topology.lean#L1890) | Classical.choice, Quot.sound, propext |
| [`coordinateSlices`](MathBooks/Topology.lean#L1908) | Classical.choice, Quot.sound, propext |
| [`orderedMinimum`](MathBooks/Topology.lean#L1929) | Classical.choice, Quot.sound, propext |
| [`mapBothFactors`](MathBooks/Topology.lean#L1945) | Classical.choice, Quot.sound, propext |
| [`separateVariables`](MathBooks/Topology.lean#L1959) | Classical.choice, Quot.sound, propext |
| [`sliceContinuity`](MathBooks/Topology.lean#L1989) | Classical.choice, Quot.sound, propext |
| [`diagonalValues`](MathBooks/Topology.lean#L2006) | Classical.choice, Quot.sound, propext |
| [`jointFailure`](MathBooks/Topology.lean#L2015) | Classical.choice, Quot.sound, propext |

### [12. Recognizing separations](https://aitobit.github.io/math-books/MathBooks/Topology/?chapter=12)

| Lean result | Axioms |
| --- | --- |
| [`noClopenCut`](MathBooks/Topology.lean#L2052) | Classical.choice, Quot.sound, propext |
| [`chooseSide`](MathBooks/Topology.lean#L2065) | Classical.choice, Quot.sound, propext |
| [`indiscreteIsConnected`](MathBooks/Topology.lean#L2076) | Classical.choice, Quot.sound, propext |
| [`splitInterval`](MathBooks/Topology.lean#L2096) | Classical.choice, Quot.sound, propext |
| [`wholeInterval`](MathBooks/Topology.lean#L2110) | Classical.choice, Quot.sound, propext |
| [`rationalPieces`](MathBooks/Topology.lean#L2123) | Classical.choice, Quot.sound, propext |
| [`rationalCut`](MathBooks/Topology.lean#L2128) | Classical.choice, Quot.sound, propext |
| [`axisAndGraph`](MathBooks/Topology.lean#L2145) | Classical.choice, Quot.sound, propext |
| [`coarsenConnectedness`](MathBooks/Topology.lean#L2172) | None |
| [`twoPointChange`](MathBooks/Topology.lean#L2179) | Classical.choice, Quot.sound, propext |
| [`connectedChain`](MathBooks/Topology.lean#L2205) | Classical.choice, Quot.sound, propext |
| [`connectedWithBase`](MathBooks/Topology.lean#L2221) | Classical.choice, Quot.sound, propext |
| [`cofiniteConnected`](MathBooks/Topology.lean#L2243) | Classical.choice, Quot.sound, propext |
| [`discretePieces`](MathBooks/Topology.lean#L2271) | Classical.choice, Quot.sound, propext |
| [`rationalConverse`](MathBooks/Topology.lean#L2275) | Classical.choice, Quot.sound, propext |
| [`crossFrontier`](MathBooks/Topology.lean#L2298) | Classical.choice, Quot.sound, propext |

### [13. Products, fibers and components](https://aitobit.github.io/math-books/MathBooks/Topology/?chapter=13)

| Lean result | Axioms |
| --- | --- |
| [`binaryConnectedProduct`](MathBooks/Topology.lean#L2335) | Classical.choice, Quot.sound, propext |
| [`removeRectangle`](MathBooks/Topology.lean#L2357) | Classical.choice, Quot.sound, propext |
| [`clopenSaturation`](MathBooks/Topology.lean#L2398) | Classical.choice, Quot.sound, propext |
| [`connectedQuotientSource`](MathBooks/Topology.lean#L2404) | Classical.choice, Quot.sound, propext |
| [`connectedFace`](MathBooks/Topology.lean#L2455) | Classical.choice, Quot.sound, propext |
| [`connectedChanges`](MathBooks/Topology.lean#L2464) | Classical.choice, Quot.sound, propext |
| [`denseChanges`](MathBooks/Topology.lean#L2471) | Classical.choice, Quot.sound, propext |
| [`allConnectedProducts`](MathBooks/Topology.lean#L2483) | Classical.choice, Quot.sound, propext |
| [`sequenceProduct`](MathBooks/Topology.lean#L2504) | Classical.choice, Quot.sound, propext |

### [14. Intermediate values and paths](https://aitobit.github.io/math-books/MathBooks/Topology/?chapter=14)

| Lean result | Axioms |
| --- | --- |
| [`orderConvexTest`](MathBooks/Topology.lean#L2533) | Classical.choice, Quot.sound, propext |
| [`realIntervals`](MathBooks/Topology.lean#L2538) | Classical.choice, Quot.sound, propext |
| [`betweenValues`](MathBooks/Topology.lean#L2553) | Classical.choice, Quot.sound, propext |
| [`intervalFixedPoint`](MathBooks/Topology.lean#L2574) | Classical.choice, Quot.sound, propext |
| [`moveTowardOne`](MathBooks/Topology.lean#L2580) | Classical.choice, Quot.sound, propext |
| [`pathsGiveConnectedness`](MathBooks/Topology.lean#L2604) | Classical.choice, Quot.sound, propext |
| [`ballPaths`](MathBooks/Topology.lean#L2623) | Classical.choice, Quot.sound, propext |
| [`closedBallPaths`](MathBooks/Topology.lean#L2626) | Classical.choice, Quot.sound, propext |
| [`puncturedPaths`](MathBooks/Topology.lean#L2646) | Classical.choice, Quot.sound, propext |
| [`spherePaths`](MathBooks/Topology.lean#L2649) | Classical.choice, Quot.sound, propext |
| [`antipodalValues`](MathBooks/Topology.lean#L2666) | Classical.choice, Quot.sound, propext |
| [`avoidCountable`](MathBooks/Topology.lean#L2705) | Classical.choice, Quot.sound, propext |
| [`planeDetour`](MathBooks/Topology.lean#L2710) | Classical.choice, Quot.sound, propext |

### [15. Components and their neighborhoods](https://aitobit.github.io/math-books/MathBooks/Topology/?chapter=15)

| Lean result | Axioms |
| --- | --- |
| [`componentRelation`](MathBooks/Topology.lean#L2741) | Classical.choice, Quot.sound, propext |
| [`componentPartition`](MathBooks/Topology.lean#L2750) | Classical.choice, Quot.sound, propext |
| [`componentCoverage`](MathBooks/Topology.lean#L2756) | Quot.sound, propext |
| [`componentMaximal`](MathBooks/Topology.lean#L2759) | None |
| [`pathRelation`](MathBooks/Topology.lean#L2780) | Classical.choice, Quot.sound, propext |
| [`pathPartition`](MathBooks/Topology.lean#L2783) | Classical.choice, Quot.sound, propext |
| [`pathCoverage`](MathBooks/Topology.lean#L2791) | Classical.choice, Quot.sound, propext |
| [`pathMaximal`](MathBooks/Topology.lean#L2794) | Classical.choice, Quot.sound, propext |
| [`componentsClosed`](MathBooks/Topology.lean#L2808) | Classical.choice, Quot.sound, propext |
| [`finiteComponentsOpen`](MathBooks/Topology.lean#L2813) | Classical.choice, Quot.sound, propext |
| [`localComponentTest`](MathBooks/Topology.lean#L2851) | Classical.choice, Quot.sound, propext |
| [`localPathTest`](MathBooks/Topology.lean#L2855) | Classical.choice, Quot.sound, propext |
| [`pathInsideComponent`](MathBooks/Topology.lean#L2869) | Classical.choice, Quot.sound, propext |
| [`sameComponents`](MathBooks/Topology.lean#L2872) | Classical.choice, Quot.sound, propext |
| [`openPaths`](MathBooks/Topology.lean#L2890) | Classical.choice, Quot.sound, propext |
| [`planeOpenPaths`](MathBooks/Topology.lean#L2894) | Classical.choice, Quot.sound, propext |
| [`weakToLocal`](MathBooks/Topology.lean#L2911) | Classical.choice, Quot.sound, propext |
| [`quotientLocalConnectedness`](MathBooks/Topology.lean#L2931) | Classical.choice, Quot.sound, propext |
| [`identityComponentGroup`](MathBooks/Topology.lean#L2958) | Classical.choice, Quot.sound, propext |
| [`normalIdentityComponent`](MathBooks/Topology.lean#L2963) | Classical.choice, Quot.sound, propext |

## Loops, Surfaces and Coverings

Source digest · `3296e9e1d97fb39b3f84ebd0eb26f736d3170f86b4e72bb223af74fa28b5d636`

### [1. Counting full turns](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=1)

| Lean result | Axioms |
| --- | --- |
| [`turns_from_lift`](MathBooks/Loops.lean#L66) | Classical.choice, Quot.sound, propext |
| [`turns_classify`](MathBooks/Loops.lean#L82) | Classical.choice, Quot.sound, propext |
| [`turns_product`](MathBooks/Loops.lean#L102) | Classical.choice, Quot.sound, propext |
| [`affine_turns`](MathBooks/Loops.lean#L113) | Classical.choice, Quot.sound, propext |
| [`affine_homotopy`](MathBooks/Loops.lean#L127) | Classical.choice, Quot.sound, propext |
| [`unique_affine_representative`](MathBooks/Loops.lean#L144) | Classical.choice, Quot.sound, propext |

### [2. Two sides of a round circle](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=2)

| Lean result | Axioms |
| --- | --- |
| [`radius_barrier`](MathBooks/Loops.lean#L175) | Classical.choice, Quot.sound, propext |
| [`inside_component`](MathBooks/Loops.lean#L192) | Classical.choice, Quot.sound, propext |
| [`outside_paths`](MathBooks/Loops.lean#L212) | Classical.choice, Quot.sound, propext |
| [`outside_component`](MathBooks/Loops.lean#L244) | Classical.choice, Quot.sound, propext |
| [`punctured_plane_paths`](MathBooks/Loops.lean#L269) | Classical.choice, Quot.sound, propext |

### [3. Gluing groups along a common part](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=3)

| Lean result | Axioms |
| --- | --- |
| [`overlap_agrees`](MathBooks/Loops.lean#L295) | Quot.sound, propext |
| [`glue_hom`](MathBooks/Loops.lean#L310) | Classical.choice, Quot.sound, propext |
| [`killed_on_one_side`](MathBooks/Loops.lean#L327) | Quot.sound, propext |
| [`obstruct_gluing`](MathBooks/Loops.lean#L340) | Quot.sound, propext |
| [`common_part_survives`](MathBooks/Loops.lean#L364) | Quot.sound, propext |

### [4. A square with paired edges](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=4)

| Lean result | Axioms |
| --- | --- |
| [`opposite_edges`](MathBooks/Loops.lean#L397) | Classical.choice, Quot.sound, propext |
| [`corner_diagonal`](MathBooks/Loops.lean#L408) | Classical.choice, Quot.sound, propext |
| [`descends_exactly`](MathBooks/Loops.lean#L423) | Classical.choice, Quot.sound, propext |
| [`first_coordinate_obstructed`](MathBooks/Loops.lean#L452) | Classical.choice, Quot.sound, propext |
| [`square_surface_properties`](MathBooks/Loops.lean#L475) | Classical.choice, Quot.sound, propext |

### [5. Which coverings are the same?](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=5)

| Lean result | Axioms |
| --- | --- |
| [`agree_at_one_point`](MathBooks/Loops.lean#L508) | Classical.choice, Quot.sound, propext |
| [`deck_fixed_point`](MathBooks/Loops.lean#L521) | Classical.choice, Quot.sound, propext |
| [`subgroup_inclusion`](MathBooks/Loops.lean#L536) | Classical.choice, Quot.sound, propext |
| [`map_of_inclusion`](MathBooks/Loops.lean#L562) | Classical.choice, Quot.sound, propext |
| [`inverse_lifts`](MathBooks/Loops.lean#L589) | Classical.choice, Quot.sound, propext |
| [`pointed_classification`](MathBooks/Loops.lean#L620) | Classical.choice, Quot.sound, propext |

### [6. Trees and the count of independent loops](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=6)

| Lean result | Axioms |
| --- | --- |
| [`extend_forest`](MathBooks/Loops.lean#L666) | Classical.choice, Quot.sound, propext |
| [`unique_tree_path`](MathBooks/Loops.lean#L679) | Classical.choice, Quot.sound, propext |
| [`tree_balance`](MathBooks/Loops.lean#L693) | Classical.choice, Quot.sound, propext |
| [`chord_balance`](MathBooks/Loops.lean#L706) | Classical.choice, Quot.sound, propext |
| [`choice_independent`](MathBooks/Loops.lean#L720) | Classical.choice, Quot.sound, propext |
| [`scaled_chords`](MathBooks/Loops.lean#L743) | Classical.choice, Quot.sound, propext |

### [7. Deforming an entire family of maps](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=7)

| Lean result | Axioms |
| --- | --- |
| [`deformation_relations`](MathBooks/Loops.lean#L778) | Classical.choice, Quot.sound, propext |
| [`path_homotopy_respects_composition`](MathBooks/Loops.lean#L791) | Classical.choice, Quot.sound, propext |
| [`path_associativity`](MathBooks/Loops.lean#L810) | Classical.choice, Quot.sound, propext |
| [`path_unit_inverse`](MathBooks/Loops.lean#L814) | Classical.choice, Quot.sound, propext |
| [`simultaneous_deformation`](MathBooks/Loops.lean#L831) | Classical.choice, Quot.sound, propext |
| [`interval_line_contract`](MathBooks/Loops.lean#L865) | Classical.choice, Quot.sound, propext |
| [`contraction_connects`](MathBooks/Loops.lean#L868) | Classical.choice, Quot.sound, propext |
| [`into_contractible`](MathBooks/Loops.lean#L871) | Classical.choice, Quot.sound, propext |
| [`from_contractible`](MathBooks/Loops.lean#L876) | Classical.choice, Quot.sound, propext |
| [`interval_classes`](MathBooks/Loops.lean#L902) | Classical.choice, Quot.sound, propext |

### [8. Changing the base point and the space](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=8)

| Lean result | Axioms |
| --- | --- |
| [`paths_in_simple_space`](MathBooks/Loops.lean#L932) | Classical.choice, Quot.sound, propext |
| [`plane_maps`](MathBooks/Loops.lean#L948) | Classical.choice, Quot.sound, propext |
| [`paths_in_convex`](MathBooks/Loops.lean#L952) | Classical.choice, Quot.sound, propext |
| [`crossed_axes`](MathBooks/Loops.lean#L973) | Classical.choice, Quot.sound, propext |
| [`star_simple`](MathBooks/Loops.lean#L985) | Classical.choice, Quot.sound, propext |
| [`fundamental_group_independent_of_basepoint`](MathBooks/Loops.lean#L1007) | Classical.choice, Quot.sound, propext |
| [`induced_identity`](MathBooks/Loops.lean#L1020) | Classical.choice, Quot.sound, propext |
| [`induced_composition`](MathBooks/Loops.lean#L1030) | Classical.choice, Quot.sound, propext |
| [`retract_induced_injective`](MathBooks/Loops.lean#L1053) | Classical.choice, Quot.sound, propext |
| [`retract_induced_surjective`](MathBooks/Loops.lean#L1064) | Classical.choice, Quot.sound, propext |

### [9. From local sheets to lifted paths](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=9)

| Lean result | Axioms |
| --- | --- |
| [`covering_is_open_and_continuous`](MathBooks/Loops.lean#L1096) | Classical.choice, Quot.sound, propext |
| [`covering_fiber_discrete`](MathBooks/Loops.lean#L1100) | Classical.choice, Quot.sound, propext |
| [`covering_restriction`](MathBooks/Loops.lean#L1114) | Classical.choice, Quot.sound, propext |
| [`onto_restriction`](MathBooks/Loops.lean#L1119) | None |
| [`angle_cover`](MathBooks/Loops.lean#L1134) | Classical.choice, Quot.sound, propext |
| [`power_cover`](MathBooks/Loops.lean#L1152) | Classical.choice, Quot.sound, propext |
| [`square_cover`](MathBooks/Loops.lean#L1157) | Classical.choice, Quot.sound, propext |
| [`unique_path_lift`](MathBooks/Loops.lean#L1172) | Classical.choice, Quot.sound, propext |
| [`unique_homotopy_lift`](MathBooks/Loops.lean#L1192) | Classical.choice, Quot.sound, propext |
| [`lift_deformation`](MathBooks/Loops.lean#L1209) | Classical.choice, Quot.sound, propext |
| [`concatenate_lifts`](MathBooks/Loops.lean#L1230) | Classical.choice, Quot.sound, propext |
| [`covering_injective_on_loops`](MathBooks/Loops.lean#L1254) | Classical.choice, Quot.sound, propext |
| [`covering_endpoint_bijection`](MathBooks/Loops.lean#L1260) | Classical.choice, Quot.sound, propext |

### [10. Detecting holes and comparing covers](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=10)

| Lean result | Axioms |
| --- | --- |
| [`covering_endpoint_surjective`](MathBooks/Loops.lean#L1289) | Classical.choice, Quot.sound, propext |
| [`monodromy_fixed_iff_induced_range`](MathBooks/Loops.lean#L1311) | Classical.choice, Quot.sound, propext |
| [`induced_range_le_of_lift`](MathBooks/Loops.lean#L1342) | Classical.choice, Quot.sound, propext |
| [`lifting_criterion`](MathBooks/Loops.lean#L1357) | Classical.choice, Quot.sound, propext |
| [`simply_connected_lift`](MathBooks/Loops.lean#L1372) | Classical.choice, Quot.sound, propext |
| [`simple_base_homeomorphism`](MathBooks/Loops.lean#L1390) | Classical.choice, Quot.sound, propext |
| [`universal_pair`](MathBooks/Loops.lean#L1418) | Classical.choice, Quot.sound, propext |
| [`deck_evaluation_injective`](MathBooks/Loops.lean#L1451) | Classical.choice, Quot.sound, propext |
| [`universal_deck_evaluation_surjective`](MathBooks/Loops.lean#L1459) | Classical.choice, Quot.sound, propext |
| [`universal_deck_evaluation_bijective`](MathBooks/Loops.lean#L1467) | Classical.choice, Quot.sound, propext |

### [11. The disk and the torus](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=11)

| Lean result | Axioms |
| --- | --- |
| [`circle_not_retract_of_simply_connected`](MathBooks/Loops.lean#L1511) | Classical.choice, Quot.sound, propext |
| [`disk_no_retraction`](MathBooks/Loops.lean#L1540) | Classical.choice, Quot.sound, propext |
| [`torus_winding_classification`](MathBooks/Loops.lean#L1595) | Classical.choice, Quot.sound, propext |

### [12. Free groups and the index of a subgroup](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=12)

| Lean result | Axioms |
| --- | --- |
| [`subgroup_of_free_is_free`](MathBooks/Loops.lean#L1636) | Classical.choice, Quot.sound, propext |
| [`subgroup_has_free_basis`](MathBooks/Loops.lean#L1639) | Classical.choice, Quot.sound, propext |
| [`finite_index_subgroup_is_finitely_generated`](MathBooks/Loops.lean#L1659) | Classical.choice, Quot.sound, propext |
| [`finite_index_subgroup_rank_bound`](MathBooks/Loops.lean#L1663) | Classical.choice, Quot.sound, propext |
| [`erase_first_letter`](MathBooks/Loops.lean#L1680) | Quot.sound, propext |
| [`first_generator_has_infinite_index`](MathBooks/Loops.lean#L1711) | Classical.choice, Quot.sound, propext |

## Differential Equations and Boundary Data

Source digest · `a45ed59dc4de139abb8d7f8602107e723ed497b43e93f10cfb52821875f0e3a7`

### [1. A slope field with one equilibrium](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=1)

| Lean result | Axioms |
| --- | --- |
| [`affine_slope`](MathBooks/Equations.lean#L69) | Classical.choice, Quot.sound, propext |
| [`affine_equilibrium`](MathBooks/Equations.lean#L73) | Classical.choice, Quot.sound, propext |
| [`affine_initial_value`](MathBooks/Equations.lean#L91) | Classical.choice, Quot.sound, propext |
| [`affine_solution`](MathBooks/Equations.lean#L95) | Classical.choice, Quot.sound, propext |
| [`affine_solution_unique`](MathBooks/Equations.lean#L116) | Classical.choice, Quot.sound, propext |
| [`affine_ivp`](MathBooks/Equations.lean#L132) | Classical.choice, Quot.sound, propext |
| [`constant_slope_ivp`](MathBooks/Equations.lean#L149) | Classical.choice, Quot.sound, propext |

### [2. Integrating factors and population thresholds](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=2)

| Lean result | Axioms |
| --- | --- |
| [`integrating_factor_identity`](MathBooks/Equations.lean#L167) | Classical.choice, Quot.sound, propext |
| [`logistic_equilibria`](MathBooks/Equations.lean#L181) | Classical.choice, Quot.sound, propext |
| [`logistic_positive_between`](MathBooks/Equations.lean#L201) | Classical.choice, Quot.sound, propext |
| [`logistic_negative_above`](MathBooks/Equations.lean#L205) | Classical.choice, Quot.sound, propext |

### [3. Linear oscillators and their forcing](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=3)

| Lean result | Axioms |
| --- | --- |
| [`superposition`](MathBooks/Equations.lean#L229) | Classical.choice, Quot.sound, propext |
| [`difference_of_particular_solutions`](MathBooks/Equations.lean#L246) | Classical.choice, Quot.sound, propext |
| [`characteristic_root_solution`](MathBooks/Equations.lean#L263) | Classical.choice, Quot.sound, propext |

### [4. A derivative list of arbitrary order](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=4)

| Lean result | Axioms |
| --- | --- |
| [`exponential_jet_derivative`](MathBooks/Equations.lean#L298) | Classical.choice, Quot.sound, propext |
| [`higher_characteristic_root`](MathBooks/Equations.lean#L314) | Classical.choice, Quot.sound, propext |
| [`exponential_forcing`](MathBooks/Equations.lean#L334) | Classical.choice, Quot.sound, propext |

### [5. Series without a convergence assumption](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=5)

| Lean result | Axioms |
| --- | --- |
| [`formal_derivative_coeff`](MathBooks/Equations.lean#L370) | Classical.choice, Quot.sound, propext |
| [`formal_second_derivative_coeff`](MathBooks/Equations.lean#L374) | Classical.choice, Quot.sound, propext |
| [`harmonic_series_iff`](MathBooks/Equations.lean#L393) | Classical.choice, Quot.sound, propext |

### [6. A transform on the half-line](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=6)

| Lean result | Axioms |
| --- | --- |
| [`laplace_add`](MathBooks/Equations.lean#L426) | Classical.choice, Quot.sound, propext |
| [`laplace_frequency_shift`](MathBooks/Equations.lean#L439) | Classical.choice, Quot.sound, propext |
| [`laplace_one`](MathBooks/Equations.lean#L459) | Classical.choice, Quot.sound, propext |
| [`laplace_exponential`](MathBooks/Equations.lean#L462) | Classical.choice, Quot.sound, propext |

### [7. Systems and eigenvectors](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=7)

| Lean result | Axioms |
| --- | --- |
| [`system_superposition`](MathBooks/Equations.lean#L491) | Classical.choice, Quot.sound, propext |
| [`difference_of_solutions`](MathBooks/Equations.lean#L501) | Classical.choice, Quot.sound, propext |
| [`real_eigenmode`](MathBooks/Equations.lean#L520) | Classical.choice, Quot.sound, propext |

### [8. One step or a thousand](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=8)

| Lean result | Axioms |
| --- | --- |
| [`euler_linear_iterates`](MathBooks/Equations.lean#L566) | Classical.choice, Quot.sound, propext |
| [`backward_euler_linear`](MathBooks/Equations.lean#L576) | Classical.choice, Quot.sound, propext |
| [`heun_linear`](MathBooks/Equations.lean#L583) | Classical.choice, Quot.sound, propext |
| [`euler_stability_interval`](MathBooks/Equations.lean#L599) | Classical.choice, Quot.sound, propext |
| [`alternating_steps`](MathBooks/Equations.lean#L616) | Classical.choice, Quot.sound, propext |

### [9. Energy estimates and nonlinear motion](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=9)

| Lean result | Axioms |
| --- | --- |
| [`lyapunov_nonincrease`](MathBooks/Equations.lean#L636) | Classical.choice, Quot.sound, propext |
| [`lyapunov_quadratic_bound`](MathBooks/Equations.lean#L641) | Classical.choice, Quot.sound, propext |
| [`pendulum_energy_derivative`](MathBooks/Equations.lean#L656) | Classical.choice, Quot.sound, propext |
| [`radial_identity`](MathBooks/Equations.lean#L677) | Classical.choice, Quot.sound, propext |
| [`unit_circle_trajectory`](MathBooks/Equations.lean#L681) | Classical.choice, Quot.sound, propext |

### [10. The heat equation on a wire](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=10)

| Lean result | Axioms |
| --- | --- |
| [`sine_mode_endpoints`](MathBooks/Equations.lean#L716) | Classical.choice, Quot.sound, propext |
| [`sine_derivatives`](MathBooks/Equations.lean#L720) | Classical.choice, Quot.sound, propext |
| [`heat_separated_sine`](MathBooks/Equations.lean#L740) | Classical.choice, Quot.sound, propext |
| [`heat_dirichlet_mode`](MathBooks/Equations.lean#L778) | Classical.choice, Quot.sound, propext |

### [11. Flux and orthogonality](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=11)

| Lean result | Axioms |
| --- | --- |
| [`robin_boundary_pairing`](MathBooks/Equations.lean#L813) | Classical.choice, Quot.sound, propext |
| [`lagrange_identity`](MathBooks/Equations.lean#L831) | Classical.choice, Quot.sound, propext |
| [`weighted_eigenfunctions_orthogonal`](MathBooks/Equations.lean#L855) | Classical.choice, Quot.sound, propext |
| [`robin_eigenfunctions_orthogonal`](MathBooks/Equations.lean#L884) | Classical.choice, Quot.sound, propext |

### [12. What a direction field predicts](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=12)

| Lean result | Axioms |
| --- | --- |
| [`subtract_center`](MathBooks/Equations.lean#L917) | Classical.choice, Quot.sound, propext |
| [`shift_condition`](MathBooks/Equations.lean#L924) | Classical.choice, Quot.sound, propext |
| [`track_ivp`](MathBooks/Equations.lean#L937) | Classical.choice, Quot.sound, propext |
| [`every_track`](MathBooks/Equations.lean#L947) | Classical.choice, Quot.sound, propext |
| [`reverse_signs`](MathBooks/Equations.lean#L954) | Classical.choice, Quot.sound, propext |
| [`track_sides`](MathBooks/Equations.lean#L970) | Classical.choice, Quot.sound, propext |
| [`attraction`](MathBooks/Equations.lean#L983) | Classical.choice, Quot.sound, propext |
| [`repulsion_above`](MathBooks/Equations.lean#L992) | Classical.choice, Quot.sound, propext |
| [`repulsion_below`](MathBooks/Equations.lean#L998) | Classical.choice, Quot.sound, propext |
| [`four_fields`](MathBooks/Equations.lean#L1020) | Classical.choice, Quot.sound, propext |
| [`inward_field`](MathBooks/Equations.lean#L1025) | Classical.choice, Quot.sound, propext |
| [`outward_field`](MathBooks/Equations.lean#L1032) | Classical.choice, Quot.sound, propext |
| [`prescribed_attractor`](MathBooks/Equations.lean#L1057) | Classical.choice, Quot.sound, propext |
| [`prescribed_repeller`](MathBooks/Equations.lean#L1062) | Classical.choice, Quot.sound, propext |

### [13. Inferring times from observations](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=13)

| Lean result | Axioms |
| --- | --- |
| [`population_law`](MathBooks/Equations.lean#L1085) | Classical.choice, Quot.sound, propext |
| [`extinction_iff`](MathBooks/Equations.lean#L1092) | Classical.choice, Quot.sound, propext |
| [`extinction_positive`](MathBooks/Equations.lean#L1108) | Classical.choice, Quot.sound, propext |
| [`extinction_850`](MathBooks/Equations.lean#L1112) | Classical.choice, Quot.sound, propext |
| [`twelve_month_start`](MathBooks/Equations.lean#L1117) | Classical.choice, Quot.sound, propext |
| [`half_contrast`](MathBooks/Equations.lean#L1138) | Classical.choice, Quot.sound, propext |
| [`sample_model`](MathBooks/Equations.lean#L1164) | Classical.choice, Quot.sound, propext |
| [`observed_rate`](MathBooks/Equations.lean#L1170) | Classical.choice, Quot.sound, propext |
| [`sample_half_life`](MathBooks/Equations.lean#L1182) | Classical.choice, Quot.sound, propext |
| [`cooling`](MathBooks/Equations.lean#L1205) | Classical.choice, Quot.sound, propext |
| [`cooling_half`](MathBooks/Equations.lean#L1212) | Classical.choice, Quot.sound, propext |

### [14. Checking proposed solutions](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=14)

| Lean result | Axioms |
| --- | --- |
| [`exp_free`](MathBooks/Equations.lean#L1238) | Classical.choice, Quot.sound, propext |
| [`cosh_free`](MathBooks/Equations.lean#L1243) | Classical.choice, Quot.sound, propext |
| [`two_free_rates`](MathBooks/Equations.lean#L1248) | Classical.choice, Quot.sound, propext |
| [`polynomial_check`](MathBooks/Equations.lean#L1254) | Classical.choice, Quot.sound, propext |
| [`fourth_chain`](MathBooks/Equations.lean#L1272) | Classical.choice, Quot.sound, propext |
| [`logarithmic_pair`](MathBooks/Equations.lean#L1298) | Classical.choice, Quot.sound, propext |
| [`gauss_derivative`](MathBooks/Equations.lean#L1334) | Classical.choice, Quot.sound, propext |
| [`forced_gaussian`](MathBooks/Equations.lean#L1341) | Classical.choice, Quot.sound, propext |

### [15. Finding every admissible rate](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=15)

| Lean result | Axioms |
| --- | --- |
| [`first_rate`](MathBooks/Equations.lean#L1369) | Classical.choice, Quot.sound, propext |
| [`second_rates`](MathBooks/Equations.lean#L1380) | Classical.choice, Quot.sound, propext |
| [`third_rates`](MathBooks/Equations.lean#L1393) | Classical.choice, Quot.sound, propext |
| [`power_derivatives`](MathBooks/Equations.lean#L1418) | Classical.choice, Quot.sound, propext |
| [`euler_factor`](MathBooks/Equations.lean#L1425) | Classical.choice, Quot.sound, propext |
| [`euler_criterion`](MathBooks/Equations.lean#L1431) | Classical.choice, Quot.sound, propext |
| [`falling_powers`](MathBooks/Equations.lean#L1453) | Classical.choice, Quot.sound, propext |
| [`rising_powers`](MathBooks/Equations.lean#L1458) | Classical.choice, Quot.sound, propext |

### [16. Heat, waves and mechanical balance](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=16)

| Lean result | Axioms |
| --- | --- |
| [`heat_trials`](MathBooks/Equations.lean#L1477) | Classical.choice, Quot.sound, propext |
| [`affine_sine_second`](MathBooks/Equations.lean#L1503) | Classical.choice, Quot.sound, propext |
| [`standing_wave`](MathBooks/Equations.lean#L1512) | Classical.choice, Quot.sound, propext |
| [`moving_wave`](MathBooks/Equations.lean#L1522) | Classical.choice, Quot.sound, propext |
| [`tangent_force`](MathBooks/Equations.lean#L1560) | Classical.choice, Quot.sound, propext |
| [`tangential_balance`](MathBooks/Equations.lean#L1564) | Classical.choice, Quot.sound, propext |
| [`angular_momentum`](MathBooks/Equations.lean#L1569) | Classical.choice, Quot.sound, propext |
| [`moment_balance`](MathBooks/Equations.lean#L1572) | Classical.choice, Quot.sound, propext |
| [`mechanical_energy`](MathBooks/Equations.lean#L1577) | Classical.choice, Quot.sound, propext |
| [`energy_test`](MathBooks/Equations.lean#L1586) | Classical.choice, Quot.sound, propext |
| [`resting_counterexample`](MathBooks/Equations.lean#L1593) | Classical.choice, Quot.sound, propext |

## Differential Geometry of Curves and Surfaces

Source digest · `ad67182575c24ed278018ef3e252de46990766e042735abef2976f0538aeaf06`

### [1. Speed and bending](https://aitobit.github.io/math-books/MathBooks/Curves/?chapter=1)

| Lean result | Axioms |
| --- | --- |
| [`constant_norm_iff`](MathBooks/Curves.lean#L74) | Classical.choice, Quot.sound, propext |
| [`acceleration_orthogonal`](MathBooks/Curves.lean#L97) | Classical.choice, Quot.sound, propext |
| [`fixed_height`](MathBooks/Curves.lean#L111) | Classical.choice, Quot.sound, propext |
| [`positive_radius`](MathBooks/Curves.lean#L129) | Classical.choice, Quot.sound, propext |
| [`zero_acceleration`](MathBooks/Curves.lean#L156) | Classical.choice, Quot.sound, propext |

### [2. Measuring a surface patch](https://aitobit.github.io/math-books/MathBooks/Curves/?chapter=2)

| Lean result | Axioms |
| --- | --- |
| [`metric_value`](MathBooks/Curves.lean#L185) | Classical.choice, Quot.sound, propext |
| [`gram_cross`](MathBooks/Curves.lean#L203) | Classical.choice, Quot.sound, propext |
| [`regular_iff_positive`](MathBooks/Curves.lean#L218) | Classical.choice, Quot.sound, propext |
| [`graph_gram`](MathBooks/Curves.lean#L240) | Classical.choice, Quot.sound, propext |
| [`graph_regular`](MathBooks/Curves.lean#L258) | Classical.choice, Quot.sound, propext |

### [3. Reading curvature from the normal](https://aitobit.github.io/math-books/MathBooks/Curves/?chapter=3)

| Lean result | Axioms |
| --- | --- |
| [`normal_tangent`](MathBooks/Curves.lean#L280) | Classical.choice, Quot.sound, propext |
| [`normal_pairing`](MathBooks/Curves.lean#L296) | Classical.choice, Quot.sound, propext |
| [`acceleration_pairing`](MathBooks/Curves.lean#L314) | Classical.choice, Quot.sound, propext |
| [`bending_bounds`](MathBooks/Curves.lean#L340) | Classical.choice, Quot.sound, propext |
| [`perpendicular_sum`](MathBooks/Curves.lean#L367) | Classical.choice, Quot.sound, propext |

### [4. Geometry measured within the surface](https://aitobit.github.io/math-books/MathBooks/Curves/?chapter=4)

| Lean result | Axioms |
| --- | --- |
| [`lengths_and_angles`](MathBooks/Curves.lean#L396) | Classical.choice, Quot.sound, propext |
| [`tangent_product_rule`](MathBooks/Curves.lean#L419) | Classical.choice, Quot.sound, propext |
| [`parallel_pairing`](MathBooks/Curves.lean#L434) | Classical.choice, Quot.sound, propext |
| [`two_components_zero`](MathBooks/Curves.lean#L453) | Classical.choice, Quot.sound, propext |
| [`straight_geodesic`](MathBooks/Curves.lean#L475) | Classical.choice, Quot.sound, propext |

### [5. Focusing in the scalar Jacobi equation](https://aitobit.github.io/math-books/MathBooks/Curves/?chapter=5)

| Lean result | Axioms |
| --- | --- |
| [`wronskian_constant`](MathBooks/Curves.lean#L506) | Classical.choice, Quot.sound, propext |
| [`flat_model`](MathBooks/Curves.lean#L526) | Classical.choice, Quot.sound, propext |
| [`spherical_derivative`](MathBooks/Curves.lean#L540) | Classical.choice, Quot.sound, propext |
| [`spherical_model`](MathBooks/Curves.lean#L555) | Classical.choice, Quot.sound, propext |
| [`spherical_first_zero`](MathBooks/Curves.lean#L584) | Classical.choice, Quot.sound, propext |
| [`hyperbolic_model`](MathBooks/Curves.lean#L612) | Classical.choice, Quot.sound, propext |

### [6. A point on a rolling rim](https://aitobit.github.io/math-books/MathBooks/Curves/?chapter=6)

| Lean result | Axioms |
| --- | --- |
| [`hasDerivAt_arcLength`](MathBooks/Curves.lean#L663) | Classical.choice, Quot.sound, propext |
| [`unit_speed_length`](MathBooks/Curves.lean#L668) | Classical.choice, Quot.sound, propext |
| [`closest_point_orthogonal`](MathBooks/Curves.lean#L684) | Classical.choice, Quot.sound, propext |
| [`clockwise_unit_circle`](MathBooks/Curves.lean#L705) | Classical.choice, Quot.sound, propext |
| [`clockwise_circle_trace`](MathBooks/Curves.lean#L710) | Classical.choice, Quot.sound, propext |
| [`clockwise_orientation`](MathBooks/Curves.lean#L735) | Classical.choice, Quot.sound, propext |
| [`cycloid_velocity`](MathBooks/Curves.lean#L757) | Classical.choice, Quot.sound, propext |
| [`cycloid_singular_iff`](MathBooks/Curves.lean#L763) | Classical.choice, Quot.sound, propext |
| [`cycloid_speed`](MathBooks/Curves.lean#L786) | Classical.choice, Quot.sound, propext |
| [`cycloid_length_one_turn`](MathBooks/Curves.lean#L797) | Classical.choice, Quot.sound, propext |
| [`closest_point_exists`](MathBooks/Curves.lean#L827) | Classical.choice, Quot.sound, propext |
| [`one_sided_escape_counterexample`](MathBooks/Curves.lean#L836) | Classical.choice, Quot.sound, propext |

### [7. A normal vector with a chosen sign](https://aitobit.github.io/math-books/MathBooks/Curves/?chapter=7)

| Lean result | Axioms |
| --- | --- |
| [`scalar_triple_product`](MathBooks/Curves.lean#L869) | Classical.choice, Quot.sound, propext |
| [`reverse_cross`](MathBooks/Curves.lean#L873) | Classical.choice, Quot.sound, propext |
| [`combine_cross`](MathBooks/Curves.lean#L876) | Classical.choice, Quot.sound, propext |
| [`cross_perpendicular`](MathBooks/Curves.lean#L881) | Classical.choice, Quot.sound, propext |
| [`regular_columns_iff_cross_ne_zero`](MathBooks/Curves.lean#L885) | Classical.choice, Quot.sound, propext |
| [`paired_cross`](MathBooks/Curves.lean#L902) | Classical.choice, Quot.sound, propext |
| [`iterated_cross`](MathBooks/Curves.lean#L906) | Classical.choice, Quot.sound, propext |
| [`exercise_plane_basis_orientation`](MathBooks/Curves.lean#L921) | Classical.choice, Quot.sound, propext |
| [`exercise_space_basis_orientation`](MathBooks/Curves.lean#L925) | Classical.choice, Quot.sound, propext |
| [`plane_normal`](MathBooks/Curves.lean#L944) | Classical.choice, Quot.sound, propext |
| [`plane_distance`](MathBooks/Curves.lean#L954) | Classical.choice, Quot.sound, propext |
| [`plane_intersection_param`](MathBooks/Curves.lean#L989) | Classical.choice, Quot.sound, propext |
| [`intersection_exact`](MathBooks/Curves.lean#L994) | Classical.choice, Quot.sound, propext |
| [`line_plane_parallel`](MathBooks/Curves.lean#L1034) | Classical.choice, Quot.sound, propext |

### [8. When a defining equation hides a smooth surface](https://aitobit.github.io/math-books/MathBooks/Curves/?chapter=8)

| Lean result | Axioms |
| --- | --- |
| [`graph_derivative`](MathBooks/Curves.lean#L1087) | Classical.choice, Quot.sound, propext |
| [`tangent_graph_equation`](MathBooks/Curves.lean#L1106) | Classical.choice, Quot.sound, propext |
| [`level_tangent_in_kernel`](MathBooks/Curves.lean#L1125) | Classical.choice, Quot.sound, propext |
| [`squared_height_zero`](MathBooks/Curves.lean#L1148) | Classical.choice, Quot.sound, propext |
| [`squared_height_derivative_zero`](MathBooks/Curves.lean#L1151) | Classical.choice, Quot.sound, propext |
| [`critical_height`](MathBooks/Curves.lean#L1157) | Classical.choice, Quot.sound, propext |
| [`flat_chart`](MathBooks/Curves.lean#L1162) | Classical.choice, Quot.sound, propext |
| [`flat_smooth`](MathBooks/Curves.lean#L1168) | Classical.choice, Quot.sound, propext |
| [`paraboloid_smooth`](MathBooks/Curves.lean#L1183) | Classical.choice, Quot.sound, propext |
| [`squared_distance_differential`](MathBooks/Curves.lean#L1210) | Classical.choice, Quot.sound, propext |
| [`squared_distance_derivative`](MathBooks/Curves.lean#L1216) | Classical.choice, Quot.sound, propext |

### [9. Area and the spherical grid](https://aitobit.github.io/math-books/MathBooks/Curves/?chapter=9)

| Lean result | Axioms |
| --- | --- |
| [`regular_differential_iff`](MathBooks/Curves.lean#L1245) | Classical.choice, Quot.sound, propext |
| [`graph_area_density`](MathBooks/Curves.lean#L1266) | Classical.choice, Quot.sound, propext |
| [`graph_area_integral`](MathBooks/Curves.lean#L1270) | Classical.choice, Quot.sound, propext |
| [`antipodal_preserves_sphere`](MathBooks/Curves.lean#L1287) | Classical.choice, Quot.sound, propext |
| [`antipodal_involution`](MathBooks/Curves.lean#L1290) | Classical.choice, Quot.sound, propext |
| [`antipodal_smooth`](MathBooks/Curves.lean#L1293) | Classical.choice, Quot.sound, propext |
| [`sphere_partial_u`](MathBooks/Curves.lean#L1325) | Classical.choice, Quot.sound, propext |
| [`sphere_partial_v`](MathBooks/Curves.lean#L1333) | Classical.choice, Quot.sound, propext |
| [`sphere_metric`](MathBooks/Curves.lean#L1341) | Classical.choice, Quot.sound, propext |
| [`sphere_velocity`](MathBooks/Curves.lean#L1364) | Classical.choice, Quot.sound, propext |
| [`sphere_rank_area`](MathBooks/Curves.lean#L1374) | Classical.choice, Quot.sound, propext |

### [10. Four quadrics and a polar plane](https://aitobit.github.io/math-books/MathBooks/Curves/?chapter=10)

| Lean result | Axioms |
| --- | --- |
| [`profile_metric`](MathBooks/Curves.lean#L1426) | Classical.choice, Quot.sound, propext |
| [`ellipsoid_metric`](MathBooks/Curves.lean#L1463) | Classical.choice, Quot.sound, propext |
| [`elliptic_paraboloid_metric`](MathBooks/Curves.lean#L1473) | Classical.choice, Quot.sound, propext |
| [`hyperbolic_paraboloid_metric`](MathBooks/Curves.lean#L1482) | Classical.choice, Quot.sound, propext |
| [`hyperboloid_metric`](MathBooks/Curves.lean#L1491) | Classical.choice, Quot.sound, propext |
| [`polar_metric`](MathBooks/Curves.lean#L1514) | Classical.choice, Quot.sound, propext |

### [11. Two measurements of curvature](https://aitobit.github.io/math-books/MathBooks/Curves/?chapter=11)

| Lean result | Axioms |
| --- | --- |
| [`metric_mul_shape`](MathBooks/Curves.lean#L1564) | Classical.choice, Quot.sound, propext |
| [`shape_determinant`](MathBooks/Curves.lean#L1571) | Classical.choice, Quot.sound, propext |
| [`shape_trace`](MathBooks/Curves.lean#L1578) | Classical.choice, Quot.sound, propext |
| [`gaussian_orientation_reversal`](MathBooks/Curves.lean#L1597) | Classical.choice, Quot.sound, propext |
| [`mean_orientation_reversal`](MathBooks/Curves.lean#L1602) | Classical.choice, Quot.sound, propext |
| [`isothermal_mean`](MathBooks/Curves.lean#L1607) | Classical.choice, Quot.sound, propext |
| [`saddle_slopes`](MathBooks/Curves.lean#L1627) | Classical.choice, Quot.sound, propext |
| [`saddle_origin_curvatures`](MathBooks/Curves.lean#L1636) | Classical.choice, Quot.sound, propext |
| [`mean_angular_average_shifted`](MathBooks/Curves.lean#L1657) | Classical.choice, Quot.sound, propext |
| [`minimal_asymptotic_directions`](MathBooks/Curves.lean#L1671) | Classical.choice, Quot.sound, propext |

### [12. The plane in moving coordinates](https://aitobit.github.io/math-books/MathBooks/Curves/?chapter=12)

| Lean result | Axioms |
| --- | --- |
| [`christoffel_metric_system`](MathBooks/Curves.lean#L1720) | Classical.choice, Quot.sound, propext |
| [`christoffel_unique`](MathBooks/Curves.lean#L1726) | Classical.choice, Quot.sound, propext |
| [`isothermal_christoffel`](MathBooks/Curves.lean#L1745) | Classical.choice, Quot.sound, propext |
| [`cartesian_christoffel`](MathBooks/Curves.lean#L1765) | Classical.choice, Quot.sound, propext |
| [`polar_christoffel`](MathBooks/Curves.lean#L1768) | Classical.choice, Quot.sound, propext |
| [`warped_curvature_formula`](MathBooks/Curves.lean#L1799) | Classical.choice, Quot.sound, propext |
| [`cartesian_plane_flat`](MathBooks/Curves.lean#L1805) | Classical.choice, Quot.sound, propext |
| [`polar_plane_flat`](MathBooks/Curves.lean#L1808) | Classical.choice, Quot.sound, propext |
| [`sphere_warped_curvature`](MathBooks/Curves.lean#L1811) | Classical.choice, Quot.sound, propext |
| [`polar_geodesic_equations`](MathBooks/Curves.lean#L1830) | Classical.choice, Quot.sound, propext |

### [13. Turning every kernel vector into a velocity](https://aitobit.github.io/math-books/MathBooks/Curves/?chapter=13)

| Lean result | Axioms |
| --- | --- |
| [`level_chart_preserves_value`](MathBooks/Curves.lean#L1887) | Classical.choice, Quot.sound, propext |
| [`level_chart_recovers_nearby_points`](MathBooks/Curves.lean#L1896) | Classical.choice, Quot.sound, propext |
| [`regular_level_velocities`](MathBooks/Curves.lean#L1923) | Classical.choice, Quot.sound, propext |
| [`waist_plane`](MathBooks/Curves.lean#L1962) | Classical.choice, Quot.sound, propext |
| [`waist_strict_derivative`](MathBooks/Curves.lean#L1974) | Classical.choice, Quot.sound, propext |
| [`waist_tangent`](MathBooks/Curves.lean#L1980) | Classical.choice, Quot.sound, propext |

## Fourier Analysis

Source digest · `83ed75b9a5f48bf62f99ad05b00a961e3b1f6b140a2ba126b57011ddebc6689c`

### [1. Waves and reflection](https://aitobit.github.io/math-books/MathBooks/Fourier/?chapter=1)

| Lean result | Axioms |
| --- | --- |
| [`initial_displacement`](MathBooks/Fourier.lean#L83) | Classical.choice, Quot.sound, propext |
| [`odd_periodic_reflection`](MathBooks/Fourier.lean#L94) | Classical.choice, Quot.sound, propext |
| [`even_periodic_reflection`](MathBooks/Fourier.lean#L108) | Classical.choice, Quot.sound, propext |
| [`fixed_endpoints`](MathBooks/Fourier.lean#L122) | Classical.choice, Quot.sound, propext |
| [`traveling_time_derivative`](MathBooks/Fourier.lean#L140) | Classical.choice, Quot.sound, propext |
| [`traveling_space_derivative`](MathBooks/Fourier.lean#L156) | Classical.choice, Quot.sound, propext |
| [`traveling_wave_equation`](MathBooks/Fourier.lean#L177) | Classical.choice, Quot.sound, propext |

### [2. Periodic signals and kernels](https://aitobit.github.io/math-books/MathBooks/Fourier/?chapter=2)

| Lean result | Axioms |
| --- | --- |
| [`finite_partial_sum_convolution`](MathBooks/Fourier.lean#L228) | Classical.choice, Quot.sound, propext |
| [`dirichlet_geometric_form`](MathBooks/Fourier.lean#L271) | Classical.choice, Quot.sound, propext |
| [`dirichlet_value_at_one`](MathBooks/Fourier.lean#L283) | Classical.choice, Quot.sound, propext |
| [`fejer_closed_nonnegative`](MathBooks/Fourier.lean#L306) | Classical.choice, Quot.sound, propext |
| [`fejer_closed_bound`](MathBooks/Fourier.lean#L321) | Classical.choice, Quot.sound, propext |

### [3. Reconstruction in mean square](https://aitobit.github.io/math-books/MathBooks/Fourier/?chapter=3)

| Lean result | Axioms |
| --- | --- |
| [`frequencies_cofinal`](MathBooks/Fourier.lean#L366) | Classical.choice, Quot.sound, propext |
| [`inner_fourier`](MathBooks/Fourier.lean#L382) | Classical.choice, Quot.sound, propext |
| [`bessel`](MathBooks/Fourier.lean#L396) | Classical.choice, Quot.sound, propext |
| [`partialSum_tendsto`](MathBooks/Fourier.lean#L411) | Classical.choice, Quot.sound, propext |
| [`mean_square_error_tendsto_zero`](MathBooks/Fourier.lean#L426) | Classical.choice, Quot.sound, propext |
| [`parseval`](MathBooks/Fourier.lean#L443) | Classical.choice, Quot.sound, propext |

### [4. Irrational rotations](https://aitobit.github.io/math-books/MathBooks/Fourier/?chapter=4)

| Lean result | Axioms |
| --- | --- |
| [`norm_phase`](MathBooks/Fourier.lean#L473) | Classical.choice, Quot.sound, propext |
| [`phase_ne_one`](MathBooks/Fourier.lean#L487) | Classical.choice, Quot.sound, propext |
| [`geometric_average_tendsto_zero`](MathBooks/Fourier.lean#L508) | Classical.choice, Quot.sound, propext |
| [`irrational_rotation_mode_average`](MathBooks/Fourier.lean#L530) | Classical.choice, Quot.sound, propext |

### [5. From a line to a circle](https://aitobit.github.io/math-books/MathBooks/Fourier/?chapter=5)

| Lean result | Axioms |
| --- | --- |
| [`transform_formula`](MathBooks/Fourier.lean#L562) | Classical.choice, Quot.sound, propext |
| [`derivative_transform`](MathBooks/Fourier.lean#L577) | Classical.choice, Quot.sound, propext |
| [`gaussian_fixed`](MathBooks/Fourier.lean#L593) | Classical.choice, Quot.sound, propext |
| [`poisson_periodization`](MathBooks/Fourier.lean#L617) | Classical.choice, Quot.sound, propext |
| [`poisson_summation`](MathBooks/Fourier.lean#L633) | Classical.choice, Quot.sound, propext |

### [6. Directions and rotations](https://aitobit.github.io/math-books/MathBooks/Fourier/?chapter=6)

| Lean result | Axioms |
| --- | --- |
| [`euclidean_formula`](MathBooks/Fourier.lean#L667) | Classical.choice, Quot.sound, propext |
| [`modulation`](MathBooks/Fourier.lean#L680) | Classical.choice, Quot.sound, propext |
| [`transform_isometry`](MathBooks/Fourier.lean#L704) | Classical.choice, Quot.sound, propext |
| [`transform_preserves_orthogonal_invariance`](MathBooks/Fourier.lean#L719) | Classical.choice, Quot.sound, propext |

### [7. A finite record](https://aitobit.github.io/math-books/MathBooks/Fourier/?chapter=7)

| Lean result | Axioms |
| --- | --- |
| [`dc_coefficient`](MathBooks/Fourier.lean#L758) | Classical.choice, Quot.sound, propext |
| [`superpose`](MathBooks/Fourier.lean#L773) | Classical.choice, Quot.sound, propext |
| [`cyclic_inversion`](MathBooks/Fourier.lean#L788) | Classical.choice, Quot.sound, propext |
| [`same_record`](MathBooks/Fourier.lean#L806) | Classical.choice, Quot.sound, propext |

### [8. Characters and arithmetic progressions](https://aitobit.github.io/math-books/MathBooks/Fourier/?chapter=8)

| Lean result | Axioms |
| --- | --- |
| [`nontrivial_character_sum`](MathBooks/Fourier.lean#L847) | Classical.choice, Quot.sound, propext |
| [`character_orthogonality`](MathBooks/Fourier.lean#L863) | Classical.choice, Quot.sound, propext |
| [`dirichlet_primes`](MathBooks/Fourier.lean#L877) | Classical.choice, Quot.sound, propext |
| [`prime_above_in_progression`](MathBooks/Fourier.lean#L892) | Classical.choice, Quot.sound, propext |
| [`successive_classes`](MathBooks/Fourier.lean#L909) | Classical.choice, Quot.sound, propext |

### [9. Complex amplitudes and phase](https://aitobit.github.io/math-books/MathBooks/Fourier/?chapter=9)

| Lean result | Axioms |
| --- | --- |
| [`modulus_distance`](MathBooks/Fourier.lean#L948) | Classical.choice, Quot.sound, propext |
| [`modulus_zero`](MathBooks/Fourier.lean#L952) | Classical.choice, Quot.sound, propext |
| [`modulus_dilation`](MathBooks/Fourier.lean#L954) | Classical.choice, Quot.sound, propext |
| [`modulus_product_sum`](MathBooks/Fourier.lean#L957) | Classical.choice, Quot.sound, propext |
| [`modulus_reciprocal`](MathBooks/Fourier.lean#L961) | Classical.choice, Quot.sound, propext |
| [`conjugate_reflects`](MathBooks/Fourier.lean#L978) | Classical.choice, Quot.sound, propext |
| [`conjugate_product`](MathBooks/Fourier.lean#L981) | Classical.choice, Quot.sound, propext |
| [`unit_circle_inverse`](MathBooks/Fourier.lean#L984) | Classical.choice, Quot.sound, propext |
| [`complex_limit_unique`](MathBooks/Fourier.lean#L1011) | Classical.choice, Quot.sound, propext |
| [`complex_cauchy`](MathBooks/Fourier.lean#L1015) | Classical.choice, Quot.sound, propext |
| [`complex_series_comparison`](MathBooks/Fourier.lean#L1022) | Classical.choice, Quot.sound, propext |
| [`amplitude_phase`](MathBooks/Fourier.lean#L1041) | Classical.choice, Quot.sound, propext |

### [10. The price of changing a coefficient](https://aitobit.github.io/math-books/MathBooks/Fourier/?chapter=10)

| Lean result | Axioms |
| --- | --- |
| [`uniform_fourier_of_summable`](MathBooks/Fourier.lean#L1081) | Classical.choice, Quot.sound, propext |
| [`continuous_zero_of_coefficients_zero`](MathBooks/Fourier.lean#L1095) | Classical.choice, Quot.sound, propext |
| [`best_approximation_identity`](MathBooks/Fourier.lean#L1121) | Classical.choice, Quot.sound, propext |
| [`best_approximation`](MathBooks/Fourier.lean#L1157) | Classical.choice, Quot.sound, propext |
| [`best_approximation_eq_iff`](MathBooks/Fourier.lean#L1165) | Classical.choice, Quot.sound, propext |
| [`fourierCoeff_tendsto_zero`](MathBooks/Fourier.lean#L1196) | Classical.choice, Quot.sound, propext |
| [`mixed_parseval`](MathBooks/Fourier.lean#L1219) | Classical.choice, Quot.sound, propext |
| [`square_complete`](MathBooks/Fourier.lean#L1247) | Classical.choice, Quot.sound, propext |

### [11. Rapid decay and the inverse transform](https://aitobit.github.io/math-books/MathBooks/Fourier/?chapter=11)

| Lean result | Axioms |
| --- | --- |
| [`schwartz_image`](MathBooks/Fourier.lean#L1272) | Classical.choice, Quot.sound, propext |
| [`transform_transfer`](MathBooks/Fourier.lean#L1289) | Classical.choice, Quot.sound, propext |
| [`schwartz_inversion`](MathBooks/Fourier.lean#L1309) | Classical.choice, Quot.sound, propext |
| [`schwartz_bijection`](MathBooks/Fourier.lean#L1330) | Classical.choice, Quot.sound, propext |
| [`schwartz_energy`](MathBooks/Fourier.lean#L1334) | Classical.choice, Quot.sound, propext |

### [12. Frequencies on a finite abelian group](https://aitobit.github.io/math-books/MathBooks/Fourier/?chapter=12)

| Lean result | Axioms |
| --- | --- |
| [`additive_character_sum`](MathBooks/Fourier.lean#L1372) | Classical.choice, Quot.sound, propext |
| [`additive_orthogonality`](MathBooks/Fourier.lean#L1393) | Classical.choice, Quot.sound, propext |
| [`characters_basis`](MathBooks/Fourier.lean#L1399) | Classical.choice, Quot.sound, propext |
| [`character_kernel`](MathBooks/Fourier.lean#L1416) | Classical.choice, Quot.sound, propext |
| [`abelian_inversion`](MathBooks/Fourier.lean#L1429) | Classical.choice, Quot.sound, propext |
| [`abelian_parseval`](MathBooks/Fourier.lean#L1459) | Classical.choice, Quot.sound, propext |
| [`abelian_plancherel`](MathBooks/Fourier.lean#L1478) | Classical.choice, Quot.sound, propext |
| [`coefficient_convolution`](MathBooks/Fourier.lean#L1507) | Classical.choice, Quot.sound, propext |
| [`character_kernel_mass`](MathBooks/Fourier.lean#L1529) | Classical.choice, Quot.sound, propext |
| [`delta_convolution`](MathBooks/Fourier.lean#L1535) | Classical.choice, Quot.sound, propext |
| [`synthesis_as_convolution`](MathBooks/Fourier.lean#L1547) | Classical.choice, Quot.sound, propext |
| [`cyclicDual_apply`](MathBooks/Fourier.lean#L1571) | Classical.choice, Quot.sound, propext |
| [`cyclic_character_unique`](MathBooks/Fourier.lean#L1574) | Classical.choice, Quot.sound, propext |
| [`cyclicCoeff_eq_coefficient`](MathBooks/Fourier.lean#L1589) | Classical.choice, Quot.sound, propext |
| [`cyclic_plancherel`](MathBooks/Fourier.lean#L1597) | Classical.choice, Quot.sound, propext |
| [`cyclic_iff_zmod`](MathBooks/Fourier.lean#L1623) | Classical.choice, Quot.sound, propext |

### [13. The overtones of a plucked string](https://aitobit.github.io/math-books/MathBooks/Fourier/?chapter=13)

| Lean result | Axioms |
| --- | --- |
| [`tent_join`](MathBooks/Fourier.lean#L1661) | Classical.choice, Quot.sound, propext |
| [`tent_continuous`](MathBooks/Fourier.lean#L1668) | Classical.choice, Quot.sound, propext |
| [`tent_values`](MathBooks/Fourier.lean#L1679) | Classical.choice, Quot.sound, propext |
| [`affine_sine_integral`](MathBooks/Fourier.lean#L1699) | Classical.choice, Quot.sound, propext |
| [`tent_spectrum`](MathBooks/Fourier.lean#L1740) | Classical.choice, Quot.sound, propext |
| [`missing_mode_iff`](MathBooks/Fourier.lean#L1771) | Classical.choice, Quot.sound, propext |
| [`missing_multiples`](MathBooks/Fourier.lean#L1790) | Classical.choice, Quot.sound, propext |
| [`even_suppression`](MathBooks/Fourier.lean#L1801) | Classical.choice, Quot.sound, propext |
| [`thirds_suppression`](MathBooks/Fourier.lean#L1814) | Classical.choice, Quot.sound, propext |
| [`initial_velocity`](MathBooks/Fourier.lean#L1846) | Classical.choice, Quot.sound, propext |

### [14. Euclidean waves and rotation of the data](https://aitobit.github.io/math-books/MathBooks/Fourier/?chapter=14)

| Lean result | Axioms |
| --- | --- |
| [`transform_radial`](MathBooks/Fourier.lean#L1888) | Classical.choice, Quot.sound, propext |
| [`euclidean_gaussian_fixed`](MathBooks/Fourier.lean#L1911) | Classical.choice, Quot.sound, propext |
| [`euclidean_schwartz_image`](MathBooks/Fourier.lean#L1935) | Classical.choice, Quot.sound, propext |
| [`euclidean_inversion`](MathBooks/Fourier.lean#L1956) | Classical.choice, Quot.sound, propext |
| [`euclidean_plancherel`](MathBooks/Fourier.lean#L1962) | Classical.choice, Quot.sound, propext |
| [`wave_mode_energy`](MathBooks/Fourier.lean#L1982) | Classical.choice, Quot.sound, propext |

### [15. Gaussian scale and a series identity](https://aitobit.github.io/math-books/MathBooks/Fourier/?chapter=15)

| Lean result | Axioms |
| --- | --- |
| [`gaussianKernel_pos`](MathBooks/Fourier.lean#L2018) | Classical.choice, Quot.sound, propext |
| [`gaussianKernel_mass`](MathBooks/Fourier.lean#L2022) | Classical.choice, Quot.sound, propext |
| [`gaussian_transform`](MathBooks/Fourier.lean#L2040) | Classical.choice, Quot.sound, propext |
| [`theta_transformation`](MathBooks/Fourier.lean#L2059) | Classical.choice, Quot.sound, propext |

## Numerical Analysis

Source digest · `1978c5102d42f2034ced204dcf6cf7e4d4a960e9466ea3bc65a57e8fd0405ddb`

### [1. Error budgets and scalar equations](https://aitobit.github.io/math-books/MathBooks/Numerical/?chapter=1)

| Lean result | Axioms |
| --- | --- |
| [`relative_error_interval`](MathBooks/Numerical.lean#L63) | Classical.choice, Quot.sound, propext |
| [`halfUnitBudget`](MathBooks/Numerical.lean#L77) | Classical.choice, Quot.sound, propext |
| [`midpoint_error_bound`](MathBooks/Numerical.lean#L94) | Classical.choice, Quot.sound, propext |
| [`bisect_preserves_bracket`](MathBooks/Numerical.lean#L121) | Classical.choice, Quot.sound, propext |
| [`bisect_contains_zero`](MathBooks/Numerical.lean#L151) | Classical.choice, Quot.sound, propext |
| [`newton_square_root_error`](MathBooks/Numerical.lean#L178) | Classical.choice, Quot.sound, propext |
| [`newton_double_root`](MathBooks/Numerical.lean#L200) | Classical.choice, Quot.sound, propext |

### [2. Interpolation, differences and quadrature](https://aitobit.github.io/math-books/MathBooks/Numerical/?chapter=2)

| Lean result | Axioms |
| --- | --- |
| [`neville_endpoints`](MathBooks/Numerical.lean#L228) | Classical.choice, Quot.sound, propext |
| [`lagrange_interpolates`](MathBooks/Numerical.lean#L260) | Classical.choice, Quot.sound, propext |
| [`centered_cubic_error`](MathBooks/Numerical.lean#L293) | Classical.choice, Quot.sound, propext |
| [`correctedCubic`](MathBooks/Numerical.lean#L310) | Classical.choice, Quot.sound, propext |
| [`richardson_fourth_order`](MathBooks/Numerical.lean#L336) | Classical.choice, Quot.sound, propext |
| [`romberg_one_panel`](MathBooks/Numerical.lean#L373) | Classical.choice, Quot.sound, propext |

### [3. Time steps and perturbations](https://aitobit.github.io/math-books/MathBooks/Numerical/?chapter=3)

| Lean result | Axioms |
| --- | --- |
| [`twoEulerSteps`](MathBooks/Numerical.lean#L404) | Classical.choice, Quot.sound, propext |
| [`correctedFirstStep`](MathBooks/Numerical.lean#L420) | Classical.choice, Quot.sound, propext |
| [`euler_step_perturbation`](MathBooks/Numerical.lean#L435) | Classical.choice, Quot.sound, propext |
| [`perturbation_iterated`](MathBooks/Numerical.lean#L455) | Classical.choice, Quot.sound, propext |
| [`heunFactor`](MathBooks/Numerical.lean#L478) | Classical.choice, Quot.sound, propext |
| [`rk4_linear_test`](MathBooks/Numerical.lean#L516) | Classical.choice, Quot.sound, propext |

### [4. Linear solves, iteration and fitting](https://aitobit.github.io/math-books/MathBooks/Numerical/?chapter=4)

| Lean result | Axioms |
| --- | --- |
| [`elimination_preserves_solutions`](MathBooks/Numerical.lean#L539) | None |
| [`eliminate_first_variable`](MathBooks/Numerical.lean#L560) | Classical.choice, Quot.sound, propext |
| [`smallSystem`](MathBooks/Numerical.lean#L582) | Classical.choice, Quot.sound, propext |
| [`residual_error_identity`](MathBooks/Numerical.lean#L609) | Classical.choice, Quot.sound, propext |
| [`row_sum_bound`](MathBooks/Numerical.lean#L625) | Classical.choice, Quot.sound, propext |
| [`residualBound`](MathBooks/Numerical.lean#L649) | Classical.choice, Quot.sound, propext |
| [`stationary_iteration_error`](MathBooks/Numerical.lean#L669) | Classical.choice, Quot.sound, propext |
| [`normal_equations_minimize`](MathBooks/Numerical.lean#L713) | Classical.choice, Quot.sound, propext |

### [5. Spectral estimates and nonlinear updates](https://aitobit.github.io/math-books/MathBooks/Numerical/?chapter=5)

| Lean result | Axioms |
| --- | --- |
| [`power_on_eigenvector`](MathBooks/Numerical.lean#L752) | Classical.choice, Quot.sound, propext |
| [`gershgorin_at_max`](MathBooks/Numerical.lean#L775) | Classical.choice, Quot.sound, propext |
| [`shifted_inverse_eigenvector`](MathBooks/Numerical.lean#L807) | Classical.choice, Quot.sound, propext |
| [`newton_affine_one_step`](MathBooks/Numerical.lean#L833) | Classical.choice, Quot.sound, propext |
| [`broyden_secant`](MathBooks/Numerical.lean#L859) | Classical.choice, Quot.sound, propext |
| [`untouchedDirection`](MathBooks/Numerical.lean#L881) | Classical.choice, Quot.sound, propext |

### [6. Boundary data and grid equations](https://aitobit.github.io/math-books/MathBooks/Numerical/?chapter=6)

| Lean result | Axioms |
| --- | --- |
| [`linear_shooting_endpoints`](MathBooks/Numerical.lean#L908) | Classical.choice, Quot.sound, propext |
| [`secant_shoots_affine`](MathBooks/Numerical.lean#L940) | Classical.choice, Quot.sound, propext |
| [`poisson_quadratic`](MathBooks/Numerical.lean#L971) | Classical.choice, Quot.sound, propext |
| [`harmonic_node_average`](MathBooks/Numerical.lean#L986) | Classical.choice, Quot.sound, propext |
| [`explicit_heat_bounds`](MathBooks/Numerical.lean#L1012) | Classical.choice, Quot.sound, propext |
| [`sharpHeatThreshold`](MathBooks/Numerical.lean#L1041) | Classical.choice, Quot.sound, propext |

### [7. Certificates from endpoint data](https://aitobit.github.io/math-books/MathBooks/Numerical/?chapter=7)

| Lean result | Axioms |
| --- | --- |
| [`zero_of_opposite_signs`](MathBooks/Numerical.lean#L1060) | Classical.choice, Quot.sound, propext |
| [`cubic_unique_zero`](MathBooks/Numerical.lean#L1082) | Classical.choice, Quot.sound, propext |
| [`uniqueWhenSlopeNonzero`](MathBooks/Numerical.lean#L1119) | Classical.choice, Quot.sound, propext |
| [`sineSize`](MathBooks/Numerical.lean#L1141) | Classical.choice, Quot.sound, propext |
| [`weightedAttainment`](MathBooks/Numerical.lean#L1161) | Classical.choice, Quot.sound, propext |
| [`averageAttainment`](MathBooks/Numerical.lean#L1175) | Classical.choice, Quot.sound, propext |
| [`signedAverageFailure`](MathBooks/Numerical.lean#L1181) | Classical.choice, Quot.sound, propext |
| [`nearbySign`](MathBooks/Numerical.lean#L1206) | Classical.choice, Quot.sound, propext |
| [`nearbyZero`](MathBooks/Numerical.lean#L1222) | Classical.choice, Quot.sound, propext |
| [`relative_error_150`](MathBooks/Numerical.lean#L1247) | Classical.choice, Quot.sound, propext |
| [`relative_error_900`](MathBooks/Numerical.lean#L1252) | Classical.choice, Quot.sound, propext |
| [`relative_error_1500`](MathBooks/Numerical.lean#L1257) | Classical.choice, Quot.sound, propext |
| [`relative_error_90`](MathBooks/Numerical.lean#L1262) | Classical.choice, Quot.sound, propext |

### [8. Polynomial algorithms and cancellation](https://aitobit.github.io/math-books/MathBooks/Numerical/?chapter=8)

| Lean result | Axioms |
| --- | --- |
| [`horner_correct`](MathBooks/Numerical.lean#L1300) | propext |
| [`nestedEvaluation`](MathBooks/Numerical.lean#L1307) | propext |
| [`cubicHornerExample`](MathBooks/Numerical.lean#L1319) | propext |
| [`nodalProductCorrect`](MathBooks/Numerical.lean#L1339) | Quot.sound, propext |
| [`linearBranch`](MathBooks/Numerical.lean#L1372) | Classical.choice, Quot.sound, propext |
| [`constantBranch`](MathBooks/Numerical.lean#L1378) | Classical.choice, Quot.sound, propext |
| [`completeQuadraticSquare`](MathBooks/Numerical.lean#L1390) | Classical.choice, Quot.sound, propext |
| [`quadraticRootTest`](MathBooks/Numerical.lean#L1395) | Classical.choice, Quot.sound, propext |
| [`doubleRootBranch`](MathBooks/Numerical.lean#L1414) | Classical.choice, Quot.sound, propext |
| [`negativeDiscriminant`](MathBooks/Numerical.lean#L1434) | Classical.choice, Quot.sound, propext |
| [`conjugateBranches`](MathBooks/Numerical.lean#L1440) | Classical.choice, Quot.sound, propext |
| [`stableDenominator`](MathBooks/Numerical.lean#L1493) | Classical.choice, Quot.sound, propext |
| [`stableQuadratic`](MathBooks/Numerical.lean#L1502) | Classical.choice, Quot.sound, propext |

### [9. Comparing root algorithms with exact fractions](https://aitobit.github.io/math-books/MathBooks/Numerical/?chapter=9)

| Lean result | Axioms |
| --- | --- |
| [`adjacentCell`](MathBooks/Numerical.lean#L1557) | propext |
| [`integerBracket`](MathBooks/Numerical.lean#L1565) | propext |
| [`squareRootCell`](MathBooks/Numerical.lean#L1599) | propext |
| [`squareRootRounding`](MathBooks/Numerical.lean#L1605) | Classical.choice, Quot.sound, propext |
| [`cubeRootCell`](MathBooks/Numerical.lean#L1639) | propext |
| [`cubeRootWitness`](MathBooks/Numerical.lean#L1645) | Classical.choice, Quot.sound, propext |
| [`cubeRootRounding`](MathBooks/Numerical.lean#L1659) | Classical.choice, Quot.sound, propext |
| [`flatResidualTest`](MathBooks/Numerical.lean#L1682) | Classical.choice, Quot.sound, propext |
| [`fourthRootForm`](MathBooks/Numerical.lean#L1716) | Classical.choice, Quot.sound, propext |
| [`secondRootForm`](MathBooks/Numerical.lean#L1722) | Classical.choice, Quot.sound, propext |
| [`ratioRootForm`](MathBooks/Numerical.lean#L1727) | Classical.choice, Quot.sound, propext |
| [`quartic_fixed_point`](MathBooks/Numerical.lean#L1733) | Classical.choice, Quot.sound, propext |
| [`fixed_point_geometric_error`](MathBooks/Numerical.lean#L1755) | Classical.choice, Quot.sound, propext |
| [`square_root_three_fourth_iterate`](MathBooks/Numerical.lean#L1785) | Classical.choice, Quot.sound, propext |
| [`averageIterations`](MathBooks/Numerical.lean#L1789) | Classical.choice, Quot.sound, propext |

### [10. A global convergence proof for square roots](https://aitobit.github.io/math-books/MathBooks/Numerical/?chapter=10)

| Lean result | Axioms |
| --- | --- |
| [`averageIsNewton`](MathBooks/Numerical.lean#L1817) | Classical.choice, Quot.sound, propext |
| [`averageError`](MathBooks/Numerical.lean#L1823) | Classical.choice, Quot.sound, propext |
| [`aboveRoot`](MathBooks/Numerical.lean#L1842) | Classical.choice, Quot.sound, propext |
| [`strictOvershoot`](MathBooks/Numerical.lean#L1847) | Classical.choice, Quot.sound, propext |
| [`averageFixed`](MathBooks/Numerical.lean#L1852) | Classical.choice, Quot.sound, propext |
| [`halveExcess`](MathBooks/Numerical.lean#L1858) | Classical.choice, Quot.sound, propext |
| [`improveOverestimate`](MathBooks/Numerical.lean#L1864) | Classical.choice, Quot.sound, propext |
| [`decreasingRootSequence`](MathBooks/Numerical.lean#L1885) | Classical.choice, Quot.sound, propext |
| [`exactRootSequence`](MathBooks/Numerical.lean#L1896) | Classical.choice, Quot.sound, propext |
| [`sqrtTwoDescent`](MathBooks/Numerical.lean#L1902) | Classical.choice, Quot.sound, propext |
| [`rootErrorEnvelope`](MathBooks/Numerical.lean#L1922) | Classical.choice, Quot.sound, propext |
| [`positiveRootLimit`](MathBooks/Numerical.lean#L1935) | Classical.choice, Quot.sound, propext |
| [`averageTwo`](MathBooks/Numerical.lean#L1957) | Classical.choice, Quot.sound, propext |
| [`undershootTwo`](MathBooks/Numerical.lean#L1963) | Classical.choice, Quot.sound, propext |
| [`sqrtTwoConvergence`](MathBooks/Numerical.lean#L1967) | Classical.choice, Quot.sound, propext |
| [`reflectAverage`](MathBooks/Numerical.lean#L1992) | Classical.choice, Quot.sound, propext |
| [`reflectSequence`](MathBooks/Numerical.lean#L1997) | Classical.choice, Quot.sound, propext |
| [`positiveRootTerms`](MathBooks/Numerical.lean#L2003) | Classical.choice, Quot.sound, propext |
| [`negativeRootTerms`](MathBooks/Numerical.lean#L2011) | Classical.choice, Quot.sound, propext |
| [`negativeRootLimit`](MathBooks/Numerical.lean#L2016) | Classical.choice, Quot.sound, propext |

### [11. Error ratios and stopping indices](https://aitobit.github.io/math-books/MathBooks/Numerical/?chapter=11)

| Lean result | Axioms |
| --- | --- |
| [`reciprocalLimit`](MathBooks/Numerical.lean#L2046) | Classical.choice, Quot.sound, propext |
| [`reciprocalRatio`](MathBooks/Numerical.lean#L2050) | Classical.choice, Quot.sound, propext |
| [`reciprocalRatioLimit`](MathBooks/Numerical.lean#L2060) | Classical.choice, Quot.sound, propext |
| [`firstReciprocalIndex`](MathBooks/Numerical.lean#L2067) | Classical.choice, Quot.sound, propext |
| [`firstSquaredIndex`](MathBooks/Numerical.lean#L2074) | Classical.choice, Quot.sound, propext |
| [`powerIndex`](MathBooks/Numerical.lean#L2088) | Classical.choice, Quot.sound, propext |
| [`halvingRatio`](MathBooks/Numerical.lean#L2106) | Classical.choice, Quot.sound, propext |
| [`halvingRatioLimit`](MathBooks/Numerical.lean#L2111) | Classical.choice, Quot.sound, propext |
| [`powerTowerStep`](MathBooks/Numerical.lean#L2129) | Classical.choice, Quot.sound, propext |
| [`powerTowerRatio`](MathBooks/Numerical.lean#L2133) | Classical.choice, Quot.sound, propext |
| [`powerTowerLimit`](MathBooks/Numerical.lean#L2138) | Classical.choice, Quot.sound, propext |
| [`cubicExample`](MathBooks/Numerical.lean#L2143) | Classical.choice, Quot.sound, propext |
| [`cubicWeightIdentity`](MathBooks/Numerical.lean#L2177) | propext |
| [`cubicTraceFormula`](MathBooks/Numerical.lean#L2184) | Classical.choice, Quot.sound, propext |
| [`cubicTraceSamples`](MathBooks/Numerical.lean#L2194) | Classical.choice, Quot.sound, propext |
| [`cubicTraceDecrease`](MathBooks/Numerical.lean#L2199) | Classical.choice, Quot.sound, propext |
| [`cubicTraceThreshold`](MathBooks/Numerical.lean#L2209) | Classical.choice, Quot.sound, propext |

## Operations Research

Source digest · `d0d3cfe651bf513655881866eddd2a9cb8dd97d781a927572d5d67fa9a9d4954`

### [1. Decisions under measurement error](https://aitobit.github.io/math-books/MathBooks/Operations/?chapter=1)

| Lean result | Axioms |
| --- | --- |
| [`reward_error`](MathBooks/Operations.lean#L47) | Classical.choice, Quot.sound, propext |
| [`error_attained`](MathBooks/Operations.lean#L67) | Classical.choice, Quot.sound, propext |

### [2. A production bound and its price](https://aitobit.github.io/math-books/MathBooks/Operations/?chapter=2)

| Lean result | Axioms |
| --- | --- |
| [`slack_equivalence`](MathBooks/Operations.lean#L85) | Classical.choice, Quot.sound, propext |
| [`kit_bound`](MathBooks/Operations.lean#L103) | Classical.choice, Quot.sound, propext |
| [`kit_plan`](MathBooks/Operations.lean#L110) | Classical.choice, Quot.sound, propext |
| [`kit_price`](MathBooks/Operations.lean#L128) | Classical.choice, Quot.sound, propext |

### [3. Following an edge](https://aitobit.github.io/math-books/MathBooks/Operations/?chapter=3)

| Lean result | Axioms |
| --- | --- |
| [`minimum_ratio_step`](MathBooks/Operations.lean#L154) | Classical.choice, Quot.sound, propext |
| [`reduced_cost_bound`](MathBooks/Operations.lean#L177) | Classical.choice, Quot.sound, propext |
| [`dual_simplex_ratio_step`](MathBooks/Operations.lean#L197) | Classical.choice, Quot.sound, propext |

### [4. Shipments and networks](https://aitobit.github.io/math-books/MathBooks/Operations/?chapter=4)

| Lean result | Axioms |
| --- | --- |
| [`transport_identity`](MathBooks/Operations.lean#L228) | Classical.choice, Quot.sound, propext |
| [`transport_optimum`](MathBooks/Operations.lean#L242) | Classical.choice, Quot.sound, propext |
| [`path_bound`](MathBooks/Operations.lean#L273) | Classical.choice, Quot.sound, propext |

### [5. Decisions in stages](https://aitobit.github.io/math-books/MathBooks/Operations/?chapter=5)

| Lean result | Axioms |
| --- | --- |
| [`bellman_lower_bound`](MathBooks/Operations.lean#L306) | None |
| [`bellman_attainment`](MathBooks/Operations.lean#L328) | None |

### [6. Switches, exclusions and search](https://aitobit.github.io/math-books/MathBooks/Operations/?chapter=6)

| Lean result | Axioms |
| --- | --- |
| [`contingent_iff`](MathBooks/Operations.lean#L354) | None |
| [`mutually_exclusive_iff`](MathBooks/Operations.lean#L358) | None |
| [`either_or_bigM`](MathBooks/Operations.lean#L374) | Classical.choice, Quot.sound, propext |
| [`bestSoFar_append`](MathBooks/Operations.lean#L402) | Quot.sound, propext |
| [`bestSoFar_never_worsens`](MathBooks/Operations.lean#L406) | Quot.sound, propext |

### [7. Games and the price of information](https://aitobit.github.io/math-books/MathBooks/Operations/?chapter=7)

| Lean result | Axioms |
| --- | --- |
| [`gain_factor`](MathBooks/Operations.lean#L430) | Classical.choice, Quot.sound, propext |
| [`fair_pair`](MathBooks/Operations.lean#L434) | Classical.choice, Quot.sound, propext |
| [`invest_threshold`](MathBooks/Operations.lean#L454) | Classical.choice, Quot.sound, propext |
| [`information_value`](MathBooks/Operations.lean#L457) | Classical.choice, Quot.sound, propext |

### [8. Repeated decisions and state probabilities](https://aitobit.github.io/math-books/MathBooks/Operations/?chapter=8)

| Lean result | Axioms |
| --- | --- |
| [`running_probability`](MathBooks/Operations.lean#L486) | Classical.choice, Quot.sound, propext |
| [`stationary`](MathBooks/Operations.lean#L491) | Classical.choice, Quot.sound, propext |
| [`mixing`](MathBooks/Operations.lean#L495) | Classical.choice, Quot.sound, propext |
| [`two_stage_bound`](MathBooks/Operations.lean#L520) | Classical.choice, Quot.sound, propext |

### [9. Inventory and nonlinear costs](https://aitobit.github.io/math-books/MathBooks/Operations/?chapter=9)

| Lean result | Axioms |
| --- | --- |
| [`eoq_cost_gap`](MathBooks/Operations.lean#L549) | Classical.choice, Quot.sound, propext |
| [`eoq_unique_optimum`](MathBooks/Operations.lean#L578) | Classical.choice, Quot.sound, propext |

### [10. Simulating a single server](https://aitobit.github.io/math-books/MathBooks/Operations/?chapter=10)

| Lean result | Axioms |
| --- | --- |
| [`interval_midpoint_bounds`](MathBooks/Operations.lean#L611) | Classical.choice, Quot.sound, propext |
| [`fcfs_start_constraints`](MathBooks/Operations.lean#L633) | Classical.choice, Quot.sound, propext |
| [`fcfs_wait_identity`](MathBooks/Operations.lean#L637) | Classical.choice, Quot.sound, propext |
| [`server_trace`](MathBooks/Operations.lean#L655) | Classical.choice, Quot.sound, propext |

### [11. Reading a feasible polygon](https://aitobit.github.io/math-books/MathBooks/Operations/?chapter=11)

| Lean result | Axioms |
| --- | --- |
| [`half_planes`](MathBooks/Operations.lean#L684) | Classical.choice, Quot.sound, propext |
| [`unused_resource`](MathBooks/Operations.lean#L689) | Classical.choice, Quot.sound, propext |
| [`exact_roof`](MathBooks/Operations.lean#L692) | Classical.choice, Quot.sound, propext |
| [`roof_break`](MathBooks/Operations.lean#L702) | Classical.choice, Quot.sound, propext |
| [`level_line`](MathBooks/Operations.lean#L719) | Classical.choice, Quot.sound, propext |
| [`three_levels`](MathBooks/Operations.lean#L722) | Classical.choice, Quot.sound, propext |
| [`resource_line`](MathBooks/Operations.lean#L727) | Classical.choice, Quot.sound, propext |
| [`best_iff`](MathBooks/Operations.lean#L745) | Classical.choice, Quot.sound, propext |
| [`fourLimits_candidate`](MathBooks/Operations.lean#L771) | Classical.choice, Quot.sound, propext |
| [`fourLimits_certificate`](MathBooks/Operations.lean#L775) | Classical.choice, Quot.sound, propext |
| [`fourLimits_optimum`](MathBooks/Operations.lean#L781) | Classical.choice, Quot.sound, propext |
| [`risingEdge_candidate`](MathBooks/Operations.lean#L803) | Classical.choice, Quot.sound, propext |
| [`risingEdge_certificate`](MathBooks/Operations.lean#L807) | Classical.choice, Quot.sound, propext |
| [`risingEdge_optimum`](MathBooks/Operations.lean#L813) | Classical.choice, Quot.sound, propext |

### [12. Turning capacities into decisions](https://aitobit.github.io/math-books/MathBooks/Operations/?chapter=12)

| Lean result | Axioms |
| --- | --- |
| [`frames_candidate`](MathBooks/Operations.lean#L838) | Classical.choice, Quot.sound, propext |
| [`frames_certificate`](MathBooks/Operations.lean#L842) | Classical.choice, Quot.sound, propext |
| [`frames_optimum`](MathBooks/Operations.lean#L848) | Classical.choice, Quot.sound, propext |
| [`midPrice_candidate`](MathBooks/Operations.lean#L863) | Classical.choice, Quot.sound, propext |
| [`midPrice_certificate`](MathBooks/Operations.lean#L867) | Classical.choice, Quot.sound, propext |
| [`midPrice_optimum`](MathBooks/Operations.lean#L873) | Classical.choice, Quot.sound, propext |
| [`lowPrice_candidate`](MathBooks/Operations.lean#L888) | Classical.choice, Quot.sound, propext |
| [`lowPrice_certificate`](MathBooks/Operations.lean#L892) | Classical.choice, Quot.sound, propext |
| [`lowPrice_optimum`](MathBooks/Operations.lean#L898) | Classical.choice, Quot.sound, propext |
| [`shortShift_candidate`](MathBooks/Operations.lean#L915) | Classical.choice, Quot.sound, propext |
| [`shortShift_certificate`](MathBooks/Operations.lean#L919) | Classical.choice, Quot.sound, propext |
| [`shortShift_optimum`](MathBooks/Operations.lean#L925) | Classical.choice, Quot.sound, propext |
| [`fixtures_candidate`](MathBooks/Operations.lean#L945) | Classical.choice, Quot.sound, propext |
| [`fixtures_certificate`](MathBooks/Operations.lean#L949) | Classical.choice, Quot.sound, propext |
| [`fixtures_optimum`](MathBooks/Operations.lean#L955) | Classical.choice, Quot.sound, propext |
| [`quotas_candidate`](MathBooks/Operations.lean#L975) | Classical.choice, Quot.sound, propext |
| [`quotas_certificate`](MathBooks/Operations.lean#L979) | Classical.choice, Quot.sound, propext |
| [`quotas_optimum`](MathBooks/Operations.lean#L985) | Classical.choice, Quot.sound, propext |
| [`bakery_candidate`](MathBooks/Operations.lean#L1009) | Classical.choice, Quot.sound, propext |
| [`bakery_certificate`](MathBooks/Operations.lean#L1013) | Classical.choice, Quot.sound, propext |
| [`bakery_optimum`](MathBooks/Operations.lean#L1019) | Classical.choice, Quot.sound, propext |

### [13. Reading prices from an optimal basis](https://aitobit.github.io/math-books/MathBooks/Operations/?chapter=13)

| Lean result | Axioms |
| --- | --- |
| [`final_dictionary`](MathBooks/Operations.lean#L1048) | Classical.choice, Quot.sound, propext |
| [`machine_candidate`](MathBooks/Operations.lean#L1052) | Classical.choice, Quot.sound, propext |
| [`machine_optimum`](MathBooks/Operations.lean#L1057) | Classical.choice, Quot.sound, propext |
| [`low_margin`](MathBooks/Operations.lean#L1086) | Classical.choice, Quot.sound, propext |
| [`first_edge`](MathBooks/Operations.lean#L1099) | Classical.choice, Quot.sound, propext |
| [`interior_margin`](MathBooks/Operations.lean#L1108) | Classical.choice, Quot.sound, propext |
| [`second_edge`](MathBooks/Operations.lean#L1125) | Classical.choice, Quot.sound, propext |
| [`high_margin`](MathBooks/Operations.lean#L1134) | Classical.choice, Quot.sound, propext |
| [`tilt_witness`](MathBooks/Operations.lean#L1168) | Classical.choice, Quot.sound, propext |
| [`tilt_criterion`](MathBooks/Operations.lean#L1173) | Classical.choice, Quot.sound, propext |

### [14. A finite test for an entire set of optima](https://aitobit.github.io/math-books/MathBooks/Operations/?chapter=14)

| Lean result | Axioms |
| --- | --- |
| [`wedge_bound`](MathBooks/Operations.lean#L1213) | Classical.choice, Quot.sound, propext |
| [`wedge_optima`](MathBooks/Operations.lean#L1229) | Classical.choice, Quot.sound, propext |
| [`threeRows_candidate`](MathBooks/Operations.lean#L1258) | Classical.choice, Quot.sound, propext |
| [`threeRows_certificate`](MathBooks/Operations.lean#L1262) | Classical.choice, Quot.sound, propext |
| [`threeRows_optimum`](MathBooks/Operations.lean#L1268) | Classical.choice, Quot.sound, propext |
| [`partners_candidate`](MathBooks/Operations.lean#L1291) | Classical.choice, Quot.sound, propext |
| [`partners_certificate`](MathBooks/Operations.lean#L1295) | Classical.choice, Quot.sound, propext |
| [`partners_optimum`](MathBooks/Operations.lean#L1301) | Classical.choice, Quot.sound, propext |

## Statistical Inference

Source digest · `b49c781e29864dda5e63511f8397fdbb55bbc81d4233c948e5024c964951569e`

### [1. From events to a diagnostic test](https://aitobit.github.io/math-books/MathBooks/Inference/?chapter=1)

| Lean result | Axioms |
| --- | --- |
| [`test_partition`](MathBooks/Inference.lean#L64) | Classical.choice, Quot.sound, propext |
| [`test_posterior`](MathBooks/Inference.lean#L85) | Classical.choice, Quot.sound, propext |
| [`rare_condition`](MathBooks/Inference.lean#L98) | Classical.choice, Quot.sound, propext |
| [`posterior_majority`](MathBooks/Inference.lean#L116) | Classical.choice, Quot.sound, propext |
| [`recover_prevalence`](MathBooks/Inference.lean#L138) | Classical.choice, Quot.sound, propext |
| [`uninformative_rate`](MathBooks/Inference.lean#L144) | Classical.choice, Quot.sound, propext |

### [2. Expectation and squared loss](https://aitobit.github.io/math-books/MathBooks/Inference/?chapter=2)

| Lean result | Axioms |
| --- | --- |
| [`mean_affine`](MathBooks/Inference.lean#L170) | Classical.choice, Quot.sound, propext |
| [`pair_risk_split`](MathBooks/Inference.lean#L186) | Classical.choice, Quot.sound, propext |
| [`pair_variance`](MathBooks/Inference.lean#L191) | Classical.choice, Quot.sound, propext |
| [`parcel_budget`](MathBooks/Inference.lean#L206) | Classical.choice, Quot.sound, propext |
| [`best_pair_prediction`](MathBooks/Inference.lean#L222) | Classical.choice, Quot.sound, propext |
| [`largest_pair_variance`](MathBooks/Inference.lean#L252) | Classical.choice, Quot.sound, propext |

### [3. Bernoulli and binomial families](https://aitobit.github.io/math-books/MathBooks/Inference/?chapter=3)

| Lean result | Axioms |
| --- | --- |
| [`bernoulli_moments`](MathBooks/Inference.lean#L276) | Classical.choice, Quot.sound, propext |
| [`binomial_pair_moments`](MathBooks/Inference.lean#L305) | Classical.choice, Quot.sound, propext |
| [`inspection_count`](MathBooks/Inference.lean#L322) | Classical.choice, Quot.sound, propext |
| [`one_success_peak`](MathBooks/Inference.lean#L338) | Classical.choice, Quot.sound, propext |
| [`recognize_binomial_pair`](MathBooks/Inference.lean#L369) | Classical.choice, Quot.sound, propext |

### [4. Joint laws and independence](https://aitobit.github.io/math-books/MathBooks/Inference/?chapter=4)

| Lean result | Axioms |
| --- | --- |
| [`binary_table`](MathBooks/Inference.lean#L416) | Classical.choice, Quot.sound, propext |
| [`binary_independence`](MathBooks/Inference.lean#L449) | Classical.choice, Quot.sound, propext |
| [`opposite_indicators`](MathBooks/Inference.lean#L469) | Classical.choice, Quot.sound, propext |
| [`unchanged_after_success`](MathBooks/Inference.lean#L487) | Classical.choice, Quot.sound, propext |
| [`count_variance`](MathBooks/Inference.lean#L512) | Classical.choice, Quot.sound, propext |

### [5. Sampling in pairs](https://aitobit.github.io/math-books/MathBooks/Inference/?chapter=5)

| Lean result | Axioms |
| --- | --- |
| [`pair_probability`](MathBooks/Inference.lean#L553) | Classical.choice, Quot.sound, propext |
| [`one_defect_probability`](MathBooks/Inference.lean#L572) | Classical.choice, Quot.sound, propext |
| [`pair_mean_moments`](MathBooks/Inference.lean#L590) | Classical.choice, Quot.sound, propext |
| [`pair_sample_variance`](MathBooks/Inference.lean#L612) | Classical.choice, Quot.sound, propext |
| [`pair_variance_maximum`](MathBooks/Inference.lean#L633) | Classical.choice, Quot.sound, propext |

### [6. How much data must we retain?](https://aitobit.github.io/math-books/MathBooks/Inference/?chapter=6)

| Lean result | Axioms |
| --- | --- |
| [`count_regroup`](MathBooks/Inference.lean#L678) | Classical.choice, Quot.sound, propext |
| [`mixed_record_mass`](MathBooks/Inference.lean#L692) | Classical.choice, Quot.sound, propext |
| [`pair_count_factorization`](MathBooks/Inference.lean#L706) | Classical.choice, Quot.sound, propext |
| [`pair_conditional_order`](MathBooks/Inference.lean#L723) | Classical.choice, Quot.sound, propext |
| [`first_observation_insufficient`](MathBooks/Inference.lean#L745) | Classical.choice, Quot.sound, propext |

### [7. Point estimates and squared loss](https://aitobit.github.io/math-books/MathBooks/Inference/?chapter=7)

| Lean result | Axioms |
| --- | --- |
| [`pair_risk_decomposition`](MathBooks/Inference.lean#L774) | Classical.choice, Quot.sound, propext |
| [`first_observation_risk`](MathBooks/Inference.lean#L795) | Classical.choice, Quot.sound, propext |
| [`pair_pooling_gain`](MathBooks/Inference.lean#L812) | Classical.choice, Quot.sound, propext |
| [`strict_pooling_gain`](MathBooks/Inference.lean#L830) | Classical.choice, Quot.sound, propext |
| [`cautious_worst_risk`](MathBooks/Inference.lean#L858) | Classical.choice, Quot.sound, propext |

### [8. Testing with a size constraint](https://aitobit.github.io/math-books/MathBooks/Inference/?chapter=8)

| Lean result | Axioms |
| --- | --- |
| [`two_defect_test`](MathBooks/Inference.lean#L896) | Classical.choice, Quot.sound, propext |
| [`pair_power_balance`](MathBooks/Inference.lean#L909) | Classical.choice, Quot.sound, propext |
| [`pair_power_ceiling`](MathBooks/Inference.lean#L926) | Classical.choice, Quot.sound, propext |
| [`quarter_randomization`](MathBooks/Inference.lean#L954) | Classical.choice, Quot.sound, propext |
| [`most_powerful_pair`](MathBooks/Inference.lean#L978) | Classical.choice, Quot.sound, propext |

### [9. Confidence from a single trial](https://aitobit.github.io/math-books/MathBooks/Inference/?chapter=9)

| Lean result | Axioms |
| --- | --- |
| [`trial_confidence`](MathBooks/Inference.lean#L1024) | Classical.choice, Quot.sound, propext |
| [`trial_boundary`](MathBooks/Inference.lean#L1038) | Classical.choice, Quot.sound, propext |
| [`trial_gap`](MathBooks/Inference.lean#L1051) | Classical.choice, Quot.sound, propext |
| [`trial_larger_cut`](MathBooks/Inference.lean#L1071) | Classical.choice, Quot.sound, propext |

### [10. From mean square error to consistency](https://aitobit.github.io/math-books/MathBooks/Inference/?chapter=10)

| Lean result | Axioms |
| --- | --- |
| [`risk_tail_bound`](MathBooks/Inference.lean#L1102) | Classical.choice, Quot.sound, propext |
| [`risk_fair_coin`](MathBooks/Inference.lean#L1127) | Classical.choice, Quot.sound, propext |
| [`risk_coin_ceiling`](MathBooks/Inference.lean#L1143) | Classical.choice, Quot.sound, propext |
| [`risk_uniform_cutoff`](MathBooks/Inference.lean#L1171) | Classical.choice, Quot.sound, propext |

### [11. Variation within and between groups](https://aitobit.github.io/math-books/MathBooks/Inference/?chapter=11)

| Lean result | Axioms |
| --- | --- |
| [`lab_pair_split`](MathBooks/Inference.lean#L1206) | Classical.choice, Quot.sound, propext |
| [`lab_anova`](MathBooks/Inference.lean#L1233) | Classical.choice, Quot.sound, propext |
| [`lab_readings`](MathBooks/Inference.lean#L1251) | Classical.choice, Quot.sound, propext |
| [`lab_repeatability`](MathBooks/Inference.lean#L1267) | Classical.choice, Quot.sound, propext |
| [`lab_calibration`](MathBooks/Inference.lean#L1295) | Classical.choice, Quot.sound, propext |

### [12. Fitting a line at three design points](https://aitobit.github.io/math-books/MathBooks/Inference/?chapter=12)

| Lean result | Axioms |
| --- | --- |
| [`line_normal_equations`](MathBooks/Inference.lean#L1325) | Classical.choice, Quot.sound, propext |
| [`line_loss_increase`](MathBooks/Inference.lean#L1341) | Classical.choice, Quot.sound, propext |
| [`line_three_readings`](MathBooks/Inference.lean#L1362) | Classical.choice, Quot.sound, propext |
| [`line_unique_fit`](MathBooks/Inference.lean#L1376) | Classical.choice, Quot.sound, propext |
| [`line_second_difference`](MathBooks/Inference.lean#L1409) | Classical.choice, Quot.sound, propext |
