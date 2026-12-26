set_option doc.verso true

/-!
# Topology

Check continuity by pulling back open sets. Next ask what changes when the topology is replaced by a subspace or quotient topology.

Each link opens the original source at the recorded revision. The names below are reading landmarks. Source inclusion does not certify successful compilation.

## Unit 1

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Topology%20Munkres/01.%20Set%20Theory%20and%20Logic/MunkresTopologyChapter01.lean) · {lit}`Legacy.Topology.Unit365`

Read {lit}`union_inter_distrib` then {lit}`de_morgan_indexed` then {lit}`tukey_finite_character`.

## Unit 2

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Topology%20Munkres/02.%20Topological%20Spaces%20and%20Continuous%20Functions/MunkresTopologyChapter02.lean) · {lit}`Legacy.Topology.Unit366`

Read {lit}`cofinite_open_iff` then {lit}`basis_generates_topology` then {lit}`box_strictly_finer_than_uniform_sequences`.

## Unit 3

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Topology%20Munkres/03.%20Connectedness%20and%20Compactness/MunkresTopologyChapter03.lean) · {lit}`Legacy.Topology.Unit367`

Read {lit}`no_separation_iff_trivial_clopen` then {lit}`connected_union_with_common_point` then {lit}`metric_compact_iff_limit_point_compact`.

## Unit 4

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Topology%20Munkres/04.%20Countability%20and%20Separation%20Axioms/MunkresTopologyChapter04.lean) · {lit}`Legacy.Topology.Unit368`

Read {lit}`first_countable_closure` then {lit}`first_countable_continuity` then {lit}`compact_topological_manifold_embedding`.

## Unit 5

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Topology%20Munkres/05.%20The%20Tychonoff%20Theorem/MunkresTopologyChapter05.lean) · {lit}`Legacy.Topology.Unit369`

Read {lit}`HasFiniteIntersectionProperty` then {lit}`exists_maximal_fip` then {lit}`stone_cech_characterization`.

## Unit 6

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Topology%20Munkres/06.%20Metrization%20Theorems%20and%20Paracompactness/MunkresTopologyChapter06.lean) · {lit}`Legacy.Topology.Unit370`

Read {lit}`HasSigmaLocallyFiniteBasis` then {lit}`locally_finite_subfamily` then {lit}`smirnov`.

## Unit 7

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Topology%20Munkres/07.%20Complete%20Metric%20Spaces%20and%20Function%20Spaces/MunkresTopologyChapter07.lean) · {lit}`Legacy.Topology.Unit371`

Read {lit}`metric_cauchy` then {lit}`complete_iff_cauchy_sequences_converge` then {lit}`classical_ascoli_euclidean`.

## Unit 8

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Topology%20Munkres/08.%20Baire%20Spaces%20and%20Dimension%20Theory/MunkresTopologyChapter08.lean) · {lit}`Legacy.Topology.Unit372`

Read {lit}`baire_iff_closed_nowhere_dense_union` then {lit}`baire_iff_dense_open_intersection` then {lit}`dimension_zero_has_clopen_basis`.

## Unit 9

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Topology%20Munkres/09.%20The%20Fundamental%20Group/MunkresTopologyChapter09.lean) · {lit}`Legacy.Topology.Unit373`

Read {lit}`path_homotopy_equivalence` then {lit}`path_homotopy_respects_composition` then {lit}`torus_fundamental_group`.

## Unit 10

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Topology%20Munkres/10.%20Separation%20Theorems%20in%20the%20Plane/MunkresTopologyChapter10.lean) · {lit}`Legacy.Topology.Unit374`

Read {lit}`PuncturedPlane` then {lit}`circleInPuncturedPlane` then {lit}`cauchy_round_circle_normalized`.

## Unit 11

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Topology%20Munkres/12.%20Classification%20of%20Surfaces/MunkresTopologyChapter12.lean) · {lit}`Legacy.Topology.Unit375`

Read {lit}`edgeIdentification` then {lit}`EdgeQuotient` then {lit}`nonorientable_presentations_distinct_crosscap_count`.

## Unit 12

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Topology%20Munkres/13.%20Classification%20of%20Covering%20Spaces/MunkresTopologyChapter13.lean) · {lit}`Legacy.Topology.Unit376`

Read {lit}`lifts_agree_from_one_point` then {lit}`induced_range_le_of_lift` then {lit}`deck_subgroup_orbit_projection_covering`.

## Unit 13

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Topology%20Munkres/14.%20Applications%20to%20Group%20Theory/MunkresTopologyChapter14.lean) · {lit}`Legacy.Topology.Unit377`

Read {lit}`covering_pathComponent_homeomorph` then {lit}`restricted_covering_pathComponent_homeomorph` then {lit}`first_generator_has_infinite_index`.
-/
