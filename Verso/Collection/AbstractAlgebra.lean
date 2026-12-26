set_option doc.verso true

/-!
# Abstract Algebra

Compute a kernel and its cosets in a small group. Then identify which operations survive passage to the quotient.

Each link opens the original source at the recorded revision. The names below are reading landmarks. Source inclusion does not certify successful compilation.

## Unit 1

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Dummit%20Abstract%20Algebra/01.%20Introduction%20to%20Groups/DummitFooteChapter01.lean) · {lit}`Legacy.AbstractAlgebra.Unit255`

Read {lit}`identity_unique` then {lit}`inverse_unique` then {lit}`orbit_membership`.

## Unit 2

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Dummit%20Abstract%20Algebra/02.%20Subgroups/DummitFooteChapter02.lean) · {lit}`Legacy.AbstractAlgebra.Unit256`

Read {lit}`subgroup_criterion` then {lit}`finite_subgroup_criterion` then {lit}`meet_membership`.

## Unit 3

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Dummit%20Abstract%20Algebra/03.%20Quotient%20Groups%20and%20Homomorphisms/DummitFooteChapter03.lean) · {lit}`Legacy.AbstractAlgebra.Unit257`

Read {lit}`hom_zpow` then {lit}`kernel_normal` then {lit}`alternating_order`.

## Unit 4

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Dummit%20Abstract%20Algebra/04.%20Group%20Actions/DummitFooteChapter04.lean) · {lit}`Legacy.AbstractAlgebra.Unit258`

Read {lit}`actionOfRepresentation` then {lit}`actionRepresentation` then {lit}`alternating_five_simple`.

## Unit 5

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Dummit%20Abstract%20Algebra/05.%20Direct%20and%20Semidirect%20Products%20and%20Abelian%20Groups/DummitFooteChapter05.lean) · {lit}`Legacy.AbstractAlgebra.Unit259`

Read {lit}`direct_product_card` then {lit}`first_projection_surjective` then {lit}`internalSemidirectProductJoin`.

## Unit 6

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Dummit%20Abstract%20Algebra/06.%20Further%20Topics%20in%20Group%20Theory/DummitFooteChapter06.lean) · {lit}`Legacy.AbstractAlgebra.Unit260`

Read {lit}`pgroup_center_nontrivial` then {lit}`finite_pgroup_nilpotent` then {lit}`presentationQuotient`.

## Unit 7

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Dummit%20Abstract%20Algebra/07.%20Introduction%20to%20Rings/DummitFooteChapter07.lean) · {lit}`Legacy.AbstractAlgebra.Unit261`

Read {lit}`zero_multiplication` then {lit}`negative_multiplication` then {lit}`zmodPrimePowerUnits`.

## Unit 8

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Dummit%20Abstract%20Algebra/08.%20Euclidean%20Domains%2C%20Principal%20Ideal%20Domains%20and%20Unique%20Factorization%20Domains/DummitFooteChapter08.lean) · {lit}`Legacy.AbstractAlgebra.Unit262`

Read {lit}`euclidean_minimal_generator` then {lit}`euclidean_is_principal` then {lit}`sum_two_squares_iff`.

## Unit 9

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Dummit%20Abstract%20Algebra/10.%20Introduction%20to%20Module%20Theory/DummitFooteChapter10.lean) · {lit}`Legacy.AbstractAlgebra.Unit263`

Read {lit}`submodule_criterion` then {lit}`quotient_add_smul` then {lit}`exists_injective_embedding`.

## Unit 10

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Dummit%20Abstract%20Algebra/11.%20Vector%20Spaces/DummitFooteChapter11.lean) · {lit}`Legacy.AbstractAlgebra.Unit264`

Read {lit}`extendIndependent` then {lit}`basis_exists` then {lit}`exterior_power_dimension`.

## Unit 11

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Dummit%20Abstract%20Algebra/12.%20Modules%20over%20Principal%20Ideal%20Domains/DummitFooteChapter12.lean) · {lit}`Legacy.AbstractAlgebra.Unit265`

Read {lit}`noetherian_iff_chain_stabilizes` then {lit}`noetherian_iff_maximal_submodule` then {lit}`matrix_charpoly_conjugacy`.

## Unit 12

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Dummit%20Abstract%20Algebra/13.%20Field%20Theory/DummitFooteChapter13.lean) · {lit}`Legacy.AbstractAlgebra.Unit266`

Read {lit}`characteristic_zero_or_prime` then {lit}`field_hom_injective` then {lit}`cyclotomic_degree`.

## Unit 13

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Dummit%20Abstract%20Algebra/14.%20Galois%20Theory/DummitFooteChapter14.lean) · {lit}`Legacy.AbstractAlgebra.Unit267`

Read {lit}`automorphism_minpoly_root` then {lit}`fixed_field_membership` then {lit}`transcendence_basis_exists`.

## Unit 14

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Dummit%20Abstract%20Algebra/15.%20Commutative%20Rings%20and%20Algebraic%20Geometry/DummitFooteChapter15.lean) · {lit}`Legacy.AbstractAlgebra.Unit268`

Read {lit}`quotient_noetherian` then {lit}`hilbert_basis` then {lit}`spectrum_morphism_unique`.

## Unit 15

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Dummit%20Abstract%20Algebra/16.%20Artinian%20Rings%2C%20Discrete%20Valuation%20Rings%2C%20and%20Dedekind%20Domains/DummitFooteChapter16.lean) · {lit}`Legacy.AbstractAlgebra.Unit269`

Read {lit}`jacobson_unit_criterion` then {lit}`nilradical_le_jacobson` then {lit}`dedekind_projective_iff_torsion_free`.

## Unit 16

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Dummit%20Abstract%20Algebra/17.%20Introduction%20to%20Homological%20Algebra%20and%20Group%20Cohomology/DummitFooteChapter17.lean) · {lit}`Legacy.AbstractAlgebra.Unit270`

Read {lit}`cohomologyMap` then {lit}`cohomology_exact` then {lit}`schur_zassenhaus`.

## Unit 17

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Dummit%20Abstract%20Algebra/18.%20Representation%20Theory%20and%20Character%20Theory/DummitFooteChapter18.lean) · {lit}`Legacy.AbstractAlgebra.Unit271`

Read {lit}`invariant_complement` then {lit}`complete_reducibility` then {lit}`abelian_irreducible_degree_one`.

## Unit 18

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Dummit%20Abstract%20Algebra/19.%20Examples%20and%20Applications%20of%20Character%20Theory/DummitFooteChapter19.lean) · {lit}`Legacy.AbstractAlgebra.Unit272`

Read {lit}`dihedral_order_eight` then {lit}`quaternion_order_eight` then {lit}`induction_average_at_identity`.
-/
