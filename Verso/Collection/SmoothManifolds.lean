set_option doc.verso true

/-!
# Smooth Manifolds

Write a map in two charts and compare derivatives using the chain rule. Recover the coordinate independent tangent map.

Each link opens the original source at the recorded revision. The names below are reading landmarks. Source inclusion does not certify successful compilation.

## Unit 1

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/4th%20year/Introduction%20to%20Smooth%20Manifolds/06.%20Sard%E2%80%99s%20Theorem/SardsTheorem.lean) · {lit}`Legacy.SmoothManifolds.Unit391`

Read {lit}`dense_complement_of_smooth_range` then {lit}`hausdorffMeasure_range_eq_zero` then {lit}`compact_manifold_embedding`.

## Unit 2

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/4th%20year/Introduction%20to%20Smooth%20Manifolds/09.%20Integral%20Curves%20and%20Flows/IntegralCurvesAndFlows.lean) · {lit}`Legacy.SmoothManifolds.Unit392`

Read {lit}`global_integral_curve_of_uniform_time` then {lit}`global_integral_curve_periodic_xor_injective` then {lit}`shearFlow_hasDerivAt`.

## Unit 3

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/4th%20year/Introduction%20to%20Smooth%20Manifolds/11.%20The%20Cotangent%20Bundle/CotangentBundle.lean) · {lit}`Legacy.SmoothManifolds.Unit393`

Read {lit}`CovectorField` then {lit}`pullback` then {lit}`integral_exact_covector`.

## Unit 4

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/4th%20year/Introduction%20to%20Smooth%20Manifolds/13.%20Riemannian%20Metrics/RiemannianMetrics.lean) · {lit}`Legacy.SmoothManifolds.Unit394`

Read {lit}`pullback_positive_iff_injective` then {lit}`manifold_pullback_positive_iff` then {lit}`gradient_maximizes_unit_direction`.

## Unit 5

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/4th%20year/Introduction%20to%20Smooth%20Manifolds/14.%20Differential%20Forms/DifferentialForms.lean) · {lit}`Legacy.SmoothManifolds.Unit395`

Read {lit}`FormField` then {lit}`pullback` then {lit}`pullback_injective`.

## Unit 6

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/4th%20year/Introduction%20to%20Smooth%20Manifolds/17.%20De%20Rham%20Cohomology/DeRhamCohomology.lean) · {lit}`Legacy.SmoothManifolds.Unit396`

Read {lit}`boundaries` then {lit}`Cohomology` then {lit}`induced_eq_of_exact_difference`.

## Unit 7

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/4th%20year/Introduction%20to%20Smooth%20Manifolds/18.%20The%20de%20Rham%20Theorem/TheDeRhamTheorem.lean) · {lit}`Legacy.SmoothManifolds.Unit397`

Read {lit}`closed_vanishes_on_boundaries` then {lit}`homologyEvaluation` then {lit}`class_eq_zero_iff_periods_eq_zero`.

## Unit 8

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/4th%20year/Introduction%20to%20Smooth%20Manifolds/20.%20The%20Exponential%20Map/TheExponentialMap.lean) · {lit}`Legacy.SmoothManifolds.Unit398`

Read {lit}`exp_add_commuting` then {lit}`exp_diagonal_generator` then {lit}`diagonal_not_exponential`.

## Unit 9

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/4th%20year/Introduction%20to%20Smooth%20Manifolds/21.%20Quotient%20Manifolds/QuotientManifolds.lean) · {lit}`Legacy.SmoothManifolds.Unit399`

Read {lit}`orbit_projection_open_quotient` then {lit}`orbit_second_countable` then {lit}`discrete_normal_commutes`.

## Unit 10

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/4th%20year/Introduction%20to%20Smooth%20Manifolds/22.%20Symplectic%20Manifolds/SymplecticManifolds.lean) · {lit}`Legacy.SmoothManifolds.Unit400`

Read {lit}`isotropic_iff_restriction_zero` then {lit}`injective_of_nondegenerate_pullback` then {lit}`manifold_differential_injective`.
-/
