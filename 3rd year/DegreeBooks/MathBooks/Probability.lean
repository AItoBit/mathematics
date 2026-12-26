-- Adapted and extended Lean proofs from AItoBit/mathematics, third year.
-- Source revision 18864285e68a6fa27bd9a294659cf79518f14324 (Apache-2.0).
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Independence.Integrable
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.CDF
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Probability.Process.Indistinguishable

import Mathlib.Data.Set.SymmDiff
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

namespace MathBooks.Probability

open Filter Function MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

/-!
# Probability and measure

A detector records a signal once a minute. Its error rate varies with time.
Can it fail infinitely often? If two detectors agree almost surely at each
instant, will they produce the same entire record? We start by adding event
probabilities and end by finding exactly where countability enters these questions.

Reading routes. For risk bounds, read Chapters 1 to 4. For inference from
observations, follow Chapters 1, 2, 3 and 6. For convergence and sample paths,
start with the first three chapters, then take Chapters 5 and 7. Each workshop
gives a problem to attempt before reading the hint and solution. Chapters 8 to 12
examine event generation, infinite mass and limits of observations. Chapters 13
and 14 develop integration estimates and applications to sums and distributions.

Prerequisites. We use sets, functions, sequences, real limits and basic topology.
The Borel sets of a metric space form the smallest σ-algebra containing the open sets.
A sequence tends to a limit if eventually it belongs to each neighborhood of that limit.
Lean writes this as Tendsto with the filter atTop. We use ℕ starting at zero.

Conventions. A measure takes values in the nonnegative extended reals, written
ℝ≥0∞, which include infinity. Addition extends by absorbing infinity, and zero
times infinity is zero. ENNReal.ofReal truncates negative numbers to zero.
For an event A of finite measure, μ.real A is its ordinary real mass.
An assertion holds almost everywhere, or almost surely for probability, if its
failure set has measure zero. The symbols ∀ᵐ and =ᵐ express this convention.
Proofs use Mathlib for the underlying constructions of measures, integrals and
limits. The prose explains each argument and the code records its precise scope.
-/

/-!
## 1. Events and repeated trials

A sample space Ω lists the possible outcomes. A σ-algebra contains Ω and is
closed under complements and countable unions. Its members are events. A
measure gives the empty event mass zero and assigns to a countable union of
pairwise disjoint events the sum of their masses. A probability measure P has
P(Ω) = 1. Inclusion gives monotonicity by splitting the larger event into
the smaller event and its remainder. A countable sum of nonnegative terms
means the supremum of its finite partial sums. Lean writes it with ∑'.

Scope. We allow dependence between trials. Even the final bound will use only
the individual error probabilities. The interval model uses Lebesgue measure,
the measure on the real line giving a half-open interval its length.
-/

section Events

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-!
Lemma. If A is an event then the probability of its complement is one minus
the probability of A.

Proof. The disjoint union of A and its complement is Ω. Additivity gives
P(A) + P(Aᶜ) = 1. Both summands are finite, so subtraction gives the identity.
-/

theorem complement_mass [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A) :
    μ Aᶜ = 1 - μ A :=
  prob_compl_eq_one_sub hA

/-!
Example. Suppose two alarms ring on events A and B. The mass of at least one
alarm plus the mass of simultaneous alarms equals the sum of their individual
masses. Lean only needs measurability of B.

Proof. Split A into its portions outside and inside B. Replace the union by
the disjoint union of the outside portion and B. The intersection restores
the inside portion once. This splitting also works for outer mass of an
arbitrary A because a measurable set splits outer mass additively.
-/

theorem overlap_balance {A B : Set Ω} (hB : MeasurableSet B) :
    μ (A ∪ B) + μ (A ∩ B) = μ A + μ B :=
  measure_union_add_inter A hB

/-!
Theorem. The probability of seeing at least one alarm is bounded by the sum of
the individual probabilities. The same bound holds for outer masses of any
countable family of subsets.

Proof. For measurable sets, remove all earlier sets from each successively.
The remainders are disjoint, have the same union and have masses bounded by
the original terms. Apply countable additivity. For arbitrary sets, take a
measurable superset of equal outer mass for each term and use monotonicity.
Such an envelope comes from intersecting measurable covers whose masses approach
the infimum defining outer mass. For infinite outer mass use the whole space.
-/

theorem countable_subadditivity (A : ℕ → Set Ω) :
    μ (⋃ n, A n) ≤ ∑' n, μ (A n) :=
  measure_iUnion_le A

/-!
Example. A uniform draw in the interval open at zero and closed at one can
be modeled by restricting length to that interval. This is a probability measure.

Proof. Restriction evaluates a set by intersecting it with the restricting
interval before measuring. The whole line therefore receives mass 1 − 0 = 1.
-/

theorem unit_interval_probability : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Ioc]⟩

/-!
Exercise. For a uniform draw as above and cutoffs a ≥ 0 and b ≤ 1, calculate
the probability of a draw strictly greater than a and at most b.

Hint. Test the order b ≤ a as well.

Solution. Every point satisfying the two inequalities is already in the
sampling interval. Restriction leaves this event unchanged. Its length is b − a
if a < b and zero otherwise. The positive part handles both orders at once.
-/

theorem unit_interval_measure_of_subinterval {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    (volume.restrict (Ioc (0 : ℝ) 1)) (Ioc a b) = ENNReal.ofReal (b - a) := by
  rw [Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc ha hb), Real.volume_Ioc]

/-!
Theorem. For decreasing measurable events in a finite measure space, the
masses converge to the mass of their intersection.

Proof. Take complements. They increase, and their successive disjoint
increments, starting with the first complement, have union equal to the union
of the complements. Countable additivity identifies the limiting partial
sum with the mass of that union. Subtract the partial sums and their limit
from the same finite total to return to the original events.
-/

theorem continuity_from_above [IsFiniteMeasure μ] {A : ℕ → Set Ω}
    (hm : ∀ n, MeasurableSet (A n)) (hA : Antitone A) :
    Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (⋂ n, A n))) :=
  tendsto_measure_iInter_atTop (fun n ↦ (hm n).nullMeasurableSet) hA
    ⟨0, measure_ne_top _ _⟩

/-!
Workshop. A detector can fail at trial n on event Aₙ. Suppose the sum of the
failure probabilities is finite. Prove that infinitely many failures have
probability zero.

Hint. An outcome with infinitely many failures has a failure after every cutoff.

Solution. The event in question, the limit superior of the events, lies in
each tail union. Its mass is bounded by the corresponding tail sum by countable
subadditivity. The tails of a convergent nonnegative series tend to zero.
A nonnegative mass bounded by all those tails must vanish. This proof works
for outer mass too, even without measurability of the individual sets.
-/

theorem first_borel_cantelli {A : ℕ → Set Ω} (hs : (∑' n, μ (A n)) ≠ ∞) :
    μ (limsup A atTop) = 0 :=
  measure_limsup_atTop_eq_zero hs

end Events

/-!
## 2. Measuring an observation

An observation T carries outcomes in Ω into a space E of readings. The inverse
image of B is the set of outcomes whose readings belong to B. The observation
is measurable if every measurable B has measurable inverse image. Its law,
also called its pushforward, is the measure on E obtained by assigning B the
mass of that inverse image.

Scope. We construct laws on measurable spaces. A family C generates the
smallest σ-algebra containing it, written generateFrom C. A π-system is a
family closed under intersections of two members when the intersection is
nonempty. We will use one containing the whole space to identify finite laws.
-/

section Observations

variable {Ω E G : Type*} [MeasurableSpace Ω]

/-!
Lemma. To verify measurability into a generated σ-algebra, it suffices to
check inverse images of its generators.

Proof. Collect all sets whose inverse images are measurable. The inverse
image of the whole space is Ω and inverse images commute with complements
and countable unions. The collection is a σ-algebra containing each generator,
so minimality includes the entire generated σ-algebra.
-/

theorem measurable_on_generators {C : Set (Set E)} {f : Ω → E}
    (h : ∀ A ∈ C, MeasurableSet (f ⁻¹' A)) : @Measurable Ω E _ (generateFrom C) f :=
  measurable_generateFrom h

/-!
Lemma. Measurable processing of a measurable reading is measurable.

Proof. For any measurable output event, first pull back through the processing
map and then through the reading. Both steps preserve measurability. Their
result is the inverse image under the composite.
-/

theorem composition_measurable [MeasurableSpace E] [MeasurableSpace G] {f : Ω → E}
    {g : E → G} (hf : Measurable f) (hg : Measurable g) : Measurable (g ∘ f) :=
  hg.comp hf

/-!
Theorem. The mass of a measurable event under the law of a measurable
observation is the mass of its inverse image.

Proof. Assign to each measurable event the mass of its inverse image. The empty
set pulls back to the empty set and disjoint unions pull back to disjoint
unions. Thus these assignments define a measure. The pushforward construction
agrees with these prescribed values on the measurable sets.
-/

theorem pushforward_on_events [MeasurableSpace E] (μ : Measure Ω) {f : Ω → E}
    (hf : Measurable f) {A : Set E} (hA : MeasurableSet A) :
    Measure.map f μ A = μ (f ⁻¹' A) :=
  Measure.map_apply hf hA

/-!
Example. Calibrate a measurement X using a measurable function g. Taking the
law first and calibrating afterwards gives the same measure as taking the law
of the calibrated measurement.

Proof. Test both measures on a measurable set B. The first takes two inverse
images, through g and then X. The second takes a single inverse image through
their composite. The resulting events coincide point by point. Measures
are equal if they agree on every measurable set.
-/

theorem law_of_processing [MeasurableSpace E] [MeasurableSpace G]
    (μ : Measure Ω) {X : Ω → E} {g : E → G} (hX : Measurable X) (hg : Measurable g) :
    (μ.map X).map g = μ.map (g ∘ X) := by
  ext B hB
  rw [pushforward_on_events _ hg hB, pushforward_on_events _ hX (hg hB),
    pushforward_on_events _ (composition_measurable hX hg) hB]
  rfl

/-!
Exercise. Express the mass up to and including threshold b under the law of a
real reading X using only an event in Ω.

Hint. The half-line ending at b is closed, hence Borel.

Solution. Pull the half-line back through X. Its inverse image consists exactly
of the outcomes satisfying X ≤ b. Apply the pushforward formula.
-/

theorem threshold_probability (μ : Measure Ω) {X : Ω → ℝ} (hX : Measurable X) (b : ℝ) :
    μ.map X (Iic b) = μ {ω | X ω ≤ b} :=
  pushforward_on_events _ hX measurableSet_Iic

/-!
Theorem. If a finite measure and another measure agree on a generating
π-system containing the whole space, the two measures coincide.

Proof. Agreement on Ω makes both totals finite and equal. The sets of agreement
contain Ω and are closed under differences of nested members by subtraction
and under countable disjoint unions by additivity. Call a family with these
three properties a Dynkin system. Let D be the smallest such system containing
the tests. For a fixed test A, the members B of D with A ∩ B in D again form
a Dynkin system containing the tests, since the empty set belongs to D. Thus
each test intersects every member of D inside D. Fixing an arbitrary member
instead and repeating this argument now gives intersection closure for all of D.
Complements and intersections give finite unions, and disjointifying gives
countable unions. Hence D is a σ-algebra and agreement extends to every event.
-/

theorem equal_on_tests {μ ν : Measure Ω} [IsFiniteMeasure μ]
    {C : Set (Set Ω)} (hg : ‹MeasurableSpace Ω› = generateFrom C) (hp : IsPiSystem C)
    (hu : univ ∈ C) (h : ∀ A ∈ C, μ A = ν A) : μ = ν := by
  exact Measure.ext_of_generateFrom_of_iUnion C (fun _ : ℕ ↦ univ) hg hp
    (Set.iUnion_const univ) (fun _ ↦ hu) (fun _ ↦ measure_ne_top _ _) h

/-!
Workshop. Two measurable sensors on one probability space have equal
probabilities of registering in each test set of a generating π-system
containing the whole output space. Show that their laws are identical.

Hint. Apply the preceding theorem in the space of readings.

Solution. Both laws have total one because the inverse image of the whole
output space is Ω. Every test is measurable by generation, so each sensor's
probability for that test is exactly the corresponding law's mass. The
hypothesis gives agreement on tests and the theorem extends it to all events.
-/

theorem identify_laws [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → E} (hX : Measurable X) (hY : Measurable Y)
    {C : Set (Set E)} (hg : ‹MeasurableSpace E› = generateFrom C) (hp : IsPiSystem C)
    (hu : univ ∈ C) (h : ∀ A ∈ C, μ (X ⁻¹' A) = μ (Y ⁻¹' A)) : μ.map X = μ.map Y := by
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  apply equal_on_tests hg hp hu
  intro A hA
  have ha : MeasurableSet A := hg ▸ measurableSet_generateFrom hA
  rw [pushforward_on_events _ hX ha, pushforward_on_events _ hY ha, h A hA]

end Observations

/-!
## 3. Integrals and limits

A simple function has finitely many values on measurable pieces. Integrate a
nonnegative simple function by multiplying each value by the measure of its
piece and adding. The nonnegative integral ∫⁻ of f is the supremum of these
sums over all simple functions between zero and f. For a real function subtract
the integrals of the positive and negative parts when both are finite. This is
the ordinary integral ∫. Integrability means measurability up to a null set
and finite integral of the absolute value.

Scope. We first allow infinite nonnegative integrals. In signed formulas we
require integrability. Modifying a measurable function on a null set preserves
its integral since simple approximants may be set to zero on a measurable null
envelope of the exceptional set. On the real line strong measurability agrees
with ordinary Borel measurability.
-/

section Integration

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-!
Lemma. An almost everywhere inequality between nonnegative functions passes
to their integrals.

Proof. Remove a measurable null envelope of the exceptional set. Every simple
function below the smaller function, set to zero on the envelope, now lies
below the larger one. Take the supremum of their unchanged integrals.
-/

theorem nonnegative_integral_monotone {f g : Ω → ℝ≥0∞} (h : f ≤ᵐ[μ] g) :
    (∫⁻ x, f x ∂μ) ≤ ∫⁻ x, g x ∂μ :=
  lintegral_mono_ae h

/-!
Theorem. For a sequence of measurable nonnegative functions increasing almost
everywhere, the integral of the pointwise supremum equals the supremum of
the integrals.

Proof. Ignore the exceptional null set. Monotonicity gives one inequality.
Take any finite-valued nonnegative simple function s below the supremum and
a constant c strictly between zero and one. The sets where the nth function
dominates c times s increase to the whole space. On each piece of s their masses
increase to the mass of that piece by countable additivity on the successive
increments. The supremum of the integrals is therefore at least c times the
integral of s. Let c increase to one and take the supremum over s. Simple
functions with infinite values give the same supremum by truncating them.
-/

theorem monotone_convergence {f : ℕ → Ω → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hm : ∀ᵐ x ∂μ, Monotone (fun n ↦ f n x)) :
    (∫⁻ x, ⨆ n, f n x ∂μ) = ⨆ n, ∫⁻ x, f n x ∂μ :=
  lintegral_iSup_ae hf (fun n ↦ hm.mono (fun _ hx ↦ hx (Nat.le_succ n)))

/-!
Lemma. The integral of a nonnegative linear combination of two measurable
nonnegative functions equals the same combination of their integrals.

Proof. For simple functions pass to the common partition and distribute the
finite sums. For each general function truncate at level n and round down to
multiples of 2⁻ⁿ. These measurable approximations increase to the original
function. Apply monotone convergence to each approximation and to their
linear combination. An infinite coefficient gives zero on a zero term and
infinity as soon as the corresponding term is positive.
-/

theorem nonnegative_integral_linear {f g : Ω → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (a b : ℝ≥0∞) :
    (∫⁻ x, a * f x + b * g x ∂μ) = a * (∫⁻ x, f x ∂μ) + b * (∫⁻ x, g x ∂μ) := by
  rw [lintegral_add_left (hf.const_mul a), lintegral_const_mul a hf, lintegral_const_mul b hg]

/-!
Theorem. The integral of the lower limit of measurable nonnegative functions
is at most the lower limit of their integrals.

Proof. The infimum over each tail is measurable because its strict sublevel
sets are countable unions. These infima increase to the lower limit. Each tail
infimum integrates to at most the infimum of integrals over that tail. Take
the supremum over cutoffs and apply monotone convergence on the left.
-/

theorem fatou {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    (∫⁻ x, liminf (fun n ↦ f n x) atTop ∂μ) ≤
      liminf (fun n ↦ ∫⁻ x, f n x ∂μ) atTop :=
  lintegral_liminf_le hf

/-!
Example. A nonnegative measurable cost f applied to a measurable reading T
has the same integral whether computed under its reading law or by integrating
the composed cost on Ω.

Proof. For indicators this is the pushforward formula in Chapter 2. Add the
identities over the pieces of a simple function. Finally approximate f from
below by the increasing rounded truncations. Composition preserves the
pointwise increase, so monotone convergence finishes both sides.
-/

theorem integrate_nonnegative_against_pushforward {E : Type*} [MeasurableSpace E]
    {T : Ω → E} {f : E → ℝ≥0∞} (hT : Measurable T) (hf : Measurable f) :
    (∫⁻ y, f y ∂Measure.map T μ) = ∫⁻ x, f (T x) ∂μ :=
  lintegral_map hf hT

/-!
Exercise. Exchange a countable sum and an integral for nonnegative
measurable costs, even if the total expected cost is infinite.

Hint. Compare the first n costs before passing to the full series.

Solution. The partial sums increase to the series. Their integrals are the
partial sums of the individual integrals by finite additivity of the integral.
Monotone convergence and the definition of a nonnegative series identify the
two limits.
-/

theorem integrate_nonnegative_series {f : ℕ → Ω → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) :
    (∫⁻ x, ∑' n, f n x ∂μ) = ∑' n, ∫⁻ x, f n x ∂μ :=
  lintegral_tsum (fun n ↦ (hf n).aemeasurable)

/-!
Theorem. Suppose a sequence of measurable real functions, up to null sets,
converges almost everywhere and each absolute value is bounded almost everywhere
by one integrable b. Every term and the limit are integrable, and the integrals
converge to the limit's integral.

Proof. Discard the countable union of exceptional sets. The limit g is measurable
up to a null set since pointwise real limits are measurable by countable operations
on threshold sets. Passing to limits yields the same bound on g, proving all
integrability claims. Apply the preceding lower-limit inequality to b plus each
term and then to b minus each term. Subtract the finite integral of b. This traps
the lower and upper limits of the integrals between the integral of g on both
sides, proving convergence.
-/

theorem dominated_convergence {f : ℕ → Ω → ℝ} {g b : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hb : Integrable b μ)
    (hdom : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ b x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    (∀ n, Integrable (f n) μ) ∧ Integrable g μ ∧
      Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  refine ⟨fun n ↦ hb.mono' (hf n) (hdom n), hb.mono' ?_ ?_, ?_⟩
  · exact aestronglyMeasurable_of_tendsto_ae atTop hf hlim
  · rw [← ae_all_iff] at hdom
    filter_upwards [hdom, hlim] with x hbound hx
    exact le_of_tendsto hx.norm (Eventually.of_forall hbound)
  · exact tendsto_integral_of_dominated_convergence b hf hb hdom hlim

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}

/-!
Lemma. A space is σ-finite if it has a countable measurable cover by sets of
finite mass. On the product of two such spaces a nonnegative measurable function
has the same integral in either order. The product σ-algebra is generated by
measurable rectangles and product measure multiplies the masses of their sides.

Proof. For a rectangle indicator both orders multiply the same two masses.
First restrict to finite boxes from increasing finite-mass covers. Within
each box the sets with measurable section masses satisfying both identities
form a Dynkin system by subtraction and monotone convergence for disjoint
unions. The π-system argument of Chapter 2 extends the identities to every
measurable set. Increase the boxes to the whole space. Add indicator identities
for simple functions and pass to increasing simple approximations.
-/

theorem tonelli [SigmaFinite μ] [SigmaFinite ν] {f : Ω × E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂μ.prod ν) = (∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ) ∧
    (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ y, ∫⁻ x, f (x, y) ∂μ ∂ν :=
  ⟨lintegral_prod f hf.aemeasurable, lintegral_prod_symm f hf.aemeasurable⟩

/-!
Workshop. A signed payoff depends on two coordinates. Assuming σ-finite
measures and absolute integrability on the product, justify both orders of
integration.

Hint. First integrate the absolute value to locate any problematic sections.

Solution. Choose a measurable representative. The preceding lemma shows the
inner absolute integral has finite integral in both orders. It must be finite
almost everywhere, since a positive-mass set where it is infinite would force
an infinite integral. The same lemma applied to a null envelope shows that a
change of representative affects only null sections for almost every outer
coordinate. Apply the two identities to the positive and negative parts
separately. All totals are finite, so subtraction gives both signed formulas.
-/

theorem fubini [SigmaFinite μ] [SigmaFinite ν] {f : Ω × E → ℝ}
    (hf : Integrable f (μ.prod ν)) :
    (∫ z, f z ∂μ.prod ν) = (∫ x, ∫ y, f (x, y) ∂ν ∂μ) ∧
    (∫ z, f z ∂μ.prod ν) = ∫ y, ∫ x, f (x, y) ∂μ ∂ν :=
  ⟨integral_prod f hf, integral_prod_symm f hf⟩

end Integration

/-!
## 4. Expectations and concentration

On a probability space a real random variable X is a measurable observation.
Its expectation is its integral. For an event A the indicator is one on A
and zero elsewhere. The variance of a square-integrable variable is the expected
square of its deviation from its mean. Lean's MemLp X 2 μ means measurability up
to a null set and a finite second absolute moment.

Scope. We use integrable costs for real expectations and square-integrable
readings for variance bounds. The estimates need no distributional formula.
Only the factorization result uses independence, meaning that for every pair
of measurable test sets the probability of both hits is the product of the
hit probabilities.
-/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-!
Lemma. The integral of an event indicator is the real mass of a finite-mass
event. Lean also assigns zero to both expressions for infinite event mass.

Proof. Its two pieces have values one on the event and zero on the complement.
For finite event mass only the event contributes to the defining simple sum.
For infinite event mass the indicator is not integrable, so Lean’s integral
and conversion of infinite mass to a real both return their default zero.
-/

theorem expectation_indicator {A : Set Ω} (hA : MeasurableSet A) :
    (∫ x, A.indicator (1 : Ω → ℝ) x ∂μ) = μ.real A :=
  integral_indicator_one hA

/-!
Theorem. The integral of a real linear combination of two integrable functions
is the same linear combination of their integrals.

Proof. First take differences of nonnegative integrable functions. Addition
of two differences adds their two positive contributions and their two
negative contributions separately. This computes the same signed integral
because equal differences give equal cross-sums, all finite. Positive scaling
distributes over the two integrals and a negative factor exchanges the roles
of the contributions.
-/

theorem integral_linear {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (a b : ℝ) :
    (∫ x, a * f x + b * g x ∂μ) = a * (∫ x, f x ∂μ) + b * (∫ x, g x ∂μ) := by
  rw [integral_add (hf.const_mul a) (hg.const_mul b), integral_const_mul, integral_const_mul]

/-!
Example. Alarms A and B cost a and b respectively, with both charges incurred
if both ring. Find the expected bill.

Proof. The cost is a times the first indicator plus b times the second. Both
indicators are integrable because their absolute values are bounded by one on
a probability space. Linearity and the indicator identity give aP(A) + bP(B).
This calculation explicitly charges the overlap twice.
-/

theorem two_alarm_cost [IsProbabilityMeasure μ] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (a b : ℝ) :
    (∫ x, a * A.indicator (1 : Ω → ℝ) x + b * B.indicator (1 : Ω → ℝ) x ∂μ) =
      a * μ.real A + b * μ.real B := by
  have ha : Integrable (A.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hA
  have hb : Integrable (B.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hB
  rw [integral_linear ha hb, expectation_indicator hA, expectation_indicator hB]

/-!
Theorem. The joint law of two measurable readings on a probability space is
the product of their laws exactly when the readings are independent.

Proof. On a measurable rectangle the joint law gives the probability of both
hits and the product law multiplies the separate probabilities. Thus equality
implies independence. Conversely, independence gives equality on all
rectangles. They contain the whole space, form a π-system and generate the
product σ-algebra. Apply Chapter 2 to the two finite laws.
-/

variable {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]

theorem independent_joint_law [IsProbabilityMeasure μ] {X : Ω → E} {Y : Ω → G}
    (hX : Measurable X) (hY : Measurable Y) :
    IndepFun X Y μ ↔ μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod (μ.map Y) :=
  indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable

/-!
Exercise. Compute the probability that a pair of independent readings falls
in an arbitrary measurable region B using only the two marginal laws.

Hint. For each first reading x, consider which second readings y satisfy
that the pair belongs to B.

Solution. Replace the event mass by the joint law of B and factor the law.
Integrating the indicator of B over the second coordinate gives the second
law's mass of the section at x. Integrate this number against the first law.
The nonnegative product formula of Chapter 3 justifies the calculation.
-/

theorem independent_joint_event [IsProbabilityMeasure μ] {X : Ω → E} {Y : Ω → G}
    (hX : Measurable X) (hY : Measurable Y) (hi : IndepFun X Y μ)
    {B : Set (E × G)} (hB : MeasurableSet B) :
    μ ((fun ω ↦ (X ω, Y ω)) ⁻¹' B) =
      ∫⁻ x, (μ.map Y) ((fun y ↦ (x, y)) ⁻¹' B) ∂μ.map X := by
  have hprob : IsProbabilityMeasure (μ.map Y) := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  rw [← Measure.map_apply (hX.prodMk hY) hB, (independent_joint_law hX hY).mp hi,
    Measure.prod_apply hB]

/-!
Lemma. For an integrable cost X nonnegative almost everywhere,
its integral dominates a times the real mass of the set where X reaches a.

Proof. For positive a the cost dominates a times the threshold indicator
off a null set. The threshold set has finite mass since otherwise the
integral would be infinite. Integration gives the bound. If a is nonpositive the left side is
nonpositive while the integral is nonnegative.
-/

theorem markov {X : Ω → ℝ} (hn : 0 ≤ᵐ[μ] X) (hi : Integrable X μ) (a : ℝ) :
    a * μ.real {x | a ≤ X x} ≤ ∫ x, X x ∂μ :=
  mul_meas_ge_le_integral_of_nonneg hn hi a

/-!
Theorem. For a square-integrable reading the probability of an absolute
deviation of at least a positive a from its mean is at most the variance
divided by a².

Proof. Square integrability implies integrability since the absolute value
is bounded by one plus its square. The squared deviation is integrable by
the bound twice the squared reading plus twice the squared mean. Apply the
preceding lemma to this cost with threshold a². Its expectation is the
variance, and squaring preserves order on nonnegative numbers. Divide by a².
-/

theorem chebyshev [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {a : ℝ} (ha : 0 < a) :
    μ {ω | a ≤ |X ω - ∫ x, X x ∂μ|} ≤ ENNReal.ofReal (variance X μ / a ^ 2) :=
  meas_ge_le_variance_div_sq hX ha

/-!
Workshop. Double the tolerance a in the last theorem. What happens to the
upper bound on the probability of a false alarm?

Hint. Square the entire new threshold.

Solution. The new tolerance 2a is positive. Its square is 4a², so the new
bound is one quarter of the old one. This concerns the numerical bound. The
actual probability can fall by a different factor.
-/

theorem double_tolerance [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {a : ℝ} (ha : 0 < a) :
    μ {ω | 2 * a ≤ |X ω - ∫ x, X x ∂μ|} ≤
      ENNReal.ofReal (variance X μ / (4 * a ^ 2)) := by
  have h := chebyshev hX (mul_pos (by norm_num : (0 : ℝ) < 2) ha)
  rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  exact h

end Moments

/-!
## 5. Convergence of laws

Weak convergence of probability laws means convergence of the integrals of
every bounded continuous real test function. We write νₙ for the approximating
laws and μ for the limiting law. The lower limit of a sequence is the supremum
of its tail infima. The upper limit is the infimum of its tail suprema.

Scope. We work with Borel probability measures on metric spaces. For a set A,
its interior is the largest open set it contains and its closure the smallest
closed set containing it. The boundary, called frontier in Lean, is the closure
minus the interior. For a law on the real line the cumulative distribution
function F at x is the probability of the half-line ending at x, including x.
-/

section Limits

variable {E G : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetricSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : ProbabilityMeasure E} {ν : ℕ → ProbabilityMeasure E}

/-!
Lemma. Convergence in the topology on probability measures is equivalent to
weak convergence as defined above.

Proof. A basic neighborhood of a law imposes finitely many open interval
constraints on test integrals. Convergence implies each individual constraint
eventually holds. Conversely, for finitely many constraints take the largest
of the finitely many required cutoffs, or zero for an empty list.
-/

theorem weak_iff_bounded_continuous_integrals :
    Tendsto ν atTop (𝓝 μ) ↔
      ∀ f : BoundedContinuousFunction E ℝ, Tendsto (fun n ↦ ∫ x, f x ∂(ν n : Measure E)) atTop
        (𝓝 (∫ x, f x ∂(μ : Measure E))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto

/-!
Theorem. Weak convergence is equivalent to the upper limit inequality on
every closed set F, namely that the upper limit of νₙ(F) is at most μ(F).

Proof. The empty set is immediate. Otherwise, approximate its indicator from
above by the positive part of one minus k times the distance to F. Distance
is continuous by the triangle inequality and positive off a closed set.
For fixed k, pass to the limit in the approximating integral, then let k
increase using dominated convergence under μ with bound one.

Conversely, take complements to get the corresponding lower inequality on
open sets. For a bounded continuous test function, cut its bounded range
into finitely many intervals of arbitrarily small mesh with endpoints of
zero mass under the test's limiting law. This is possible because at most
finitely many values have mass at least 1/k for each positive integer k,
so the exceptional values are countable. The preimage of each interval
lies between its open and closed versions, which have the same limiting
mass. The two inequalities squeeze its mass to that limit. The resulting
finite step sums converge and approximate all test integrals within the mesh.
Let the mesh shrink to zero.
-/

theorem weak_iff_closed_limsup :
    Tendsto ν atTop (𝓝 μ) ↔ ∀ F : Set E, IsClosed F →
      limsup (fun n ↦ (ν n : Measure E) F) atTop ≤ (μ : Measure E) F :=
  ⟨fun h _ hF ↦ ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hF,
    tendsto_of_forall_isClosed_limsup_le'⟩

/-!
Lemma. Under weak convergence, any set with boundary of limiting mass zero
has convergent masses, including outer masses.

Proof. Its interior and closure differ only by a null set. The open lower
bound from taking complements and the closed upper bound from the theorem
squeeze the masses to the common value.
-/

theorem weak_continuity_set (h : Tendsto ν atTop (𝓝 μ))
    {A : Set E} (hA : (μ : Measure E) (frontier A) = 0) :
    Tendsto (fun n ↦ (ν n : Measure E) A) atTop (𝓝 ((μ : Measure E) A)) :=
  ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hA

/-!
Theorem. A measurable map continuous almost everywhere for the limiting law
preserves weak convergence under pushforward.

Proof. For closed F in the target let A be its inverse image. At a continuity
point in the closure of A, the image belongs to the closure of F and therefore
to F. Thus closure adds only a null set under the limiting law. Bound the
approximating masses of A by the masses of its closure, apply the closed-set
inequality, then remove the closure. The pushforward formula turns this into
the desired closed-set inequality on the target.
-/

theorem weak_mapping (h : Tendsto ν atTop (𝓝 μ)) {f : E → G} (hf : Measurable f)
    (hc : ∀ᵐ x ∂(μ : Measure E), ContinuousAt f x) :
    Tendsto (fun n ↦ (ν n).map f) atTop (𝓝 (μ.map f)) := by
  apply (weak_iff_closed_limsup (E := G)).mpr
  intro F hF
  simp_rw [ProbabilityMeasure.map_apply' _ hf.aemeasurable hF.measurableSet]
  have heq : (μ : Measure E) (closure (f ⁻¹' F)) = (μ : Measure E) (f ⁻¹' F) := by
    apply measure_congr
    filter_upwards [hc] with x hx
    exact ⟨fun hx' ↦
      closure_minimal (image_preimage_subset f F) hF (mem_closure_image hx hx'),
      fun hy ↦ subset_closure (show x ∈ f ⁻¹' F from hy)⟩
  calc
    _ ≤ limsup (fun n ↦ (ν n : Measure E) (closure (f ⁻¹' F))) atTop :=
      limsup_le_limsup (Eventually.of_forall fun n ↦ measure_mono subset_closure)
    _ ≤ (μ : Measure E) (closure (f ⁻¹' F)) :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h isClosed_closure
    _ = _ := heq

/-!
Example. A real cumulative distribution is continuous at x exactly when
the limiting law gives zero mass to the singleton x.

Proof. The half-lines ending at x + 1/(n + 1) decrease to the half-line ending
at x. Continuity from above gives right continuity. The half-lines ending at
x − 1/(n + 1) increase to the open half-line ending there, so their masses tend
to its probability by the disjoint increment argument. The difference between
the value and its left limit is precisely the singleton mass.
-/

theorem cdf_continuous_iff_atom_free (μ : ProbabilityMeasure ℝ) (x : ℝ) :
    ContinuousAt (cdf (μ : Measure ℝ)) x ↔ (μ : Measure ℝ) {x} = 0 := by
  let F := cdf (μ : Measure ℝ)
  change ContinuousAt F x ↔ (μ : Measure ℝ) {x} = 0
  have hbelow : Function.leftLim F x ≤ F x := F.mono.leftLim_le le_rfl
  rw [F.mono.continuousAt_iff_leftLim_eq_rightLim, F.rightLim_eq,
    ← measure_cdf (μ : Measure ℝ), StieltjesFunction.measure_singleton]
  change Function.leftLim F x = F x ↔ ENNReal.ofReal (F x - Function.leftLim F x) = 0
  rw [ENNReal.ofReal_eq_zero, sub_nonpos]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm hbelow h⟩

/-!
Exercise. Suppose the probability laws νₙ converge weakly to μ.
Prove convergence of the cumulative probabilities at every
continuity point of the limiting distribution function.

Hint. Locate the boundary of the half-line.

Solution. The boundary is contained in the singleton consisting of its
endpoint. Its limiting mass vanishes by the preceding equivalence. Apply the
boundary lemma and convert the finite masses to real numbers, a continuous
operation at a finite limit.
-/

theorem weak_implies_cdf_convergence {μ : ProbabilityMeasure ℝ} {ν : ℕ → ProbabilityMeasure ℝ}
    (h : Tendsto ν atTop (𝓝 μ)) {x : ℝ} (hx : ContinuousAt (cdf (μ : Measure ℝ)) x) :
    Tendsto (fun n ↦ cdf (ν n : Measure ℝ) x) atTop (𝓝 (cdf (μ : Measure ℝ) x)) := by
  have hb : (μ : Measure ℝ) (frontier (Iic x)) = 0 :=
    measure_mono_null (frontier_Iic_subset x) ((cdf_continuous_iff_atom_free μ x).mp hx)
  have hl := weak_continuity_set h hb
  simpa only [cdf_eq_real, measureReal_def, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure ℝ) (Iic x))).comp hl

/-!
Workshop. Conversely, assume convergence of distribution functions at each
continuity point of the limit. Prove weak convergence.

Hint. Use differences of two cumulative probabilities on half-open intervals.

Solution. Only countably many points can have positive mass, as in the
closed-set proof. The remaining points are dense. On every interval open
at the left and closed at the right with both endpoints in this dense set,
the mass is the difference of the two cumulative probabilities. These
interval masses therefore converge. Choose a countable dense subset of the
allowed endpoints by taking one in each rational open interval. Each open
set is a countable union of the resulting intervals contained inside it.
Masses of their finite unions converge by splitting at the finitely many
endpoints. The lower limit of the masses of the open set dominates each such
finite limiting mass. Increase the finite unions to the full open set and
take complements to apply the closed-set criterion.
-/

theorem cdf_convergence_implies_weak {μ : ProbabilityMeasure ℝ} {ν : ℕ → ProbabilityMeasure ℝ}
    (h : ∀ x, ContinuousAt (cdf (μ : Measure ℝ)) x →
      Tendsto (fun n ↦ cdf (ν n : Measure ℝ) x) atTop (𝓝 (cdf (μ : Measure ℝ) x))) :
    Tendsto ν atTop (𝓝 μ) := by
  let C : Set ℝ := {x | ContinuousAt (cdf (μ : Measure ℝ)) x}
  have hd : Dense C := by
    have hc := Set.Countable.dense_compl ℝ (monotone_cdf (μ : Measure ℝ)).countable_not_continuousAt
    simpa only [C, Set.compl_ofPred, not_not] using hc
  apply (isPiSystem_Ioc_mem C C).tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨a, _, b, _, _, rfl⟩
    exact measurableSet_Ioc
  · intro U hU x hx
    obtain ⟨l, u, hx', hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
    obtain ⟨a, ha, haC⟩ := hd.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hx'.1)
    obtain ⟨b, hb, hbC⟩ := hd.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hx'.2)
    exact ⟨Ioc a b, ⟨a, haC, b, hbC, ha.2.trans hb.1, rfl⟩,
      Ioc_mem_nhds ha.2 hb.1, fun y hy ↦ hsub ⟨ha.1.trans hy.1, hy.2.trans_lt hb.2⟩⟩
  · rintro _ ⟨a, ha, b, hb, hab, rfl⟩
    have hmass (ρ : ProbabilityMeasure ℝ) :
        cdf (ρ : Measure ℝ) b - cdf (ρ : Measure ℝ) a = (ρ : Measure ℝ).real (Ioc a b) := by
      rw [cdf_eq_real, cdf_eq_real, ← Iic_sdiff_Iic,
        measureReal_sdiff (Set.Iic_subset_Iic.mpr hab.le) measurableSet_Iic]
    have hl := (h b hb).sub (h a ha)
    simp_rw [hmass] at hl
    simpa only [Function.comp_def, measureReal_def, ENNReal.toNNReal_toReal_eq,
      ProbabilityMeasure.coeFn_def] using (continuous_real_toNNReal.tendsto _).comp hl

end Limits

/-!
## 6. Densities and conditional information

A density w relative to ν is a measurable nonnegative weight. It assigns
each measurable A the integral of w over A. A measure μ is absolutely
continuous with respect to ν, written μ ≪ ν, if every ν-null set is μ-null.
For conditioning we return to probability P. A smaller σ-algebra m describes
what an observer can distinguish.

Scope. We use σ-finite measures for densities. We take Mathlib's constructions
of the Radon–Nikodym derivative and conditional expectation as background,
including their defining integration identities. We prove how to recover
measures, identify conditional means and combine observations. Equality of
conditional expectations is generally almost sure.
-/

section Densities

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}

/-!
Theorem. If μ ≪ ν and both measures are σ-finite, there is a measurable
nonnegative extended weight whose ν-integral over every event A gives μ(A).

Proof. Take the Radon–Nikodym derivative of μ with respect to ν. Its
decomposition identity writes μ as ν weighted by this derivative plus a
singular part carried on a ν-null set. Absolute continuity gives that set
μ-mass zero. The singular part is dominated by μ and hence vanishes. Evaluate
the remaining weighted measure on A to obtain the asserted formula.
-/

theorem radon_nikodym [SigmaFinite μ] [SigmaFinite ν] (h : μ ≪ ν) :
    ∃ f : Ω → ℝ≥0∞, Measurable f ∧ ∀ A, MeasurableSet A →
      μ A = ∫⁻ x in A, f x ∂ν := by
  refine ⟨μ.rnDeriv ν, μ.measurable_rnDeriv ν, fun A hA ↦ ?_⟩
  calc
    μ A = ν.withDensity (μ.rnDeriv ν) A := congrArg (fun m : Measure Ω ↦ m A)
      (Measure.withDensity_rnDeriv_eq μ ν h).symm
    _ = _ := withDensity_apply _ hA

/-!
Lemma. Two measurable weights producing the same measure over a σ-finite
base agree almost everywhere.

Proof. If one weight exceeds the other on a positive-mass set, then on a
positive-mass subset the smaller is below a rational a and the larger above
a rational b greater than a, by countability. Intersect with one member of a
finite-mass cover retaining positive mass. The first integral on this set
is bounded above by a times its mass and the second below by b times its mass.
This contradicts agreement. Exchange the weights for the other inequality.
-/

theorem density_unique [SigmaFinite ν] {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (he : ν.withDensity f = ν.withDensity g) :
    f =ᵐ[ν] g := by
  have H := ν.rnDeriv_withDensity hf
  rw [he] at H
  exact H.symm.trans (ν.rnDeriv_withDensity hg)

end Densities

section Information

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {m : MeasurableSpace Ω}

/-!
Definition. For an integrable real X its conditional expectation given m is
an integrable m-measurable forecast having the same integral as X on each
m-event. We use the existence of this forecast from Mathlib.

Lemma. Integrating the conditional expectation over a given m-event A yields
the integral of X over A.

Proof. The defining restricted integration identity tests the forecast
against every observable event. Apply that identity to the given event A,
which belongs to the ambient σ-algebra because m is smaller. The finite
probability measure remains finite when restricted to the observer's events.
-/

theorem cond_exp_integral_identity (hm : m ≤ mΩ) {X : Ω → ℝ} (hX : Integrable X P)
    {A : Set Ω} (hA : MeasurableSet[m] A) :
    (∫ x in A, P[X | m] x ∂P) = ∫ x in A, X x ∂P :=
  setIntegral_condExp hm hX hA

/-!
Theorem. An integrable m-measurable forecast Y satisfying all these
integration tests agrees almost surely with the conditional expectation.

Proof. Both forecasts integrate to the same value over the observable set
where the first exceeds the second. Their nonnegative difference there has
integral zero. If positive on a set of positive mass, it would exceed 1/n
on a positive-mass subset for some positive n, contradicting zero integral.
Reverse their roles to eliminate the opposite strict inequality.
-/

theorem cond_exp_unique (hm : m ≤ mΩ) {X Y : Ω → ℝ} (hX : Integrable X P)
    (hY : Integrable Y P) (hYm : StronglyMeasurable[m] Y)
    (h : ∀ A, MeasurableSet[m] A → (∫ x in A, Y x ∂P) = ∫ x in A, X x ∂P) :
    Y =ᵐ[P] P[X | m] :=
  ae_eq_condExp_of_forall_setIntegral_eq hm hX (fun _ _ _ ↦ hY.integrableOn)
    (fun A hA _ ↦ h A hA) hYm.aestronglyMeasurable

/-!
Example. A constant forecast is unchanged by conditioning.

Proof. A constant is measurable for every observer and already has the desired
integrals. Uniqueness gives almost sure equality. For an already measurable
integrable input Mathlib's chosen version returns the input itself, yielding
the pointwise equality here.
-/

theorem cond_exp_constant (hm : m ≤ mΩ) (c : ℝ) :
    P[(fun _ : Ω ↦ c) | m] = fun _ ↦ c :=
  condExp_const hm c

/-!
Exercise. Define conditional probability by conditioning the indicator of an
ambient event. Show that its values lie between zero and one almost surely.

Hint. Compare the indicator with both constants before testing integrals.

Solution. The indicator is integrable and bounded by zero from below and one
from above. A negative conditional forecast on a positive-mass observable set
would give a negative integral there, contrary to the indicator identity.
Likewise, on a set where it exceeded one, subtracting one would give a
strictly positive integral contrary to the upper bound. Discard both null
sets simultaneously.
-/

theorem cond_probability_bounds (hm : m ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[mΩ] A) :
    ∀ᵐ x ∂P, 0 ≤ P[A.indicator (1 : Ω → ℝ) | m] x ∧ P[A.indicator (1 : Ω → ℝ) | m] x ≤ 1 := by
  let f : Ω → ℝ := A.indicator 1
  have hf : Integrable f P := (integrable_const 1).indicator hA
  have h₀ : 0 ≤ᵐ[P] P[f | m] := condExp_nonneg (Eventually.of_forall fun x ↦ by
    change 0 ≤ A.indicator (1 : Ω → ℝ) x
    exact indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have h₁ : P[f | m] ≤ᵐ[P] P[(fun _ : Ω ↦ (1 : ℝ)) | m] :=
    condExp_mono hf (integrable_const 1) (Eventually.of_forall fun x ↦ by
      change A.indicator (1 : Ω → ℝ) x ≤ 1
      by_cases hx : x ∈ A <;> simp [Set.indicator, hx])
  rw [condExp_const hm] at h₁
  exact h₀.and h₁

/-!
Theorem. If the first observer has less information than the second,
conditioning an integrable forecast first on the second and then on the first
agrees almost surely with conditioning directly on the first.

Proof. Test the doubly conditioned forecast on any first-observer event.
Remove the outer conditioning by its integration identity. This event also
belongs to the second observer, so remove the inner conditioning in the same
way. The resulting integral is that of the original input. Use uniqueness
for the first observer.
-/

theorem tower {m₁ m₂ : MeasurableSpace Ω} (hle : m₁ ≤ m₂) (hm₂ : m₂ ≤ mΩ)
    {X : Ω → ℝ} (hX : Integrable X P) :
    P[P[X | m₂] | m₁] =ᵐ[P] P[X | m₁] := by
  let : MeasurableSpace Ω := mΩ
  refine cond_exp_unique (mΩ := mΩ) (hle.trans hm₂) hX
    integrable_condExp stronglyMeasurable_condExp ?_
  intro A hA
  exact (setIntegral_condExp (hle.trans hm₂) integrable_condExp hA).trans
    (setIntegral_condExp hm₂ hX (hle A hA))

/-!
Workshop. Average an observer's conditional probability over all outcomes.
What number is recovered?

Hint. Every observer can distinguish the whole space as an event.

Solution. Use the whole space in the integration identity for the indicator.
The restricted integrals become ordinary integrals, and the original
indicator integrates to the event probability. Thus the average forecast
recovers the unconditional probability.
-/

theorem recover_probability (hm : m ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[mΩ] A) :
    (∫ x, P[A.indicator (1 : Ω → ℝ) | m] x ∂P) = P.real A := by
  let : MeasurableSpace Ω := mΩ
  rw [integral_condExp hm, integral_indicator_one hA]

end Information

/-!
## 7. Processes and sample paths

A stochastic process is a family of readings Xₜ indexed by times in T.
Fixing the outcome ω gives a path, the function sending t to Xₜ at ω.
The path space carries the product σ-algebra generated by cylinders. A
cylinder tests a measurable condition on the values at finitely many times.
The finite-dimensional law is the law of this finite vector of values.

Scope. We distinguish equality of path laws, almost sure equality at each
fixed time, and simultaneous almost sure equality. When using path laws we
assume the path map is measurable up to a null set. The last argument uses
continuous paths only on a full-measure set of outcomes.
-/

section Paths

variable {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : T → Ω → ℝ}

/-!
Lemma. The finite-dimensional laws of a process with almost everywhere
measurable coordinates are consistent. Restricting a larger vector to a
smaller set of times produces the law of the smaller vector.

Proof. A finite list of coordinates admits measurable versions simultaneously
off a finite union of null sets. Projection onto a smaller list is measurable.
Apply the processing identity from Chapter 2 to these versions. The composite
is exactly the smaller list, and changing the versions on null sets leaves
all the laws unchanged.
-/

theorem process_laws_consistent (hX : ∀ t, AEMeasurable (X t) P) :
    IsProjectiveMeasureFamily (fun I : Finset T ↦ P.map (fun ω ↦ I.restrict (X · ω))) :=
  isProjectiveMeasureFamily_map_restrict hX

/-!
Theorem. Under a finite measure, two processes have the same path law exactly
when all their finite-dimensional laws agree.

Proof. Equal laws remain equal after restriction to any finite list of times.
Conversely, the finite laws give the masses of every cylinder. Intersect two
cylinders by taking the union of their time lists and requiring both tests
on the resulting vector. Thus cylinders form a generating π-system containing
the whole space. The finite-measure uniqueness theorem in Chapter 2 applies.
-/

theorem process_law_iff_finite_laws [IsFiniteMeasure P]
    (hX : AEMeasurable (fun ω ↦ (X · ω)) P)
    (hY : AEMeasurable (fun ω ↦ (Y · ω)) P) :
    P.map (fun ω ↦ (X · ω)) = P.map (fun ω ↦ (Y · ω)) ↔
      ∀ I : Finset T, P.map (fun ω ↦ I.restrict (X · ω)) =
        P.map (fun ω ↦ I.restrict (Y · ω)) :=
  map_eq_iff_forall_finset_map_restrict_eq hX hY

/-!
Example. Suppose the two readings agree almost surely at each fixed time.
Such processes are called modifications. They have the same path law under
a finite measure.

Proof. For any one finite list of times discard the union of the corresponding
null exceptions. The vectors agree on the remaining outcomes, so their
laws agree. Apply the finite-dimensional criterion. The exceptional set can
still depend on the chosen list.
-/

theorem modification_same_law [IsFiniteMeasure P]
    (hX : AEMeasurable (fun ω ↦ (X · ω)) P)
    (hY : AEMeasurable (fun ω ↦ (Y · ω)) P)
    (h : ∀ t, X t =ᵐ[P] Y t) :
    P.map (fun ω ↦ (X · ω)) = P.map (fun ω ↦ (Y · ω)) :=
  (process_law_iff_finite_laws hX hY).mpr (map_restrict_eq_of_forall_ae_eq h)

/-!
Theorem. Each measurable set of paths has membership determined by the
values on some countable set of times.

Proof. Cylinders have this property with their finite time lists. The empty
set needs no times and taking a complement preserves the same test times.
For a countable union take the union of all the countable test lists.
Agreement there decides membership in every constituent and hence their union.
These closure rules cover the generated σ-algebra.
-/

theorem measurable_event_countable_coordinates {A : Set (T → ℝ)} (hA : MeasurableSet A) :
    ∃ D : Set T, D.Countable ∧
      ∀ f g : T → ℝ, EqOn f g D → (f ∈ A ↔ g ∈ A) := by
  rw [← generateFrom_measurableCylinders (α := fun _ : T ↦ ℝ)] at hA
  refine MeasurableSpace.generateFrom_induction _
    (fun A _ ↦ ∃ D : Set T, D.Countable ∧
      ∀ f g : T → ℝ, EqOn f g D → (f ∈ A ↔ g ∈ A)) ?_ ?_ ?_ ?_ A hA
  · intro A h _
    obtain ⟨I, U, _, rfl⟩ := (mem_measurableCylinders A).mp h
    refine ⟨I, I.countable_toSet, fun f g he ↦ ?_⟩
    have hrestrict : I.restrict f = I.restrict g := funext fun i ↦ he i.property
    change I.restrict f ∈ U ↔ I.restrict g ∈ U
    rw [hrestrict]
  · exact ⟨∅, countable_empty, fun _ _ _ ↦ Iff.rfl⟩
  · intro A _ ih
    obtain ⟨D, hc, he⟩ := ih
    exact ⟨D, hc, fun f g h ↦ not_congr (he f g h)⟩
  · intro A _ ih
    choose D hc he using ih
    refine ⟨⋃ n, D n, countable_iUnion hc, fun f g h ↦ ?_⟩
    simp only [mem_iUnion]
    exact exists_congr fun n ↦ he n f g (h.mono (subset_iUnion D n))

/-!
Exercise. On all real functions of real time, show that the set of continuous
paths is not measurable for the product σ-algebra.

Hint. A countable set of observation times misses at least one real time.

Solution. If the event were measurable, choose its countable determining set
and a time outside it. Compare the zero path with the path equal to one only
at that time and zero elsewhere. The test times cannot distinguish the two.
Yet a continuous function equal to zero on the dense complement of a point
must vanish everywhere. The second path violates this conclusion.
-/

theorem continuous_paths_not_cylinder_measurable :
    ¬ MeasurableSet {f : ℝ → ℝ | Continuous f} := by
  classical
  intro h
  obtain ⟨D, hc, he⟩ := measurable_event_countable_coordinates h
  have hnot : D ≠ univ := fun hD ↦ (not_countable_univ (α := ℝ)) (hD ▸ hc)
  obtain ⟨x, hx⟩ : ∃ x, x ∉ D := by
    by_contra! hall
    exact hnot (eq_univ_of_forall hall)
  let spike : ℝ → ℝ := fun t ↦ if t = x then 1 else 0
  have hagree : EqOn (fun _ ↦ 0) spike D := by
    intro t ht
    have ht' : t ≠ x := fun e ↦ hx (e ▸ ht)
    simp [spike, ht']
  have hcont : Continuous spike := (he _ _ hagree).mp (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
  have heq : spike = fun _ ↦ 0 :=
    Continuous.ext_on (dense_compl_singleton x) hcont continuous_const (by
      intro t ht
      have ht' : t ≠ x := ht
      simp [spike, ht'])
  have := congrFun heq x
  simp [spike] at this

/-!
Lemma. If time is countable, modifications are indistinguishable, meaning
that almost every outcome gives equal paths for all times at once.

Proof. Unite the exceptional null sets over all times. Countable
subadditivity makes that union null. Each remaining outcome works
simultaneously for all coordinates.
-/

theorem countable_modifications [Countable T] (h : ∀ t, X t =ᵐ[P] Y t) :
    Indistinguishable P X Y :=
  ae_all_iff.mpr h

/-!
Workshop. Suppose the paths of both detectors are almost surely continuous.
At each time in a fixed countable dense set the detectors agree almost surely.
Show that they are indistinguishable, even with uncountably many times.

Hint. First make agreement simultaneous only on the chosen dense set.

Solution. Remove the two exceptional sets for continuity and the countably
many exceptional sets for agreement. For any remaining outcome the equality
set of the two continuous paths is closed because distinct real values can
be separated by disjoint open intervals. The equality set contains the dense
set and therefore its closure, the entire time domain. The one exceptional
set discarded at the start works for all times.
-/

theorem continuous_modifications_indistinguishable [TopologicalSpace T] {D : Set T} (hc : D.Countable) (hd : Dense D)
    (hX : ∀ᵐ ω ∂P, Continuous (X · ω)) (hY : ∀ᵐ ω ∂P, Continuous (Y · ω))
    (h : ∀ t ∈ D, X t =ᵐ[P] Y t) : Indistinguishable P X Y := by
  have := hc.to_subtype
  have ht : ∀ᵐ ω ∂P, ∀ t : D, X t ω = Y t ω :=
    ae_all_iff.mpr (fun t ↦ h t t.2)
  filter_upwards [hX, hY, ht] with ω hxc hyc hw t
  have hs : IsClosed {s | X s ω = Y s ω} := isClosed_eq hxc hyc
  have hsub : D ⊆ {s | X s ω = Y s ω} := fun s hD ↦ hw ⟨s, hD⟩
  have hall := closure_minimal hsub hs
  exact hall (hd t)

end Paths

/-!
## 8. Event algebra and countable evidence

An event can also be studied as a yes-or-no measurement. Its indicator at
a point is one for membership and zero otherwise. The symmetric difference
of two events consists of points belonging to exactly one. Where these
events disagree, their indicators differ by one in absolute value.

Scope. The pointwise calculations hold on an arbitrary type, before any
choice of measure. Only the last part needs a σ-algebra. A countable
family in this chapter may be finite or empty.

Exercise. Express the indicators of a union, intersection, complement and
symmetric difference using just the two indicator values.

Hint. For a fixed outcome write the possible pairs of values in four rows.

Solution. For pairs (0,0), (0,1), (1,0), (1,1) the union column reads
0,1,1,1, precisely the maximum. The intersection column reads 0,0,0,1,
the minimum. Complementation exchanges zero and one and so subtracts the
value from one. The disagreement column reads 0,1,1,0, the absolute
difference. These calculations are valid even if some rows never occur.
-/

section EventLogic

open scoped symmDiff

variable {Ω : Type*}

noncomputable def flag (A : Set Ω) (ω : Ω) : ℝ :=
  A.indicator (fun _ ↦ 1) ω

theorem flag_union (A B : Set Ω) (ω : Ω) :
    flag (A ∪ B) ω = max (flag A ω) (flag B ω) := by
  by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [flag, Set.indicator, ha, hb]

theorem flag_inter (A B : Set Ω) (ω : Ω) :
    flag (A ∩ B) ω = min (flag A ω) (flag B ω) := by
  by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [flag, Set.indicator, ha, hb]

theorem flag_compl (A : Set Ω) (ω : Ω) :
    flag Aᶜ ω = 1 - flag A ω := by
  by_cases ha : ω ∈ A <;> simp [flag, Set.indicator, ha]

theorem flag_disagreement (A B : Set Ω) (ω : Ω) :
    flag (A ∆ B) ω = |flag A ω - flag B ω| := by
  by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;>
    simp [flag, Set.indicator, Set.mem_symmDiff, ha, hb]

/-!
Lemma. Inclusion A ⊆ B holds exactly when the first indicator is everywhere
at most the second.

Proof. The forbidden pair of values is (1,0). Inclusion excludes it. In
the reverse direction, any point of A outside B would realize that pair.
-/

theorem flag_order (A B : Set Ω) : A ⊆ B ↔ ∀ ω, flag A ω ≤ flag B ω := by
  constructor
  · intro h ω
    by_cases ha : ω ∈ A
    · simp [flag, Set.indicator, ha, h ha]
    · by_cases hb : ω ∈ B <;> simp [flag, Set.indicator, ha, hb]
  · intro h ω ha
    by_contra hb
    exact one_pos.not_ge (show (1 : ℝ) ≤ 0 by simpa [flag, Set.indicator, ha, hb] using h ω)

/-!
Theorem. Taking the minimum with a fixed number distributes over a maximum.
Consequently intersection distributes over union. Union distributes over
intersection as well.

Proof. When y ≤ z the larger of the two minima is the minimum involving z.
When z ≤ y exchange the roles. Apply this equality to indicator values.
Equal indicators imply equal sets by the inclusion criterion in both
directions. Complement the first set identity and use De Morgan's laws
to obtain its dual.
-/

theorem clip_max (x y z : ℝ) :
    min x (max y z) = max (min x y) (min x z) := by
  rcases le_total y z with h | h
  · rw [max_eq_right h, max_eq_right (inf_le_inf_left x h)]
  · rw [max_eq_left h, max_eq_left (inf_le_inf_left x h)]

theorem inter_distributes (A B C : Set Ω) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  have he (ω : Ω) : flag (A ∩ (B ∪ C)) ω = flag ((A ∩ B) ∪ (A ∩ C)) ω := by
    rw [flag_inter, flag_union, clip_max, flag_union, flag_inter, flag_inter]
  exact Set.Subset.antisymm ((flag_order _ _).mpr fun ω ↦ (he ω).le)
    ((flag_order _ _).mpr fun ω ↦ (he ω).ge)

theorem union_distributes (A B C : Set Ω) :
    A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) :=
  union_inter_distrib_left A B C

/-!
Example. If two sensors A and C disagree, at least one of them disagrees
with a third sensor B.

Proof. At the outcome in question, B agrees with at most one of the opposite
values. Hence the disagreement event is contained in the union of the two
comparison events.
-/

theorem disagreement_triangle (A B C : Set Ω) :
    A ∆ C ⊆ (A ∆ B) ∪ (B ∆ C) :=
  symmDiff_triangle A B C

/-!
Lemma. The complement of a countable union is the intersection of the
complements. The complement of a countable intersection is their union.

Proof. An outcome outside the union belongs to none of the events,
so it belongs to all the complements. The converse follows by reversing the test. Failing the universal
condition means there exists an index witnessing nonmembership.
-/

theorem countable_complements (A : ℕ → Set Ω) :
    (⋃ n, A n)ᶜ = (⋂ n, (A n)ᶜ) ∧ (⋂ n, A n)ᶜ = ⋃ n, (A n)ᶜ :=
  ⟨compl_iUnion A, compl_iInter A⟩

/-!
Workshop. Suppose an event A belongs to the σ-algebra generated by a
possibly uncountable collection C. Show that some countable subcollection
of C already generates a σ-algebra containing A.

Hint. Track the number of generators needed as a set is constructed.

Solution. A generator uses its singleton family. The empty event needs none.
Taking complements keeps the same family. For a countable union, choose one
witnessing family for each event and unite them. This union of families is
countable and each constituent event is measurable in the larger generated
σ-algebra by monotonicity. These are precisely the generation rules.
-/

theorem countable_witness {C : Set (Set Ω)} {A : Set Ω}
    (h : MeasurableSet[generateFrom C] A) :
    ∃ D ⊆ C, D.Countable ∧ MeasurableSet[generateFrom D] A := by
  refine generateFrom_induction C (fun A _ ↦
    ∃ D ⊆ C, D.Countable ∧ MeasurableSet[generateFrom D] A) ?_ ?_ ?_ ?_ A h
  · intro B hB _
    exact ⟨{B}, singleton_subset_iff.mpr hB, countable_singleton B,
      measurableSet_generateFrom (mem_singleton B)⟩
  · exact ⟨∅, empty_subset _, countable_empty, measurableSet_empty _⟩
  · rintro B _ ⟨D, hs, hc, hm⟩
    exact ⟨D, hs, hc, hm.compl⟩
  · intro B _ ih
    choose D hs hc hm using ih
    exact ⟨⋃ n, D n, iUnion_subset hs, countable_iUnion hc,
      MeasurableSet.iUnion fun n ↦ generateFrom_mono (subset_iUnion D n) _ (hm n)⟩

end EventLogic

/-!
## 9. Removing the finite mass assumption

On an infinite space one can measure a local region accurately even when
the whole space has infinite mass. The trace on S records only what can be
seen within S. A σ-finite measure has a countable cover by measurable
regions of finite mass.

Scope. All measures below are defined on σ-algebras. Countability of
positive disjoint pieces also holds for an s-finite measure, which by
definition is a countable sum of finite measures. Every σ-finite measure
has such a representation by restriction to a disjointified cover.

Theorem. Traces of measurable sets form a σ-algebra on S. If C generates
the original σ-algebra, the traces of C generate the trace σ-algebra.

Proof. Pull back by the inclusion of S. This gives exactly the traces,
including the whole of S, and preserves complements and countable unions.
For the generation equality, the pullbacks of the generators belong to
the trace. Conversely the original sets whose pullbacks belong to the
σ-algebra generated by the smaller tests form a σ-algebra containing C.
-/

section LocalMeasures

open scoped Function

variable {Ω : Type*}

theorem trace_events (m : MeasurableSpace Ω) (S : Set Ω) (B : Set S) :
    MeasurableSet[m.comap (Subtype.val : S → Ω)] B ↔
      ∃ A : Set Ω, MeasurableSet[m] A ∧ (Subtype.val : S → Ω) ⁻¹' A = B :=
  Iff.rfl

theorem trace_of_generated_sigma_algebra (C : Set (Set Ω)) (S : Set Ω) :
    (generateFrom C).comap (Subtype.val : S → Ω) =
      generateFrom (preimage (Subtype.val : S → Ω) '' C) :=
  comap_generateFrom

variable [MeasurableSpace Ω] {μ ν : Measure Ω}

/-!
Lemma. For an increasing sequence, mass tends to the mass of its union.
For a decreasing sequence of events, the corresponding intersection
formula holds as soon as one term has finite mass.

Proof. In the increasing measurable case sum the disjoint increments.
For arbitrary sets choose measurable envelopes of equal outer mass and
replace each envelope by its intersection with all later ones. This
preserves the mass of each original set and makes the envelopes increasing.
Squeeze the outer mass of the union between the supremum of the individual
masses and the mass of the union of envelopes. For decreasing events discard
terms before the finite one. Inside it, subtract the increasing differences
from its finite mass.
-/

theorem continuity_from_below {A : ℕ → Set Ω} (hA : Monotone A) :
    Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (⋃ n, A n))) :=
  tendsto_measure_iUnion_atTop hA

theorem one_finite_term {A : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (A n))
    (hA : Antitone A) (hf : ∃ n, μ (A n) < ∞) :
    Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (⋂ n, A n))) :=
  tendsto_measure_iInter_atTop (fun n ↦ (hm n).nullMeasurableSet) hA
    (hf.imp fun _ h ↦ h.ne)

/-!
Exercise. Construct a decreasing sequence of infinite-mass events with
empty intersection. Explain why this defeats continuity from above.

Hint. Use counting measure on the natural numbers and keep moving the
first permitted index.

Solution. The nth tail contains all natural numbers at least n. Raising n
shrinks it, and every tail is unbounded, hence infinite. For any proposed
common element k, the tail starting at k + 1 excludes k. All masses are
infinite while the intersection has mass zero.
-/

theorem counting_tails :
    Antitone (fun n : ℕ ↦ Ici n) ∧ (⋂ n : ℕ, Ici n) = ∅ ∧
      ∀ n : ℕ, Measure.count (Ici n) = ∞ := by
  refine ⟨fun _ _ h ↦ Ici_subset_Ici.mpr h, ?_, ?_⟩
  · exact eq_empty_iff_forall_notMem.mpr fun k hk ↦
      (Nat.not_succ_le_self k) (mem_iInter.mp hk (k + 1))
  · intro n
    apply Measure.count_apply_infinite
    exact Set.infinite_iff_exists_gt.mpr fun k ↦
      ⟨max n (k + 1), mem_Ici.mpr (le_max_left n (k + 1)),
        lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right n (k + 1))⟩

/-!
Theorem. In an s-finite space a disjoint measurable family has at most
countably many positive-mass members.

Proof. For one finite component and any positive integer k only finitely
many disjoint members can have component mass at least 1/k. Otherwise
finite subfamilies would exceed the total component mass. Union these
finite lists over all k and all components. Every member of positive mass
appears, since a sum of zero components vanishes.
-/

theorem countable_positive_disjoint_sets [SFinite μ] {ι : Type*}
    {A : ι → Set Ω} (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) :
    Set.Countable { i | 0 < μ (A i) } :=
  Measure.countable_meas_pos_of_disjoint_iUnion hm hd

/-!
Theorem. Let C be a generating π-system covering the whole space by
countably many members. If two measures agree on C and each member of
the chosen cover has finite mass, the measures agree everywhere.

Proof. Restrict both measures to a single cover member B. Their finite
totals agree, and testing any generator now tests its intersection with B.
That intersection lies in C or is empty. Adjoin the whole space as one
extra test and apply the finite uniqueness theorem. Thus the restrictions
agree on all events. Partition the cover by removing earlier members and
sum the resulting equal masses to recover the original measures.
-/

theorem agreement_on_generating_pi_system {C : Set (Set Ω)} {B : ℕ → Set Ω}
    (hgen : ‹MeasurableSpace Ω› = generateFrom C) (hC : IsPiSystem C)
    (hcover : ⋃ n, B n = univ) (hB : ∀ n, B n ∈ C)
    (hfinite : ∀ n, μ (B n) < ∞) (heq : ∀ A ∈ C, μ A = ν A) : μ = ν :=
  Measure.ext_of_generateFrom_of_iUnion C B hgen hC hcover hB (fun n ↦ (hfinite n).ne) heq

/-!
Example. For a finite measure every member of the chosen countable cover
automatically has finite mass, so the extra local tests of finiteness disappear.

Proof. Bound each mass by the total mass. Apply the preceding theorem, which
also forces the other measure to be finite.
-/

theorem finite_measure_agreement_on_generators [IsFiniteMeasure μ]
    {C : Set (Set Ω)} {B : ℕ → Set Ω}
    (hgen : ‹MeasurableSpace Ω› = generateFrom C) (hC : IsPiSystem C)
    (hcover : ⋃ n, B n = univ) (hB : ∀ n, B n ∈ C)
    (heq : ∀ A ∈ C, μ A = ν A) : μ = ν :=
  agreement_on_generating_pi_system hgen hC hcover hB (fun _ ↦ measure_lt_top _ _) heq

/-!
Workshop. Enlarge a measure space so that every subset of a null set is
measurable while keeping all original measurements unchanged.

Hint. Include all sets differing from a measurable event by a null set.

Solution. Complements preserve this property, and countable unions do too
because the union of the exceptional sets remains null. Keep the original
outer mass. For disjoint new events their measurable representatives overlap
only on null sets. Removing earlier representatives therefore leaves their
masses unchanged and permits countable additivity. Every old event represents
itself and every null set is represented by the empty set. This constructs
the completed measure.
-/

theorem complete_extension (μ : Measure Ω) :
    μ.completion.IsComplete ∧ (∀ A : Set Ω, MeasurableSet A → NullMeasurableSet A μ) ∧
      ∀ A : Set Ω, μ.completion A = μ A :=
  ⟨inferInstance, fun _ h ↦ h.nullMeasurableSet, μ.completion_apply⟩

end LocalMeasures

/-!
## 10. Building measurable observations

A sensor can report one coordinate, an entire vector or a classification
chosen according to a measurable condition. We want a test that survives
these operations. Given a mapping T, the pullback of a σ-algebra consists of
the inverse images of its events. The map construction in the opposite
direction selects all target sets having measurable inverse image.

Scope. Both constructions work without assuming that T is onto or one-to-one.
For real-valued functions the output σ-algebra is Borel. A product uses
the σ-algebra generated by all the coordinate observations.

Exercise. Let a countable family of measurable regions cover Ω, allowing
overlap. Prove that a reading is measurable exactly when its restriction
to each region is measurable for the trace σ-algebra.

Hint. Recover an inverse image by uniting its pieces in the regions.

Solution. Restriction composes with the measurable inclusion. Conversely
fix a target event. In each region the inverse image is the trace of an
ambient event. Its image under inclusion is the intersection of this event
with the region, hence measurable. The countable union of those images
is exactly the required inverse image by the cover condition.
-/

section Sensors

variable {Ω E : Type*}

theorem measurable_by_pieces [MeasurableSpace Ω] [MeasurableSpace E]
    (T : Ω → E) (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n))
    (cover : ⋃ n, A n = univ) :
    Measurable T ↔ ∀ n, Measurable (fun x : A n ↦ T x) := by
  refine ⟨fun h _ ↦ h.comp measurable_subtype_coe, ?_⟩
  intro h B hB
  have he : T ⁻¹' B = ⋃ n, (Subtype.val : A n → Ω) ''
      ((fun x : A n ↦ T x) ⁻¹' B) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp (show x ∈ ⋃ n, A n by rw [cover]; exact mem_univ _)
      exact mem_iUnion.mpr ⟨n, ⟨x, hn⟩, hx, rfl⟩
    · intro hx
      obtain ⟨n, y, hy, rfl⟩ := mem_iUnion.mp hx
      exact hy
  rw [he]
  exact MeasurableSet.iUnion fun n ↦ (hA n).subtype_image (h n hB)

/-!
Workshop. Characterize measurability by containment in either direction.
Identify the information supplied by a vector of simple observations.
Show that pulling back a generated σ-algebra commutes with generation,
and recover the trace rule.

Hint. For the vector, test individual coordinates. To handle generation,
compare the two candidate σ-algebras by inclusion.

Solution. Pullbacks commute with complements and countable unions. Thus
both the collection of pullbacks and the collection of target events with
measurable pullback are σ-algebras. Containment in either formulation
says exactly that every target event has measurable pullback. A vector
generates the least σ-algebra containing the pullbacks of all coordinate
tests, since these tests generate the product. This applies in particular
to simple variables. For a generating family C every pulled-back generator
belongs to the pullback σ-algebra. Conversely the target sets whose
pullbacks are measurable for the pulled-back generators form a σ-algebra
containing C. Taking T to be the inclusion of S recovers Chapter 9's trace
identity, even if S is not itself measurable.
-/

theorem admissible_observation (m : MeasurableSpace Ω) (n : MeasurableSpace E)
    (T : Ω → E) :
    (Measurable[m, n] T ↔ n.comap T ≤ m) ∧ (Measurable[m, n] T ↔ n ≤ m.map T) :=
  ⟨measurable_iff_comap_le, measurable_iff_le_map⟩

theorem vector_information {ι : Type*} (X : ι → Ω → ℝ) :
    (inferInstance : MeasurableSpace (ι → ℝ)).comap (fun ω i ↦ X i ω) =
      ⨆ i, (inferInstance : MeasurableSpace ℝ).comap (X i) := by
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]

theorem pullback_tests (T : Ω → E) (C : Set (Set E)) :
    (generateFrom C).comap T = generateFrom (preimage T '' C) :=
  comap_generateFrom

/-!
Theorem. A real statistic Y is measurable for the information generated by
T if and only if it can be written as g composed with T for a measurable g.

Proof. For each rational q choose a measurable target set Bq whose inverse
image is the event Y < q. At each target point take the infimum of all q
whose sets contain it, allowing both infinite endpoints. This is measurable
because each strict lower ray can be tested using a countable union of the
sets Bq. Replace infinite values by zero to obtain g. At a point Tω the
selected rationals are precisely those above Yω, so g recovers Y exactly.
Conversely T is measurable for the pullback by definition. Compose with g.
-/

theorem recover_from_observation [m : MeasurableSpace E] (T : Ω → E) (Y : Ω → ℝ) :
    Measurable[m.comap T] Y ↔ ∃ g : E → ℝ, Measurable g ∧ Y = g ∘ T := by
  constructor
  · exact fun h ↦ h.exists_eq_measurable_comp
  · rintro ⟨g, hg, rfl⟩
    exact hg.comp (comap_measurable T)

/-!
Example. A continuous map between finite-dimensional real coordinate spaces is
measurable. More generally, a vector of real measurements is measurable
exactly when each coordinate is measurable. Consequently applying any Borel
real function to a finite vector of measurable readings is measurable.

Proof. For a continuous map pull back open sets to open sets, then generate
all the Borel tests. For a vector pull back individual coordinate tests.
These generate the product, and conversely every coordinate projection is
measurable. Compose the resulting vector with the prescribed real function.
-/

variable [MeasurableSpace Ω]

theorem continuous_euclidean_measurable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : (ι → ℝ) → (κ → ℝ)} (hf : Continuous f) : Measurable f :=
  hf.measurable

theorem measurable_coordinates {ι : Type*} {f : Ω → ι → ℝ} :
    Measurable f ↔ ∀ i, Measurable (fun ω ↦ f ω i) :=
  measurable_pi_iff

theorem process_vector {ι : Type*} (X : ι → Ω → ℝ) (h : ∀ i, Measurable (X i))
    {g : (ι → ℝ) → ℝ} (hg : Measurable g) :
    Measurable (fun ω ↦ g (fun i ↦ X i ω)) :=
  hg.comp (measurable_pi_iff.mpr h)

/-!
Exercise. Show that u + v < x holds precisely when u and v have strictly
larger rational approximants r and s with r + s < x. Prove measurability
of a sum directly using this test.

Hint. Choose the first approximant below x − v and then use the remaining gap.

Solution. Density of the rationals gives r between u and x − v. Now v lies
below x − r, so choose s in that interval. Conversely add the two strict
inequalities. For functions u and v each strict sublevel set of the sum
is therefore the union over admissible rational pairs of intersections
of measurable strict sublevel sets. This countable union is measurable.
-/

theorem rational_margin (u v x : ℝ) :
    u + v < x ↔ ∃ r s : ℚ, u < r ∧ v < s ∧ (r : ℝ) + s < x := by
  constructor
  · intro h
    obtain ⟨r, hr, hrv⟩ := exists_rat_btwn (show u < x - v by linarith)
    obtain ⟨s, hs, hsr⟩ := exists_rat_btwn (show v < x - r by linarith)
    exact ⟨r, s, hr, hs, by linarith⟩
  · rintro ⟨r, s, hr, hs, h⟩
    linarith

theorem measurable_sum_by_rationals {u v : Ω → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun ω ↦ u ω + v ω) := by
  apply measurable_of_Iio
  intro x
  have he : (fun ω ↦ u ω + v ω) ⁻¹' Iio x =
      ⋃ r : ℚ, ⋃ s : ℚ, ⋃ (_ : (r : ℝ) + s < x), (u ⁻¹' Iio (r : ℝ)) ∩ (v ⁻¹' Iio (s : ℝ)) := by
    ext ω
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_inter_iff]
    rw [rational_margin (u ω) (v ω) x]
    exact exists_congr fun _ ↦ exists_congr fun _ ↦
      ⟨fun h ↦ ⟨h.2.2, h.1, h.2.1⟩, fun h ↦ ⟨h.2.1, h.2.2, h.1⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun _ ↦ (hu measurableSet_Iio).inter (hv measurableSet_Iio)

/-!
Exercise. Which σ-algebras on the real line make every continuous real
function measurable into the Borel line? Also prove that every upper
semicontinuous real function on the line is Borel measurable.

Hint. Among continuous functions is the identity. Upper semicontinuity
means that near x the function stays below any strict upper bound at x.

Solution. Every σ-algebra containing the Borel sets works by pulling back
open sets and generating. Conversely pulling back by the identity recovers
every Borel set. For the last assertion, each strict sublevel set of an
upper semicontinuous function is open by the neighborhood condition.
The strict lower rays generate the Borel sets, proving measurability.
-/

theorem continuous_test (m : MeasurableSpace ℝ) :
    borel ℝ ≤ m ↔ ∀ f : ℝ → ℝ, Continuous f → Measurable[m, borel ℝ] f := by
  constructor
  · intro h f hf
    exact hf.borel_measurable.mono h le_rfl
  · intro h
    exact fun _ hA ↦ h id continuous_id hA

theorem upper_semi_measurable {f : ℝ → ℝ} (hf : UpperSemicontinuous f) :
    Measurable f :=
  hf.measurable

end Sensors

/-!
## 11. Measuring the set where a limit exists

Suppose a measuring instrument provides a sequence of finer readings.
One event of interest is convergence to a prescribed target. Another is
convergence to some value, which can vary from outcome to outcome.

Scope. Extended real values include both infinities. For the final uniform
estimate and the simple-function construction we restrict to finite real
values. All pointwise assertions below concern every indicated outcome.

Lemma. Countable suprema and infima of measurable extended real readings
are measurable. Their upper and lower limits are measurable as well.

Proof. The set where a supremum exceeds a threshold is the union of the
corresponding exceedance sets. For infima use strict lower sets. Apply these
operations twice, first on each tail and then over the countable set of
starting indices. Taking the infimum of the tail suprema gives the upper
limit, and the supremum of tail infima gives the lower limit.
-/

section ObservedLimits

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_extended_real_sup {f : ℕ → Ω → EReal} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun ω ↦ ⨆ n, f n ω) :=
  Measurable.iSup hf

theorem measurable_extended_real_inf {f : ℕ → Ω → EReal} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun ω ↦ ⨅ n, f n ω) :=
  Measurable.iInf hf

theorem measurable_extended_real_limsup {f : ℕ → Ω → EReal} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun ω ↦ limsup (fun n ↦ f n ω) atTop) :=
  Measurable.limsup hf

theorem measurable_extended_real_liminf {f : ℕ → Ω → EReal} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun ω ↦ liminf (fun n ↦ f n ω) atTop) :=
  Measurable.liminf hf

/-!
Theorem. A pointwise limit of measurable extended real functions is
measurable. The convergence event and the event of convergence to a
specified measurable target are both measurable.

Proof. A limit where it exists is the upper limit. Thus a limit defined
everywhere is measurable. For convergence somewhere, the lower and upper
limits must be equal, and conversely their equality squeezes the terms
between the eventual lower and upper bounds. Their equality is measurable
by testing whether a rational strictly separates them. For a given target
also intersect with the event where the upper limit equals that target.
-/

theorem measurable_pointwise_limit {f : ℕ → Ω → EReal} {g : Ω → EReal}
    (hf : ∀ n, Measurable (f n)) (hg : ∀ ω, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    Measurable g :=
  measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr hg)

theorem measurable_convergence_locus {f : ℕ → Ω → EReal} (hf : ∀ n, Measurable (f n)) :
    MeasurableSet {ω | ∃ a, Tendsto (fun n ↦ f n ω) atTop (𝓝 a)} :=
  measurableSet_exists_tendsto hf

theorem measurable_target_locus {f : ℕ → Ω → EReal} {g : Ω → EReal}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) :
    MeasurableSet {ω | Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))} :=
  measurableSet_tendsto_fun hf hg

/-!
Example. Approximate a measurable real signal by measurable functions of
finite range. Require monotone increase from zero on its nonnegative part
and monotone decrease from zero on its nonpositive part.

Proof. Approximate the positive part and the negative magnitude separately
by increasing nonnegative simple functions. For example truncate at n and
round down to the nearest multiple of 2⁻ⁿ. Every value is finite and each
zero input stays zero. Subtract the approximations. At a positive input
only the increasing term remains. At a negative input only the subtracted
term remains. At zero both vanish. Taking limits recovers the signal.
-/

theorem signed_monotone_simple_approximation {f : Ω → ℝ} (hf : Measurable f) :
    ∃ s : ℕ → SimpleFunc Ω ℝ,
      (∀ ω, Tendsto (fun n ↦ s n ω) atTop (𝓝 (f ω))) ∧
      (∀ ω, 0 ≤ f ω → Monotone (fun n ↦ s n ω) ∧ ∀ n, 0 ≤ s n ω) ∧
      (∀ ω, f ω ≤ 0 → Antitone (fun n ↦ s n ω) ∧ ∀ n, s n ω ≤ 0) := by
  let positive := fun ω ↦ ENNReal.ofReal (f ω)
  let negative := fun ω ↦ ENNReal.ofReal (-f ω)
  let make := fun (g : Ω → ℝ≥0∞) (n : ℕ) ↦ (SimpleFunc.eapprox g n).map ENNReal.toReal
  have hlim {g : Ω → ℝ≥0∞} (hg : Measurable g) (ω : Ω) (hfin : g ω ≠ ∞) :
      Tendsto (fun n ↦ make g n ω) atTop (𝓝 (g ω).toReal) := by
    simpa only [make, SimpleFunc.coe_map, Function.comp_def] using
      (ENNReal.tendsto_toReal hfin).comp (SimpleFunc.tendsto_eapprox hg ω)
  have hmono (g : Ω → ℝ≥0∞) (ω : Ω) : Monotone (fun n ↦ make g n ω) :=
    fun m n hmn ↦ ENNReal.toReal_mono (SimpleFunc.eapprox_lt_top g n ω).ne
      (SimpleFunc.monotone_eapprox g hmn ω)
  have hzero {g : Ω → ℝ≥0∞} (hg : Measurable g) {ω : Ω} (hz : g ω = 0) (n : ℕ) :
      make g n ω = 0 := by
    have hle := le_iSup (fun k ↦ SimpleFunc.eapprox g k ω) n
    rw [SimpleFunc.iSup_eapprox_apply hg, hz] at hle
    change (SimpleFunc.eapprox g n ω).toReal = 0
    rw [nonpos_iff_eq_zero.mp hle, ENNReal.toReal_zero]
  have hpos : Measurable positive := hf.ennreal_ofReal
  have hneg : Measurable negative := hf.neg.ennreal_ofReal
  have hnn (g : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : 0 ≤ make g n ω :=
    ENNReal.toReal_nonneg
  refine ⟨fun n ↦ make positive n - make negative n, ?_, ?_, ?_⟩
  · intro ω
    have heq : (positive ω).toReal - (negative ω).toReal = f ω := by
      rcases le_total 0 (f ω) with h | h
      · simp [positive, negative, ENNReal.toReal_ofReal h, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h)]
      · simp [positive, negative, ENNReal.toReal_ofReal (neg_nonneg.mpr h), ENNReal.ofReal_eq_zero.mpr h]
    rw [← heq]
    exact (hlim hpos ω ENNReal.ofReal_ne_top).sub (hlim hneg ω ENNReal.ofReal_ne_top)
  · intro ω hω
    have hz n := hzero hneg (ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hω)) n
    refine ⟨fun m n hmn ↦ ?_, fun n ↦ ?_⟩
    · simpa only [sub_apply, hz, sub_zero] using hmono positive ω hmn
    · simpa only [sub_apply, hz, sub_zero] using hnn positive n ω
  · intro ω hω
    have hz n := hzero hpos (ENNReal.ofReal_eq_zero.mpr hω) n
    refine ⟨fun m n hmn ↦ ?_, fun n ↦ ?_⟩
    · simpa only [sub_apply, hz, zero_sub] using neg_le_neg (hmono negative ω hmn)
    · simpa only [sub_apply, hz, zero_sub] using neg_nonpos.mpr (hnn negative n ω)

/-!
Workshop. Let measurable real functions converge at every point of a
measurable set A of finite mass to a measurable function. For each positive
tolerance ε remove a measurable subset of A of mass strictly below ε so
that convergence on the remainder is uniform.

Hint. Treat each desired accuracy separately and give it a summable
portion of the exceptional mass.

Solution. Choose a positive budget strictly below ε. For accuracy 1/(k + 1)
consider the points of A where some term from index N onward misses that
accuracy. The sets are measurable by countable unions and decrease to the
empty set as N increases. By the one-finite-term lemma their masses tend
to zero. Choose a cutoff for each k with cost at most the budget divided
by 2 raised to k + 1. The union of the chosen bad sets costs at most the
budget. Outside it, each accuracy has one cutoff valid at every point,
which is uniform convergence.
-/

theorem uniform_after_removal {μ : Measure Ω} {A : Set Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {ε : ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hm : MeasurableSet A) (ha : μ A ≠ ∞)
    (h : ∀ ω ∈ A, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) (he : 0 < ε) :
    ∃ B ⊆ A, MeasurableSet B ∧ μ B < ε ∧ TendstoUniformlyOn f g atTop (A \ B) := by
  obtain ⟨δ, hd, he'⟩ := exists_between he
  obtain ⟨B, hs, hb, hm', hu⟩ := tendstoUniformlyOn_of_ae_tendsto
    (fun n ↦ (hf n).stronglyMeasurable) hg.stronglyMeasurable hm ha
    (Eventually.of_forall h) hd
  exact ⟨B, hs, hb, hm'.trans_lt he', hu⟩

end ObservedLimits

/-!
## 12. Uniform accuracy and countable dependence

Scope. This chapter tests the two countability arguments from Chapters 8
and 11. Counting measure on the natural numbers gives each point mass one.
We use its full σ-algebra, so every real function on the space is measurable.

Exercise. Can we remove an arbitrarily small set to obtain uniform
convergence in Chapter 11 when the original set has infinite mass?

Hint. At stage n, make exactly one point carry an error of one. Move
that point at the next stage.

Solution. On all natural numbers take the indicator of the singleton
containing n. Each fixed point sees zero at every later stage, so the
sequence tends pointwise to zero. The whole space has infinite mass.
Any exceptional set of mass below one must be empty, since each point
already costs one unit. Uniform convergence would eventually force the
error at every point below one. At the point n and stage n the error
is exactly one, a contradiction.
-/

noncomputable def movingPulse (n k : ℕ) : ℝ := if k = n then 1 else 0

theorem pulse_converges :
    (∀ n, Measurable (movingPulse n)) ∧
      ∀ k, Tendsto (fun n ↦ movingPulse n k) atTop (𝓝 0) := by
  refine ⟨fun _ ↦ measurable_of_countable _, fun k ↦ ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop k] with n hn
  simp [movingPulse, hn.ne]

theorem pulse_defeats_uniformity :
    Measure.count (univ : Set ℕ) = ∞ ∧
      ∀ B : Set ℕ, Measure.count B < 1 →
        ¬ TendstoUniformlyOn movingPulse (fun _ ↦ 0) atTop (univ \ B) := by
  refine ⟨Measure.count_apply_infinite Set.infinite_univ, ?_⟩
  intro B hB hu
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos).exists
  have hnB : n ∉ B := by
    intro h
    have hh := measure_mono (μ := Measure.count) (singleton_subset_iff.mpr h)
    rw [Measure.count_singleton] at hh
    exact hB.not_ge hh
  have h := hn n ⟨mem_univ _, hnB⟩
  simp [movingPulse] at h

/-!
Workshop. Suppose a real observation is measurable for the σ-algebra
generated by a possibly uncountable class C. Show that a countable
subclass already suffices for that observation.

Hint. Test strict sublevel sets at rational thresholds and use the
countable witness result of Chapter 8 on each event.

Solution. For every rational q choose a countable subclass generating
the event that the value is less than q. Their union is a countable
subclass of C and generates every one of these events. A strict sublevel
set at an arbitrary real threshold is the union of the rational ones
below it, by density. These half-lines generate the Borel σ-algebra.
The same subclass therefore works for every Borel test on the reading.
-/

theorem observable_countable_witness {Ω : Type*} {C : Set (Set Ω)} {f : Ω → ℝ}
    (hf : Measurable[generateFrom C] f) :
    ∃ D ⊆ C, D.Countable ∧ Measurable[generateFrom D] f := by
  have h (q : ℚ) := countable_witness (hf (show MeasurableSet (Iio (q : ℝ)) from measurableSet_Iio))
  choose D hs hc hm using h
  refine ⟨⋃ q, D q, iUnion_subset hs, countable_iUnion hc, ?_⟩
  change Measurable[generateFrom (⋃ q, D q), borel ℝ] f
  rw [Real.borel_eq_generateFrom_Iio_rat, iUnion_singleton_eq_range]
  let : MeasurableSpace Ω := generateFrom (⋃ q, D q)
  apply measurable_generateFrom
  rintro _ ⟨q, rfl⟩
  exact generateFrom_mono (subset_iUnion D q) _ (hm q)

/-!
## 13. When can an integral detect a difference?

Scope. Nonnegative functions may take the value infinity. The integral of
a real or complex function is used with an integrability hypothesis, so
the integral of its magnitude is finite. We allow sets of infinite mass.

Example. For a nonnegative measurable function with finite range, compute
the integral using exactly one summand for each distinct output.

Proof. Partition the sample space by the sets on which the function has
a given value. These sets are measurable, pairwise disjoint and cover the
space. Each piece contributes its value times its measure by the definition
of a simple integral. Combining equal values is legitimate by additivity,
including on the zero level where zero times infinity gives zero.
-/

section Detection

open scoped Function

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem simple_integral (f : SimpleFunc Ω ℝ≥0∞) :
    (∫⁻ x, f x ∂μ) = ∑ y ∈ f.range, y * μ (f ⁻¹' {y}) := by
  rw [f.lintegral_eq_lintegral μ]
  rfl

/-!
Theorem. A nonnegative measurable function integrates to zero exactly
when it vanishes almost everywhere. Equivalently, its integral is positive
exactly when its nonzero set has positive measure. A finite integral forces
the value to be finite almost everywhere. Almost everywhere equality of
two functions gives equality of their nonnegative integrals.

Proof. By almost everywhere monotonicity, a function vanishing almost
everywhere integrates to zero. Its nonzero set is the union over positive
integers k of the events where its value exceeds 1/k. If the union has
positive measure, some such event has positive measure and the integral
is bounded below by its mass divided by k. On the infinite level, each
integer bound k is a lower bound. Positive mass there would make the
integral infinite. Finally almost everywhere equality supplies both
orders and hence both integral inequalities.
-/

theorem nonnegative_integral_zero_iff {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) = 0 ↔ f =ᵐ[μ] 0 :=
  lintegral_eq_zero_iff hf

theorem nonnegative_integral_positive_iff {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (0 < ∫⁻ x, f x ∂μ) ↔ 0 < μ (Function.support f) :=
  lintegral_pos_iff_support hf

theorem finite_integral_finite_ae {f : Ω → ℝ≥0∞} (hf : Measurable f)
    (hi : (∫⁻ x, f x ∂μ) < ∞) : ∀ᵐ x ∂μ, f x < ∞ :=
  ae_lt_top hf hi.ne

theorem nonnegative_integral_congr {f g : Ω → ℝ≥0∞} (h : f =ᵐ[μ] g) :
    (∫⁻ x, f x ∂μ) = ∫⁻ x, g x ∂μ :=
  lintegral_congr_ae h

/-!
Theorem. Almost everywhere order passes to the real integrals of
integrable functions. Every real linear combination of such functions
is integrable, so the linearity formula in Chapter 4 applies.

Proof. The difference of the larger and smaller function is integrable
and nonnegative almost everywhere. Its integral is nonnegative, giving
the asserted order after subtraction. For the linear combination, its
absolute value is bounded by the sum of the two absolute values weighted
by the absolute coefficients. The bound has finite integral, which gives
integrability of the combination.
-/

theorem integral_monotone {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : f ≤ᵐ[μ] g) : (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ :=
  integral_mono_ae hf hg h

theorem integrable_combination {f g : Ω → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (a b : ℝ) :
    Integrable (fun x ↦ a * f x + b * g x) μ :=
  (hf.const_mul a).add (hg.const_mul b)

/-!
Exercise. Show that the error made by integrating a replacement g
for f is at most the integral of the pointwise absolute error.

Hint. Integrate both inequalities bounding a real number by its magnitude
and the negative of its magnitude.

Solution. Apply these inequalities to f − g, whose absolute value is
integrable. Monotonicity puts the difference of the integrals between
the negative integral of the absolute error and the positive one.
This is exactly the desired absolute bound.
-/

theorem integrated_error {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ ∫ x, |f x - g x| ∂μ := by
  rw [← integral_sub hf hg]
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ := μ) (fun x ↦ f x - g x))

/-!
Workshop. Given an integrable function and a positive tolerance, find
a positive mass threshold guaranteeing that the integral of the magnitude
over any smaller set stays below that tolerance.

Hint. Split off a bounded approximation before choosing the threshold.

Solution. The truncations of the magnitude at positive integer levels
increase to the magnitude. By monotone convergence choose a level K
at least one such that the integral of the discarded tail is below half
the tolerance. On a set of mass below the tolerance divided by twice K
the truncated part contributes less than the other half. The tail on a
subset costs at most its integral on the whole space. The formal bound
uses the extended nonnegative norm so that it applies directly on
restricted measures.
-/

theorem small_sets_small_integrals {f : Ω → ℝ} (hf : Integrable f μ)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ δ > 0, ∀ A, μ A < δ → (∫⁻ x in A, ‖f x‖ₑ ∂μ) < ε :=
  exists_pos_setLIntegral_lt_of_measure_lt hf.hasFiniteIntegral.ne he.ne'

end Detection

/-!
## 14. Sums, partitions and changing the space

Scope. We first use counting measure on the natural numbers. The last
three arguments use arbitrary measures and measurable transformations.
A nonnegative sum may diverge to infinity. A signed sum here is absolutely
convergent whenever it is identified with a finite integral.

Example. Evaluate a nonnegative integral for counting measure. For a real
sequence characterize integrability and give the value when integrable.

Proof. Each singleton has mass one, so truncation to finitely many
coordinates gives the sum of those coordinates. For nonnegative entries
monotone convergence gives the full sum. Apply this to absolute values
to see that integrability means absolute summability. Summing positive
and negative parts separately and subtracting gives the signed formula.
-/

theorem counting_sum (f : ℕ → ℝ≥0∞) :
    (∫⁻ n, f n ∂Measure.count) = ∑' n, f n :=
  lintegral_count f

theorem counting_integrability (f : ℕ → ℝ) :
    Integrable f Measure.count ↔ Summable (fun n ↦ |f n|) := by
  simp only [integrable_count_iff, Real.norm_eq_abs]

theorem counting_signed_sum {f : ℕ → ℝ} (hf : Integrable f Measure.count) :
    (∫ n, f n ∂Measure.count) = ∑' n, f n := by
  simpa only [count_real_singleton, one_smul] using integral_countable hf

/-!
Exercise. For an array of nonnegative entries increasingly approaching
a limit in each column, show that the supremum of the row sums equals
the sum of the column limits.

Hint. Write each infinite row sum as an integral.

Solution. Regard the nth row as a measurable function of the column
index. At each index its values are increasing, so the pointwise limit
is the supremum over n. Integrate that supremum against counting measure.
Monotone convergence moves the supremum outside the integral, giving the
desired supremum of sums, including the case of infinite total.
-/

theorem increasing_rows (f : ℕ → ℕ → ℝ≥0∞)
    (h : ∀ k, Monotone (fun n ↦ f n k)) :
    (∑' k, ⨆ n, f n k) = ⨆ n, ∑' k, f n k := by
  simpa only [lintegral_count] using
    (monotone_convergence (μ := Measure.count) (f := f)
      (fun _ ↦ measurable_of_countable _) (Eventually.of_forall h))

/-!
Workshop. Suppose instead that each real entry converges down its
column and its absolute value is bounded by the corresponding entry
of a single summable sequence. Prove convergence of the row sums to
the sum of the column limits.

Hint. Integrate the majorant with counting measure.

Solution. The majorant is nonnegative by the bound applied to the first
row. Thus its absolute series converges and it is integrable. The
dominated convergence argument of Chapter 3 now gives integrability of
all rows and of the limiting row, together with convergence of their
integrals. Each integral is its absolutely convergent row sum.
-/

theorem dominated_rows {f : ℕ → ℕ → ℝ} {M g : ℕ → ℝ}
    (hM : Summable M) (h : ∀ n k, |f n k| ≤ M k)
    (hl : ∀ k, Tendsto (fun n ↦ f n k) atTop (𝓝 (g k))) :
    Tendsto (fun n ↦ ∑' k, f n k) atTop (𝓝 (∑' k, g k)) := by
  have hi : Integrable M Measure.count := by
    apply (counting_integrability M).mpr
    have hpos : ∀ k, 0 ≤ M k := fun k ↦ (abs_nonneg _).trans (h 0 k)
    simpa only [abs_of_nonneg (hpos _)] using hM
  obtain ⟨hr, hg, ht⟩ := dominated_convergence (f := f) (g := g)
    (fun n ↦ (measurable_of_countable (f n)).aestronglyMeasurable) hi
    (fun n ↦ Eventually.of_forall fun k ↦ by simpa only [Real.norm_eq_abs] using h n k)
    (Eventually.of_forall hl)
  simpa only [counting_signed_sum hg, counting_signed_sum (hr _)] using ht

/-!
Theorem. On a finite measure space a common constant bound suffices
for almost everywhere convergence to pass through real integration.

Proof. The constant function with that value has absolute integral equal
to its magnitude times the mass of the space. This is finite. Apply
dominated convergence with this integrable majorant.
-/

section Transport

open scoped Function

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

theorem bounded_convergence [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (c : ℝ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ c)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
  (dominated_convergence hf (integrable_const c) hbound hlim).2.2

/-!
Example. Restrict a measure to a smaller σ-algebra. The integral of
a nonnegative function already measurable for this smaller σ-algebra
is unchanged.

Proof. For an indicator this is the defining equality of masses on
the smaller σ-algebra. Finite linear combinations give the same rule
for nonnegative simple functions. Increasing simple approximations in
the smaller σ-algebra and monotone convergence finish the argument.
-/

theorem integrate_with_less_information {m : MeasurableSpace Ω} (hle : m ≤ mΩ)
    {f : Ω → ℝ≥0∞} (hf : Measurable[m] f) :
    (∫⁻ x, f x ∂μ.trim hle) = ∫⁻ x, f x ∂μ :=
  lintegral_trim hle hf

/-!
Example. The integral of a nonnegative measurable function against
a finite or countable sum of measures is the sum of its integrals.

Proof. For indicators this follows from the definition of the sum
measure. For simple functions distribute the finite level sum through
the measure sum. Pass to increasing simple approximations. The preceding
monotone interchange gives the desired sum at the limit.
-/

theorem integration_sum_measure {ι : Type*} (ν : ι → Measure Ω) (f : Ω → ℝ≥0∞) :
    (∫⁻ x, f x ∂Measure.sum ν) = ∑' i, ∫⁻ x, f x ∂ν i :=
  lintegral_sum_measure f ν

/-!
Theorem. An integral over a countable disjoint union of measurable
sets is the sum of the integrals over those sets. This holds for
nonnegative functions and for real functions integrable on the union.

Proof. Split the indicator of the union into a sum of indicators.
For a nonnegative integrand the nonnegative series rule applies.
For a real integrand apply the rule to both positive and negative
parts. The sum of the absolute contributions is bounded by the integral
of the absolute value on the union, so subtraction is legitimate.
-/

theorem integrate_disjoint_union {A : ℕ → Set Ω}
    (hm : ∀ n, MeasurableSet (A n)) (hd : Pairwise (Disjoint on A)) (f : Ω → ℝ≥0∞) :
    (∫⁻ x in ⋃ n, A n, f x ∂μ) = ∑' n, ∫⁻ x in A n, f x ∂μ :=
  lintegral_iUnion hm hd f

theorem integrate_disjoint_union_signed {A : ℕ → Set Ω}
    (hm : ∀ n, MeasurableSet (A n)) (hd : Pairwise (Disjoint on A))
    {f : Ω → ℝ} (hf : IntegrableOn f (⋃ n, A n) μ) :
    (∫ x in ⋃ n, A n, f x ∂μ) = ∑' n, ∫ x in A n, f x ∂μ :=
  integral_iUnion hm hd hf

/-!
Theorem. For a measurable transformation T and a measurable output
function, integration against the transported measure equals integration
after composition with T. Integrability is equivalent on the two sides.
Restricting to a measurable output event restricts the input integral to
its preimage. This restriction rule also holds for nonnegative functions
of possibly infinite integral.

Proof. For an indicator, both sides measure the same preimage by definition.
Linearity and monotone approximation extend the formula to nonnegative
functions as in Chapter 3. Apply this formula to the magnitude to obtain
the integrability test, then subtract positive and negative parts for
the signed formula. Multiplying the output function by an indicator
before composition multiplies the input by the indicator of the preimage.
This gives the two set formulas.
-/

theorem integrate_against_pushforward {E : Type*} [MeasurableSpace E]
    {T : Ω → E} {f : E → ℝ} (hT : Measurable T) (hf : Measurable f) :
    (∫ y, f y ∂Measure.map T μ) = ∫ x, f (T x) ∂μ :=
  integral_map hT.aemeasurable hf.aestronglyMeasurable

theorem integrable_pushforward {E : Type*} [MeasurableSpace E]
    {T : Ω → E} {f : E → ℝ} (hT : Measurable T) (hf : Measurable f) :
    Integrable f (Measure.map T μ) ↔ Integrable (f ∘ T) μ :=
  integrable_map_measure hf.aestronglyMeasurable hT.aemeasurable

theorem localized_nonnegative_transport {E : Type*} [MeasurableSpace E]
    {T : Ω → E} {f : E → ℝ≥0∞} {A : Set E}
    (hT : Measurable T) (hf : Measurable f) (hA : MeasurableSet A) :
    (∫⁻ y in A, f y ∂Measure.map T μ) = ∫⁻ x in T ⁻¹' A, f (T x) ∂μ :=
  setLIntegral_map hA hf hT

theorem localized_real_transport {E : Type*} [MeasurableSpace E]
    {T : Ω → E} {f : E → ℝ} {A : Set E}
    (hT : Measurable T) (hf : Measurable f) (hA : MeasurableSet A) :
    (∫ y in A, f y ∂Measure.map T μ) = ∫ x in T ⁻¹' A, f (T x) ∂μ :=
  setIntegral_map hA hf.aestronglyMeasurable hT.aemeasurable

end Transport

end MathBooks.Probability
