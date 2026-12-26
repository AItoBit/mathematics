-- Adapted and extended proofs from AItoBit/mathematics, third year, numerical analysis.
-- Source revision 18864285e68a6fa27bd9a294659cf79518f14324 (Apache-2.0).
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue

open scoped BigOperators Matrix

namespace MathBooks.Numerical

/-!
# Numerical Analysis

A good numerical answer comes with a reason to trust its digits. Sometimes
the reason is a bracket that still contains a zero. Sometimes it is an
identity showing how a small residual turns into an error. In each chapter
we derive such a test, work a problem and inspect the assumptions in Lean.

Reading routes. For approximation, follow Chapters 1, 2 and 4 from a
single unknown to a fit to many observations. For dynamics, take Chapters
1, 3 and 6 and compare error propagation at each step. For linear algebra,
begin with Chapter 4 and apply its residual estimates to Chapter 5.

Conventions. The data are exact real or rational numbers unless a result
specifies a more general algebraic structure. A field permits division by
any nonzero element. A ring permits addition, subtraction and multiplication.
A semiring permits addition and multiplication. All have zero and one here.
Theorems using a quotient state the nonvanishing assumptions needed for
cancellation. None of the error estimates includes machine rounding.
-/

/-!
## 1. Error budgets and scalar equations

The absolute error of q as an approximation to p is the distance between
them. The relative error divides it by the magnitude of the nonzero target.
The order of the two arguments matters.
-/

noncomputable def relativeError (exactValue approximate : ℝ) : ℝ :=
  |exactValue - approximate| / |exactValue|

/-!
Lemma. For positive p, relative error strictly below ε means precisely
that q lies strictly between p minus εp and p plus εp.

Proof. Multiply by p, which preserves the strict comparison. The magnitude
of p minus q is below εp exactly when p minus q lies between the negative
and positive of εp. Moving terms gives the desired interval. Each step
can be reversed, including when both tests fail for a nonpositive ε.
-/

theorem relative_error_interval {p ε q : ℝ} (hp : 0 < p) :
    relativeError p q < ε ↔ p - ε * p < q ∧ q < p + ε * p := by
  unfold relativeError
  rw [abs_of_pos hp, div_lt_iff₀ hp, abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-!
Example. At a target of 32 with relative tolerance one sixty-fourth, the
acceptable interval has endpoints 31.5 and 32.5, both excluded.

Proof. The error budget is 32 divided by 64, or one half. Subtract and
add this amount to the target in the preceding lemma.
-/

theorem halfUnitBudget (q : ℝ) :
    relativeError 32 q < 1 / 64 ↔ 63 / 2 < q ∧ q < 65 / 2 := by
  rw [relative_error_interval (by norm_num : (0 : ℝ) < 32)]
  norm_num

/-!
When an unknown root lies in a closed interval, the width of the interval
also provides an error budget.

Lemma. The midpoint is at distance at most half the width from any point
of the interval.

Proof. Subtract the root from the midpoint. The largest possible result
occurs at the left endpoint and is half the width. At the right endpoint
the result is its negative. Both inequalities hold also for a zero width.
-/

theorem midpoint_error_bound {a b root : ℝ} (ha : a ≤ root) (hb : root ≤ b) :
    |(a + b) / 2 - root| ≤ (b - a) / 2 := by
  rw [abs_le]
  constructor <;> linarith

/-!
Bisection starts with f nonpositive on the left endpoint and nonnegative
on the right. Evaluate the midpoint. If its value is nonpositive it
becomes the new left endpoint. Otherwise it becomes the new right endpoint.
-/

noncomputable def bisect (f : ℝ → ℝ) (a b : ℝ) : ℝ × ℝ :=
  let m := (a + b) / 2
  if f m ≤ 0 then (m, b) else (a, m)

/-!
Theorem. One bisection step preserves the ordering and weak signs of
the endpoints, stays inside the original interval and halves its width.

Proof. The midpoint is at least the left endpoint and at most the right
by the original ordering. In the first branch the right endpoint retains
its sign and the midpoint passes the left test. In the second the left
endpoint stays and the midpoint is strictly positive. Subtracting the
new endpoints in either order prescribed by the branch gives half the
old width.
-/

theorem bisect_preserves_bracket (f : ℝ → ℝ) {a b : ℝ}
    (hab : a ≤ b) (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    let next := bisect f a b
    a ≤ next.1 ∧ next.1 ≤ next.2 ∧ next.2 ≤ b ∧
      f next.1 ≤ 0 ∧ 0 ≤ f next.2 ∧ next.2 - next.1 = (b - a) / 2 := by
  dsimp [bisect]
  split
  · exact ⟨by linarith, by linarith, le_rfl, by assumption, hb, by ring⟩
  · exact ⟨le_rfl, by linarith, by linarith, ha, le_of_lt (lt_of_not_ge (by assumption)), by ring⟩

/-!
Exercise. Prove that the new bracket contains a zero if f is continuous
on the original bracket. Continuity means that for every point and every
positive output tolerance some positive input tolerance works for all
nearby inputs in the interval.

Hint. On the new bracket take the supremum of the points where f is
nonpositive.

Solution. The bracket lemma lets us restrict continuity to a smaller
closed interval with the same weak signs. The set in the hint contains
its left endpoint and is bounded above by its right endpoint, so its
supremum belongs to the interval. A positive value there would give a
relative neighborhood of positivity, contradicting approximation of the
supremum from below by points of the set. A negative value would place
the supremum strictly before the right endpoint and give a larger
nonpositive point by continuity. The value is therefore zero. Lean uses
the intermediate value theorem for this argument.
-/

theorem bisect_contains_zero (f : ℝ → ℝ) {a b : ℝ}
    (hab : a ≤ b) (ha : f a ≤ 0) (hb : 0 ≤ f b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ x ∈ Set.Icc (bisect f a b).1 (bisect f a b).2, f x = 0 := by
  obtain ⟨hleft, horder, hright, hneg, hpos, _⟩ := bisect_preserves_bracket f hab ha hb
  exact intermediate_value_Icc horder (hf.mono (Set.Icc_subset_Icc hleft hright)) ⟨hneg, hpos⟩

/-!
A Newton step takes the zero of the affine model with value f(x) and
slope given by the derivative at x. This means solving f(x) plus the
slope times the change in x equal to zero. The following calculations
supply the slope as data.
-/

noncomputable def newtonStep (f derivative : ℝ → ℝ) (x : ℝ) : ℝ :=
  x - f x / derivative x

/-!
Theorem. For the equation with residual x squared minus r squared and
slope 2x, the new signed error is the square of the old error divided
by 2x, provided x is nonzero.

Proof. Multiply the new error by 2x. Its numerator becomes twice x
times the old error minus the residual. Expansion gives x squared minus
2xr plus r squared, the square of the old error. Divide back by 2x.
-/

theorem newton_square_root_error {x r : ℝ} (hx : x ≠ 0) :
    newtonStep (fun t => t ^ 2 - r ^ 2) (fun t => 2 * t) x - r =
      (x - r) ^ 2 / (2 * x) := by
  unfold newtonStep
  field_simp
  ring

/-!
Workshop. How does the step change for the residual equal to the square
of x minus r, with the difference taken before squaring? Suppose x and
r are distinct.

Hint. Factor the entire correction by the signed error.

Solution. The slope is twice the signed error. Dividing the squared
error by this slope cancels one factor, leaving half the signed error.
Subtracting the correction from the old error leaves the other half.

Scope. Bisection certifies existence under continuity. The two Newton
identities quantify one step and require no claim of global convergence.
-/

theorem newton_double_root {x r : ℝ} (hx : x ≠ r) :
    newtonStep (fun t => (t - r) ^ 2) (fun t => 2 * (t - r)) x - r = (x - r) / 2 := by
  have h : x - r ≠ 0 := sub_ne_zero.mpr hx
  unfold newtonStep
  field_simp
  ring

/-!
## 2. Interpolation, differences and quadrature

Interpolation prescribes values at nodes. For two distinct nodes a and
b the straight-line rule weights the value on the right by the fraction
of the interval already traversed, and the left value by the remainder.
-/

def neville {K : Type*} [Field K] (a b left right t : K) : K :=
  ((t - a) * right - (t - b) * left) / (b - a)

/-!
Lemma. The two-node interpolation formula returns the prescribed values
at both endpoints over any field.

Proof. At a the right coefficient vanishes and the numerator reduces
to the left value times b minus a, with the difference grouped. At b
the left coefficient vanishes and the same factor multiplies the right
value. Since b differs from a, cancellation is valid.
-/

theorem neville_endpoints {K : Type*} [Field K] {a b left right : K} (h : a ≠ b) :
    neville a b left right a = left ∧ neville a b left right b = right := by
  have hz : b - a ≠ 0 := sub_ne_zero.mpr h.symm
  constructor <;> unfold neville <;> field_simp <;> ring

/-!
For a finite set of nodes, the Lagrange basis function at index i
multiplies the factors formed by dividing the distance in signed
coordinates from node j by the corresponding difference of nodes i
and j, over all j other than i. The interpolant adds the resulting
functions weighted by the given data.
-/

def lagrangeBasis {I K : Type*} [DecidableEq I] [Field K]
    (s : Finset I) (x : I → K) (i : I) (t : K) : K :=
  ∏ j ∈ s.erase i, (t - x j) / (x i - x j)

def lagrangeValue {I K : Type*} [DecidableEq I] [Field K]
    (s : Finset I) (x y : I → K) (t : K) : K :=
  ∑ i ∈ s, y i * lagrangeBasis s x i t

/-!
Theorem. If the node coordinates are distinct on the index set, the
Lagrange interpolant returns every prescribed value at its node.

Proof. Evaluate at node k. For any basis function indexed by a different
i, the factor for j equal to k has numerator zero. In the kth function
each factor divides a nonzero difference by itself and equals one.
The sum therefore retains just the kth value. For a single node the
empty product is one, as required.
-/

theorem lagrange_interpolates {I K : Type*} [DecidableEq I] [Field K]
    (s : Finset I) (x y : I → K) (hx : Set.InjOn x (↑s : Set I))
    {k : I} (hk : k ∈ s) : lagrangeValue s x y (x k) = y k := by
  unfold lagrangeValue
  rw [Finset.sum_eq_single_of_mem k hk]
  · have h : lagrangeBasis s x k (x k) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      obtain ⟨hjk, hjs⟩ := Finset.mem_erase.mp hj
      exact div_self (sub_ne_zero.mpr (fun e => hjk (hx hk hjs e).symm))
    rw [h, mul_one]
  · intro i _ hik
    have h : lagrangeBasis s x i (x k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hik, hk⟩) (by simp)
    rw [h, mul_zero]

/-!
A centered difference estimates a slope from two samples at equal
distances on opposite sides of the input.
-/

def centeredDifference {K : Type*} [Field K] (f : K → K) (x h : K) : K :=
  (f (x + h) - f (x - h)) / (2 * h)

/-!
Example. For a cubic monomial and nonzero step h the estimate is
three times the square of the input plus h squared.

Proof. Expand the two cubes. The constant and quadratic terms in h
cancel in their difference, leaving six times the square of the input
times h plus twice the cube of h. Divide by 2h.
-/

theorem centered_cubic_error (x h : ℝ) (hh : h ≠ 0) :
    centeredDifference (fun t => t ^ 3) x h = 3 * x ^ 2 + h ^ 2 := by
  unfold centeredDifference
  field_simp
  ring

/-!
Exercise. Combine centered differences at steps h and h divided by two
to recover the exact cubic slope polynomial for nonzero h.

Hint. The smaller step divides the additional term by four.

Solution. Four times the fine estimate minus the coarse estimate
cancels the error terms. The common slope term has coefficient three.
Dividing by three gives the claimed polynomial.
-/

theorem correctedCubic (x h : ℝ) (hh : h ≠ 0) :
    (4 * centeredDifference (fun t ↦ t ^ 3) x (h / 2) -
      centeredDifference (fun t ↦ t ^ 3) x h) / 3 = 3 * x ^ 2 := by
  rw [centered_cubic_error x (h / 2) (div_ne_zero hh (by norm_num)),
    centered_cubic_error x h hh]
  ring

/-!
For estimates with leading error smaller by a known factor on the fine
grid, Richardson extrapolation multiplies the fine estimate by the factor,
subtracts the coarse estimate and divides by the factor minus one.
-/

def richardson {K : Type*} [Field K] (factor coarse fine : K) : K :=
  (factor * fine - coarse) / (factor - 1)

/-!
Lemma. If the entire error has fourth and sixth degree terms in h with
coefficients c and d, using factor sixteen and halving h leaves exactly
minus one twentieth of d times h to the sixth.

Proof. The two fourth degree contributions cancel. The coefficient on
the sixth degree term before division is sixteen divided by sixty-four
minus one. Divide this by fifteen to obtain minus one twentieth.
-/

theorem richardson_fourth_order (target c d h : ℝ) :
    richardson 16 (target + c*h^4 + d*h^6)
      (target + c*(h/2)^4 + d*(h/2)^6) = target - d*h^6/20 := by
  unfold richardson
  ring

/-!
Quadrature estimates accumulated area by a weighted sum of function
values. The trapezoid uses the interval width times the mean of the
endpoint values. Simpson's rule weights the midpoint four times as
heavily as either endpoint, with total weight equal to the width.
-/

def trapezoid {K : Type*} [Field K] (f : K → K) (a b : K) : K :=
  (b - a) * (f a + f b) / 2

def simpson {K : Type*} [Field K] (f : K → K) (a b : K) : K :=
  (b - a) * (f a + 4 * f ((a + b) / 2) + f b) / 6

/-!
Workshop. Recover Simpson's rule by extrapolating one trapezoid and
the sum of two half-width trapezoids with factor four.

Hint. Compare the coefficient of a single endpoint before looking at
the midpoint.

Solution. Write w for the full width. Four times the fine estimate
has endpoint weights w and midpoint weight 2w. Subtract the coarse
estimate, removing half of w at each endpoint. Divide by three. The
weights now read w divided by six, four times that amount, and w
divided by six. This identity holds for any sampled function.

Scope. These are exact interpolation and cancellation identities. The
last identity compares two quadrature algorithms without imposing
smoothness or asserting an integration error bound.
-/

theorem romberg_one_panel (f : ℝ → ℝ) (a b : ℝ) :
    richardson 4 (trapezoid f a b)
      (trapezoid f a ((a + b) / 2) + trapezoid f ((a + b) / 2) b) = simpson f a b := by
  unfold richardson trapezoid simpson
  ring

/-!
## 3. Time steps and perturbations

An initial value problem gives the rate of change f(t,y) of the state y
at time t together with an initial state. For a step of size h, Euler's
method advances by h times the starting rate. Heun's method first uses
Euler to predict the endpoint, then advances from the original state
using the mean of the starting rate and the predicted endpoint rate.
-/

def euler {K : Type*} [Field K] (f : K → K → K) (t y h : K) : K :=
  y + h * f t y

def heun {K : Type*} [Field K] (f : K → K → K) (t y h : K) : K :=
  y + h * (f t y + f (t + h) (euler f t y h)) / 2

/-!
Example. For rate equal to time plus state, start at time zero with
state one. Two Euler steps of size one half give first three halves
and then five halves.

Proof. The first rate is one. The second is one half plus three halves,
or two. Add half of each successive rate to the current state.
-/

theorem twoEulerSteps :
    let f := fun t y : ℚ ↦ t + y
    euler f 0 1 (1 / 2) = 3 / 2 ∧
      euler f (1 / 2) (euler f 0 1 (1 / 2)) (1 / 2) = 5 / 2 := by
  norm_num [euler]

/-!
Exercise. Compute one Heun step for the same problem.

Hint. Reuse the second rate from the preceding example.

Solution. The average of one and two is three halves. Half a step at
this average adds three quarters to the initial one, giving seven
quarters. The predictor is used to evaluate a rate only.
-/

theorem correctedFirstStep :
    heun (fun t y : ℚ ↦ t + y) 0 1 (1 / 2) = 7 / 4 := by
  norm_num [heun, euler]

/-!
Lemma. Suppose the difference of the rates at two states u and v is
bounded in magnitude by L times their distance. After one Euler step
of nonnegative size their distance is at most 1 + hL times the original.

Proof. Subtract the updates. The difference is the old difference plus
h times the rate difference. Apply the triangle inequality and then
the given bound, multiplying it by the nonnegative h. Factor out the
original distance.
-/

theorem euler_step_perturbation (f : ℝ → ℝ → ℝ) (t u v h L : ℝ)
    (hh : 0 ≤ h) (hf : |f t u - f t v| ≤ L * |u - v|) :
    |euler f t u h - euler f t v h| ≤ (1 + h * L) * |u - v| := by
  rw [show euler f t u h - euler f t v h = (u - v) + h * (f t u - f t v) by unfold euler; ring]
  calc
    _ ≤ |u - v| + |h * (f t u - f t v)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg hh]
      nlinarith [mul_le_mul_of_nonneg_left hf hh]

/-!
Theorem. If each step multiplies a distance by at most a fixed
nonnegative factor, the distance after n steps is bounded by the nth
power of that factor times the initial distance.

Proof. At zero steps the factor has power zero and the bound is equality.
For the induction step first apply the one-step estimate. Multiply the
previous bound by the nonnegative factor and absorb it into the power.
-/

theorem perturbation_iterated (u v : ℕ → ℝ) (factor : ℝ) (hf : 0 ≤ factor)
    (hstep : ∀ n, |u (n + 1) - v (n + 1)| ≤ factor * |u n - v n|) (n : ℕ) :
    |u n - v n| ≤ factor ^ n * |u 0 - v 0| := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ _ := hstep n
      _ ≤ factor * (factor ^ n * |u 0 - v 0|) := mul_le_mul_of_nonneg_left ih hf
      _ = _ := by rw [pow_succ]; ring

/-!
For the linear test problem the rate is λ times the state. The
amplification factor tells how much of a state survives a time step.

Lemma. Heun's factor on this problem is one plus z plus half of z
squared, where z is h times λ.

Proof. The predictor is the initial state multiplied by 1 + z. The
two rates therefore sum to λ times the initial state times 2 + z.
Multiply by half the step, then add the original state.
-/

theorem heunFactor (lam t y h : ℝ) :
    heun (fun _ w ↦ lam * w) t y h = y * (1 + h * lam + (h * lam)^2 / 2) := by
  unfold heun euler
  ring

/-!
The classical four-stage Runge–Kutta step samples at the start, twice
at the midpoint and once at the end. Each stage below is a rate times
the step size. The middle stages receive double weight.
-/

def rk4 {K : Type*} [Field K] (f : K → K → K) (t y h : K) : K :=
  let k₁ := h * f t y
  let k₂ := h * f (t + h / 2) (y + k₁ / 2)
  let k₃ := h * f (t + h / 2) (y + k₂ / 2)
  let k₄ := h * f (t + h) (y + k₃)
  y + (k₁ + 2 * k₂ + 2 * k₃ + k₄) / 6

/-!
Workshop. Determine the amplification factor of this four-stage step
for the linear test problem.

Hint. Factor out the starting state in every stage. Use z for h times λ.

Solution. The first stage contributes z times the state. The second
multiplier is z + z²/2. Using half this increment gives the third
multiplier z + z²/2 + z³/4. The last stage uses the entire third
increment, giving z + z² + z³/2 + z⁴/4. Combine with weights one, two,
two, one and divide by six. Including the starting state gives
successive coefficients one, one, one half, one sixth and one
twenty-fourth.

Scope. These factors describe the linear test equation exactly. The
perturbation result tracks two discrete trajectories under a stated
one-step bound and does not assess their distance to a differential
equation's exact solution.
-/

theorem rk4_linear_test (lam t y h : ℝ) :
    rk4 (fun _ w => lam * w) t y h =
      y * (1 + h * lam + (h * lam)^2 / 2 + (h * lam)^3 / 6 + (h * lam)^4 / 24) := by
  unfold rk4
  ring


/-!
## 4. Linear solves, iteration and fitting

An equation describes the set of inputs at which two expressions agree.
Elimination replaces a system by an equivalent one while removing an
unknown from one of its rows.

Lemma. Retaining a first equation and adding the same multiple of its
two sides to the corresponding sides of a second equation preserves
the common solutions.

Proof. Given both original equalities, substitute them to obtain the
modified one. Conversely use the retained equality to put identical
added terms on both sides of the modified equation and cancel them.
-/

theorem elimination_preserves_solutions {K : Type*} [Ring K] (a b r s m : K) :
    (a = r ∧ b = s) ↔ (a = r ∧ b + m * a = s + m * r) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, add_right_cancel h⟩

/-!
Theorem. For the two equations with rows (a,b) and (c,d), right sides
r and s, and nonzero pivot a, elimination leaves the first equation
and gives coefficient d minus cb divided by a on y, with right side
s minus cr divided by a.

Proof. Use the preceding lemma with multiplier negative c divided by a.
The coefficient of x becomes c minus c, hence zero. Collect the two
multiples of y and simplify the new right side. The argument works
even if the remaining coefficient vanishes, in which case the second
equation is a consistency test.
-/

theorem eliminate_first_variable {K : Type*} [Field K]
    (a b c d r s x y : K) (ha : a ≠ 0) :
    (a * x + b * y = r ∧ c * x + d * y = s) ↔
      (a * x + b * y = r ∧ (d - c / a * b) * y = s - c / a * r) := by
  have hca : c / a * a = c := div_mul_cancel₀ _ ha
  have hid : c * x + d * y + (-(c / a)) * (a * x + b * y) =
      (d - c / a * b) * y := by
    calc
      _ = c * x - (c / a * a) * x + (d - c / a * b) * y := by ring
      _ = _ := by rw [hca]; ring
  rw [elimination_preserves_solutions _ _ _ _ (-(c / a)), hid]
  simp only [neg_mul, sub_eq_add_neg]

/-!
Example. Solve the system twice x plus y equal to seven, x minus y
equal to two.

Proof. Adding the equations gives three times x equal to nine, so x
is three. Substitution gives y equal to one. In reverse these numbers
give the desired right sides seven and two.
-/

theorem smallSystem (x y : ℝ) :
    (2 * x + y = 7 ∧ x - y = 2) ↔ (x = 3 ∧ y = 1) := by
  constructor
  · rintro ⟨h, k⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

/-!
A finite vector is a function on a finite index set. A matrix assigns
a scalar to each row and column. The ith coordinate of its product
with x is the sum over columns j of the row entry times the jth
coordinate. Matrix multiplication combines these row actions.
A left inverse B of A satisfies BA equal to the identity matrix.

Exercise. If Ax equals b and a proposed solution is u, the residual
is b minus Au. Recover the exact error x minus u from this residual
using a left inverse.

Hint. Write the residual as one matrix acting on a difference.

Solution. Substitute Ax for b and combine to obtain A acting on x
minus u. Applying B gives BA on this difference, which returns it
unchanged. This explains why a small residual can still correspond
to a large error when B greatly amplifies vectors.
-/

theorem residual_error_identity {I K : Type*} [Fintype I] [DecidableEq I] [Ring K]
    (A B : Matrix I I K) (x approx b : I → K) (hBA : B * A = 1)
    (hx : A *ᵥ x = b) :
    x - approx = B *ᵥ (b - A *ᵥ approx) := by
  rw [← hx, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]

/-!
Lemma. If all coordinates of a real vector have magnitude at most B,
the magnitude of a chosen output coordinate is bounded by the sum of
absolute entries in its row times B.

Proof. Apply the triangle inequality to the finite sum defining that
coordinate. Each product contributes at most the absolute matrix entry
times B. Sum and take B outside the sum.
-/

theorem row_sum_bound {I : Type*} [Fintype I] (A : Matrix I I ℝ) (x : I → ℝ)
    (B : ℝ) (hx : ∀ j, |x j| ≤ B) (i : I) :
    |(A *ᵥ x) i| ≤ (∑ j, |A i j|) * B := by
  unfold Matrix.mulVec dotProduct
  calc
    _ ≤ ∑ j, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * B := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

/-!
Theorem. Suppose B is a left inverse of A and x solves Ax equal to b.
If every coordinate of the residual at u has magnitude at most δ, each
coordinate of the error is bounded in magnitude by δ times the absolute
row sum of the corresponding row of B.

Proof. Substitute the residual identity from the exercise. The error
vector now has the form required by the row lemma, with B as the
matrix and the residual as the input vector. Apply the lemma to row i.
-/

theorem residualBound {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℝ) (x u b : I → ℝ) (δ : ℝ) (i : I)
    (hBA : B * A = 1) (hx : A *ᵥ x = b) (hr : ∀ j, |(b - A *ᵥ u) j| ≤ δ) :
    |(x - u) i| ≤ (∑ j, |B i j|) * δ := by
  rw [residual_error_identity A B x u b hBA hx]
  exact row_sum_bound B _ δ hr i

/-!
Theorem. Suppose each error vector is obtained by multiplying the
previous one by a fixed matrix T. If each absolute row sum is at most
a nonnegative q and the initial coordinates have magnitude at most a
nonnegative B, the nth error coordinates have magnitude at most q to
the nth power times B.

Proof. For n equal to zero the initial bound suffices. Apply the row
lemma to the preceding vector with its induction bound. Replacing the
row sum by q preserves the inequality since the induction bound is
nonnegative. Combine powers to finish the induction.
-/

theorem stationary_iteration_error {I : Type*} [Fintype I] (T : Matrix I I ℝ)
    (err : ℕ → I → ℝ) (q B : ℝ) (hq : 0 ≤ q) (hB : 0 ≤ B)
    (hrows : ∀ i, ∑ j, |T i j| ≤ q) (hzero : ∀ i, |err 0 i| ≤ B)
    (hstep : ∀ n, err (n + 1) = T *ᵥ err n) (n : ℕ) (i : I) :
    |err n i| ≤ q ^ n * B := by
  induction n generalizing i with
  | zero => simpa using hzero i
  | succ n ih =>
    rw [hstep]
    calc
      _ ≤ (∑ j, |T i j|) * (q ^ n * B) := row_sum_bound T (err n) _ ih i
      _ ≤ q * (q ^ n * B) :=
        mul_le_mul_of_nonneg_right (hrows i) (mul_nonneg (pow_nonneg hq _) hB)
      _ = _ := by rw [pow_succ]; ring

/-!
For noisy data we may seek a line with small errors instead of a line
through every point. The least squares objective for intercept a and
slope b sums the squares of all residuals y minus the fitted value
a + bx.
-/

def leastSquaresError {I : Type*} [Fintype I] (x y : I → ℝ) (a b : ℝ) : ℝ :=
  ∑ i, (y i - (a + b * x i)) ^ 2

/-!
Workshop. Suppose the residuals of a candidate line sum to zero and
the sum of each residual times its input also vanishes. Show that this
line minimizes the least squares objective over all lines.

Hint. Express a competing line as the candidate plus an affine change.

Solution. Let the change have intercept c minus a and slope d minus b.
At each input the new residual equals the old residual minus the
change. Squaring gives the old square, the square of the change and
minus twice their unsquared product. On summation the cross term
vanishes because it is a linear combination of the two assumed zero
sums. Only a sum of nonnegative squares is added to the old objective.

Scope. The last result certifies a global minimum without assuming that
the data determine a unique slope. The geometric iteration bound is
valid even when q is at least one, in which case it gives no decay.
-/

theorem normal_equations_minimize {I : Type*} [Fintype I]
    (x y : I → ℝ) (a b c d : ℝ)
    (h₀ : (∑ i, (y i - (a + b * x i))) = 0)
    (h₁ : (∑ i, x i * (y i - (a + b * x i))) = 0) :
    leastSquaresError x y a b ≤ leastSquaresError x y c d := by
  have hsum :
      (∑ i, (y i - (c + d * x i)) ^ 2) =
        (∑ i, (y i - (a + b * x i)) ^ 2) + (∑ i, ((c - a) + (d - b) * x i) ^ 2) := by
    calc
      _ = ∑ i, ((y i - (a + b * x i)) ^ 2 + ((c - a) + (d - b) * x i) ^ 2 -
          2 * (c - a) * (y i - (a + b * x i)) -
          2 * (d - b) * (x i * (y i - (a + b * x i)))) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          h₀, h₁, mul_zero, sub_zero]
  unfold leastSquaresError
  rw [hsum]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-!
## 5. Spectral estimates and nonlinear updates

An eigenvector of A for a scalar e is a nonzero vector v for which
Av equals e times v. This turns the effect of iteration along a single
direction into a scalar problem. Scalar multiplication acts on each
coordinate. Some identities below hold for the zero vector too.

Lemma. After n multiplications a vector satisfying the eigenvector
equation is multiplied by e to the nth power.

Proof. At zero steps the identity matrix leaves the vector unchanged.
For the next power write it as the previous matrix power times A.
Apply A first, pull the factor e outside the remaining matrix action
and use the induction hypothesis. Multiply the two scalar factors.
-/

theorem power_on_eigenvector {I K : Type*} [Fintype I] [DecidableEq I] [CommSemiring K]
    (A : Matrix I I K) (v : I → K) (e : K) (h : A *ᵥ v = e • v) (n : ℕ) :
    (A ^ n) *ᵥ v = e ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul,
      pow_succ, mul_comm e]

/-!
Theorem. Choose a nonzero coordinate of maximal magnitude in a real
eigenvector. The distance from the eigenvalue to the diagonal entry
in that row is bounded by the sum of the absolute off-diagonal entries
in the row.

Proof. In the chosen row move the diagonal term to the eigenvalue
side. This gives the eigenvalue difference times the chosen coordinate
as a sum over all other columns. Bound the magnitude of this sum by
the sum of the magnitudes, and replace every coordinate magnitude by
the chosen one. Divide the resulting inequality by its strictly positive
magnitude.
-/

theorem gershgorin_at_max {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : I → ℝ) (e : ℝ) (i : I)
    (hi : v i ≠ 0) (hmax : ∀ j, |v j| ≤ |v i|) (hv : A *ᵥ v = e • v) :
    |e - A i i| ≤ ∑ j ∈ Finset.univ.erase i, |A i j| := by
  have hrow := congrFun hv i
  change (∑ j, A i j * v j) = e * v i at hrow
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hrow
  have hsplit : (e - A i i) * v i = ∑ j ∈ Finset.univ.erase i, A i j * v j := by
    linarith
  have hbound : |(e - A i i) * v i| ≤ (∑ j ∈ Finset.univ.erase i, |A i j|) * |v i| := by
    rw [hsplit, Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hmax j) (abs_nonneg _)
  rw [abs_mul] at hbound
  exact le_of_mul_le_mul_right hbound (abs_pos.mpr hi)

/-!
Exercise. Suppose B is a left inverse of A minus a scalar shift times
the identity. Determine how B acts on an eigenvector of A if the shift
differs from its eigenvalue.

Hint. Apply B after the shifted operator before dividing by anything.

Solution. The shifted operator sends v to the eigenvalue difference
times v. Applying B restores v by the inverse equation. By linearity
this is also the eigenvalue difference times Bv. Dividing by the
nonzero difference gives the reciprocal multiplier.
-/

theorem shifted_inverse_eigenvector {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (A B : Matrix I I K) (v : I → K) (e shift : K)
    (hinv : B * (A - shift • 1) = 1) (hv : A *ᵥ v = e • v) (he : e - shift ≠ 0) :
    B *ᵥ v = (e - shift)⁻¹ • v := by
  have hs : (A - shift • 1) *ᵥ v = (e - shift) • v := by
    rw [Matrix.sub_mulVec, hv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
  have h := congrArg (fun M : Matrix I I K => M *ᵥ v) hinv
  rw [← Matrix.mulVec_mulVec, hs, Matrix.mulVec_smul, Matrix.one_mulVec] at h
  calc
    B *ᵥ v = (e - shift)⁻¹ • ((e - shift) • (B *ᵥ v)) := by
      rw [smul_smul, inv_mul_cancel₀ he, one_smul]
    _ = _ := by rw [h]

/-!
In solving a nonlinear equation, a Newton step replaces the residual
near x by an affine model with matrix A and applies an inverse matrix
B to compute a correction. For an affine residual Ax minus b the
model is exact.

Example. When BA is the identity, the Newton update x minus B applied
to the residual Ax minus b equals Bb, independently of x.

Proof. Expand the correction into BAx minus Bb. The first term equals
x and cancels the starting vector. What remains is Bb.
-/

theorem newton_affine_one_step {I K : Type*} [Fintype I] [DecidableEq I] [Ring K]
    (A B : Matrix I I K) (b x : I → K) (hBA : B * A = 1) :
    x - B *ᵥ (A *ᵥ x - b) = B *ᵥ b := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec, sub_sub_cancel]

/-!
The dot product of two vectors is the sum of their coordinate products.
Given a measured step s and residual change y, the secant requirement
asks that an updated matrix send s to y. One can add to each old output
a multiple of the discrepancy y minus Bs. Choose the multiple to be
the dot product of s and the input divided by the dot product of s
with itself.
-/

def broydenAction {I K : Type*} [Fintype I] [Field K]
    (B : Matrix I I K) (s y x : I → K) : I → K :=
  B *ᵥ x + (dotProduct s x / dotProduct s s) • (y - B *ᵥ s)

/-!
Lemma. This update satisfies the secant requirement when the dot
product of s with itself is nonzero.

Proof. At input s the scalar multiplier is one. Adding the full
discrepancy to Bs gives exactly y.
-/

theorem broyden_secant {I K : Type*} [Fintype I] [Field K]
    (B : Matrix I I K) (s y : I → K) (h : dotProduct s s ≠ 0) :
    broydenAction B s y s = y := by
  rw [broydenAction, div_self h, one_smul, add_sub_cancel]

/-!
Workshop. Show that the same update leaves the matrix action unchanged
on every vector orthogonal to the measured step. Orthogonality here
means a zero dot product.

Hint. Track the numerator in the correction.

Solution. A zero dot product gives zero correction coefficient. Its
product with the discrepancy vector vanishes, leaving the old output.

Scope. These are identities for exact matrices. The shift calculation
specifies the action on a given direction, without assuming that a
power iteration from some other starting vector must find it. The
secant and orthogonality tests describe the new matrix, without
claiming convergence of repeated updates.
-/

theorem untouchedDirection {I : Type*} [Fintype I] (B : Matrix I I ℝ)
    (s y x : I → ℝ) (h : dotProduct s x = 0) : broydenAction B s y x = B *ᵥ x := by
  simp [broydenAction, h]

/-!
## 6. Boundary data and grid equations

A boundary problem prescribes values at both ends of an interval.
In a shooting method one varies an initial parameter to hit the second
boundary value. When a family of candidate functions has the form u
plus a scalar times v, the terminal equation is linear in that scalar.
-/

noncomputable def linearShot (u v : ℝ → ℝ) (b beta : ℝ) (x : ℝ) : ℝ :=
  u x + ((beta - u b) / v b) * v x

/-!
Lemma. Suppose u already has the desired value α on the left, while
v vanishes there and is nonzero on the right. Adding v multiplied by
the terminal discrepancy divided by the right value of v gives the
desired values α and β at both ends.

Proof. At the left endpoint the added term vanishes. At the right,
cancel the nonzero value of v. The correction equals β minus the old
endpoint value and thus gives β on addition.
-/

theorem linear_shooting_endpoints (u v : ℝ → ℝ) (a b alpha beta : ℝ)
    (hu : u a = alpha) (hv : v a = 0) (hb : v b ≠ 0) :
    linearShot u v b beta a = alpha ∧ linearShot u v b beta b = beta := by
  constructor
  · simp [linearShot, hu, hv]
  · unfold linearShot
    rw [div_mul_cancel₀ _ hb]
    ring

/-!
The secant method evaluates an endpoint function at parameters s and t,
draws the line through those two points and solves its equation at
height β.
-/

noncomputable def secantShot (endpoint : ℝ → ℝ) (beta s t : ℝ) : ℝ :=
  t - (endpoint t - beta) * (t - s) / (endpoint t - endpoint s)

/-!
Exercise. For an affine endpoint function with nonzero slope, show that
a single secant correction from two distinct parameters attains the
prescribed height.

Hint. Factor the difference between the two terminal values.

Solution. For slope m and intercept c the difference is m times the
difference of parameters. Both factors are nonzero. After cancellation
the new parameter is t minus the discrepancy at t divided by m.
Evaluating the affine map subtracts the full discrepancy from the old
value, leaving β.
-/

theorem secant_shoots_affine (m c beta s t : ℝ) (hm : m ≠ 0) (hst : t ≠ s) :
    m * secantShot (fun d => m * d + c) beta s t + c = beta := by
  unfold secantShot
  have he : m * t + c - (m * s + c) = m * (t - s) := by ring
  rw [he]
  have hd := mul_ne_zero hm (sub_ne_zero.mpr hst)
  field_simp
  ring

/-!
A grid method instead samples a field at a regular array of points.
The five-point stencil below sums the values at the four horizontal
and vertical neighbors, subtracts four times the center, and divides
by the square of the grid spacing.
-/

def poissonStencil {K : Type*} [Field K] (u : K → K → K) (x y h : K) : K :=
  (u (x + h) y + u (x - h) y + u x (y + h) + u x (y - h) - 4 * u x y) / h ^ 2

/-!
Theorem. For a quadratic with pure square coefficients a and c,
arbitrary mixed term and arbitrary affine terms, the stencil returns
twice a plus twice c for every nonzero spacing.

Proof. Pair the horizontal neighbors and subtract twice the center.
The terms linear in the spacing cancel and only twice a times its
square survives. The vertical pair likewise contributes twice c times
that square. The mixed term is affine in either variable separately,
so contributes zero to both pairs. Divide by the nonzero square.
-/

theorem poisson_quadratic (a b c d e f x y h : ℝ) (hh : h ≠ 0) :
    poissonStencil (fun s t => a*s^2 + b*s*t + c*t^2 + d*s + e*t + f) x y h =
      2 * a + 2 * c := by
  unfold poissonStencil
  field_simp
  ring

/-!
Example. At a node where the numerator of the stencil vanishes the
center equals the arithmetic mean of the four neighbors.

Proof. Move the four copies of the center across the equality and divide
by four.
-/

theorem harmonic_node_average (center left right lower upper : ℝ)
    (h : left + right + lower + upper - 4 * center = 0) :
    center = (left + right + lower + upper) / 4 := by
  linarith

/-!
For one spatial dimension, a simple heat update adds to the center
a nonnegative multiple λ of the sum of its two neighbors minus twice
the center. The coefficients below display this as a weighted average
whenever the center coefficient is nonnegative.
-/

def heatStep {K : Type*} [Ring K] (lam left center right : K) : K :=
  (1 - 2 * lam) * center + lam * left + lam * right

/-!
Theorem. If λ lies between zero and one half inclusive, the update
preserves any common lower and upper bounds on the three inputs.

Proof. The three coefficients are λ, one minus twice λ and λ. The
interval for λ makes each nonnegative, so multiplying the individual
bounds by the corresponding coefficients preserves order. Add the
bounds. Since the coefficients sum to one, each common bound survives
unchanged.
-/

theorem explicit_heat_bounds (lam left center right lo hi : ℝ)
    (h₀ : 0 ≤ lam) (h₁ : lam ≤ 1 / 2)
    (hl : lo ≤ left ∧ left ≤ hi) (hc : lo ≤ center ∧ center ≤ hi)
    (hr : lo ≤ right ∧ right ≤ hi) :
    lo ≤ heatStep lam left center right ∧ heatStep lam left center right ≤ hi := by
  have hw : 0 ≤ 1 - 2 * lam := by linarith
  unfold heatStep
  constructor <;> linarith [
    mul_le_mul_of_nonneg_left hl.1 h₀, mul_le_mul_of_nonneg_left hl.2 h₀,
    mul_le_mul_of_nonneg_left hc.1 hw, mul_le_mul_of_nonneg_left hc.2 hw,
    mul_le_mul_of_nonneg_left hr.1 h₀, mul_le_mul_of_nonneg_left hr.2 h₀]

/-!
Workshop. Is the upper restriction on λ necessary for preservation of
every interval? Construct a counterexample for each larger λ.

Hint. Make the center as large as possible and the neighbors as small
as possible in the unit interval.

Solution. Set the center equal to one and both neighbors to zero. The
result is one minus twice λ, strictly negative when λ exceeds one half.
Thus even the lower bound zero fails on this input.

Scope. The shooting results certify the boundary equations of a given
family. The grid results are local identities and bounds. They make no
assumption that a discretization converges to a prescribed continuous
solution as the mesh is refined.
-/

theorem sharpHeatThreshold {lam : ℝ} (h : 1 / 2 < lam) :
    heatStep lam 0 1 0 < 0 := by
  unfold heatStep
  linarith

/-!
## 7. Certificates from endpoint data

A sign change can establish a root, while a derivative test can rule
out a second one. In applications the same principles turn averages
into function values and strict tolerances into intervals.

Lemma. A continuous real function with negative left value and
positive right value has a zero in the closed interval.

Proof. Zero lies between the endpoint values. The intermediate value
argument of Chapter 1 supplies a point with that value.
-/

theorem zero_of_opposite_signs {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (ha : f a < 0) (hb : 0 < f b) :
    ∃ x ∈ Set.Icc a b, f x = 0 :=
  intermediate_value_Icc hab hf ⟨ha.le, hb.le⟩

/-!
Exercise. Prove that for each real k the equation x³ + 2x + k = 0
has exactly one real solution.

Hint. Use symmetric endpoints beyond the magnitude of k. Compare
two putative roots by factoring the difference of their cubes.

Solution. Put r equal to the magnitude of k plus one. At r the
positive linear term dominates any negative contribution from k,
and the cube is positive. At −r both variable terms are negative
and dominate k. Continuity gives a zero. For roots x and y the
difference factors into y − x times y² + xy + x² + 2. Twice the
quadratic part is the sum of the squares of x, y and x + y. The
second factor is at least two. Only the first can vanish.
-/

theorem cubic_unique_zero (k : ℝ) : ∃! x : ℝ, x ^ 3 + 2 * x + k = 0 := by
  let r : ℝ := |k| + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr.le _
  have hl : (-r) ^ 3 + 2 * (-r) + k < 0 := by
    linarith [le_abs_self k, show r = |k| + 1 from rfl]
  have hu : 0 < r ^ 3 + 2 * r + k := by
    linarith [neg_abs_le k, show r = |k| + 1 from rfl]
  obtain ⟨x, _, hx⟩ := zero_of_opposite_signs (f := fun x => x ^ 3 + 2 * x + k)
    (show -r ≤ r by linarith) (by fun_prop) hl hu
  refine ⟨x, hx, ?_⟩
  intro y hy
  have hfactor : (y - x) * (y ^ 2 + y * x + x ^ 2 + 2) = 0 := by
    calc
      _ = (y ^ 3 + 2 * y + k) - (x ^ 3 + 2 * x + k) := by ring
      _ = _ := by rw [hy, hx, sub_self]
  have hpos : 0 < y ^ 2 + y * x + x ^ 2 + 2 := by
    nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hpos.ne')

/-!
Exercise. A real function is continuous on a closed interval and has
a nonzero derivative throughout its interior. Show that any two zeros
in the closed interval must agree.

Hint. Apply Rolle's theorem only between the proposed zeros.

Solution. Suppose the first zero comes before the second. The shorter
closed interval inherits continuity. Its endpoint values agree, so a
point strictly between them has zero derivative. Indeed a continuous
function on the shorter interval has maximum and minimum. If it is
nonconstant one extreme occurs in the interior, where the one-sided
difference quotients force derivative zero. For a constant function
any interior point works. Either case contradicts the hypothesis.
Interchanging the zeros rules out the reverse ordering too.
-/

theorem uniqueWhenSlopeNonzero {a b p q : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, deriv f t ≠ 0)
    (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b)
    (hfp : f p = 0) (hfq : f q = 0) : p = q := by
  have forbid {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
      (he : f x = f y) (hlt : x < y) : False := by
    obtain ⟨t, ht, ht'⟩ :=
      exists_deriv_eq_zero hlt (hc.mono (Set.Icc_subset_Icc hx.1 hy.2)) he
    exact hd t ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩ ht'
  exact le_antisymm (le_of_not_gt (forbid hq hp (hfq.trans hfp.symm)))
    (le_of_not_gt (forbid hp hq (hfp.trans hfq.symm)))

/-!
Example. Bound the magnitude of sine by the magnitude of its argument.

Proof. For positive x, the mean value theorem between zero and x writes
sin x as x times the cosine of an intermediate angle. The absolute value
of that cosine is at most one. For negative x apply the same bound to
its opposite and use oddness. At zero both sides vanish.
-/

theorem sineSize (x : ℝ) : |Real.sin x| ≤ |x| :=
  Real.abs_sin_le_abs

/-!
Exercise. Must a continuous function attain the mean of its endpoint
values? What about a weighted mean with nonnegative weights of positive
sum? Find a failure if one weight can be negative.

Hint. Bound the numerator between the smaller and larger endpoint
values multiplied by the sum of the weights.

Solution. Multiplying the two endpoint bounds by their nonnegative
weights and adding preserves both inequalities. Divide by the positive
sum. The weighted mean therefore lies between the two endpoint values
in either order, so the intermediate value theorem applies. Equal unit
weights yield the ordinary mean. For the negative-weight test take
x² + 1 at zero and one with weights two and minus one. The weighted
mean vanishes even though the function is always positive.
-/

theorem weightedAttainment {a b c d : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.uIcc a b)) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : 0 < c + d) :
    ∃ t ∈ Set.uIcc a b, f t = (c * f a + d * f b) / (c + d) := by
  apply intermediate_value_uIcc hf
  change min (f a) (f b) ≤ _ ∧ _ ≤ max (f a) (f b)
  constructor
  · rw [le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left (f a) (f b)) hc,
      mul_le_mul_of_nonneg_left (min_le_right (f a) (f b)) hd]
  · rw [div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left (f a) (f b)) hc,
      mul_le_mul_of_nonneg_left (le_max_right (f a) (f b)) hd]

theorem averageAttainment {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.uIcc a b)) :
    ∃ t ∈ Set.uIcc a b, f t = (f a + f b) / 2 := by
  simpa only [one_mul, one_add_one_eq_two] using
    weightedAttainment hf (c := 1) (d := 1) zero_le_one zero_le_one (by norm_num)

theorem signedAverageFailure :
    let f := fun x : ℝ ↦ x ^ 2 + 1
    Continuous f ∧ (∀ x, 0 < f x) ∧ (2 * f 0 - f 1) / (2 - 1) = 0 := by
  refine ⟨(continuous_id.pow 2).add continuous_const, ?_, ?_⟩
  · intro x
    exact add_pos_of_nonneg_of_pos (sq_nonneg x) zero_lt_one
  · norm_num

/-!
Exercise. For a continuous function on a closed interval, prove that a
nonzero value at p keeps its sign near p. If the value at p is zero,
make the magnitude of the nearby values less than any prescribed
positive bound. Include points p at either endpoint.

Hint. In the first case choose half the magnitude at p as output
tolerance. In the second use the requested bound itself.

Solution. Restrict attention to input points still in the interval.
Continuity provides a positive input radius. In the nonzero case the
change in value has magnitude below half the original magnitude, so
a positive value remains positive and a negative one remains negative.
In the zero case distance from the original value is the magnitude
itself. Halving the input radius allows the closed neighborhood test.
-/

theorem nearbySign {a b p : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hp : p ∈ Set.Icc a b) (hn : f p ≠ 0) :
    ∃ δ > 0, ∀ x ∈ Set.Icc a b, |x - p| ≤ δ →
      (0 < f p ∧ 0 < f x) ∨ (f p < 0 ∧ f x < 0) := by
  obtain ⟨r, hr, h⟩ := Metric.continuousOn_iff.mp hf p hp (|f p| / 2)
    (half_pos (abs_pos.mpr hn))
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro x hx hxp
  have hclose := h x hx (by rw [Real.dist_eq]; linarith)
  rw [Real.dist_eq, abs_lt] at hclose
  rcases hn.lt_or_gt with hneg | hpos
  · rw [abs_of_neg hneg] at hclose
    exact Or.inr ⟨hneg, by linarith⟩
  · rw [abs_of_pos hpos] at hclose
    exact Or.inl ⟨hpos, by linarith⟩

theorem nearbyZero {a b p k : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hp : p ∈ Set.Icc a b) (hz : f p = 0) (hk : 0 < k) :
    ∃ δ > 0, ∀ x ∈ Set.Icc a b, |x - p| ≤ δ → |f x| < k := by
  obtain ⟨r, hr, h⟩ := Metric.continuousOn_iff.mp hf p hp k hk
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro x hx hxp
  have hclose := h x hx (by rw [Real.dist_eq]; linarith)
  simpa only [Real.dist_eq, hz, sub_zero] using hclose

/-!
Workshop. Find the largest intervals of approximations with relative
error strictly below one thousandth for targets 150, 900, 1500 and 90.

Hint. Use both implications of the relative error test in Chapter 1.

Solution. The half-widths are 0.15, 0.9, 1.5 and 0.09 respectively.
Subtracting and adding gives the open intervals from 149.85 to 150.15,
from 899.1 to 900.9, from 1498.5 to 1501.5 and from 89.91 to 90.09.
At either endpoint the error equals the forbidden threshold. The reverse
implication excludes every point beyond an endpoint as well.

Scope. All decimal endpoints are represented as exact fractions. The
strict comparisons are part of the specifications.
-/

theorem relative_error_150 (q : ℝ) :
    relativeError 150 q < 1 / 1000 ↔ 14985 / 100 < q ∧ q < 15015 / 100 := by
  rw [relative_error_interval (by norm_num : (0 : ℝ) < 150)]
  norm_num

theorem relative_error_900 (q : ℝ) :
    relativeError 900 q < 1 / 1000 ↔ 8991 / 10 < q ∧ q < 9009 / 10 := by
  rw [relative_error_interval (by norm_num : (0 : ℝ) < 900)]
  norm_num

theorem relative_error_1500 (q : ℝ) :
    relativeError 1500 q < 1 / 1000 ↔ 14985 / 10 < q ∧ q < 15015 / 10 := by
  rw [relative_error_interval (by norm_num : (0 : ℝ) < 1500)]
  norm_num

theorem relative_error_90 (q : ℝ) :
    relativeError 90 q < 1 / 1000 ↔ 8991 / 100 < q ∧ q < 9009 / 100 := by
  rw [relative_error_interval (by norm_num : (0 : ℝ) < 90)]
  norm_num

/-!
## 8. Polynomial algorithms and cancellation

A coefficient list starts with the constant term. Nested evaluation
peels off the first coefficient, evaluates the remaining list and
multiplies that value by x before adding the first coefficient. The
empty list denotes zero. A second evaluator uses explicit powers,
starting at a supplied natural exponent called the offset.
-/

def horner {R : Type*} [Semiring R] (x : R) : List R → R
  | [] => 0
  | a :: as => a + x * horner x as

def powerSum {R : Type*} [Semiring R] (x : R) (offset : ℕ) : List R → R
  | [] => 0
  | a :: as => x ^ offset * a + powerSum x (offset + 1) as

/-!
Exercise. Prove that the nested algorithm evaluates the intended
polynomial, for every list of coefficients.

Hint. Strengthen the identity to allow an arbitrary starting power.

Solution. For the empty list both evaluators give zero. Suppose the
first coefficient is a and the offset is m. The direct evaluator
contributes the mth power of x times a, followed by the tail evaluated
with offset m + 1. By induction the tail is the next power of x times
its nested value. Factoring out the mth power leaves exactly the nested
recursion. At offset zero this factor is one. Multiplying powers on the
left keeps the argument valid even in a noncommutative semiring.
-/

theorem horner_correct {R : Type*} [Semiring R] (x : R) (as : List R) (offset : ℕ) :
    powerSum x offset as = x ^ offset * horner x as := by
  induction as generalizing offset with
  | nil => simp [powerSum, horner]
  | cons a as ih =>
    simp only [powerSum, horner, ih, mul_add, pow_succ, mul_assoc]

theorem nestedEvaluation {R : Type*} [Semiring R] (x : R) (as : List R) :
    horner x as = powerSum x 0 as := by
  rw [horner_correct, pow_zero, one_mul]

/-!
Example. At x equal to two, the coefficients 3, −4, 0, 5 give 35.

Proof. Read the coefficients backwards. Start with five. Multiplying
by two and adding zero gives ten. Repeat with minus four to obtain
sixteen, and finally with three to obtain thirty-five.
-/

theorem cubicHornerExample : horner (2 : ℤ) [3, -4, 0, 5] = 35 := by
  norm_num [horner]

/-!
Exercise. Compute the product of the differences between x and each
node in a list. Stop immediately if a factor vanishes. Prove this
early return cannot change the result.

Hint. Split on equality with the first node, then use induction.

Solution. The product of no factors is one. A matching first node
makes the entire product zero. In the other branch keep its difference
and multiply by the recursively computed tail product. The induction
hypothesis identifies this tail with the full tail product.
-/

def nodalProduct {K : Type*} [Field K] [DecidableEq K] (x : K) : List K → K
  | [] => 1
  | a :: tail => if x = a then 0 else (x - a) * nodalProduct x tail

theorem nodalProductCorrect {K : Type*} [Field K] [DecidableEq K]
    (x : K) (nodes : List K) :
    nodalProduct x nodes = (nodes.map (x - ·)).prod := by
  induction nodes with
  | nil => simp [nodalProduct]
  | cons a tail ih =>
    by_cases h : x = a
    · simp [nodalProduct, h]
    · simp [nodalProduct, h, ih]

/-!
The quadratic equation illustrates why equivalent formulas can have
different numerical behavior. Write D for b² − 4ac and q(x) for
ax² + bx + c. A tiny difference between two nearly equal computed
values can be inaccurate even when each value is accurate. We will
construct one root using addition of quantities of the same sign,
and recover its companion by division.
-/

noncomputable def discriminant (a b c : ℝ) : ℝ := b ^ 2 - 4 * a * c

noncomputable def quadValue (a b c x : ℝ) : ℝ := a * x ^ 2 + b * x + c

/-!
Lemma. When the leading coefficient vanishes, a nonzero b gives the
unique root −c/b. If b vanishes too, every x solves the equation when
c is zero, and no x solves it otherwise.

Proof. With a equal to zero the equation is bx = −c. Divide by the
nonzero coefficient in the first case. With both coefficients zero,
the equation reduces to c = 0 independently of x.
-/

theorem linearBranch (b c x : ℝ) (hb : b ≠ 0) :
    quadValue 0 b c x = 0 ↔ x = -c / b := by
  rw [eq_div_iff hb]
  unfold quadValue
  constructor <;> intro h <;> linarith

theorem constantBranch (c x : ℝ) : quadValue 0 0 c x = 0 ↔ c = 0 := by
  simp [quadValue]

/-!
Lemma. The square of 2ax + b equals D plus 4a times q(x).

Proof. Expanding the square gives 4a²x² + 4abx + b². On the other
side the term 4ac cancels its negative in D, leaving the same terms.
For nonzero a, testing a root is thus equivalent to checking that
this square equals D.
-/

theorem completeQuadraticSquare (a b c x : ℝ) :
    (2 * a * x + b) ^ 2 = discriminant a b c + 4 * a * quadValue a b c x := by
  unfold discriminant quadValue
  ring

theorem quadraticRootTest {a : ℝ} (ha : a ≠ 0) (b c x : ℝ) :
    quadValue a b c x = 0 ↔ (2 * a * x + b) ^ 2 = discriminant a b c := by
  rw [completeQuadraticSquare]
  constructor
  · intro h
    rw [h, mul_zero, add_zero]
  · intro h
    have h₀ : 4 * a * quadValue a b c x = 0 := by
      exact add_left_cancel (h.trans (add_zero _).symm)
    exact (mul_eq_zero.mp h₀).resolve_left (mul_ne_zero (by norm_num) ha)

/-!
Theorem. For nonzero a and zero D the sole root is −b/(2a).

Proof. The square in the root test vanishes only when its base does.
Solving 2ax + b = 0 gives the unique value. In fact the completed
square shows the root has multiplicity two.
-/

theorem doubleRootBranch {a b c : ℝ} (ha : a ≠ 0)
    (hd : discriminant a b c = 0) (x : ℝ) :
    quadValue a b c x = 0 ↔ x = -b / (2 * a) := by
  rw [quadraticRootTest ha, hd, sq_eq_zero_iff, eq_div_iff (mul_ne_zero (by norm_num) ha)]
  constructor <;> intro h <;> linarith

/-!
Theorem. For nonzero a and negative D there are no real roots. The
complex roots have real part −b/(2a) and imaginary parts obtained
by dividing either sign of the square root of −D by 2a.

Proof. A real square cannot be negative. For a complex input u + iv,
equating real and imaginary parts to zero gives the two equations
a(u² − v²) + bu + c = 0 and v(2au + b) = 0. If v vanished the first
would give a real root, already excluded. Thus 2au + b vanishes.
The real equation then reduces to (2av)² = −D. Taking both square
roots gives the stated values. Conversely each choice satisfies
both equations by substitution.
-/

theorem negativeDiscriminant {a b c : ℝ} (ha : a ≠ 0)
    (hd : discriminant a b c < 0) (x : ℝ) :
    quadValue a b c x ≠ 0 := by
  intro h
  exact hd.not_ge (((quadraticRootTest ha b c x).mp h) ▸ sq_nonneg (2 * a * x + b))

theorem conjugateBranches {a b c : ℝ} (ha : a ≠ 0)
    (hd : discriminant a b c < 0) (u v : ℝ) :
    (a * (u ^ 2 - v ^ 2) + b * u + c = 0 ∧ v * (2 * a * u + b) = 0) ↔
    u = -b / (2 * a) ∧ (v = Real.sqrt (-discriminant a b c) / (2 * a) ∨
      v = -Real.sqrt (-discriminant a b c) / (2 * a)) := by
  have hn : 2 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  have hs := Real.sq_sqrt (neg_nonneg.mpr hd.le)
  rw [eq_div_iff hn, eq_div_iff hn, eq_div_iff hn]
  constructor
  · rintro ⟨hr, hi⟩
    have hv : v ≠ 0 := by
      intro hz
      apply negativeDiscriminant ha hd u
      simpa [hz, quadValue] using hr
    have hu := (mul_eq_zero.mp hi).resolve_left hv
    refine ⟨by linarith, ?_⟩
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [hs]
    unfold discriminant
    linear_combination (2 * a * u + b) * hu - 4 * a * hr
  · rintro ⟨hu, hv⟩
    have he := sq_eq_sq_iff_eq_or_eq_neg.mpr hv
    rw [hs] at he
    have hu' : 2 * a * u + b = 0 := by linarith
    refine ⟨?_, by rw [hu', mul_zero]⟩
    refine (mul_eq_zero.mp (show 4 * a * (a * (u ^ 2 - v ^ 2) + b * u + c) = 0 from ?_)).resolve_left
      (mul_ne_zero (by norm_num) ha)
    unfold discriminant at he
    linear_combination (2 * a * u + b) * hu' - he

/-!
Workshop. For positive D, avoid subtracting nearly equal magnitudes.
Prove that the two reported numbers exhaust the real roots.

Hint. Give the square root the same sign as b, taking the positive
sign when b vanishes. Call the signed value s and put d = b + s.

Solution. This choice makes d strictly positive when b is nonnegative
and strictly negative otherwise. The root test factors into the two
possibilities 2ax + b = s and 2ax + b = −s. The second gives −d/(2a).
For the first multiply s − b by d. The resulting difference of squares
is D − b² = −4ac, so the first root is −2c/d. In the negative-b case
writing the positive quantity −d as the denominator reverses the signs
of both numerators. No cancellation of close magnitudes is needed in d.

Scope. The complex branch uses pairs of real coordinates. The formulas
are verified in exact arithmetic. Their motivation concerns cancellation,
but no rounding model is assumed.
-/

noncomputable def signedRadical (b D : ℝ) : ℝ :=
  if 0 ≤ b then Real.sqrt D else -Real.sqrt D

theorem stableDenominator {b D : ℝ} (h : 0 < D) :
    signedRadical b D ^ 2 = D ∧ b + signedRadical b D ≠ 0 := by
  have hp := Real.sqrt_pos.mpr h
  unfold signedRadical
  split
  · exact ⟨Real.sq_sqrt h.le, by linarith⟩
  · rw [neg_sq]
    exact ⟨Real.sq_sqrt h.le, by linarith⟩

theorem stableQuadratic {a b c : ℝ} (ha : a ≠ 0) (hd : 0 < discriminant a b c)
    (x : ℝ) :
    let d := b + signedRadical b (discriminant a b c)
    quadValue a b c x = 0 ↔ x = -2 * c / d ∨ x = -d / (2 * a) := by
  let s := signedRadical b (discriminant a b c)
  obtain ⟨hs, hn⟩ := stableDenominator (b := b) hd
  change s ^ 2 = discriminant a b c at hs
  change b + s ≠ 0 at hn
  change quadValue a b c x = 0 ↔ x = -2 * c / (b + s) ∨ x = -(b + s) / (2 * a)
  have he : (s - b) * (b + s) = -4 * a * c := by
    unfold discriminant at hs
    nlinarith
  rw [quadraticRootTest ha, ← hs, sq_eq_sq_iff_eq_or_eq_neg, eq_div_iff hn,
    eq_div_iff (mul_ne_zero (by norm_num) ha)]
  apply or_congr
  · constructor
    · intro h
      apply mul_left_cancel₀ (show 2 * a ≠ 0 from mul_ne_zero (by norm_num) ha)
      linear_combination (b + s) * h + he
    · intro h
      apply mul_right_cancel₀ hn
      linear_combination 2 * a * h - he
  · constructor <;> intro h <;> linarith

/-!
## 9. Comparing root algorithms with exact fractions

For a positive integer exponent d, locate a positive dth root of N
in a unit interval starting at the natural number a. After n decisions
the width is 1/2ⁿ. Store only the numerator k of the left endpoint
over denominator 2ⁿ. The next midpoint has numerator 2k + 1 over
twice the old denominator. Comparing integer powers avoids a rounded
decision near a root.
-/

def leftCell (d N a : ℕ) : ℕ → ℕ
  | 0 => a
  | n + 1 =>
    let k := leftCell d N a n
    let m := 2 * k + 1
    if m ^ d ≤ N * (2 ^ (n + 1)) ^ d then m else 2 * k

/-!
Lemma. Each new numerator is either twice the old one or its successor.
When the target power lies between the powers of the old endpoints,
the corresponding scaled comparison remains true after the decision.

Proof. Doubling a numerator multiplies its dth power by 2ᵈ. The new
target is multiplied by precisely the same factor. If the midpoint
power is small enough, it supplies the new lower bound and doubling
the old right numerator gives the upper bound. Otherwise keep the
doubled lower numerator and use the midpoint for the new upper bound.
Induction starts with denominator one.
-/

theorem adjacentCell (d N a n : ℕ) :
    leftCell d N a (n + 1) = 2 * leftCell d N a n ∨
    leftCell d N a (n + 1) = 2 * leftCell d N a n + 1 := by
  rw [leftCell]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem integerBracket (d N a : ℕ) (hl : a ^ d ≤ N) (hr : N ≤ (a + 1) ^ d) (n : ℕ) :
    leftCell d N a n ^ d ≤ N * (2 ^ n) ^ d ∧
      N * (2 ^ n) ^ d ≤ (leftCell d N a n + 1) ^ d := by
  induction n with
  | zero => simpa [leftCell] using And.intro hl hr
  | succ n ih =>
    let k := leftCell d N a n
    have hl' : (2 * k) ^ d ≤ N * (2 ^ (n + 1)) ^ d := by
      rw [mul_pow, pow_succ' 2 n, mul_pow]
      exact (Nat.mul_le_mul_left (2 ^ d) ih.1).trans_eq (by ring)
    have hr' : N * (2 ^ (n + 1)) ^ d ≤ (2 * k + 1 + 1) ^ d := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, mul_pow, pow_succ' 2 n, mul_pow]
      exact (show N * (2 ^ d * (2 ^ n) ^ d) = 2 ^ d * (N * (2 ^ n) ^ d) by ring).trans_le
        (Nat.mul_le_mul_left (2 ^ d) ih.2)
    rw [leftCell]
    split
    · exact ⟨by assumption, hr'⟩
    · exact ⟨hl', le_of_not_ge (by assumption)⟩

/-!
Exercise. Starting between one and two, compute the fourteenth
midpoint for the square root of three and justify four decimal places.

Hint. The first midpoint uses zero previous decisions.

Solution. After thirteen choices the left numerator is 14188.
The next midpoint is 28377/16384. Squaring the two endpoints
28377/16384 and 28378/16384 brackets three. Both endpoints lie
within one ten-thousandth of 1.7320. The midpoint rounds to
1.7320. To check the exact root separately, the squares of 1.73205
and 1.73215 lie on opposite sides of three. Thus the exact root
rounds to 1.7321, just above the cutoff.
-/

theorem squareRootCell : 2 * leftCell 2 3 1 13 + 1 = 28377 ∧
    (28377 : ℕ) ^ 2 ≤ 3 * 16384 ^ 2 ∧ 3 * 16384 ^ 2 ≤ (28378 : ℕ) ^ 2 ∧
    (173195 : ℕ) * 16384 < 28377 * 100000 ∧
    (28377 : ℕ) * 100000 < 173205 * 16384 := by
  decide

theorem squareRootRounding :
    173205 / 100000 < Real.sqrt 3 ∧ Real.sqrt 3 < 173215 / 100000 := by
  have he := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hn := Real.sqrt_nonneg 3
  constructor
  · by_contra! hle
    have h := pow_le_pow_left₀ hn hle 2
    rw [he] at h
    norm_num at h
  · by_contra! hle
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 173215 / 100000) hle 2
    rw [he] at h
    norm_num at h

/-!
Exercise. Repeat with the cube root of 25, starting between two and
three. Report the fourteenth midpoint and justify five decimal places
for the root.

Hint. Compare cubes rather than evaluating a fractional power.

Solution. Cubing is continuous and takes the values eight and
twenty-seven at the endpoints. Hence a root exists between them. For
two such roots the difference of cubes factors as their difference
times the sum of their squares and product. This last sum is positive,
so they coincide. The left numerator after thirteen choices is 23953.
The midpoint is 47907/16384. The next larger numerator brackets the cube
root with it. For the more precise rounding, cubing 2.924015 and
2.924025 places 25 strictly between the results. Since cubing is
strictly increasing, the exact root rounds to 2.92402. The fourteenth
midpoint itself rounds to 2.92401. This distinction matters at the
last digit.
-/

theorem cubeRootCell : 2 * leftCell 3 25 2 13 + 1 = 47907 ∧
    (47907 : ℕ) ^ 3 ≤ 25 * 16384 ^ 3 ∧ 25 * 16384 ^ 3 ≤ (47908 : ℕ) ^ 3 ∧
    (2924005 : ℕ) * 16384 < 47907 * 1000000 ∧
    (47907 : ℕ) * 1000000 < 2924015 * 16384 := by
  decide

theorem cubeRootWitness : ∃! x : ℝ, x ∈ Set.Icc (2 : ℝ) 3 ∧ x ^ 3 = 25 := by
  have hc : Continuous (fun x : ℝ ↦ x ^ 3) := continuous_id.pow 3
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (show (2 : ℝ) ≤ 3 by norm_num)
    hc.continuousOn (show (25 : ℝ) ∈ Set.Icc (2 ^ 3) (3 ^ 3) by norm_num [Set.mem_Icc])
  change x ^ 3 = 25 at he
  refine ⟨x, ⟨hx, he⟩, ?_⟩
  rintro y ⟨hy, h⟩
  have hx' : 0 < x := by linarith [hx.1]
  have hy' : 0 < y := by linarith [hy.1]
  have hp : 0 < y ^ 2 + x * y + x ^ 2 := by positivity
  have hd : (y - x) * (y ^ 2 + x * y + x ^ 2) = 0 := by
    linear_combination h - he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hp.ne')

theorem cubeRootRounding {x : ℝ} (hx : 0 ≤ x) (h : x ^ 3 = 25) :
    2924015 / 1000000 < x ∧ x < 2924025 / 1000000 := by
  constructor
  · by_contra! hle
    have he := pow_le_pow_left₀ hx hle 3
    rw [h] at he
    norm_num at he
  · by_contra! hle
    have he := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2924025 / 1000000) hle 3
    rw [h] at he
    norm_num at he

/-!
Example. Suppose the absolute root error at step n is 1/n and the
magnitude of the residual is its tenth power. A residual tolerance
of one thousandth can give a misleading stopping signal.

Proof. For integral n at least two the residual is at most 1/1024,
already below the tolerance. The error itself is below one thousandth
exactly when n exceeds one thousand. Positivity permits cross
multiplication without changing the order.
-/

theorem flatResidualTest {n : ℕ} (hn : 2 ≤ n) :
    (1 / (n : ℝ)) ^ 10 < 1 / 1000 ∧
      (1 / (n : ℝ) < 1 / 1000 ↔ 1000 < n) := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  constructor
  · have hh : 1 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hp (by norm_num)]; linarith
    exact (pow_le_pow_left₀ (by positivity) hh 10).trans_lt (by norm_num)
  · rw [div_lt_div_iff₀ hp (by norm_num), one_mul, one_mul]
    norm_cast

/-!
A fixed point is an input returned unchanged. Rewriting an equation
as a fixed-point problem can introduce sign restrictions or a pole.
The following four rearrangements all concern x⁴ + 2x² − x − 3 = 0.

Exercise. Check the three nonnegative radical rearrangements below
and the rational rearrangement with nonzero denominator. Determine
why the side conditions are needed.

Hint. Squaring an equality is reversible for two nonnegative numbers.
For the rational expression cancel only after excluding its pole.

Solution. For a nonnegative argument and proposed nonnegative output,
the square-root test is equivalent to equality of the argument with
the square of the output. Apply it twice for the fourth root. For the
second formula multiply the resulting square relation by two. For
the third multiply by x² + 2, which is positive. Each gives the same
quartic. For the final formula distribute x across the denominator
and subtract the numerator. The difference is the quartic itself.
A negative x cannot equal a real principal square root, and a zero
denominator would invalidate the last multiplication as an equivalence.
-/

theorem fourthRootForm {x : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ 3 + x - 2 * x ^ 2) :
    Real.sqrt (Real.sqrt (3 + x - 2 * x ^ 2)) = x ↔ x ^ 4 + 2 * x ^ 2 - x - 3 = 0 := by
  rw [Real.sqrt_eq_iff_mul_self_eq (Real.sqrt_nonneg _) hx,
    Real.sqrt_eq_iff_mul_self_eq ha (mul_self_nonneg x)]
  constructor <;> intro h <;> linarith

theorem secondRootForm {x : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ (x + 3 - x ^ 4) / 2) :
    Real.sqrt ((x + 3 - x ^ 4) / 2) = x ↔ x ^ 4 + 2 * x ^ 2 - x - 3 = 0 := by
  rw [Real.sqrt_eq_iff_mul_self_eq ha hx]
  constructor <;> intro h <;> linarith

theorem ratioRootForm {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt ((x + 3) / (x ^ 2 + 2)) = x ↔ x ^ 4 + 2 * x ^ 2 - x - 3 = 0 := by
  have hp : 0 < x ^ 2 + 2 := by positivity
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) hx, div_eq_iff hp.ne']
  constructor <;> intro h <;> linarith

theorem quartic_fixed_point {x : ℝ} (h : 4 * x ^ 3 + 4 * x - 1 ≠ 0) :
    (3 * x ^ 4 + 2 * x ^ 2 + 3) / (4 * x ^ 3 + 4 * x - 1) = x ↔
      x ^ 4 + 2 * x ^ 2 - x - 3 = 0 := by
  rw [div_eq_iff h]
  constructor <;> intro he <;> nlinarith only [he]

/-!
Lemma. Starting from a given initial state, repeatedly apply a map
g. If p is fixed and one application reduces the distance to p by
a factor at most k, with k nonnegative, the nth distance is bounded
by k to the nth power times the initial distance.

Proof. At step zero the bound is equality. For the next step replace
p by g(p) in the new distance. Apply the one-step hypothesis and
multiply the induction hypothesis by the nonnegative k. Combine the
two powers.
-/

def iterateFrom {T : Type*} (g : T → T) (initial : T) : ℕ → T
  | 0 => initial
  | n + 1 => g (iterateFrom g initial n)

theorem fixed_point_geometric_error (g : ℝ → ℝ) (initial p k : ℝ)
    (hk : 0 ≤ k) (hp : g p = p) (hcontract : ∀ x, |g x - g p| ≤ k * |x - p|)
    (n : ℕ) :
    |iterateFrom g initial n - p| ≤ k ^ n * |initial - p| := by
  induction n with
  | zero => simp [iterateFrom]
  | succ n ih =>
    calc
      |iterateFrom g initial (n + 1) - p| ≤ k * |iterateFrom g initial n - p| := by
        rw [iterateFrom]
        simpa only [hp] using hcontract (iterateFrom g initial n)
      _ ≤ k * (k ^ n * |initial - p|) := mul_le_mul_of_nonneg_left ih hk
      _ = k ^ (n + 1) * |initial - p| := by rw [pow_succ]; ring

/-!
Workshop. Starting at one, iterate the average of x and 3/x four
times. Determine the exact fourth iterate and its five-place rounding.

Hint. Keep the reciprocal as a fraction at every step.

Solution. The first three results are 2, 7/4 and 97/56. Substituting
the third fraction gives 18817/10864. Comparing this with 1.732045
and 1.732055 gives the rounding 1.73205. The square of the fraction
exceeds three by exactly the reciprocal of 10864 squared.

Scope. The last statement concerns a prescribed finite iteration.
The geometric estimate requires its own bound on g. No uniform
contraction on the whole real line is assumed for this example.
-/

theorem square_root_three_fourth_iterate :
    iterateFrom (fun x : ℝ => (x + 3 / x) / 2) 1 4 = 18817 / 10864 := by
  norm_num [iterateFrom]

theorem averageIterations :
    let a := iterateFrom (fun x : ℝ ↦ (x + 3 / x) / 2) 1
    a 1 = 2 ∧ a 2 = 7 / 4 ∧ a 3 = 97 / 56 ∧
    1732045 / 1000000 < a 4 ∧ a 4 < 1732055 / 1000000 ∧
    a 4 ^ 2 - 3 = 1 / 10864 ^ 2 := by
  norm_num [iterateFrom]

/-!
## 10. A global convergence proof for square roots

To compute a positive root r of A, replace an estimate x by
the average of x and A/x. This is the Newton step for x² − A.
Throughout the chapter the intended inputs are nonzero. We will
prove that every such input remains admissible at every iteration.

Lemma. The signed error of an update is the old error squared
divided by twice the old estimate.

Proof. Substitute A = r² and put the two terms of the average
and the subtracted root over a common denominator 2x. The
numerator is x² + r² − 2rx. This also identifies the average
with the Newton correction from Chapter 1.
-/

open Filter Topology

noncomputable def rootAverage (A x : ℝ) : ℝ := x / 2 + A / (2 * x)

theorem averageIsNewton (A x : ℝ) (hx : x ≠ 0) :
    rootAverage A x = newtonStep (fun t ↦ t ^ 2 - A) (fun t ↦ 2 * t) x := by
  unfold rootAverage newtonStep
  field_simp
  ring

theorem averageError {A r x : ℝ} (hr : r ^ 2 = A) (hx : x ≠ 0) :
    rootAverage A x - r = (x - r) ^ 2 / (2 * x) := by
  rw [averageIsNewton _ _ hx, ← hr]
  exact newton_square_root_error hx

/-!
Lemma. From any positive input the next estimate lies at or above
the positive root. It lies strictly above unless the input was
exact. A root is unchanged, and an overestimate drops by at least
half its error on the next step.

Proof. The error identity has positive denominator. Its numerator
vanishes precisely at equality. For x at least r, the error x−r
is nonnegative and at most x. Thus the squared numerator is at
most x times the error. Divide by 2x. When x exceeds r, half
the error is strictly smaller than the full error, so the new
estimate also lies strictly below the old estimate.
-/

theorem aboveRoot {A r x : ℝ} (hr : r ^ 2 = A) (hx : 0 < x) :
    r ≤ rootAverage A x := by
  rw [← sub_nonneg, averageError hr hx.ne']
  exact div_nonneg (sq_nonneg _) (by linarith)

theorem strictOvershoot {A r x : ℝ} (hr : r ^ 2 = A) (hx : 0 < x) (hne : x ≠ r) :
    r < rootAverage A x := by
  rw [← sub_pos, averageError hr hx.ne']
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by linarith)

theorem averageFixed {A r : ℝ} (hr : r ^ 2 = A) (hp : 0 < r) :
    rootAverage A r = r := by
  apply sub_eq_zero.mp
  rw [averageError hr hp.ne']
  simp

theorem halveExcess {A r x : ℝ} (hr : r ^ 2 = A) (hp : 0 < r) (hx : r ≤ x) :
    rootAverage A x - r ≤ (x - r) / 2 := by
  have hx' := hp.trans_le hx
  rw [averageError hr hx'.ne', div_le_iff₀ (by linarith : 0 < 2 * x)]
  nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hx)]

theorem improveOverestimate {A r x : ℝ} (hr : r ^ 2 = A) (hp : 0 < r) (hx : r < x) :
    r < rootAverage A x ∧ rootAverage A x < x := by
  refine ⟨strictOvershoot hr (hp.trans hx) hx.ne', ?_⟩
  linarith [halveExcess hr hp hx.le]

/-!
Exercise. Start strictly above the positive square root of two.
Show that all subsequent estimates stay above the root and
strictly decrease. What happens when the initial value is that
root?

Hint. Identify the property that must be passed from an iterate to
its successor before claiming monotonicity.

Solution. The strict improvement lemma gives both assertions at
once for a single step. Pass the lower bound forward by induction
and then apply the upper bound at every index. At equality the
fixed point calculation applies repeatedly. We first prove both
arguments with an arbitrary positive root.
-/

theorem decreasingRootSequence {A r x : ℝ} (hr : r ^ 2 = A) (hp : 0 < r) (hx : r < x)
    (n : ℕ) :
    r < iterateFrom (rootAverage A) x n ∧
      iterateFrom (rootAverage A) x (n + 1) < iterateFrom (rootAverage A) x n := by
  have h : ∀ k, r < iterateFrom (rootAverage A) x k := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih => exact (improveOverestimate hr hp ih).1
  exact ⟨h n, (improveOverestimate hr hp (h n)).2⟩

theorem exactRootSequence {A r : ℝ} (hr : r ^ 2 = A) (hp : 0 < r) (n : ℕ) :
    iterateFrom (rootAverage A) r n = r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterateFrom, ih, averageFixed hr hp]

theorem sqrtTwoDescent {x : ℝ} (hx : Real.sqrt 2 < x) (n : ℕ) :
    Real.sqrt 2 < iterateFrom (rootAverage 2) x n ∧
    iterateFrom (rootAverage 2) x (n + 1) < iterateFrom (rootAverage 2) x n :=
  decreasingRootSequence (Real.sq_sqrt (by norm_num)) (Real.sqrt_pos.mpr (by norm_num)) hx n

/-!
Theorem. For x positive, after n additional updates beyond the
first, the error is between zero and the first error times
(1/2)ⁿ. Every positive initial value therefore converges to the
positive root.

Proof. The first update reaches the region at or above r, even
if the initial estimate was tiny. There the half-error inequality
applies at every step. Induction multiplies the bound by one half
each time, while the nonnegative error keeps the iterates positive.
The geometric multiplier tends to zero. Squeeze the estimates
between r and r plus the resulting upper bound. Discarding the
single initial term does not affect the limit.
-/

theorem rootErrorEnvelope {A r x : ℝ} (hr : r ^ 2 = A) (hp : 0 < r) (hx : 0 < x)
    (n : ℕ) :
    r ≤ iterateFrom (rootAverage A) x (n + 1) ∧
    iterateFrom (rootAverage A) x (n + 1) - r ≤
      (1 / 2 : ℝ) ^ n * (rootAverage A x - r) := by
  induction n with
  | zero =>
    exact ⟨aboveRoot hr hx, by simp [iterateFrom]⟩
  | succ n ih =>
    have h := halveExcess hr hp ih.1
    rw [iterateFrom, pow_succ]
    exact ⟨aboveRoot hr (hp.trans_le ih.1), by linarith [ih.2]⟩

theorem positiveRootLimit {A x : ℝ} (ha : 0 < A) (hx : 0 < x) :
    Tendsto (iterateFrom (rootAverage A) x) atTop (𝓝 (Real.sqrt A)) := by
  let r := Real.sqrt A
  have h := rootErrorEnvelope (Real.sq_sqrt ha.le) (Real.sqrt_pos.mpr ha) hx
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have ht : Tendsto (fun n : ℕ ↦ r + (1 / 2 : ℝ) ^ n * (rootAverage A x - r))
      atTop (𝓝 r) := by
    simpa using (hg.mul_const (rootAverage A x - r)).const_add r
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n ↦ (h n).1) ?_
  intro n
  exact sub_le_iff_le_add'.mp (h n).2

/-!
Example. For A = 2 the average is x/2 + 1/x. A start between
zero and the root overshoots on the first step, then descends.
The exact start is stationary, and a larger start descends
immediately. All three converge to the same value.
-/

theorem averageTwo (x : ℝ) : rootAverage 2 x = x / 2 + 1 / x := by
  by_cases hx : x = 0
  · simp [hx, rootAverage]
  · unfold rootAverage
    field_simp

theorem undershootTwo {x : ℝ} (hx : 0 < x) (hl : x < Real.sqrt 2) :
    Real.sqrt 2 < rootAverage 2 x :=
  strictOvershoot (Real.sq_sqrt (by norm_num)) hx hl.ne

theorem sqrtTwoConvergence {x : ℝ} (hx : 0 < x) :
    Tendsto (iterateFrom (fun y ↦ y / 2 + 1 / y) x) atTop (𝓝 (Real.sqrt 2)) := by
  rw [show (fun y : ℝ ↦ y / 2 + 1 / y) = rootAverage 2 from
    funext fun y ↦ (averageTwo y).symm]
  exact positiveRootLimit (by norm_num) hx

/-!
Workshop. Determine the limit for any negative initial estimate
when A is positive. Prove that no iterate is zero.

Hint. Negate the input of the average before beginning a new
convergence argument.

Solution. Both summands in the update change sign under reflection.
Induction shows that the entire sequence starting at −x is the
negative of the sequence starting at x. The reflected start is
positive, all its iterates are positive by the first-step bound,
and its limit is the positive root. Negating the sequence recovers
the original one and its limit is the negative root.

Scope. Zero is excluded as an initial value because the mathematical
update divides by its input. The limit proofs are for real arithmetic
and do not assert identical behavior for rounded updates.
-/

theorem reflectAverage (A x : ℝ) : rootAverage A (-x) = -rootAverage A x := by
  unfold rootAverage
  rw [mul_neg, div_neg, neg_div]
  ring

theorem reflectSequence (A x : ℝ) (n : ℕ) :
    iterateFrom (rootAverage A) (-x) n = -iterateFrom (rootAverage A) x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterateFrom, iterateFrom, ih, reflectAverage]

theorem positiveRootTerms {A x : ℝ} (ha : 0 < A) (hx : 0 < x) (n : ℕ) :
    0 < iterateFrom (rootAverage A) x n := by
  cases n with
  | zero => exact hx
  | succ n =>
    exact (Real.sqrt_pos.mpr ha).trans_le
      (rootErrorEnvelope (Real.sq_sqrt ha.le) (Real.sqrt_pos.mpr ha) hx n).1

theorem negativeRootTerms {A x : ℝ} (ha : 0 < A) (hx : x < 0) (n : ℕ) :
    iterateFrom (rootAverage A) x n < 0 := by
  have h := positiveRootTerms ha (neg_pos.mpr hx) n
  rwa [reflectSequence, neg_pos] at h

theorem negativeRootLimit {A x : ℝ} (ha : 0 < A) (hx : x < 0) :
    Tendsto (iterateFrom (rootAverage A) x) atTop (𝓝 (-Real.sqrt A)) := by
  have h := (positiveRootLimit ha (neg_pos.mpr hx)).neg
  simpa only [reflectSequence, neg_neg] using h

/-!
## 11. Error ratios and stopping indices

If the error magnitude is eₙ, the ratio eₙ₊₁/eₙ describes the
fraction of the error left after another step. A limiting ratio
strictly between zero and one indicates linear convergence. A
limit of one can occur even for a sequence converging to zero,
so one should also inspect explicit stopping bounds.

Exercise. For the errors 1/n and 1/n² with n positive, compute
the limiting ratios and the first indices at which the error is
strictly below 0.05. Distinguish this from allowing equality.

Hint. Write n/(n+1) as one minus a term tending to zero.

Solution. The two ratios are n/(n+1) and its square. Both tend
to one, although the errors themselves tend to zero. The first
strict inequality requires n greater than 20. Equality occurs
at 20, so the first strict index is 21 and the first weak index
is 20. The second strict inequality requires n² greater than 20,
first true at 5. More generally the ratio for 1/nᵏ is the kth
power of the first ratio, and a tolerance of ten to the negative
m requires nᵏ greater than 10ᵐ.
-/

theorem reciprocalLimit {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) ^ k) atTop (𝓝 0) := by
  simpa [zero_pow hk] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow k

theorem reciprocalRatio (k n : ℕ) :
    (1 / ((n : ℝ) + 1)) ^ k / (1 / (n : ℝ)) ^ k =
      (1 - 1 / ((n : ℝ) + 1)) ^ k := by
  rw [← div_pow]
  congr 1
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [div_div_eq_mul_div, div_one]
  field_simp
  ring

theorem reciprocalRatioLimit (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ k / (1 / (n : ℝ)) ^ k)
      atTop (𝓝 1) := by
  simp_rw [reciprocalRatio]
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa using (h.const_sub 1).pow k

theorem firstReciprocalIndex {n : ℕ} (hn : 0 < n) :
    (1 / (n : ℝ) < 1 / 20 ↔ 20 < n) ∧ (1 / (n : ℝ) ≤ 1 / 20 ↔ 20 ≤ n) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_div_iff₀ hp (by norm_num), div_le_div_iff₀ hp (by norm_num)]
  simp only [one_mul]
  norm_cast

theorem firstSquaredIndex {n : ℕ} (hn : 0 < n) :
    1 / (n : ℝ) ^ 2 < 1 / 20 ↔ 5 ≤ n := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_div_iff₀ (pow_pos hp _) (by norm_num), one_mul, one_mul]
  have h : (20 : ℝ) < (n : ℝ) ^ 2 ↔ 20 < n ^ 2 := by norm_cast
  rw [h]
  constructor
  · intro hn'
    by_contra h₅
    have hu := Nat.pow_le_pow_left (show n ≤ 4 by omega) 2
    omega
  · intro h₅
    exact lt_of_lt_of_le (by decide : 20 < 5 ^ 2) (Nat.pow_le_pow_left h₅ 2)

theorem powerIndex (k m : ℕ) {n : ℕ} (hn : 0 < n) :
    1 / (n : ℝ) ^ k < 1 / 10 ^ m ↔ 10 ^ m < n ^ k := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_div_iff₀ (pow_pos hp _) (by positivity), one_mul, one_mul]
  norm_cast

/-!
Exercise. Determine the asymptotic ratio of the bisection error
bounds for a starting interval of positive length L.

Hint. Cancel the common length before taking a limit.

Solution. The ratio of L/2ⁿ⁺¹ to L/2ⁿ is exactly one half at every
step. The constant sequence has that same limit. This calculation
concerns the guaranteed bound. An actual midpoint may already
equal the root.
-/

theorem halvingRatio {L : ℝ} (hl : 0 < L) (n : ℕ) :
    (L / 2 ^ (n + 1)) / (L / 2 ^ n) = 1 / 2 := by
  rw [pow_succ]
  field_simp

theorem halvingRatioLimit {L : ℝ} (hl : 0 < L) :
    Tendsto (fun n : ℕ ↦ (L / 2 ^ (n + 1)) / (L / 2 ^ n)) atTop (𝓝 (1 / 2)) := by
  simp_rw [halvingRatio hl]
  exact tendsto_const_nhds

/-!
Example. Construct errors of cubic convergence, and then of
arbitrary prescribed integer order k greater than one.

Proof. Take the nth error to be the reciprocal of ten raised
to kⁿ. Raising this error to k gives exactly the next term by
the exponent law. The normalized ratio is consequently one.
The errors tend to zero because kⁿ tends to infinity and powers
of one tenth tend to zero.
-/

noncomputable def modelError (k n : ℕ) : ℝ := (1 / 10 : ℝ) ^ (k ^ n)

theorem powerTowerStep (k n : ℕ) : modelError k (n + 1) = modelError k n ^ k := by
  unfold modelError
  rw [pow_succ, pow_mul]

theorem powerTowerRatio (k n : ℕ) :
    modelError k (n + 1) / modelError k n ^ k = 1 := by
  rw [powerTowerStep]
  exact div_self (by unfold modelError; positivity)

theorem powerTowerLimit {k : ℕ} (hk : 1 < k) : Tendsto (modelError k) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num)).comp
      (tendsto_pow_atTop_atTop_of_one_lt hk)

theorem cubicExample : Tendsto (modelError 3) atTop (𝓝 0) ∧
    ∀ n, modelError 3 (n + 1) / modelError 3 n ^ 3 = 1 :=
  ⟨powerTowerLimit (by decide), powerTowerRatio 3⟩

/-!
Workshop. Suppose an error starts at one half and each new
error equals three quarters of its predecessor cubed. Find the
first index with error at most 10⁻⁸ and justify the bound for all
later indices.

Hint. Keep the coefficients and powers separate until substituting
the index. Check monotonicity on the unit interval.

Solution. The exponent on the initial error triples every step.
The exponent on three quarters triples and increases by one, so
after n steps it is the sum of the first n powers of three. Twice
this sum plus one is 3ⁿ. This gives exact rational errors, with
the first equal to 3/32 and the second equal to 81/131072.
The second is larger than 10⁻⁸, and the third is smaller.
An error between zero and one decreases on cubing and multiplying
by three quarters. Induction keeps all subsequent errors below
the required tolerance.

Scope. The last recurrence is an equality. A limiting quotient
alone would not determine the first successful step.
-/

def cubicWeight : ℕ → ℕ
  | 0 => 0
  | n + 1 => 3 * cubicWeight n + 1

noncomputable def errorTrace : ℕ → ℝ :=
  iterateFrom (fun e ↦ 3 / 4 * e ^ 3) (1 / 2)

theorem cubicWeightIdentity (n : ℕ) : 2 * cubicWeight n + 1 = 3 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cubicWeight, pow_succ, ← ih]
    ring

theorem cubicTraceFormula (n : ℕ) :
    errorTrace n = (3 / 4 : ℝ) ^ cubicWeight n * (1 / 2 : ℝ) ^ (3 ^ n) := by
  induction n with
  | zero => norm_num [errorTrace, iterateFrom, cubicWeight]
  | succ n ih =>
    change 3 / 4 * errorTrace n ^ 3 = _
    rw [ih, cubicWeight, Nat.mul_comm 3 (cubicWeight n),
      pow_succ (3 / 4 : ℝ) (cubicWeight n * 3), pow_mul, pow_succ (3 : ℕ) n, pow_mul]
    ring

theorem cubicTraceSamples :
    errorTrace 1 = 3 / 32 ∧ errorTrace 2 = 81 / 131072 ∧
    1 / 10 ^ 8 < errorTrace 2 ∧ errorTrace 3 < 1 / 10 ^ 8 := by
  norm_num [errorTrace, iterateFrom]

theorem cubicTraceDecrease : Antitone errorTrace := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => norm_num [errorTrace, iterateFrom]
  | succ n ih =>
    change 3 / 4 * errorTrace (n + 1) ^ 3 ≤ 3 / 4 * errorTrace n ^ 3
    have hp : 0 ≤ errorTrace (n + 1) := by rw [cubicTraceFormula]; positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp ih 3) (by norm_num)

theorem cubicTraceThreshold (n : ℕ) : errorTrace n ≤ 1 / 10 ^ 8 ↔ 3 ≤ n := by
  constructor
  · intro h
    by_contra hn
    exact (not_le_of_gt cubicTraceSamples.2.2.1)
      ((cubicTraceDecrease (show n ≤ 2 by omega)).trans h)
  · intro h
    exact (cubicTraceDecrease h).trans cubicTraceSamples.2.2.2.le

end MathBooks.Numerical
