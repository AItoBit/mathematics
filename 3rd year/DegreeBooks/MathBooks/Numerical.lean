-- Adapted and extended proofs from AItoBit/mathematics, third year, numerical analysis.
-- Source revision 18864285e68a6fa27bd9a294659cf79518f14324 (Apache-2.0).
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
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

end MathBooks.Numerical
