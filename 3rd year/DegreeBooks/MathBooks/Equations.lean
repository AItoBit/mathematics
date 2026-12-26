-- Adapted and expanded from the third-year Lean formalizations in AItoBit/mathematics
-- at 18864285e68a6fa27bd9a294659cf79518f14324, Apache-2.0.
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathBooks.Equations

open Filter Set MeasureTheory
open scoped Topology Interval

noncomputable section

/-!
# Differential Equations and Boundary Data

A temperature sensor reports one value at noon. A wire is held cold at both ends.
Both experiments lead to differential equations. The data in the first experiment
select a trajectory. In the second they can select the permitted frequencies.

Reading routes. Follow 1, 2, 3, 7, 8 and 9 to compare continuous and discrete dynamics.
For series and diffusion take 1, 3, 4, 5, 6, 10 and 11. For a first workshop, sketch
the signs in 2 before calculating anything, then try the borderline step in 8.

For a second pass, use 12 and 13 after Chapter 1 to study observed lifetimes,
then work through 14 and 15 after Chapter 4. Chapter 16 connects 9 and 10
to the mechanics of waves and pendulums.

Conventions. Time, position and scalar coefficients are real. A solution must have the
derivatives stated in its equation. In Lean, HasDerivAt y v t asserts that y has derivative
v at t. An initial value fixes one point on a solution curve. We assume single-variable
calculus, including the product and chain rules, the mean value theorem and the fundamental
theorem of calculus. Each chapter specifies what else it uses.
-/

/-!
## 1. A slope field with one equilibrium

We prescribe the slope at height y to be a y − b. A horizontal solution is called
an equilibrium. For nonzero a, put c = b / a. The candidate through the point
(t₀,y₀) is c + (y₀ − c) exp(a(t − t₀)).
-/

def SolvesAffine (a b : ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt y (a * y t - b) t

noncomputable def affineSolution (a b t₀ y₀ t : ℝ) : ℝ :=
  b / a + (y₀ - b / a) * Real.exp (a * (t - t₀))

/-!
Lemma. For nonzero a the slope is a(y − c), and the only constant solution has height c.

Proof. Multiply c by a to recover b. A constant function has derivative zero, so
a y = b is necessary. Conversely this identity makes the required derivative zero at every time.
-/

theorem affine_slope (a b y : ℝ) (ha : a ≠ 0) :
    a * y - b = a * (y - b / a) := by
  field_simp

theorem affine_equilibrium (a b y : ℝ) (ha : a ≠ 0) :
    SolvesAffine a b (fun _ ↦ y) ↔ y = b / a := by
  constructor
  · intro h
    have hz := (h 0).deriv
    simp only [deriv_const] at hz
    exact (eq_div_iff ha).mpr (by linarith)
  · intro h t
    rw [affine_slope a b y ha, h, sub_self, mul_zero]
    exact hasDerivAt_const t (b / a)

/-!
Theorem. The candidate takes its initial value, and for nonzero a it solves the equation.

Proof. At the initial time the exponent vanishes. At any time, differentiating the
exponential multiplies the displacement from c by a. The slope identity gives the result.
-/

theorem affine_initial_value (a b t₀ y₀ : ℝ) :
    affineSolution a b t₀ y₀ t₀ = y₀ := by
  simp [affineSolution]

theorem affine_solution (a b t₀ y₀ : ℝ) (ha : a ≠ 0) :
    SolvesAffine a b (affineSolution a b t₀ y₀) := by
  intro t
  have h := (((hasDerivAt_id t).sub_const t₀).const_mul a).exp
  rw [affine_slope _ _ _ ha]
  have hh := (h.const_mul (y₀ - b / a)).const_add (b / a)
  change HasDerivAt (affineSolution a b t₀ y₀) _ t at hh
  convert hh using 1
  dsimp [affineSolution, id]
  ring

/-!
Theorem. Equal initial data force two solutions to coincide, including when a vanishes.
Consequently the formula gives the unique solution for nonzero a.

Proof. Subtraction cancels the forcing. Multiply the difference by exp(−at).
Differentiating gives two opposite terms. By the mean value theorem the product is
constant, and its initial value is zero. Divide by the strictly positive exponential.
Combine uniqueness with the two checks above to get existence and uniqueness together.
-/

theorem affine_solution_unique {a b t₀ : ℝ} {y z : ℝ → ℝ}
    (hy : SolvesAffine a b y) (hz : SolvesAffine a b z) (h₀ : y t₀ = z t₀) : y = z := by
  let w : ℝ → ℝ := fun t ↦ Real.exp (-a * t) * (y t - z t)
  have hw (t : ℝ) : HasDerivAt w 0 t := by
    have h := (((hasDerivAt_id t).const_mul (-a)).exp).mul ((hy t).sub (hz t))
    change HasDerivAt w _ t at h
    convert h using 1
    simp only [id_eq, Pi.sub_apply]
    ring
  have hconst (t : ℝ) : w t = w t₀ :=
    is_const_of_deriv_eq_zero (fun s ↦ (hw s).differentiableAt) (fun s ↦ (hw s).deriv) t t₀
  funext t
  have ht : Real.exp (-a * t) * (y t - z t) = 0 := by
    simpa [w, h₀] using hconst t
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (Real.exp_ne_zero _))

theorem affine_ivp {a : ℝ} (ha : a ≠ 0) (b t₀ y₀ : ℝ) :
    ∃! y : ℝ → ℝ, SolvesAffine a b y ∧ y t₀ = y₀ :=
  ⟨affineSolution a b t₀ y₀, ⟨affine_solution a b t₀ y₀ ha, affine_initial_value a b t₀ y₀⟩,
    fun _ hy ↦ affine_solution_unique hy.1 (affine_solution a b t₀ y₀ ha)
      (hy.2.trans (affine_initial_value a b t₀ y₀).symm)⟩

/-!
Exercise. Solve the omitted case a = 0 for arbitrary initial data.

Hint. Draw a line with slope −b.

Solution. Use y₀ − b(t − t₀). Its derivative is −b and its value at t₀ is y₀.
The difference argument works unchanged.

Scope. These are global real solutions. Dividing by a in the last case would lose the line.
-/

theorem constant_slope_ivp (b t₀ y₀ : ℝ) :
    ∃! y : ℝ → ℝ, SolvesAffine 0 b y ∧ y t₀ = y₀ := by
  have hsolve : SolvesAffine 0 b (fun t ↦ y₀ - b * (t - t₀)) := by
    intro t
    simpa using (((hasDerivAt_id t).sub_const t₀).const_mul b).const_sub y₀
  refine ⟨fun t ↦ y₀ - b * (t - t₀), ⟨hsolve, by simp⟩, ?_⟩
  intro y hy
  exact affine_solution_unique (t₀ := t₀) hy.1 hsolve (by simpa using hy.2)

/-!
## 2. Integrating factors and population thresholds

Lemma. If y′ + py = q and A′ = p at t, then the derivative of exp(A)y at t is exp(A)q.

Proof. The chain rule gives p exp(A) from the first factor. The product rule contributes
a second term exp(A)(q − py). Their sum cancels the two terms containing p.
-/

theorem integrating_factor_identity {p q y A : ℝ → ℝ} {t : ℝ}
    (hA : HasDerivAt A (p t) t) (hy : HasDerivAt y (q t - p t * y t) t) :
    HasDerivAt (fun s ↦ Real.exp (A s) * y s) (Real.exp (A t) * q t) t := by
  convert hA.exp.mul hy using 1
  ring

/-!
Example. For logistic growth the slope at population P is rP(1 − P/K).
For nonzero r and K its zeros are precisely 0 and K.

Proof. A product vanishes when a factor vanishes. The first parameter is nonzero
and P/K = 1 is equivalent to P = K because K is nonzero.
-/

theorem logistic_equilibria {r K p : ℝ} (hr : r ≠ 0) (hK : K ≠ 0) :
    r * p * (1 - p / K) = 0 ↔ p = 0 ∨ p = K := by
  rw [mul_eq_zero, mul_eq_zero, or_iff_right_of_imp (fun h ↦ (hr h).elim)]
  have he : 1 - p / K = 0 ↔ p = K := by
    rw [sub_eq_zero, eq_comm, div_eq_iff hK, one_mul]
  rw [he]

/-!
Workshop. Suppose r and K are positive. Determine the direction of motion for
positive populations on either side of K.

Hint. Divide the comparison with K by K before multiplying by rP.

Solution. Below K the ratio is less than one, hence all factors are positive.
Above K the last factor alone is negative. The arrows point toward K in both regions.

Scope. These statements concern the slope at a point. Proving convergence of a
trajectory would also require control of its full interval of existence.
-/

theorem logistic_positive_between {r K p : ℝ} (hr : 0 < r) (hp : 0 < p) (hpK : p < K) :
    0 < r * p * (1 - p / K) :=
  mul_pos (mul_pos hr hp) (sub_pos.mpr ((div_lt_one (hp.trans hpK)).mpr hpK))

theorem logistic_negative_above {r K p : ℝ} (hr : 0 < r) (hK : 0 < K) (hp : K < p) :
    r * p * (1 - p / K) < 0 :=
  mul_neg_of_pos_of_neg (mul_pos hr (hK.trans hp))
    (sub_neg.mpr ((one_lt_div hK).mpr hp))

/-!
## 3. Linear oscillators and their forcing

We record both displacement y and velocity v. The two derivative equations read
y′ = v and v′ = g − pv − qy. The functions p, q and g are given, with g the forcing.
-/

def Solves (p q g y v : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt y (v t) t) ∧
  (∀ t, HasDerivAt v (g t - p t * v t - q t * y t) t)

/-!
Theorem. A linear combination of two solutions is a solution with the same combination
of their forcings, provided the coefficients p and q agree.

Proof. Differentiate the two weighted sums separately. Collect the terms in p and
q, which are common to both equations. What remains is the weighted forcing.
-/

theorem superposition {p q g₁ g₂ y₁ v₁ y₂ v₂ : ℝ → ℝ}
    (h₁ : Solves p q g₁ y₁ v₁) (h₂ : Solves p q g₂ y₂ v₂) (a b : ℝ) :
    Solves p q (fun t ↦ a * g₁ t + b * g₂ t)
      (fun t ↦ a * y₁ t + b * y₂ t) (fun t ↦ a * v₁ t + b * v₂ t) := by
  refine ⟨fun t ↦ ((h₁.1 t).const_mul a).add ((h₂.1 t).const_mul b), fun t ↦ ?_⟩
  convert ((h₁.2 t).const_mul a).add ((h₂.2 t).const_mul b) using 1
  ring

/-!
Exercise. Take two solutions with identical forcing. Which equation describes their error?

Hint. Subtract the two acceleration equations first.

Solution. The forcing cancels, leaving minus p times the velocity difference minus
q times the position difference. The velocity difference is the derivative of the error.
-/

theorem difference_of_particular_solutions {p q g y₁ v₁ y₂ v₂ : ℝ → ℝ}
    (h₁ : Solves p q g y₁ v₁) (h₂ : Solves p q g y₂ v₂) :
    Solves p q (fun _ ↦ 0) (fun t ↦ y₁ t - y₂ t) (fun t ↦ v₁ t - v₂ t) := by
  refine ⟨fun t ↦ (h₁.1 t).sub (h₂.1 t), fun t ↦ ?_⟩
  convert (h₁.2 t).sub (h₂.2 t) using 1
  ring

/-!
Example. For constant p and q, a real root r of r² + pr + q = 0 produces the free
motion exp(rt), with velocity r exp(rt).

Proof. Differentiate twice. The required residual is exp(rt) times the polynomial,
which vanishes by assumption.

Scope. This constructs a mode for each real root. It does not assert that these modes span.
-/

theorem characteristic_root_solution {p q r : ℝ} (hr : r^2 + p*r + q = 0) :
    Solves (fun _ ↦ p) (fun _ ↦ q) (fun _ ↦ 0)
      (fun t ↦ Real.exp (r*t)) (fun t ↦ r * Real.exp (r*t)) := by
  have he (t : ℝ) : HasDerivAt (fun s ↦ Real.exp (r*s)) (r * Real.exp (r*t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul r).exp
  refine ⟨he, fun t ↦ ?_⟩
  convert (he t).const_mul r using 1
  linear_combination -Real.exp (r*t) * hr

/-!
## 4. A derivative list of arbitrary order

Write Y k for the kth derivative of a function. A jet here is a list of functions
whose adjacent entries up to order n satisfy the derivative rule. The operator adds
Y n to the sum of pᵢ Y i over i from 0 to n − 1. Its value must equal the forcing g.
For the exponential jet take Y k at time t to be r to the power k times exp(rt).
-/

abbrev Coefficients (n : ℕ) := Fin n → ℝ → ℝ

def operator {n : ℕ} (p : Coefficients n) (Y : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  Y n t + ∑ i : Fin n, p i t * Y i t

def SolvesJet {n : ℕ} (p : Coefficients n) (g : ℝ → ℝ) (Y : ℕ → ℝ → ℝ) : Prop :=
  (∀ k < n, ∀ t, HasDerivAt (Y k) (Y (k+1) t) t) ∧ ∀ t, operator p Y t = g t

noncomputable def exponentialJet (r : ℝ) (k : ℕ) (t : ℝ) : ℝ := r^k * Real.exp (r*t)

/-!
Lemma. The derivative of each exponential entry is the next one.

Proof. The coefficient is constant in time. Differentiating the exponential introduces
one more factor r, giving precisely the next power.
-/

theorem exponential_jet_derivative (r : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (exponentialJet r k) (exponentialJet r (k+1) t) t := by
  have h := (((hasDerivAt_id t).const_mul r).exp).const_mul (r^k)
  change HasDerivAt (exponentialJet r k) _ t at h
  convert h using 1
  simp only [exponentialJet, id_eq, pow_succ, mul_one]
  ring

/-!
Theorem. For constant coefficients aᵢ let D(r) be r to the power n plus the sum of
aᵢ times r to the power i. A zero of D gives a homogeneous exponential solution.

Proof. The preceding lemma checks the derivative list. Factor exp(rt) out of every
term of the finite sum. Its coefficient is D(r), so the output is zero.
-/

theorem higher_characteristic_root {n : ℕ} {a : Fin n → ℝ} {r : ℝ}
    (h : r^n + ∑ i : Fin n, a i * r^(i : ℕ) = 0) :
    SolvesJet (fun i _ ↦ a i) (fun _ ↦ 0) (exponentialJet r) := by
  refine ⟨fun k _ t ↦ exponential_jet_derivative r k t, fun t ↦ ?_⟩
  have he : operator (fun i _ ↦ a i) (exponentialJet r) t =
      (r^n + ∑ i : Fin n, a i * r^(i : ℕ)) * Real.exp (r*t) := by
    simp only [operator, exponentialJet, add_mul, Finset.sum_mul, mul_assoc]
  rw [he, h, zero_mul]

/-!
Exercise. Find a particular solution for forcing b exp(rt) if D(r) is nonzero.

Hint. Try a constant multiple of every entry in the list.

Solution. Scale by b/D(r). The adjacent derivative relations persist, and the output
is b/D(r) times D(r) exp(rt), as required.

Scope. The nonresonance hypothesis is essential to this division.
-/

theorem exponential_forcing {n : ℕ} (a : Fin n → ℝ) (r b : ℝ)
    (h : r^n + ∑ i : Fin n, a i * r^(i : ℕ) ≠ 0) :
    let c := b / (r^n + ∑ i : Fin n, a i * r^(i : ℕ))
    SolvesJet (fun i _ ↦ a i) (fun t ↦ b * Real.exp (r*t))
      (fun k t ↦ c * exponentialJet r k t) := by
  dsimp only
  refine ⟨fun k _ t ↦ (exponential_jet_derivative r k t).const_mul _, fun t ↦ ?_⟩
  let D := r^n + ∑ i : Fin n, a i * r^(i : ℕ)
  have he : (b / D) * D = b := div_mul_cancel₀ b h
  have hf : operator (fun i _ ↦ a i) (fun k t ↦ (b/D) * exponentialJet r k t) t =
      ((b/D) * D) * Real.exp (r*t) := by
    simp only [operator, exponentialJet, D, mul_add, add_mul, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      ring
  exact hf.trans (by rw [he])

/-!
## 5. Series without a convergence assumption

A formal power series is its sequence of coefficients, with multiplication by
convolution. Equality means equality in every degree. Formal differentiation replaces
the monomial of degree k by k times the monomial of degree k − 1 and kills constants.

Lemma. The coefficient of degree n after one derivative is (n + 1)aₙ₊₁.
After two derivatives it is (n + 2)(n + 1)aₙ₊₂.

Proof. The first coefficient can come only from degree n + 1. Apply that rule again
to the shifted sequence. The second shift introduces the factor n + 2.
-/

open PowerSeries
open scoped PowerSeries

theorem formal_derivative_coeff (a : ℕ → ℝ) (n : ℕ) :
    coeff n (derivative (mk a)) = (n + 1 : ℝ) * a (n + 1) := by
  rw [coeff_derivative, coeff_mk, mul_comm]

theorem formal_second_derivative_coeff (a : ℕ → ℝ) (n : ℕ) :
    coeff n (derivative (derivative (mk a))) =
      (n + 2 : ℝ) * (n + 1 : ℝ) * a (n + 2) := by
  rw [coeff_derivative, formal_derivative_coeff]
  push_cast
  ring

/-!
Workshop. Characterize every formal solution of y″ + y = 0 by a recurrence.

Hint. Read the equation in degree n, and check the converse as well.

Solution. The two summands contribute (n + 2)(n + 1)aₙ₊₂ and aₙ. Their sum must
vanish in every degree. Conversely these equations make every coefficient zero, so
the entire series vanishes.

Scope. This equivalence is coefficientwise. Analytic convergence requires a separate estimate.
-/

theorem harmonic_series_iff (a : ℕ → ℝ) :
    derivative (derivative (mk a)) + mk a = 0 ↔
      ∀ n : ℕ, (n + 2 : ℝ) * (n + 1 : ℝ) * a (n + 2) + a n = 0 := by
  constructor
  · intro h n
    simpa only [map_add, map_zero, formal_second_derivative_coeff, coeff_mk] using
      congrArg (coeff n) h
  · intro h
    ext n
    simpa only [map_add, map_zero, formal_second_derivative_coeff, coeff_mk] using h n

/-!
## 6. A transform on the half-line

Weight a signal f(t) by exp(−st) and integrate over positive times. We call this the
Laplace transform at s when the product is integrable. Lean assigns zero to the integral
of a nonintegrable function, so identities of total expressions need careful interpretation.
-/

noncomputable def laplace (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Ioi 0, Real.exp (-s*t) * f t

abbrev LaplaceIntegrable (f : ℝ → ℝ) (s : ℝ) : Prop :=
  IntegrableOn (fun t ↦ Real.exp (-s*t) * f t) (Ioi 0)

/-!
Lemma. At a common parameter where both products are integrable, the transform of
a sum equals the sum of transforms.

Proof. Distribute the exponential across the sum. The two integrability hypotheses
allow addition to pass through the integral.
-/

theorem laplace_add {f g : ℝ → ℝ} {s : ℝ}
    (hf : LaplaceIntegrable f s) (hg : LaplaceIntegrable g s) :
    laplace (fun t ↦ f t + g t) s = laplace f s + laplace g s := by
  simp only [laplace, mul_add]
  exact integral_add hf hg

/-!
Theorem. Multiplying a signal by exp(at) shifts the parameter from s to s − a.

Proof. Combine the two exponentials. The exponent −st + at is exactly −(s − a)t,
so the integrands agree at every time, including in the total integral convention.
-/

theorem laplace_frequency_shift (f : ℝ → ℝ) (a s : ℝ) :
    laplace (fun t ↦ Real.exp (a*t) * f t) s = laplace f (s-a) := by
  apply integral_congr_ae
  exact Eventually.of_forall fun t ↦ by
    change Real.exp (-s*t) * (Real.exp (a*t) * f t) = Real.exp (-(s-a)*t) * f t
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring

/-!
Exercise. Transform the constant signal one for positive s, then exp(at) for s greater than a.

Hint. What happens to exp(−st) at infinity?

Solution. The primitive −exp(−st)/s tends to zero and equals −1/s at zero.
Subtraction gives 1/s. Apply the shift with s − a positive to get 1/(s − a).

Scope. These formulas use strict inequalities. The boundary value s = a is excluded.
-/

theorem laplace_one {s : ℝ} (hs : 0 < s) : laplace (fun _ ↦ 1) s = 1/s := by
  simpa [laplace] using integral_exp_mul_Ioi (a := -s) (neg_lt_zero.mpr hs) 0

theorem laplace_exponential {a s : ℝ} (hs : a < s) :
    laplace (fun t ↦ Real.exp (a*t)) s = 1/(s-a) := by
  have h := laplace_frequency_shift (fun _ ↦ 1) a s
  simpa only [mul_one] using h.trans (laplace_one (sub_pos.mpr hs))

/-!
## 7. Systems and eigenvectors

A finite system packages scalar unknowns into a vector x indexed by a finite type.
At each time its derivative is the matrix product A(t)x(t) plus a vector g(t).
A real eigenvector v for the eigenvalue r satisfies Av = rv and is nonzero.
-/

open Matrix

variable {ι : Type*} [Fintype ι]

def SolvesSystem (A : ℝ → Matrix ι ι ℝ) (g x : ℝ → ι → ℝ) : Prop :=
  ∀ t, HasDerivAt x (A t *ᵥ x t + g t) t

/-!
Lemma. For a common matrix, linear combinations combine forcings with the same
weights. In particular two solutions with identical forcing differ by a free solution.

Proof. Take the vector derivative term by term. Move each scalar past the matrix
and distribute the product over vector addition. For the difference take weights
one and minus one. The two copies of the forcing cancel.
-/

theorem system_superposition {A : ℝ → Matrix ι ι ℝ} {g h x y : ℝ → ι → ℝ}
    (hx : SolvesSystem A g x) (hy : SolvesSystem A h y) (a b : ℝ) :
    SolvesSystem A (fun t ↦ a • g t + b • h t) (fun t ↦ a • x t + b • y t) := by
  intro t
  have hd₁ := (hx t).const_smul a
  have hd₂ := (hy t).const_smul b
  convert hd₁.add hd₂ using 1
  simp only [mulVec_add, mulVec_smul, smul_add]
  abel

theorem difference_of_solutions {A : ℝ → Matrix ι ι ℝ} {g x y : ℝ → ι → ℝ}
    (hx : SolvesSystem A g x) (hy : SolvesSystem A g y) :
    SolvesSystem A (fun _ ↦ 0) (fun t ↦ x t - y t) := by
  intro t
  convert (hx t).sub (hy t) using 1
  simp [Matrix.mulVec_sub]

/-!
Exercise. Given a constant matrix with Av = rv, construct a free solution starting at v.

Hint. Keep the direction fixed and let the amplitude solve the scalar equation z′ = rz.

Solution. Use exp(rt)v. At zero its value is v since exp(0) = 1.
Differentiation gives r exp(rt)v. Moving the scalar out
of the matrix product and substituting Av = rv gives the same vector.

Scope. The verification even allows v = 0. No diagonalizability hypothesis is needed.
-/

theorem real_eigenmode {A : Matrix ι ι ℝ} {r : ℝ} {v : ι → ℝ}
    (hv : A *ᵥ v = r • v) :
    SolvesSystem (fun _ ↦ A) (fun _ ↦ 0) (fun t ↦ Real.exp (r*t) • v) ∧
      Real.exp (r*0) • v = v := by
  refine ⟨?_, by simp⟩
  intro t
  have hd := (((hasDerivAt_id t).const_mul r).exp).smul_const v
  change HasDerivAt (fun t ↦ Real.exp (r*t) • v) _ t at hd
  convert hd using 1
  rw [Matrix.mulVec_smul, hv, add_zero, smul_smul]
  simp [id_eq]

/-!
## 8. One step or a thousand

A forward Euler step adds h times the current slope. Backward Euler evaluates
the slope at the proposed next point. Heun averages the current slope and the
slope predicted by a forward step. Iteration starts at y₀ and increments time by h.
-/

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def eulerStep (f : ℝ → E → E) (h t : ℝ) (y : E) : E :=
  y + h • f t y

def backwardEuler (f : ℝ → E → E) (h t : ℝ) (y next : E) : Prop :=
  next = y + h • f (t+h) next

noncomputable def heunStep (f : ℝ → E → E) (h t : ℝ) (y : E) : E :=
  y + (h/2) • (f t y + f (t+h) (eulerStep f h t y))

def iterateSteps (step : ℝ → E → E) (h t₀ : ℝ) (y₀ : E) : ℕ → E
  | 0 => y₀
  | n+1 => step (t₀+n*h) (iterateSteps step h t₀ y₀ n)

/-!
Theorem. On y′ = ay the nth forward value is (1 + ha) raised to n times y₀.
Backward Euler requires the next value y/(1 − ha) when that denominator is nonzero.
Heun multiplies by 1 + ha + (ha)²/2.

Proof. At step zero the multiplier is one. Each forward update factors as
(1 + ha)y, giving the induction step. Bring the term ha times the proposed next
value to the left in the backward equation and divide. For Heun, average ay
and a(1 + ha)y, multiply by h and add y.
-/

theorem euler_linear_iterates (a h t₀ y₀ : ℝ) (n : ℕ) :
    iterateSteps (eulerStep (fun _ z : ℝ ↦ a*z) h) h t₀ y₀ n =
      (1+h*a)^n*y₀ := by
  induction n with
  | zero => simp [iterateSteps]
  | succ n ih =>
    rw [iterateSteps, ih, pow_succ]
    simp only [eulerStep, smul_eq_mul]
    ring

theorem backward_euler_linear {a h t y next : ℝ} (ha : 1-h*a ≠ 0) :
    backwardEuler (fun _ z : ℝ ↦ a*z) h t y next ↔ next = y/(1-h*a) := by
  unfold backwardEuler
  rw [eq_div_iff ha]
  change next = y + h * (a * next) ↔ next * (1-h*a) = y
  constructor <;> intro he <;> nlinarith

theorem heun_linear (a h t y : ℝ) :
    heunStep (fun _ z : ℝ ↦ a*z) h t y =
      (1+h*a+(h*a)^2/2)*y := by
  simp only [heunStep, eulerStep, smul_eq_mul]
  ring

/-!
Exercise. For a negative and h positive find exactly when the forward multiplier
has magnitude less than one.

Hint. Separate the two strict inequalities in the absolute value.

Solution. The upper bound follows from ha being negative. The lower bound says
ha is greater than −2, or h is less than 2/(−a). Reverse the steps for sufficiency.
-/

theorem euler_stability_interval {a h : ℝ} (ha : a < 0) (hh : 0 < h) :
    |1+h*a| < 1 ↔ h < 2/(-a) := by
  rw [abs_lt, lt_div_iff₀ (neg_pos.mpr ha)]
  have he : h*a < 0 := mul_neg_of_pos_of_neg hh ha
  constructor <;> intro h₁
  · linarith [h₁.1]
  · constructor <;> linarith

/-!
Example. With a = −4 and h = 1/2 the forward method alternates signs for any
nonzero starting value and preserves zero.

Proof. Substitution gives multiplier −1. Apply the iteration formula.

Scope. This is a stability test on one linear equation. It gives no general truncation error bound.
-/

theorem alternating_steps (t y : ℝ) (n : ℕ) :
    iterateSteps (eulerStep (fun _ z : ℝ ↦ -4*z) (1/2)) (1/2) t y n =
      (-1)^n*y := by
  rw [euler_linear_iterates]
  norm_num

/-!
## 9. Energy estimates and nonlinear motion

A Lyapunov function is a scalar quantity used to control a trajectory. Write V for
its value along the trajectory and R for a quantity we want to bound.

Theorem. If V has nonpositive derivative then it is nonincreasing. If also mR ≤ V
everywhere and V(0) ≤ MR(0), with m positive, then R(t) ≤ MR(0)/m for nonnegative t.

Proof. On any interval the mean value theorem expresses the increment of V as
a nonpositive derivative times the interval length. Thus mR(t) ≤ V(t) ≤ V(0) ≤ MR(0).
Divide by m without changing the order.
-/

theorem lyapunov_nonincrease {V D : ℝ → ℝ} (hV : ∀ t, HasDerivAt V (D t) t)
    (hD : ∀ t, D t ≤ 0) : Antitone V :=
  antitone_of_deriv_nonpos (fun t ↦ (hV t).differentiableAt)
    (fun t ↦ (hV t).deriv.symm ▸ hD t)

theorem lyapunov_quadratic_bound {V D R : ℝ → ℝ} {m M : ℝ}
    (hm : 0 < m) (hV : ∀ t, HasDerivAt V (D t) t) (hD : ∀ t, D t ≤ 0)
    (hl : ∀ t, m * R t ≤ V t) (hu : V 0 ≤ M * R 0) {t : ℝ} (ht : 0 ≤ t) :
    R t ≤ (M * R 0)/m := by
  apply (le_div_iff₀ hm).mpr
  simpa only [mul_comm] using (hl t).trans (((lyapunov_nonincrease hV hD) ht).trans hu)

/-!
Example. A damped pendulum with x′ = v and v′ = −k sin x − dv has energy
v²/2 + k(1 − cos x). Its derivative is −dv².

Proof. Differentiate the two terms. The potential contributes k sin(x)v and the
kinetic part contributes −kv sin(x) − dv². The restoring terms cancel.
-/

theorem pendulum_energy_derivative {x v : ℝ → ℝ} {k d t : ℝ}
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-k*Real.sin (x t)-d*v t) t) :
    HasDerivAt (fun s ↦ v s^2/2 + k*(1-Real.cos (x s))) (-d*v t^2) t := by
  have h := ((hv.pow 2).div_const 2).add ((hx.cos.const_sub 1).const_mul k)
  convert h using 1
  ring

/-!
Workshop. In the plane set R = x² + y² and take velocities x + y − xR and
−x + y − yR. Compute x times the first velocity plus y times the second, then
find a trajectory on the unit circle.

Hint. The cross terms cancel. Try a clockwise rotation.

Solution. Expansion gives R − R². Substitute x = cos t and y = −sin t. Since
R = 1 the velocities reduce to y and −x, precisely the derivatives of the chosen functions.

Scope. A trajectory is exhibited. Attraction to the circle is a different question.
-/

theorem radial_identity (x y : ℝ) :
    x*(x+y-x*(x^2+y^2))+y*(-x+y-y*(x^2+y^2)) =
      (x^2+y^2)*(1-(x^2+y^2)) := by ring

theorem unit_circle_trajectory (t : ℝ) :
    let x := Real.cos t
    let y := -Real.sin t
    HasDerivAt Real.cos (x+y-x*(x^2+y^2)) t ∧
      HasDerivAt (fun s ↦ -Real.sin s) (-x+y-y*(x^2+y^2)) t := by
  dsimp only
  rw [neg_sq, Real.cos_sq_add_sin_sq]
  constructor
  · convert Real.hasDerivAt_cos t using 1
    ring
  · convert (Real.hasDerivAt_sin t).neg using 1
    ring

/-!
## 10. The heat equation on a wire

Let u(t,x) denote temperature. The heat equation requires the time derivative
to be κ times the second spatial derivative. Zero Dirichlet conditions prescribe
temperature zero at both endpoints. Choose frequency k = nπ/L for integer n ≥ 0.
-/

noncomputable def frequency (L : ℝ) (n : ℕ) : ℝ := n * Real.pi / L

def SolvesHeat (κ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t, Differentiable ℝ (u t) ∧ Differentiable ℝ (deriv (u t))) ∧
  ∀ t x, HasDerivAt (fun s ↦ u s x) (κ * deriv (fun y ↦ deriv (u t) y) x) t

/-!
Lemma. When L is nonzero this sine mode vanishes at 0 and L. For any frequency k
its first derivative is k cos(kx), and its second is −k² sin(kx).

Proof. The endpoint arguments are zero and nπ. The chain rule gives the first
factor k, and differentiation of cosine contributes the second k and the minus sign.
-/

theorem sine_mode_endpoints {L : ℝ} (hL : L ≠ 0) (n : ℕ) :
    Real.sin (frequency L n * 0) = 0 ∧ Real.sin (frequency L n * L) = 0 := by
  simp [frequency, div_mul_cancel₀ _ hL, Real.sin_nat_mul_pi]

theorem sine_derivatives (k x : ℝ) :
    HasDerivAt (fun u ↦ Real.sin (k*u)) (k * Real.cos (k*x)) x ∧
    HasDerivAt (fun u ↦ k * Real.cos (k*u)) (-k^2 * Real.sin (k*x)) x := by
  have h := (hasDerivAt_id x).const_mul k
  constructor
  · simpa [mul_comm] using h.sin
  · have hh := h.cos.const_mul k
    change HasDerivAt (fun u ↦ k * Real.cos (k*u)) _ x at hh
    convert hh using 1
    simp only [id_eq]
    ring

/-!
Theorem. Multiplying sin(kx) by exp(−κk²t) solves the heat equation.

Proof. Hold time fixed and differentiate twice in space using the lemma. This
multiplies the product by −k². Holding space fixed and differentiating once in
time gives the multiplier −κk², exactly the required multiple.
-/

theorem heat_separated_sine (κ k : ℝ) :
    SolvesHeat κ (fun t x ↦ Real.exp (-(κ*k^2)*t) * Real.sin (k*x)) := by
  constructor
  · intro t
    let c := Real.exp (-(κ*k^2)*t)
    have hd (x : ℝ) := ((sine_derivatives k x).1).const_mul c
    refine ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
    have he : deriv (fun x ↦ c * Real.sin (k*x)) =
        fun x ↦ c * (k * Real.cos (k*x)) := funext fun x ↦ (hd x).deriv
    rw [he]
    exact fun x ↦ (((sine_derivatives k x).2).const_mul c).differentiableAt
  intro t x
  let E := Real.exp (-(κ*k^2)*t)
  have h₁ : deriv (fun x ↦ E * Real.sin (k*x)) =
      fun x ↦ E * (k * Real.cos (k*x)) :=
    funext fun x ↦ (((sine_derivatives k x).1).const_mul E).deriv
  rw [show deriv (fun x ↦ Real.exp (-(κ*k^2)*t) * Real.sin (k*x)) =
      fun x ↦ E * (k * Real.cos (k*x)) from h₁,
    (((sine_derivatives k x).2).const_mul E).deriv]
  have h := (((hasDerivAt_id t).const_mul (-(κ*k^2))).exp).mul_const (Real.sin (k*x))
  change HasDerivAt (fun s ↦ Real.exp (-(κ*k^2)*s) * Real.sin (k*x)) _ t at h
  convert h using 1
  simp only [E, id_eq]
  ring

/-!
Exercise. Solve the zero-endpoint problem on a wire of positive length for one
initial sine mode.

Hint. Check the boundary values and the initial profile independently.

Solution. Use the theorem with frequency nπ/L. The sine factor vanishes at both
ends, and the time factor equals one at t = 0. The calculation only needs L nonzero.

Scope. This constructs a classical solution for individual modes. It does not exchange
a derivative with an infinite sum.
-/

theorem heat_dirichlet_mode {L : ℝ} (hL : L ≠ 0) (κ : ℝ) (n : ℕ) :
    let u := fun t x ↦ Real.exp (-(κ*(frequency L n)^2)*t) * Real.sin (frequency L n*x)
    SolvesHeat κ u ∧ (∀ t, u t 0 = 0 ∧ u t L = 0) ∧
      ∀ x, u 0 x = Real.sin (frequency L n*x) := by
  refine ⟨heat_separated_sine κ _, ?_, ?_⟩
  · intro t
    obtain ⟨_,h₁⟩ := sine_mode_endpoints hL n
    exact ⟨by simp, by simp only [h₁, mul_zero]⟩
  · intro x
    simp

/-!
## 11. Flux and orthogonality

Let U = pu′ be the flux. We impose U′ = qu − λru − f. With f zero, a nonzero
solution satisfying the boundary conditions is an eigenfunction for λ. A Robin
condition is αu + βU = 0 with coefficients not both zero. The oriented integral
from a to b changes sign if the endpoints are exchanged.
-/

def Robin (α β y flux : ℝ) : Prop := α*y + β*flux = 0

def SolvesOn (p q r : ℝ → ℝ) (μ : ℝ) (f y flux : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ uIcc a b,
    ∃ dy : ℝ, HasDerivAt y dy x ∧ flux x = p x*dy ∧
      HasDerivAt flux (q x*y x-μ*r x*y x-f x) x

/-!
Lemma. For two value and flux pairs satisfying the same Robin condition, uV − Uv = 0.

Proof. Multiply the first condition by V and subtract U times the second to get
α times the determinant. Alternatively multiply the second by u and subtract v
times the first to get β times the determinant. One multiplier is nonzero.
-/

theorem robin_boundary_pairing {α β u v U V : ℝ} (h : α ≠ 0 ∨ β ≠ 0)
    (hu : Robin α β u U) (hv : Robin α β v V) : u*V-U*v = 0 := by
  unfold Robin at hu hv
  rcases h with hα | hβ
  · apply (mul_eq_zero.mp (show α*(u*V-U*v) = 0 by linear_combination V*hu-U*hv)).resolve_left hα
  · apply (mul_eq_zero.mp (show β*(u*V-U*v) = 0 by linear_combination u*hv-v*hu)).resolve_left hβ

/-!
Theorem. Take solutions with common p, q and r, parameters λ₁ and λ₂, and forcings
f and g. The change in uV − Uv from a to b is the integral of
(λ₁ − λ₂)ruv + fv − ug, assuming this expression is interval integrable.

Proof. Differentiate the determinant by the product rule. Terms involving u′V
and Uv′ cancel because the two fluxes have the same coefficient p. Substitute the
flux derivatives. The q terms cancel too, leaving the displayed integrand. Apply
the fundamental theorem of calculus.
-/

theorem lagrange_identity {p q r f g u U v V : ℝ → ℝ} {lam₁ lam₂ a b : ℝ}
    (hu : SolvesOn p q r lam₁ f u U a b) (hv : SolvesOn p q r lam₂ g v V a b)
    (hi : IntervalIntegrable
      (fun x ↦ (lam₁-lam₂)*(r x*u x*v x)+f x*v x-u x*g x) volume a b) :
    (∫ x in a..b, (lam₁-lam₂)*(r x*u x*v x)+f x*v x-u x*g x) =
      (u b*V b-U b*v b)-(u a*V a-U a*v a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
  intro x hx
  obtain ⟨du, hdu, hU, hdU⟩ := hu x hx
  obtain ⟨dv, hdv, hV, hdV⟩ := hv x hx
  have hd := (hdu.mul hdV).sub (hdU.mul hdv)
  change HasDerivAt (fun x ↦ u x*V x-U x*v x) _ x at hd
  convert hd using 1
  rw [hU, hV]
  ring

/-!
Corollary. For zero forcing and different parameters, if the determinant vanishes
at each endpoint and ruv is interval integrable, the weighted integral of uv is zero.

Proof. Both endpoint terms vanish. Pull the constant difference of the parameters
out of the integral and cancel it using distinctness.
-/

theorem weighted_eigenfunctions_orthogonal {p q r u U v V : ℝ → ℝ} {lam₁ lam₂ a b : ℝ}
    (hne : lam₁ ≠ lam₂)
    (hu : SolvesOn p q r lam₁ (fun _ ↦ 0) u U a b)
    (hv : SolvesOn p q r lam₂ (fun _ ↦ 0) v V a b)
    (ha : u a*V a-U a*v a = 0) (hb : u b*V b-U b*v b = 0)
    (hi : IntervalIntegrable (fun x ↦ r x*u x*v x) volume a b) :
    (∫ x in a..b, r x*u x*v x) = 0 := by
  have hin : IntervalIntegrable
      (fun x ↦ (lam₁-lam₂)*(r x*u x*v x)+(fun _ : ℝ ↦ (0 : ℝ)) x*v x-u x*0) volume a b := by
    simpa only [zero_mul, mul_zero, add_zero, sub_zero] using hi.const_mul (lam₁-lam₂)
  have h := lagrange_identity hu hv hin
  simp only [zero_mul, mul_zero, add_zero, sub_zero, ha, hb,
    intervalIntegral.integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

/-!
Workshop. Prove the same conclusion for common Robin conditions, allowing different
coefficients at the two ends.

Hint. Compare the pairs at a single endpoint before looking across the interval.

Solution. Use the determinant lemma with the coefficients at a, then repeat at b
with its own coefficients. These are precisely the two endpoint hypotheses of the
corollary. The integrability and distinctness requirements have not changed.

Scope. Orthogonality here means a vanishing weighted integral. For an inner product
one would additionally require positivity of the weight and appropriate function spaces.
-/

theorem robin_eigenfunctions_orthogonal {p q r u U v V : ℝ → ℝ}
    {lam₁ lam₂ a b α₁ α₂ β₁ β₂ : ℝ} (hne : lam₁ ≠ lam₂)
    (hu : SolvesOn p q r lam₁ (fun _ ↦ 0) u U a b)
    (hv : SolvesOn p q r lam₂ (fun _ ↦ 0) v V a b)
    (hα : α₁ ≠ 0 ∨ α₂ ≠ 0) (hβ : β₁ ≠ 0 ∨ β₂ ≠ 0)
    (hua : Robin α₁ α₂ (u a) (U a)) (hva : Robin α₁ α₂ (v a) (V a))
    (hub : Robin β₁ β₂ (u b) (U b)) (hvb : Robin β₁ β₂ (v b) (V b))
    (hi : IntervalIntegrable (fun x ↦ r x*u x*v x) volume a b) :
    (∫ x in a..b, r x*u x*v x) = 0 :=
  weighted_eigenfunctions_orthogonal hne hu hv (robin_boundary_pairing hα hua hva)
    (robin_boundary_pairing hβ hub hvb) hi

/-!
## 12. What a direction field predicts

A direction field attaches a slope to each point of the time and height plane.
For an autonomous equation the slope depends only on height. The plane splits
into horizontal bands on which a solution climbs or descends.

Exercise. Reduce y′ = ay − b to a homogeneous equation by shifting height.
Can one recover every solution by adding a constant to a homogeneous one?
Repeat for y′ = −ay + b.

Hint. A shift does not change a derivative. Equate the two right sides.

Solution. Write y = z + c. The condition for z′ = az is ac = b, so for
nonzero a use c = b/a. Conversely the difference y − c has derivative
ay − ac = a(y − c). A solution with initial displacement d must therefore be
c + d exp(at), by the uniqueness argument in Chapter 1. Reversing both signs
preserves the equilibrium and reverses the exponent. If a is zero a constant
shift works only for zero forcing, and Chapter 1 gives the general line.
-/

theorem subtract_center {a b c : ℝ} (hc : a*c = b) {y : ℝ → ℝ}
    (hy : SolvesAffine a b y) : SolvesAffine a 0 (fun t ↦ y t - c) := by
  intro t
  convert (hy t).sub_const c using 1
  rw [← hc]
  ring

theorem shift_condition {a b c : ℝ} {z : ℝ → ℝ} (hz : SolvesAffine a 0 z) :
    SolvesAffine a b (fun t ↦ z t + c) ↔ a*c = b := by
  constructor
  · intro h
    have hh := (h 0).unique ((hz 0).add_const c)
    linarith
  · intro h t
    convert (hz t).add_const c using 1
    rw [← h]
    ring

def track (a c d t : ℝ) := c + d * Real.exp (a*t)

theorem track_ivp (a c d : ℝ) :
    SolvesAffine a (a*c) (track a c d) ∧ track a c d 0 = c + d := by
  refine ⟨?_, by simp [track]⟩
  intro t
  have h := ((((hasDerivAt_id t).const_mul a).exp).const_mul d).const_add c
  change HasDerivAt (track a c d) _ t at h
  convert h using 1
  simp only [track, id_eq]
  ring

theorem every_track {a b c : ℝ} (hc : a*c = b) {y : ℝ → ℝ}
    (hy : SolvesAffine a b y) : y = track a c (y 0 - c) := by
  subst b
  apply affine_solution_unique (t₀ := 0) hy (track_ivp a c (y 0-c)).1
  rw [(track_ivp a c (y 0-c)).2]
  ring

theorem reverse_signs (a c d : ℝ) : SolvesAffine (-a) (-(a*c)) (track (-a) c d) := by
  simpa only [neg_mul] using (track_ivp (-a) c d).1

/-!
Lemma. The position relative to the equilibrium has the sign of the initial
displacement. A negative rate attracts every solution. A positive rate takes
positive displacements to positive infinity and negative ones to negative infinity.
Zero displacement always gives the horizontal line.

Proof. The difference from c is d exp(at), with a strictly positive exponential
factor. For negative a the exponent goes to negative infinity, so its exponential
goes to zero. For positive a the exponential grows without bound. Multiplication
by a negative number reverses the direction of divergence. Adding c has no
effect on either infinite limit.
-/

theorem track_sides (a c d t : ℝ) :
    (c < track a c d t ↔ 0 < d) ∧ (track a c d t < c ↔ d < 0) ∧
    track a c 0 t = c := by
  have he := Real.exp_pos (a*t)
  unfold track
  refine ⟨?_,?_,by ring⟩
  · rw [lt_add_iff_pos_right, mul_pos_iff_of_pos_right he]
  · have hi : d * Real.exp (a*t) < 0 * Real.exp (a*t) ↔ d < 0 := mul_lt_mul_iff_left₀ he
    rw [zero_mul] at hi
    constructor <;> intro h
    · exact hi.mp (by linarith)
    · linarith [hi.mpr h]

theorem attraction {a : ℝ} (ha : a < 0) (c d : ℝ) :
    Tendsto (track a c d) atTop (𝓝 c) := by
  have h : Tendsto (fun t : ℝ ↦ a*t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg ha
  have g := Real.tendsto_exp_atBot.comp h
  unfold track
  simpa [Function.comp_def] using
    (tendsto_const_nhds (x := c)).add ((tendsto_const_nhds (x := d)).mul g)

theorem repulsion_above {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (c : ℝ) :
    Tendsto (track a c d) atTop atTop := by
  have h : Tendsto (fun t : ℝ ↦ a*t) atTop atTop :=
    tendsto_id.const_mul_atTop ha
  exact tendsto_atTop_add_const_left _ c ((Real.tendsto_exp_atTop.comp h).const_mul_atTop hd)

theorem repulsion_below {a d : ℝ} (ha : 0 < a) (hd : d < 0) (c : ℝ) :
    Tendsto (track a c d) atTop atBot := by
  have h : Tendsto (fun t : ℝ ↦ a*t) atTop atTop :=
    tendsto_id.const_mul_atTop ha
  exact tendsto_atBot_add_const_left _ c ((Real.tendsto_exp_atTop.comp h).const_mul_atTop_of_neg hd)

/-!
Exercise. Describe the fields and long-run behavior for slopes 3 − 2y,
2y − 3, −1 − 2y and 1 + 2y, in that order. Include all initial heights u.

Hint. Draw the horizontal row with zero slope first. Read the sign of
the coefficient of y to assign the arrows on the other rows.

Solution. The first pair vanishes at 3/2 and the second at −1/2.
In each pair, the first field points up below its zero row and down above
it. The second field reverses every arrow. The actual tangent on a row
of height y has slope ±2 times the signed distance from that row to the
equilibrium. The solutions are the tracks with displacement u − c.
The inward fields converge to c. In the outward fields starts above c
escape upward, those below escape downward and a start at c stays there.
-/

theorem four_fields (y : ℝ) :
    3-2*y = -2*(y-3/2) ∧ 2*y-3 = 2*(y-3/2) ∧
    -1-2*y = -2*(y-(-1/2)) ∧ 1+2*y = 2*(y-(-1/2)) := by
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem inward_field (u c : ℝ) :
    let y := track (-2) c (u-c)
    y 0 = u ∧ (∀ t, HasDerivAt y (-2*(y t-c)) t) ∧ Tendsto y atTop (𝓝 c) := by
  refine ⟨by simp [track], fun t ↦ ?_, attraction (by norm_num) _ _⟩
  rw [mul_sub]
  exact (track_ivp _ _ _).1 t

theorem outward_field (u c : ℝ) :
    let y := track 2 c (u-c)
    y 0 = u ∧ (∀ t, HasDerivAt y (2*(y t-c)) t) ∧
    (u < c → Tendsto y atTop atBot) ∧ (u = c → ∀ t, y t = c) ∧
    (c < u → Tendsto y atTop atTop) := by
  refine ⟨by simp [track], fun t ↦ ?_,
    fun h ↦ repulsion_below (by norm_num) (sub_neg.mpr h) c,
    fun h t ↦ by simp [track,h], fun h ↦ repulsion_above (by norm_num) (sub_pos.mpr h) c⟩
  rw [mul_sub]
  exact (track_ivp _ _ _).1 t

/-!
Workshop. Design a field that attracts every solution to 2/3 and one in
which all solutions except the horizontal one diverge from 2.

Hint. Pick the sign of the rate before the intercept.

Solution. Use slopes −3y + 2 and 2y − 4 respectively. Each has the required
zero row. The first rate is negative. The second field is the outward
field with c = 2, so the two one-sided escape tests apply.

Scope. These classifications concern affine fields on the whole real line.
A nonlinear field may have a solution that escapes in finite time.
-/

theorem prescribed_attractor {y : ℝ → ℝ} (hy : SolvesAffine (-3) (-2) y) :
    Tendsto y atTop (𝓝 (2/3)) := by
  rw [every_track (c := 2/3) (by norm_num) hy]
  exact attraction (by norm_num) _ _

theorem prescribed_repeller {y : ℝ → ℝ} (hy : SolvesAffine 2 4 y) :
    (y 0 < 2 → Tendsto y atTop atBot) ∧ (y 0 = 2 → ∀ t, y t = 2) ∧
    (2 < y 0 → Tendsto y atTop atTop) := by
  have h := (outward_field (y 0) 2).2.2
  rw [← every_track (c := 2) (by norm_num) hy] at h
  exact h

/-!
## 13. Inferring times from observations

Exercise. Model a population by p′ = p/2 − 450, with time in months.
When does a population of 850 vanish? Give the answer for every start u
strictly between 0 and 900. Find the start that yields exactly a year.

Hint. Use the difference 900 − p as a positive growing quantity.

Solution. The trajectory is 900 + (u − 900) exp(t/2). Its zero occurs
exactly when exp(t/2) = 900/(900 − u). This ratio exceeds one, so the
unique extinction time is positive. It is twice the logarithm of that
ratio, or 2 log 18 months for 850. At twelve months solve the same
equation for u to obtain 900(1 − exp(−6)).
-/

theorem population_law (u : ℝ) :
    let p := track (1/2) 900 (u-900)
    p 0 = u ∧ ∀ t, HasDerivAt p (p t / 2 - 450) t := by
  refine ⟨by simp [track], fun t ↦ ?_⟩
  convert (track_ivp (1/2) 900 (u-900)).1 t using 1
  ring

theorem extinction_iff {u : ℝ} (hu : 0 < u) (hv : u < 900) (t : ℝ) :
    track (1/2) 900 (u-900) t = 0 ↔ t = 2 * Real.log (900/(900-u)) := by
  have h := sub_pos.mpr hv
  have he : 1 < 900/(900-u) := (one_lt_div h).mpr (by linarith)
  rw [track, show (1:ℝ)/2*t = t/2 by ring]
  constructor
  · intro hz
    have hx : Real.exp (t/2) = 900/(900-u) := (eq_div_iff h.ne').mpr (by linarith)
    rw [← hx, Real.log_exp]
    ring
  · intro ht
    rw [ht, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Real.exp_log (by linarith : 0 < 900/(900-u))]
    field_simp
    ring

theorem extinction_positive {u : ℝ} (hu : 0 < u) (hv : u < 900) :
    0 < 2 * Real.log (900/(900-u)) := by
  exact mul_pos (by norm_num) (Real.log_pos ((one_lt_div (sub_pos.mpr hv)).mpr (by linarith)))

theorem extinction_850 (t : ℝ) :
    track (1/2) 900 (850-900) t = 0 ↔ t = 2 * Real.log 18 := by
  rw [extinction_iff (by norm_num) (by norm_num)]
  norm_num

theorem twelve_month_start (u : ℝ) :
    track (1/2) 900 (u-900) 12 = 0 ↔ u = 900 * (1-Real.exp (-6)) := by
  rw [track, show (1:ℝ)/2*12 = 6 by norm_num, Real.exp_neg]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-!
Lemma. For nonzero d the displacement of track(−r,c,d) equals d/2
at time t exactly when rt = log 2.

Proof. Cancel d in d exp(−rt) = d/2. Taking the reciprocal and then
the logarithm gives rt = log 2. Conversely exponentiate that equality
and take the reciprocal. If r is positive the time is log(2)/r.
-/

theorem half_contrast {d : ℝ} (hd : d ≠ 0) (r c t : ℝ) :
    track (-r) c d t - c = d/2 ↔ r*t = Real.log 2 := by
  rw [track, add_sub_cancel_left, neg_mul, Real.exp_neg]
  constructor
  · intro h
    field_simp at h
    have e : Real.exp (r*t) = 2 := by linarith
    rw [← e, Real.log_exp]
  · intro h
    rw [h, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    ring

/-!
Exercise. A sample obeys Q′ = −rQ. Its initial 100 milligrams fall to
82.04 after one week. Determine the rate, the entire trajectory and the
half-life. Does the product of rate and half-life depend on the initial mass?

Hint. Keep the ratio 82.04/100 as a reduced fraction.

Solution. Every trajectory through 100 is 100 exp(−rt). At one week the
fraction left is 2051/2500. Inverting and taking logarithms yields the
unique positive rate log(2500/2051) per week. Divide log 2 by this rate
for the half-life in weeks. The preceding lemma with c = 0 shows why
every nonzero starting mass gives the same product.
-/

theorem sample_model (r : ℝ) :
    let q := track (-r) 0 100
    q 0 = 100 ∧ ∀ t, HasDerivAt q (-r * q t) t := by
  refine ⟨by simp [track], fun t ↦ ?_⟩
  simpa only [mul_zero, sub_zero] using (track_ivp (-r) 0 100).1 t

theorem observed_rate (r : ℝ) :
    track (-r) 0 100 1 = 82.04 ↔ r = Real.log (2500/2051) := by
  rw [track, mul_one, Real.exp_neg]
  constructor
  · intro h
    field_simp at h
    have he : Real.exp r = 2500/2051 := by linarith
    rw [← he, Real.log_exp]
  · intro h
    rw [h, Real.exp_log (by norm_num : (0:ℝ) < 2500/2051)]
    norm_num

theorem sample_half_life (t : ℝ) :
    let r := Real.log (2500/2051)
    0 < r ∧ (track (-r) 0 100 t = 50 ↔ t = Real.log 2/r) := by
  have hr : 0 < Real.log (2500/2051) := Real.log_pos (by norm_num)
  refine ⟨hr, ?_⟩
  simpa only [sub_zero, show (100:ℝ)/2 = 50 by norm_num, eq_div_iff hr.ne',
    mul_comm t] using half_contrast (by norm_num : (100:ℝ) ≠ 0) (Real.log (2500/2051)) 0 t

/-!
Workshop. With fixed room temperature c and k positive, solve
u′ = −k(u − c) for u(0) = v. When does the initial contrast halve?

Hint. The sign of the contrast can be either positive or negative.

Solution. The formula c + (v − c) exp(−kt) has the prescribed value
and slope. Subtraction reduces uniqueness to Chapter 1. It tends to c.
For v different from c the half-contrast condition is kt = log 2.
For v = c every time meets the equality, so it selects no unique time.

Scope. Population is a continuous quantity only up to the first zero.
The material and temperature models use constant rates over each experiment.
-/

theorem cooling {k : ℝ} (hk : 0 < k) (v c : ℝ) :
    let u := track (-k) c (v-c)
    u 0 = v ∧ (∀ t, HasDerivAt u (-k*(u t-c)) t) ∧ Tendsto u atTop (𝓝 c) := by
  refine ⟨by simp [track], fun t ↦ ?_, attraction (neg_lt_zero.mpr hk) _ _⟩
  rw [mul_sub]
  exact (track_ivp _ _ _).1 t

theorem cooling_half (k v c t : ℝ) :
    track (-k) c (v-c) t - c = (v-c)/2 ↔ v = c ∨ k*t = Real.log 2 := by
  by_cases e : v = c
  · simp [track,e]
  · rw [half_contrast (sub_ne_zero.mpr e), or_iff_right e]

/-!
## 14. Checking proposed solutions

To check a solution, state the domain first, compute derivatives there and
substitute. The residual is the left side minus the right side. Vanishing at
one test point is usually insufficient.

Exercise. Check exp(t) and cosh(t) for y″ − y = 0. Check exp(−3t)
and exp(t) for y″ + 2y′ − 3y = 0. Does 3t + t² satisfy ty′ − y = t²
even at zero?

Hint. For the exponential tests use the characteristic polynomial in
Chapter 3. For the polynomial test keep the factor t on the left.

Solution. The second derivative of exp(t) is itself. Differentiating cosh
gives sinh, whose derivative is cosh. The second characteristic polynomial
is (r + 3)(r − 1), which vanishes for both indicated rates. Finally
t(3 + 2t) − (3t + t²) = t² for every t, including zero.
-/

theorem exp_free :
    Solves (fun _ ↦ 0) (fun _ ↦ -1) (fun _ ↦ 0) Real.exp Real.exp := by
  simpa only [one_mul] using
    (characteristic_root_solution (p := 0) (q := -1) (r := 1) (by norm_num))

theorem cosh_free :
    Solves (fun _ ↦ 0) (fun _ ↦ -1) (fun _ ↦ 0) Real.cosh Real.sinh := by
  refine ⟨Real.hasDerivAt_cosh, fun t ↦ ?_⟩
  simpa using Real.hasDerivAt_sinh t

theorem two_free_rates (r : ℝ) (hr : r = -3 ∨ r = 1) :
    Solves (fun _ ↦ 2) (fun _ ↦ -3) (fun _ ↦ 0)
      (fun t ↦ Real.exp (r*t)) (fun t ↦ r * Real.exp (r*t)) := by
  apply characteristic_root_solution
  rcases hr with rfl | rfl <;> norm_num

theorem polynomial_check (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 3*s+s^2) (3+2*t) t ∧
    t*(3+2*t) - (3*t+t^2) = t^2 := by
  refine ⟨?_,by ring⟩
  convert ((hasDerivAt_id' t).const_mul 3).add ((hasDerivAt_id' t).pow 2) using 1
  norm_num

/-!
Exercise. Check t/3 and exp(−t) + t/3 in y⁽⁴⁾ + 4y‴ + 3y = t.

Hint. Let a multiply the exponential, so that a = 0 and a = 1 are
the two proposed cases.

Solution. The linear part contributes only 3(t/3) = t, since its second
and higher derivatives vanish. The exponential part alternates in sign,
hence contributes (1 − 4 + 3)a exp(−t) = 0 for every real a.
-/

theorem fourth_chain (a t : ℝ) :
    let E := fun s : ℝ ↦ a * Real.exp (-s)
    HasDerivAt (fun s ↦ E s + s/3) (-E t + 1/3) t ∧
    HasDerivAt (fun s ↦ -E s + 1/3) (E t) t ∧
    HasDerivAt E (-E t) t ∧ HasDerivAt (fun s ↦ -E s) (E t) t ∧
    E t + 4*(-E t) + 3*(E t + t/3) = t := by
  let E := fun s : ℝ ↦ a * Real.exp (-s)
  have he : HasDerivAt E (-E t) t := by
    simpa [E] using ((hasDerivAt_id t).neg.exp).const_mul a
  have hn : HasDerivAt (fun s ↦ -E s) (E t) t := by
    have hh := he.neg
    rw [neg_neg] at hh
    exact hh
  exact ⟨he.add ((hasDerivAt_id' t).div_const 3), hn.add_const _, he, hn, by ring⟩

/-!
Exercise. Test 1/t² and log(t)/t² against t²y″ + 5ty′ + 4y = 0 for t positive.

Hint. Differentiate the more general numerator A + B log t.

Solution. Put u = A + B log t. Its derivative is B/t. Differentiating
u/t² gives (B − 2u)/t³ and then (6u − 5B)/t⁴. After multiplying the
residual by t² its numerator is (6u − 5B) + 5(B − 2u) + 4u, which
cancels. Take (A,B) = (1,0) and (0,1).
-/

theorem logarithmic_pair (A B : ℝ) {t : ℝ} (ht : 0 < t) :
    let u := fun s ↦ A+B*Real.log s
    HasDerivAt (fun s ↦ u s/s^2) ((B-2*u t)/t^3) t ∧
    HasDerivAt (fun s ↦ (B-2*u s)/s^3) ((6*u t-5*B)/t^4) t ∧
    t^2*((6*u t-5*B)/t^4) + 5*t*((B-2*u t)/t^3) + 4*(u t/t^2) = 0 := by
  have hu := ((Real.hasDerivAt_log ht.ne').const_mul B).const_add A
  refine ⟨?_, ?_, ?_⟩
  · convert hu.div ((hasDerivAt_id' t).pow 2) (pow_ne_zero 2 ht.ne') using 1
    norm_num
    field_simp
  · convert ((hu.const_mul 2).const_sub B).div ((hasDerivAt_id' t).pow 3)
      (pow_ne_zero 3 ht.ne') using 1
    norm_num
    field_simp
    ring
  · field_simp
    ring

/-!
Workshop. Let I(t) be the integral of exp(−s²) from 0 to t.
Check that exp(t²)(I(t)+1) satisfies y′ − 2ty = 1.

Hint. There is no need to evaluate the integral.

Solution. Its integrand is continuous on the whole line. The fundamental
theorem of calculus gives I′(t) = exp(−t²). The product rule contributes
2ty from the first factor and exp(t²)exp(−t²) = 1 from the second.
Moving the first term to the left gives the required identity.

Scope. All candidates except the logarithmic ones are tested on the real
line. A substitution establishes existence for the candidate. Uniqueness
would require separate data and an argument such as that in Chapter 1.
-/

def gaussPrimitive (t : ℝ) := ∫ s in (0:ℝ)..t, Real.exp (-(s^2))

theorem gauss_derivative (t : ℝ) :
    HasDerivAt gaussPrimitive (Real.exp (-(t^2))) t := by
  have hc : Continuous (fun x : ℝ ↦ Real.exp (-(x^2))) :=
    Real.continuous_exp.comp (continuous_id.pow 2).neg
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem forced_gaussian (t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (s^2)*(gaussPrimitive s+1))
      (2*t*(Real.exp (t^2)*(gaussPrimitive t+1))+1) t := by
  have h := ((hasDerivAt_id' t).pow 2).exp.mul ((gauss_derivative t).add_const 1)
  convert h using 1
  norm_num
  rw [Real.exp_neg]
  field_simp

/-!
## 15. Finding every admissible rate

An exponential mode of rate r has kth derivative rᵏ exp(rt), by Chapter 4.
A residual which is a constant multiple of this exponential vanishes for
all t exactly when its coefficient is zero.

Exercise. Find every real r for which exp(rt) solves each of y′ + 2y = 0,
y″ + y′ − 6y = 0 and y‴ − 3y″ + 2y′ = 0.

Hint. Test the residual at zero to prove necessity.

Solution. The three coefficients are r + 2, (r + 3)(r − 2) and
r(r − 1)(r − 2). Each must vanish because exp(0) = 1. Conversely
a zero factor kills the residual at every time. The lists are therefore
−2 alone, then −3 and 2, then 0, 1 and 2. In particular dividing the
last polynomial by r without first considering zero loses the constant mode.
-/

theorem first_rate (r : ℝ) :
    (∀ t, exponentialJet r 1 t + 2*exponentialJet r 0 t = 0) ↔ r = -2 := by
  constructor
  · intro h
    have e := h 0
    simp [exponentialJet] at e
    linarith
  · rintro rfl t
    simp only [exponentialJet]
    ring

theorem second_rates (r : ℝ) :
    (∀ t, exponentialJet r 2 t + exponentialJet r 1 t - 6*exponentialJet r 0 t = 0) ↔
      r = -3 ∨ r = 2 := by
  constructor
  · intro h
    have e := h 0
    simp [exponentialJet] at e
    have hf : (r+3)*(r-2) = 0 := by linarith
    rcases mul_eq_zero.mp hf with h' | h'
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) t <;> simp only [exponentialJet] <;> ring

theorem third_rates (r : ℝ) :
    (∀ t, exponentialJet r 3 t - 3*exponentialJet r 2 t + 2*exponentialJet r 1 t = 0) ↔
      r = 0 ∨ r = 1 ∨ r = 2 := by
  constructor
  · intro h
    have e := h 0
    simp only [exponentialJet, mul_zero, Real.exp_zero, mul_one, pow_one] at e
    have hf : r*((r-1)*(r-2)) = 0 := by linarith
    simpa only [mul_eq_zero, sub_eq_zero] using hf
  · rintro (rfl | rfl | rfl) t <;> simp only [exponentialJet] <;> ring

/-!
Lemma. On positive t the power y = tʳ has derivatives r tʳ⁻¹ and
r(r − 1)tʳ⁻². Its Euler residual t²y″ + pty′ + qy equals
(r(r − 1) + pr + q)tʳ.

Proof. Apply the real power rule twice. Multiplication by t or t² raises
the exponent by one or two. Factor out the resulting common power.
In particular the residual vanishes identically exactly when the coefficient
vanishes, since at t = 1 the common factor is 1.
-/

def eulerResidual (r p q t : ℝ) :=
  t^2*(r*(r-1)*t^(r-2)) + p*t*(r*t^(r-1)) + q*t^r

theorem power_derivatives (r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ s^r) (r*t^(r-1)) t ∧
    HasDerivAt (fun s : ℝ ↦ r*s^(r-1)) (r*(r-1)*t^(r-2)) t := by
  refine ⟨Real.hasDerivAt_rpow_const (.inl ht.ne'), ?_⟩
  have h := (Real.hasDerivAt_rpow_const (p := r-1) (.inl ht.ne')).const_mul r
  rwa [show r-1-1 = r-2 by ring, ← mul_assoc] at h

theorem euler_factor (r p q : ℝ) {t : ℝ} (ht : 0 < t) :
    eulerResidual r p q t = (r*(r-1)+p*r+q)*t^r := by
  unfold eulerResidual
  rw [Real.rpow_sub ht, Real.rpow_sub ht, Real.rpow_one, Real.rpow_two]
  field_simp

theorem euler_criterion (r p q : ℝ) :
    (∀ t : ℝ, 0 < t → eulerResidual r p q t = 0) ↔ r*(r-1)+p*r+q = 0 := by
  constructor
  · intro h
    simpa only [euler_factor r p q zero_lt_one, Real.one_rpow, mul_one] using h 1 zero_lt_one
  · intro h t ht
    rw [euler_factor _ _ _ ht,h,zero_mul]

/-!
Workshop. Classify the powers for (p,q) = (4,2) and (−4,4).

Hint. Subtract the r from the second derivative before combining terms.

Solution. The first coefficient becomes r² + 3r + 2, or (r + 1)(r + 2).
The second becomes r² − 5r + 4, or (r − 1)(r − 4). The real roots are
−1 and −2 in the first case, 1 and 4 in the second. The criterion proves
both inclusion and exhaustion in the chosen family.

Scope. The classifications are exhaustive within the specified trial
families. The real power calculations require t positive throughout.
-/

theorem falling_powers (r : ℝ) :
    (∀ t : ℝ, 0 < t → eulerResidual r 4 2 t = 0) ↔ r = -1 ∨ r = -2 := by
  rw [euler_criterion, show r*(r-1)+4*r+2 = (r-(-1))*(r-(-2)) by ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem rising_powers (r : ℝ) :
    (∀ t : ℝ, 0 < t → eulerResidual r (-4) 4 t = 0) ↔ r = 1 ∨ r = 4 := by
  rw [euler_criterion, show r*(r-1)+ -4*r+4 = (r-1)*(r-4) by ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-!
## 16. Heat, waves and mechanical balance

Exercise. For the heat equation uₜ = α²uₓₓ, test a sine with frequency λ
whose amplitude is exp(−α²λ²t). What does frequency one give?

Hint. Keep x fixed for the time derivative and t fixed for the spatial ones.

Solution. The time derivative multiplies the profile by −α²λ².
Two spatial derivatives multiply it by −λ². These expressions agree
after the spatial derivative is multiplied by α². Substituting λ = 1
leaves exp(−α²t) sin x. Chapter 10 gives the actual derivative tests.
-/

theorem heat_trials (α k : ℝ) :
    SolvesHeat (α^2) (fun t x ↦ Real.exp (-(α^2*k^2)*t) * Real.sin (k*x)) ∧
    SolvesHeat (α^2) (fun t x ↦ Real.exp (-(α^2)*t) * Real.sin x) := by
  refine ⟨heat_separated_sine _ _,?_⟩
  simpa using heat_separated_sine (α^2) 1

/-!
Exercise. Verify the wave equation uₜₜ = a²uₓₓ for the standing wave
sin(kx) sin(kat) and the travelling wave sin(x − at).

Hint. First find the second derivative of a sine of an affine argument.

Solution. A sine with argument bs + c has first derivative b cos(bs+c)
and second derivative −b² sin(bs+c). In the standing wave the constant
factor in each partial derivative can be taken outside. The time and space
multipliers are −(ka)² and −k², respectively. In the travelling wave the
two slopes are −a and 1, giving multipliers −a² and −1. In both cases
the first multiplier is a² times the second.
-/

def TwiceAt (f : ℝ → ℝ) (s d : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ t, HasDerivAt f (g t) t) ∧ HasDerivAt g d s

def WaveAt (a : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  ∃ d : ℝ, TwiceAt (fun s ↦ u s t) x d ∧ TwiceAt (u x) t (a^2*d)

theorem affine_sine_second (b c s : ℝ) :
    TwiceAt (fun t ↦ Real.sin (b*t+c)) s (-(b^2)*Real.sin (b*s+c)) := by
  have ha (t : ℝ) := ((hasDerivAt_id' t).const_mul b).add_const c
  refine ⟨fun t ↦ b*Real.cos (b*t+c),fun t ↦ ?_,?_⟩
  · convert (ha t).sin using 1
    ring
  · convert (ha s).cos.const_mul b using 1
    ring

theorem standing_wave (a k x t : ℝ) :
    WaveAt a (fun u v ↦ Real.sin (k*u)*Real.sin (k*a*v)) x t := by
  refine ⟨(-k^2*Real.sin (k*x))*Real.sin (k*a*t),?_,?_⟩
  · exact ⟨fun s ↦ k*Real.cos (k*s)*Real.sin (k*a*t),
      fun s ↦ (sine_derivatives k s).1.mul_const _,(sine_derivatives k x).2.mul_const _⟩
  · refine ⟨fun s ↦ Real.sin (k*x)*(k*a*Real.cos (k*a*s)),
      fun s ↦ (sine_derivatives (k*a) s).1.const_mul _,?_⟩
    convert (sine_derivatives (k*a) t).2.const_mul (Real.sin (k*x)) using 1
    ring

theorem moving_wave (a x t : ℝ) :
    WaveAt a (fun u v ↦ Real.sin (u-a*v)) x t := by
  refine ⟨-Real.sin (x-a*t),?_,?_⟩
  · simpa [sub_eq_add_neg] using affine_sine_second 1 (-(a*t)) x
  · have h := affine_sine_second (-a) x t
    rw [show (fun s ↦ Real.sin (-a*s+x)) = (fun s ↦ Real.sin (x-a*s)) by
      funext s; congr 1; ring] at h
    rw [show -a*t+x = x-a*t by ring, neg_sq, neg_mul, ← mul_neg] at h
    exact h

/-!
Workshop. A point mass m swings at distance L from a pivot. Assume m and L
positive and let θ be measured from the downward vertical. Derive the
equation of motion by tangential balance, torque and conservation of energy.
Identify the extra condition needed by the last argument.

Hint. Draw the position vector (L sin θ, −L cos θ) and the unit tangent
(cos θ, sin θ). The force of the rod points toward the pivot.

Solution. The dot product of the tension with the tangent vanishes. The
downward force contributes −mg sin θ, so mLθ″ = −mg sin θ. Dividing by
mL gives θ″ = −(g/L) sin θ. Alternatively the moment of the weight is
−mgL sin θ and angular momentum is mL²θ′. Its derivative gives the same
equation after division by mL².

The speed along the arc is L times angular speed v and the elevation above
the lowest point is L(1 − cos θ). Thus energy is mL²v²/2 + mgL(1 − cos θ).
With acceleration b its derivative factors as mLv(Lb + g sin θ).
If v is nonzero, setting this derivative to zero gives the same equation.
At rest the derivative vanishes for every acceleration. For example a body
held fixed at angle π/2 has constant energy yet fails the free equation
whenever gravity is positive.

Scope. These force and moment laws are physical assumptions. The energy
calculation alone cannot justify cancellation at turning points. The
wave calculations impose no boundary or initial conditions.
-/

theorem tangent_force (m g τ θ : ℝ) :
    (-τ*Real.sin θ)*Real.cos θ + (τ*Real.cos θ-m*g)*Real.sin θ =
      -m*g*Real.sin θ := by ring

theorem tangential_balance {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (g θ b : ℝ) :
    m*L*b = -m*g*Real.sin θ ↔ b = -(g/L)*Real.sin θ := by
  rw [show -m*g*Real.sin θ = m*L*(-(g/L)*Real.sin θ) by field_simp]
  exact mul_right_inj' (mul_pos hm hL).ne'

theorem angular_momentum {v : ℝ → ℝ} {b t : ℝ} (hv : HasDerivAt v b t) (m L : ℝ) :
    HasDerivAt (fun s ↦ m*L^2*v s) (m*L^2*b) t := hv.const_mul _

theorem moment_balance {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (g θ b : ℝ) :
    m*L^2*b = -m*g*L*Real.sin θ ↔ b = -(g/L)*Real.sin θ := by
  rw [show -m*g*L*Real.sin θ = m*L^2*(-(g/L)*Real.sin θ) by field_simp]
  exact mul_right_inj' (mul_pos hm (sq_pos_of_pos hL)).ne'

theorem mechanical_energy {θ v : ℝ → ℝ} {t b : ℝ} (hθ : HasDerivAt θ (v t) t)
    (hv : HasDerivAt v b t) (m L g : ℝ) :
    HasDerivAt (fun s ↦ m*L^2*v s^2/2+m*g*L*(1-Real.cos (θ s)))
      (m*L*v t*(L*b+g*Real.sin (θ t))) t := by
  have h := (((hv.pow 2).const_mul (m*L^2)).div_const 2).add
    ((hθ.cos.const_sub 1).const_mul (m*g*L))
  convert h using 1
  ring

theorem energy_test {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (v g θ b : ℝ) :
    m*L*v*(L*b+g*Real.sin θ) = 0 ↔ v = 0 ∨ b = -(g/L)*Real.sin θ := by
  have h : L*b+g*Real.sin θ = 0 ↔ b = -(g/L)*Real.sin θ := by
    rw [show -(g/L)*Real.sin θ = (-g*Real.sin θ)/L by ring,eq_div_iff hL.ne']
    constructor <;> intro e <;> linarith
  rw [mul_eq_zero, h, mul_eq_zero, or_iff_right (mul_pos hm hL).ne']

theorem resting_counterexample {L g : ℝ} (hL : 0 < L) (hg : 0 < g) (m : ℝ) :
    m*L*0*(L*0+g*Real.sin (Real.pi/2)) = 0 ∧ (0:ℝ) ≠ -(g/L)*Real.sin (Real.pi/2) := by
  rw [Real.sin_pi_div_two,mul_one]
  exact ⟨by ring, by simpa using (neg_lt_zero.mpr (div_pos hg hL)).ne'⟩

end

end MathBooks.Equations
