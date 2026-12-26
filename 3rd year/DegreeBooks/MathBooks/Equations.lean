-- Adapted and expanded from the third-year Lean formalizations in AItoBit/mathematics
-- at 18864285e68a6fa27bd9a294659cf79518f14324, Apache-2.0.
import Mathlib.Analysis.Calculus.MeanValue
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
For waves and diffusion take 1, 3, 4, 5, 6, 10 and 11. For a first workshop, sketch
the signs in 2 before calculating anything, then try the unstable step in 8.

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
Exercise. Given a constant matrix with Av = rv, construct a free solution starting along v.

Hint. Keep the direction fixed and let the amplitude solve the scalar equation z′ = rz.

Solution. Use exp(rt)v. Differentiation gives r exp(rt)v. Moving the scalar out
of the matrix product and substituting Av = rv gives the same vector.

Scope. The verification even allows v = 0. No diagonalizability hypothesis is needed.
-/

theorem real_eigenmode {A : Matrix ι ι ℝ} {r : ℝ} {v : ι → ℝ}
    (hv : A *ᵥ v = r • v) :
    SolvesSystem (fun _ ↦ A) (fun _ ↦ 0) (fun t ↦ Real.exp (r*t) • v) := by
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

end

end MathBooks.Equations
