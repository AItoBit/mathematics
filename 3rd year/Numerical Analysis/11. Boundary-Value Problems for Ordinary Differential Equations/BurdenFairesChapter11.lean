import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace BurdenFaires.Chapter11

/-- Combine the inhomogeneous and homogeneous solutions in linear shooting. -/
noncomputable def linearShot (u v : ℝ → ℝ) (b beta : ℝ) (x : ℝ) : ℝ :=
  u x + ((beta - u b) / v b) * v x

theorem linear_shooting_endpoints (u v : ℝ → ℝ) (a b alpha beta : ℝ)
    (hu : u a = alpha) (hv : v a = 0) (hb : v b ≠ 0) :
    linearShot u v b beta a = alpha ∧ linearShot u v b beta b = beta := by
  constructor
  · simp [linearShot, hu, hv]
  · unfold linearShot
    rw [div_mul_cancel₀ _ hb]
    ring

/-- Linear superposition for the two derivative equations in Exercise 11.1.6. -/
theorem shooting_superposition (u v up vp p q r : ℝ → ℝ) (x c : ℝ)
    (hu : HasDerivAt u (up x) x) (hv : HasDerivAt v (vp x) x)
    (hu' : HasDerivAt up (p x * up x + q x * u x + r x) x)
    (hv' : HasDerivAt vp (p x * vp x + q x * v x) x) :
    HasDerivAt (fun t => u t + c * v t) (up x + c * vp x) x ∧
    HasDerivAt (fun t => up t + c * vp t)
      (p x * (up x + c * vp x) + q x * (u x + c * v x) + r x) x := by
  refine ⟨HasDerivAt.add hu (hv.const_mul c), ?_⟩
  have he : p x * (up x + c * vp x) + q x * (u x + c * v x) + r x =
      (p x * up x + q x * u x + r x) + c * (p x * vp x + q x * v x) := by ring
  rw [he]
  exact HasDerivAt.add hu' (hv'.const_mul c)

noncomputable def secantShot (endpoint : ℝ → ℝ) (beta s t : ℝ) : ℝ :=
  t - (endpoint t - beta) * (t - s) / (endpoint t - endpoint s)

/-- The secant correction solves an affine terminal-value map in one step. -/
theorem secant_shoots_affine (m c beta s t : ℝ) (hm : m ≠ 0) (hst : t ≠ s) :
    m * secantShot (fun d => m * d + c) beta s t + c = beta := by
  unfold secantShot
  have he : m * t + c - (m * s + c) = m * (t - s) := by ring
  rw [he]
  have hd := mul_ne_zero hm (sub_ne_zero.mpr hst)
  field_simp
  ring

noncomputable def centeredFirst (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (f (x + h) - f (x - h)) / (2 * h)

noncomputable def centeredSecond (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (f (x + h) - 2 * f x + f (x - h)) / h ^ 2

theorem centered_first_cubic (x h : ℝ) (hh : h ≠ 0) :
    centeredFirst (fun t => t ^ 3) x h = 3 * x ^ 2 + h ^ 2 := by
  unfold centeredFirst
  field_simp
  ring

theorem centered_second_quartic (x h : ℝ) (hh : h ≠ 0) :
    centeredSecond (fun t => t ^ 4) x h = 12 * x ^ 2 + 2 * h ^ 2 := by
  unfold centeredSecond
  field_simp
  ring

/-- Linear finite-difference row from Section 11.3. -/
theorem finite_difference_row (f : ℝ → ℝ) (x h p q r : ℝ) (hh : h ≠ 0) :
    -(h ^ 2) * (centeredSecond f x h - p * centeredFirst f x h - q * f x - r) =
      (2 + h ^ 2 * q) * f x - (1 - h * p / 2) * f (x + h) -
        (1 + h * p / 2) * f (x - h) + h ^ 2 * r := by
  unfold centeredSecond centeredFirst
  field_simp
  ring

theorem interior_diagonal_dominance (h p q : ℝ) (hh : h ≠ 0)
    (hp : |h * p / 2| < 1) (hq : 0 < q) :
    |-1 - h * p / 2| + |-1 + h * p / 2| < 2 + h ^ 2 * q := by
  rw [abs_lt] at hp
  rw [abs_of_neg (by linarith [hp.1]), abs_of_neg (by linarith [hp.2])]
  nlinarith [mul_pos (sq_pos_of_ne_zero hh) hq]

/-- The affine boundary lift used before applying the homogeneous-endpoint basis. -/
def boundaryLift (alpha beta x : ℝ) : ℝ := beta * x + alpha * (1 - x)

theorem affine_lift_homogenizes (y : ℝ → ℝ) (alpha beta : ℝ)
    (h₀ : y 0 = alpha) (h₁ : y 1 = beta) :
    y 0 - boundaryLift alpha beta 0 = 0 ∧ y 1 - boundaryLift alpha beta 1 = 0 := by
  simp [boundaryLift, h₀, h₁]

/-- At a grid node, the cardinal basis recovers its coefficient (Exercise 11.5.10). -/
theorem cardinal_basis_coefficient {I K : Type*} [Fintype I] [DecidableEq I] [Semiring K]
    (phi : I → I → K) (c : I → K) (h : ∀ i j, phi i j = if i = j then 1 else 0)
    (j : I) : (∑ i, c i * phi i j) = c j := by
  simp [h]

/-- The boundary rows of the nonlinear finite-difference Jacobian have one neighbor. -/
theorem nonlinear_boundary_rows (h fy fyp : ℝ)
    (hp : |h * fyp / 2| < 1) (hq : 0 ≤ fy) :
    |-1 - h * fyp / 2| < 2 + h ^ 2 * fy ∧
      |-1 + h * fyp / 2| < 2 + h ^ 2 * fy := by
  rw [abs_lt] at hp
  rw [abs_of_neg (by linarith [hp.1]), abs_of_neg (by linarith [hp.2])]
  have hnonneg := mul_nonneg (sq_nonneg h) hq
  constructor <;> linarith [hp.1, hp.2]

/-- Exercise 11.1.10, the exponential solution satisfies both boundary values. -/
theorem exponential_boundary_values (b beta : ℝ) (hb : Real.exp b - Real.exp (-b) ≠ 0) :
    let c := beta / (Real.exp b - Real.exp (-b))
    let y := fun x => c * (Real.exp x - Real.exp (-x))
    y 0 = 0 ∧ y b = beta := by
  dsimp only
  constructor
  · simp
  · exact div_mul_cancel₀ _ hb

/-- The two first-order equations verifying that the exponential solution has y'' = y. -/
theorem exponential_solution_derivatives (c x : ℝ) :
    HasDerivAt (fun t => c * (Real.exp t - Real.exp (-t)))
      (c * (Real.exp x + Real.exp (-x))) x ∧
    HasDerivAt (fun t => c * (Real.exp t + Real.exp (-t)))
      (c * (Real.exp x - Real.exp (-x))) x := by
  have hneg : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (((hasDerivAt_id x).neg).exp)
  constructor
  · simpa only [sub_neg_eq_add, Pi.sub_apply] using ((Real.hasDerivAt_exp x).sub hneg).const_mul c
  · simpa only [sub_eq_add_neg, Pi.add_apply] using ((Real.hasDerivAt_exp x).add hneg).const_mul c

end BurdenFaires.Chapter11
