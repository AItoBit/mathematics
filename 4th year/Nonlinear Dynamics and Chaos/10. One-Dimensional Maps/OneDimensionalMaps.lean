import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strogatz, Nonlinear Dynamics and Chaos, Chapter 10: One-Dimensional Maps -/

open Set Function
namespace Strogatz.Chapter10

def logistic (r x : ℝ) : ℝ := r * x * (1 - x)

/-- Sections 10.2–10.3. The logistic map preserves the unit interval for 0 ≤ r ≤ 4. -/
theorem logistic_maps_interval {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 4) :
    MapsTo (logistic r) (Icc 0 1) (Icc 0 1) := by
  intro x hx
  have h : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hquarter : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  refine ⟨by unfold logistic; exact mul_nonneg (mul_nonneg hr.1 hx.1) (sub_nonneg.mpr hx.2), ?_⟩
  calc
    logistic r x = r * (x * (1 - x)) := by unfold logistic; ring
    _ ≤ 4 * (1 / 4) := mul_le_mul hr.2 hquarter h (by norm_num)
    _ = 1 := by norm_num

theorem logistic_fixed_iff {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    logistic r x = x ↔ x = 0 ∨ x = 1 - 1 / r := by
  have h : logistic r x - x = x * (r * (1 - x) - 1) := by unfold logistic; ring
  rw [← sub_eq_zero (a := logistic r x), h, mul_eq_zero, sub_eq_zero]
  refine or_congr_right ?_
  constructor
  · intro he
    apply (eq_sub_iff_add_eq).2
    field_simp [hr]
    nlinarith
  · rintro rfl
    field_simp [hr]

theorem logistic_derivative (r x : ℝ) : HasDerivAt (logistic r) (r * (1 - 2 * x)) x := by
  unfold logistic
  convert ((hasDerivAt_id x).const_mul r).mul (HasDerivAt.sub (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_id x)) using 1
  norm_num
  ring

/-- Section 10.3. The nonzero branch has multiplier strictly inside the unit
circle exactly between r = 1 and r = 3. -/
theorem logistic_nonzero_branch_multiplier {r : ℝ} (hr : r ≠ 0) :
    |deriv (logistic r) (1 - 1 / r)| < 1 ↔ 1 < r ∧ r < 3 := by
  rw [(logistic_derivative r (1 - 1 / r)).deriv,
    show r * (1 - 2 * (1 - 1 / r)) = 2 - r by field_simp [hr]; ring, abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Exercise 10.3.1. The fixed points with zero multiplier, including the
degenerate constant map at r = 0. -/
theorem logistic_superstable_fixed (r x : ℝ) :
    (logistic r x = x ∧ deriv (logistic r) x = 0) ↔
      (r = 2 ∧ x = 1 / 2) ∨ (r = 0 ∧ x = 0) := by
  rw [(logistic_derivative r x).deriv]
  constructor
  · rintro ⟨he, hd⟩
    rcases mul_eq_zero.mp hd with hr | hx
    · right
      subst r
      exact ⟨rfl, by simpa [logistic] using he.symm⟩
    · left
      have hx' : x = 1 / 2 := by linarith
      subst x
      exact ⟨by unfold logistic at he; linarith, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num [logistic]

/-- Exercise 10.3.2. Any nontrivial superstable two-cycle contains the critical point. -/
theorem superstable_two_cycle_critical {r p q : ℝ} (hp : logistic r p = q)
    (hq : logistic r q = p) (hpq : p ≠ q)
    (h : deriv (logistic r) p * deriv (logistic r) q = 0) :
    p = 1 / 2 ∨ q = 1 / 2 := by
  have hr : r ≠ 0 := by
    rintro rfl
    apply hpq
    simp [logistic] at hp hq
    rw [← hp, ← hq]
  rw [(logistic_derivative r p).deriv, (logistic_derivative r q).deriv] at h
  rcases mul_eq_zero.mp h with h₁ | h₂
  · exact Or.inl (by linarith [(mul_eq_zero.mp h₁).resolve_left hr])
  · exact Or.inr (by linarith [(mul_eq_zero.mp h₂).resolve_left hr])

/-- Exercise 10.3.2. The positive parameter for which the critical point has
least period two. -/
theorem logistic_critical_period_two {r : ℝ} (hr : 0 < r) :
    (logistic r (logistic r (1 / 2)) = 1 / 2 ∧ logistic r (1 / 2) ≠ 1 / 2) ↔
      r = 1 + Real.sqrt 5 := by
  have hfactor : logistic r (logistic r (1 / 2)) - 1 / 2 =
      -(r - 2) * (r ^ 2 - 2 * r - 4) / 16 := by unfold logistic; ring
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have hfixed : logistic r (1 / 2) = 1 / 2 ↔ r = 2 := by unfold logistic; constructor <;> intro h <;> linarith
  change (_ ∧ ¬ logistic r (1 / 2) = 1 / 2) ↔ _
  rw [hfixed, ← sub_eq_zero (a := logistic r (logistic r (1 / 2))), hfactor]
  constructor
  · rintro ⟨h, hn⟩
    have hquad : r ^ 2 - 2 * r - 4 = 0 := by
      rcases mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (by norm_num)) with h | h
      · exact False.elim (hn (sub_eq_zero.mp (neg_eq_zero.mp h)))
      · exact h
    have hprod : (r - 1 - Real.sqrt 5) * (r - 1 + Real.sqrt 5) = 0 := by
      linear_combination hquad - hs
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · have hs1 : 1 < Real.sqrt 5 := by nlinarith
      linarith
  · rintro rfl
    constructor
    · rw [show (1 + Real.sqrt 5) ^ 2 - 2 * (1 + Real.sqrt 5) - 4 = 0 by nlinarith, mul_zero, zero_div]
    · intro h
      nlinarith

/-- Exercise 10.3.5. Affine change of variables to the quadratic family. -/
theorem logistic_quadratic_change (r x : ℝ) :
    r * (1 / 2 - logistic r x) = (r * (1 / 2 - x)) ^ 2 + r * (2 - r) / 4 := by
  unfold logistic
  ring

/-- Exercise 10.3.10. The sine-square expression gives exact iterates at r = 4. -/
theorem logistic_four_orbit (θ : ℝ) (n : ℕ) :
    (logistic 4)^[n] (Real.sin θ ^ 2) = Real.sin ((2 : ℝ) ^ n * θ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, show (2 : ℝ) ^ (n + 1) * θ = 2 * ((2 : ℝ) ^ n * θ) by rw [pow_succ']; ring,
      Real.sin_two_mul]
    unfold logistic
    nlinarith [Real.sin_sq_add_cos_sq ((2 : ℝ) ^ n * θ),
      congrArg (fun u : ℝ ↦ Real.sin ((2 : ℝ) ^ n * θ) ^ 2 * u)
        (Real.sin_sq_add_cos_sq ((2 : ℝ) ^ n * θ))]

/-- Exercise 10.5.1. Every finite Lyapunov average for the linear map is log |r|. -/
theorem linear_lyapunov_average (r x : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (∑ i ∈ Finset.range n, Real.log |deriv (fun u : ℝ ↦ r * u) (((fun u : ℝ ↦ r * u)^[i]) x)|) /
      (n : ℝ) = Real.log |r| := by
  have hd (y : ℝ) : deriv (fun u : ℝ ↦ r * u) y = r := by
    simpa using ((hasDerivAt_id y).const_mul r).deriv
  simp only [hd, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast hn)]

/-- Exercise 10.7.2. Rescaling commutes with taking iterates. -/
theorem rescaled_iterates (f : ℝ → ℝ) {B : ℝ} (hB : B ≠ 0) (x : ℝ) (n : ℕ) :
    (fun y ↦ B * f (y / B))^[n] x = B * (f^[n]) (x / B) := by
  induction n with
  | zero => simp [mul_div_cancel₀, hB, mul_comm]
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, mul_div_cancel_left₀ _ hB]

end Strogatz.Chapter10
