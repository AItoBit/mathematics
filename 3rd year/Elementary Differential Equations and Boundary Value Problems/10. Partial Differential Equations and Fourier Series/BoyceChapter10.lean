import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Selected results from Chapter 10 of Boyce, DiPrima, and Meade. -/

open MeasureTheory
open scoped Interval ENNReal

namespace Boyce.Chapter10

noncomputable def frequency (L : ℝ) (n : ℕ) : ℝ := n * Real.pi / L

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

theorem cosine_derivatives (k x : ℝ) :
    HasDerivAt (fun u ↦ Real.cos (k*u)) (-k * Real.sin (k*x)) x ∧
    HasDerivAt (fun u ↦ -k * Real.sin (k*u)) (-k^2 * Real.cos (k*x)) x := by
  have h := (hasDerivAt_id x).const_mul k
  constructor
  · simpa [mul_comm] using h.cos
  · have hh := h.sin.const_mul (-k)
    change HasDerivAt (fun u ↦ -k * Real.sin (k*u)) _ x at hh
    convert hh using 1
    simp only [id_eq]
    ring

theorem neumann_mode_endpoints {L : ℝ} (hL : L ≠ 0) (n : ℕ) :
    HasDerivAt (fun u ↦ Real.cos (frequency L n * u)) 0 0 ∧
      HasDerivAt (fun u ↦ Real.cos (frequency L n * u)) 0 L := by
  obtain ⟨_,h₁⟩ := sine_mode_endpoints hL n
  exact ⟨by simpa using (cosine_derivatives (frequency L n) 0).1,
    by simpa only [h₁, mul_zero] using (cosine_derivatives (frequency L n) L).1⟩

theorem odd_integral_symmetric {f : ℝ → ℝ} (hf : Function.Odd f) (L : ℝ) :
    (∫ x in -L..L, f x) = 0 := by
  have h := intervalIntegral.integral_comp_neg (f := f) (a := -L) (b := L)
  rw [show (fun x ↦ f (-x)) = (fun x ↦ -f x) from funext hf] at h
  simp only [neg_neg, intervalIntegral.integral_neg] at h
  linarith

theorem even_integral_symmetric {f : ℝ → ℝ} {L : ℝ} (hf : Function.Even f)
    (hI : IntervalIntegrable f volume (-L) 0) (hJ : IntervalIntegrable f volume 0 L) :
    (∫ x in -L..L, f x) = 2 * ∫ x in 0..L, f x := by
  have h := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := L)
  rw [show (fun x ↦ f (-x)) = f from funext hf] at h
  simp only [neg_zero] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals hI hJ, ← h, two_mul]

theorem even_sine_coefficient_zero {f : ℝ → ℝ} (hf : Function.Even f) (k L : ℝ) :
    (∫ x in -L..L, f x * Real.sin (k*x)) = 0 := by
  apply odd_integral_symmetric
  intro x
  simp [hf x, Real.sin_neg]

theorem odd_cosine_coefficient_zero {f : ℝ → ℝ} (hf : Function.Odd f) (k L : ℝ) :
    (∫ x in -L..L, f x * Real.cos (k*x)) = 0 := by
  apply odd_integral_symmetric
  intro x
  simp [hf x, Real.cos_neg]

theorem sine_cosine_orthogonality (k l L : ℝ) :
    (∫ x in -L..L, Real.cos (k*x) * Real.sin (l*x)) = 0 :=
  even_sine_coefficient_zero (fun x ↦ by simp [Real.cos_neg]) l L

theorem fourier_L2_convergence {T : ℝ} [Fact (0 < T)]
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle T _)) :
    HasSum (fun i : ℤ ↦ AddCircle.fourierCoeff f i • AddCircle.fourierLp 2 i) f :=
  AddCircle.hasSum_fourier_series_L2 f

theorem fourier_parseval {T : ℝ} [Fact (0 < T)]
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle T _)) :
    HasSum (fun i : ℤ ↦ ‖AddCircle.fourierCoeff f i‖^2)
      (∫ x : AddCircle T, ‖f x‖^2 ∂AddCircle.haarAddCircle) :=
  AddCircle.hasSum_sq_fourierCoeff f

theorem sine_square_half_period :
    (∫ x in 0..Real.pi, Real.sin x ^ 2) = Real.pi / 2 := by
  rw [integral_sin_sq]
  simp

theorem fourier_pointwise_of_summable {T : ℝ} [Fact (0 < T)]
    (f : C(AddCircle T, ℂ)) (hf : Summable (AddCircle.fourierCoeff f)) (x : AddCircle T) :
    HasSum (fun i : ℤ ↦ AddCircle.fourierCoeff f i • AddCircle.fourier i x) (f x) :=
  AddCircle.hasSum_fourier_series_apply_of_summable hf x

/-- Partial derivatives are expressed on time and space slices. -/
def SolvesHeat (κ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x, HasDerivAt (fun s ↦ u s x) (κ * deriv (fun y ↦ deriv (u t) y) x) t

theorem heat_separated_sine (κ k : ℝ) :
    SolvesHeat κ (fun t x ↦ Real.exp (-(κ*k^2)*t) * Real.sin (k*x)) := by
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

theorem heat_separated_cosine (κ k : ℝ) :
    SolvesHeat κ (fun t x ↦ Real.exp (-(κ*k^2)*t) * Real.cos (k*x)) := by
  intro t x
  let E := Real.exp (-(κ*k^2)*t)
  have h₁ : deriv (fun x ↦ E * Real.cos (k*x)) =
      fun x ↦ E * (-k * Real.sin (k*x)) :=
    funext fun x ↦ (((cosine_derivatives k x).1).const_mul E).deriv
  rw [show deriv (fun x ↦ Real.exp (-(κ*k^2)*t) * Real.cos (k*x)) =
      fun x ↦ E * (-k * Real.sin (k*x)) from h₁,
    (((cosine_derivatives k x).2).const_mul E).deriv]
  have h := (((hasDerivAt_id t).const_mul (-(κ*k^2))).exp).mul_const (Real.cos (k*x))
  change HasDerivAt (fun s ↦ Real.exp (-(κ*k^2)*s) * Real.cos (k*x)) _ t at h
  convert h using 1
  simp only [E, id_eq]
  ring

theorem wave_separated_mode (c k t x : ℝ) :
    deriv (fun s ↦ deriv (fun u ↦ Real.cos (c*k*u) * Real.sin (k*x)) s) t =
      c^2 * deriv (fun y ↦ deriv (fun v ↦ Real.cos (c*k*t) * Real.sin (k*v)) y) x := by
  rw [show deriv (fun u ↦ Real.cos (c*k*u) * Real.sin (k*x)) =
      fun s ↦ (- (c*k) * Real.sin (c*k*s)) * Real.sin (k*x) from
        funext fun s ↦ ((cosine_derivatives (c*k) s).1.mul_const _).deriv,
      show deriv (fun v ↦ Real.cos (c*k*t) * Real.sin (k*v)) =
      fun y ↦ Real.cos (c*k*t) * (k * Real.cos (k*y)) from
        funext fun y ↦ ((sine_derivatives k y).1.const_mul _).deriv,
      ((cosine_derivatives (c*k) t).2.mul_const _).deriv,
      ((sine_derivatives k x).2.const_mul _).deriv]
  ring

theorem laplace_separated_mode (k x y : ℝ) :
    deriv (fun s ↦ deriv (fun u ↦ Real.sin (k*u) * Real.exp (k*y)) s) x +
    deriv (fun s ↦ deriv (fun v ↦ Real.sin (k*x) * Real.exp (k*v)) s) y = 0 := by
  have he (z : ℝ) : HasDerivAt (fun s ↦ Real.exp (k*s)) (k * Real.exp (k*z)) z := by
    simpa [mul_comm] using ((hasDerivAt_id z).const_mul k).exp
  rw [show deriv (fun u ↦ Real.sin (k*u) * Real.exp (k*y)) =
    fun s ↦ (k * Real.cos (k*s)) * Real.exp (k*y) from
      funext fun s ↦ ((sine_derivatives k s).1.mul_const _).deriv,
    show deriv (fun v ↦ Real.sin (k*x) * Real.exp (k*v)) =
    fun s ↦ Real.sin (k*x) * (k * Real.exp (k*s)) from
      funext fun s ↦ ((he s).const_mul _).deriv,
    ((sine_derivatives k x).2.mul_const _).deriv,
    (((he y).const_mul k).const_mul (Real.sin (k*x))).deriv]
  ring

end Boyce.Chapter10
