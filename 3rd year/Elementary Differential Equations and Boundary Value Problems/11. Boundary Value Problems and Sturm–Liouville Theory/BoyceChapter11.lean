import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Selected results from Chapter 11 of Boyce, DiPrima, and Meade. -/

open Set MeasureTheory
open scoped Interval

namespace Boyce.Chapter11

/-- Homogeneous separated boundary condition in value and flux variables. -/
def Robin (α β y flux : ℝ) : Prop := α*y + β*flux = 0

theorem robin_boundary_pairing {α β u v U V : ℝ} (h : α ≠ 0 ∨ β ≠ 0)
    (hu : Robin α β u U) (hv : Robin α β v V) : u*V-U*v = 0 := by
  unfold Robin at hu hv
  rcases h with hα | hβ
  · apply (mul_eq_zero.mp (show α*(u*V-U*v) = 0 by linear_combination V*hu-U*hv)).resolve_left hα
  · apply (mul_eq_zero.mp (show β*(u*V-U*v) = 0 by linear_combination u*hv-v*hu)).resolve_left hβ

/-- Monic or variable-leading-coefficient Sturm–Liouville equation in flux form. -/
def SolvesOn (p q r : ℝ → ℝ) (μ : ℝ) (f y flux : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ uIcc a b,
    ∃ dy : ℝ, HasDerivAt y dy x ∧ flux x = p x*dy ∧
      HasDerivAt flux (q x*y x-μ*r x*y x-f x) x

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

/-- The energy identity with a zero endpoint contribution, for example under Dirichlet conditions. -/
theorem dirichlet_energy_identity {p q r y dy flux : ℝ → ℝ} {μ a b : ℝ}
    (hy : SolvesOn p q r μ (fun _ ↦ 0) y flux a b)
    (hdy : ∀ x ∈ uIcc a b, HasDerivAt y (dy x) x)
    (ha : y a = 0) (hb : y b = 0)
    (hE : IntervalIntegrable (fun x ↦ p x*(dy x)^2+q x*(y x)^2) volume a b)
    (hN : IntervalIntegrable (fun x ↦ r x*(y x)^2) volume a b) :
    (∫ x in a..b, p x*(dy x)^2+q x*(y x)^2) =
      μ * ∫ x in a..b, r x*(y x)^2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ y x*flux x)
    (f' := fun x ↦ p x*(dy x)^2+q x*(y x)^2-μ*(r x*(y x)^2))
    (fun x hx ↦ by
      obtain ⟨v,hv,hflux,hdflux⟩ := hy x hx
      have he := (hdy x hx).deriv.symm.trans hv.deriv
      have hD := (hdy x hx).mul hdflux
      convert hD using 1
      rw [hflux, ← he]
      ring)
    (hE.sub (hN.const_mul μ))
  rw [intervalIntegral.integral_sub hE (hN.const_mul μ), intervalIntegral.integral_const_mul,
    ha, hb, zero_mul, zero_mul, sub_self, sub_eq_zero] at h
  exact h

/-- A forcing at an eigenvalue must be orthogonal to the homogeneous eigenfunction. -/
theorem resonant_forcing_compatibility {p q r f u U v V : ℝ → ℝ} {μ a b : ℝ}
    (hu : SolvesOn p q r μ f u U a b)
    (hv : SolvesOn p q r μ (fun _ ↦ 0) v V a b)
    (ha : u a*V a-U a*v a = 0) (hb : u b*V b-U b*v b = 0)
    (hi : IntervalIntegrable (fun x ↦ f x*v x) volume a b) :
    (∫ x in a..b, f x*v x) = 0 := by
  have hin : IntervalIntegrable
      (fun x ↦ (μ-μ)*(r x*u x*v x)+f x*v x-u x*0) volume a b := by simpa using hi
  simpa [ha, hb] using lagrange_identity hu hv hin

theorem add_homogeneous_solution {p q r f u U v V : ℝ → ℝ} {μ a b c : ℝ}
    (hu : SolvesOn p q r μ f u U a b)
    (hv : SolvesOn p q r μ (fun _ ↦ 0) v V a b) :
    SolvesOn p q r μ f (fun x ↦ u x+c*v x) (fun x ↦ U x+c*V x) a b := by
  intro x hx
  obtain ⟨du,hdu,hU,hdU⟩ := hu x hx
  obtain ⟨dv,hdv,hV,hdV⟩ := hv x hx
  refine ⟨du+c*dv, hdu.add (hdv.const_mul c), ?_, ?_⟩
  · change U x+c*V x = _
    rw [hU,hV]
    ring
  · convert hdU.add (hdV.const_mul c) using 1
    ring

theorem robin_add_homogeneous {α β u U v V c : ℝ}
    (hu : Robin α β u U) (hv : Robin α β v V) :
    Robin α β (u+c*v) (U+c*V) := by
  unfold Robin at *
  linear_combination hu+c*hv

theorem dirichlet_sine_mode {L : ℝ} (hL : L ≠ 0) (n : ℕ) :
    let k := (n : ℝ)*Real.pi/L
    let y := fun x ↦ Real.sin (k*x)
    SolvesOn (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (k^2) (fun _ ↦ 0)
      y (fun x ↦ k*Real.cos (k*x)) 0 L ∧ y 0 = 0 ∧ y L = 0 := by
  let k : ℝ := (n : ℝ)*Real.pi/L
  change SolvesOn (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (k^2) (fun _ ↦ 0)
    (fun x ↦ Real.sin (k*x)) (fun x ↦ k*Real.cos (k*x)) 0 L ∧
      Real.sin (k*0) = 0 ∧ Real.sin (k*L) = 0
  refine ⟨?_, by simp, ?_⟩
  · intro x _
    have h := (hasDerivAt_id x).const_mul k
    have hs : HasDerivAt (fun x ↦ Real.sin (k*x)) (k*Real.cos (k*x)) x := by
      simpa only [id_eq, mul_one, mul_comm] using h.sin
    refine ⟨k*Real.cos (k*x), hs, one_mul _ |>.symm, ?_⟩
    have hd := h.cos.const_mul k
    change HasDerivAt (fun x ↦ k*Real.cos (k*x)) _ x at hd
    convert hd using 1
    simp only [id_eq]
    ring
  · have he : k*L = (n : ℝ)*Real.pi := div_mul_cancel₀ _ hL
    rw [he, Real.sin_nat_mul_pi]

theorem dirichlet_sine_mode_nonzero {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) :
    ∃ x ∈ Ioo 0 L, Real.sin ((n : ℝ)*Real.pi/L*x) = 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < 2*(n : ℝ) := by linarith
  refine ⟨L/(2*(n : ℝ)), ⟨div_pos hL hd, (div_lt_iff₀ hd).mpr ?_⟩, ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left hn' hL.le, hL]
  · rw [show (n : ℝ)*Real.pi/L*(L/(2*(n : ℝ))) = Real.pi/2 by
      field_simp [hL.ne', (show (n : ℝ) ≠ 0 by linarith)] ]
    exact Real.sin_pi_div_two

theorem eigenvalue_nonnegative_of_energy {p q r y dy : ℝ → ℝ} {μ a b : ℝ}
    (hab : a ≤ b) (hp : ∀ x ∈ Icc a b, 0 ≤ p x)
    (hq : ∀ x ∈ Icc a b, 0 ≤ q x)
    (hN : 0 < ∫ x in a..b, r x*(y x)^2)
    (he : (∫ x in a..b, p x*(dy x)^2+q x*(y x)^2) =
      μ * ∫ x in a..b, r x*(y x)^2) : 0 ≤ μ := by
  have h : 0 ≤ ∫ x in a..b, p x*(dy x)^2+q x*(y x)^2 :=
    intervalIntegral.integral_nonneg hab (fun x hx ↦
    add_nonneg (mul_nonneg (hp x hx) (sq_nonneg _)) (mul_nonneg (hq x hx) (sq_nonneg _)))
  rw [he] at h
  exact nonneg_of_mul_nonneg_left h hN

/-- The order-zero Bessel equation, in radial divergence form away from zero. -/
theorem bessel_radial_flux {y dy : ℝ → ℝ} {x k : ℝ}
    (hx : 0 < x)
    (hd : HasDerivAt dy (-(dy x)/x-k^2*y x) x) :
    HasDerivAt (fun s ↦ s*dy s) (-(k^2)*x*y x) x := by
  have h := (hasDerivAt_id x).mul hd
  change HasDerivAt (fun s ↦ s*dy s) _ x at h
  convert h using 1
  simp only [id_eq]
  field_simp [hx.ne']; ring

theorem bessel_divergence_equivalence {x ν lam y v w : ℝ} (hx : x ≠ 0) :
    -(v+x*w)+(ν^2/x)*y = lam*x*y ↔
      x^2*w+x*v+(lam*x^2-ν^2)*y = 0 := by
  constructor
  · intro h
    field_simp [hx] at h
    linear_combination -h
  · intro h
    field_simp [hx]
    linear_combination -h

/-- Mean convergence once a complete orthonormal eigenbasis is supplied. -/
theorem mean_convergence_of_hilbert_basis {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (e : HilbertBasis ι ℝ E) (f : E) :
    HasSum (fun i ↦ e.repr f i • e i) f :=
  e.hasSum_repr f

end Boyce.Chapter11
