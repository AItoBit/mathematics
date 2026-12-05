import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Apostol, Calculus II, Chapter 10: line integrals

A real-valued differential one-form represents the integrand of a work integral.
The results below concern endpoint evaluation, closed paths, and the construction
of a potential on an open convex domain.
-/

namespace Apostol.Chapter10.LineIntegrals

open Set MeasureTheory
open scoped unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a b : E} {s : Set E} {ω : E → E →L[ℝ] ℝ}

/-- Reversing the orientation changes the sign of the integral. -/
theorem integral_reverse (γ : Path a b) :
    curveIntegral ω γ.symm = -curveIntegral ω γ :=
  curveIntegral_symm ω γ

/-- The work of a constant one-form along a segment is its value on the displacement. -/
theorem constant_work_on_segment (L : E →L[ℝ] ℝ) :
    curveIntegral (fun _ => L) (Path.segment a b) = L (b - a) :=
  curveIntegral_segment_const L a b

/-- Endpoint evaluation (Theorem 10.3) for a continuous path differentiable
on the interior of its parameter interval, with integrable work integrand. -/
theorem integral_eq_potential_sub (γ : Path a b) {φ : E → ℝ}
    (hφ : ContinuousOn φ s)
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1, γ.extend t ∈ s)
    (hpot : ∀ x ∈ s, HasFDerivAt φ (ω x) x)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ γ.extend t)
    (hi : IntervalIntegrable (fun t => ω (γ.extend t) (deriv γ.extend t)) volume 0 1) :
    curveIntegral ω γ = φ b - φ a := by
  rw [curveIntegral_eq_intervalIntegral_deriv]
  have hc : ContinuousOn (fun t => φ (γ.extend t)) (Icc (0 : ℝ) 1) :=
    hφ.comp γ.continuous_extend.continuousOn hpath
  have hderiv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun u => φ (γ.extend u)) (ω (γ.extend t) (deriv γ.extend t)) t :=
    (hpot _ (hpath t (Ioo_subset_Icc_self ht))).comp_hasDerivAt t (hd t ht).hasDerivAt
  simpa only [γ.extend_zero, γ.extend_one] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hderiv hi

/-- The path-independence and closed-path conditions of Theorem 10.5 are
equivalent on the class of curve-integrable paths contained in the domain. -/
theorem path_independent_iff_zero_on_loops :
    (∀ x y : E, ∀ γ η : Path x y, range γ ⊆ s → range η ⊆ s →
      CurveIntegrable ω γ → CurveIntegrable ω η → curveIntegral ω γ = curveIntegral ω η) ↔
    (∀ x : E, ∀ γ : Path x x, range γ ⊆ s → CurveIntegrable ω γ → curveIntegral ω γ = 0) := by
  constructor
  · intro hi x γ hγ hI
    have hx : x ∈ s := hγ ⟨0, γ.source⟩
    have hr : range (Path.refl x) ⊆ s := by simpa using hx
    simpa using hi x x γ (Path.refl x) hγ hr hI (CurveIntegrable.refl ω x)
  · intro hz x y γ η hγ hη hI hJ
    have hr : range (γ.trans η.symm) ⊆ s := by
      rw [Path.trans_range, Path.symm_range]
      exact union_subset hγ hη
    have h := hz x (γ.trans η.symm) hr (hI.trans hJ.symm)
    rw [curveIntegral_trans hI hJ.symm, curveIntegral_symm, ← sub_eq_add_neg] at h
    exact sub_eq_zero.mp h

/-- The segment integral from a fixed base point gives a potential for a
differentiable closed one-form on an open convex set (Theorem 10.9, sufficiency). -/
theorem segment_potential_hasFDerivAt (hs : Convex ℝ s) (ho : IsOpen s)
    (hω : DifferentiableOn ℝ ω s)
    (hsymm : ∀ x ∈ s, ∀ u v, fderiv ℝ ω x u v = fderiv ℝ ω x v u)
    (ha : a ∈ s) (hb : b ∈ s) :
    HasFDerivAt (fun x => curveIntegral ω (Path.segment a x)) (ω b) b := by
  have hd (x : E) (hx : x ∈ s) : HasFDerivWithinAt ω (fderiv ℝ ω x) s x :=
    (hω.differentiableAt (ho.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt
  exact (hs.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    hd (fun x hx u _ v _ => hsymm x hx u v) ha hb).hasFDerivAt (ho.mem_nhds hb)

end Apostol.Chapter10.LineIntegrals
