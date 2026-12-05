import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.LinearCombination

/-!
# Apostol, Calculus II, Chapter 9: implicit differentiation and extrema

Selected results from §§9.6, 9.9, 9.14, 9.16 and 9.17. Compact sets
generalize the closed boxes in the extreme-value theorem.
-/

namespace Apostol.Chapter09.Extrema

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Theorem 9.3 along an arbitrary direction. The graph equation holds near
the point, and the derivative in the last coordinate is nonzero. -/
theorem implicit_directional_derivative {F : E × ℝ → ℝ} {g : E → ℝ} {x v : E}
    {A : (E × ℝ) →L[ℝ] ℝ} {B : E →L[ℝ] ℝ}
    (hF : HasFDerivAt F A (x, g x)) (hg : HasFDerivAt g B x)
    (hgraph : ∀ᶠ y in 𝓝 x, F (y, g y) = 0) (hreg : A (0, 1) ≠ 0) :
    B v = - A (v, 0) / A (0, 1) := by
  have hγ : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hg' : HasFDerivAt g B (x + (0 : ℝ) • v) := by simpa using hg
  have hpath := hγ.prodMk (hg'.comp_hasDerivAt 0 hγ)
  have hF' : HasFDerivAt F A (x + (0 : ℝ) • v, g (x + (0 : ℝ) • v)) := by
    simpa using hF
  have hcomp := hF'.comp_hasDerivAt 0 hpath
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using hγ.continuousAt.tendsto
  have heq : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 0] fun t => F (x + t • v, g (x + t • v)) :=
    (ht.eventually hgraph).mono fun _ hz => hz.symm
  have hz : A (v, B v) = 0 := (hcomp.congr_of_eventuallyEq heq).unique (hasDerivAt_const 0 0)
  have hsplit : (v, B v) = (v, 0) + B v • ((0 : E), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul] at hz
  apply (eq_div_iff hreg).2
  linear_combination hz

/-- Fermat's necessary condition for an unconstrained local extremum. -/
theorem total_derivative_eq_zero_at_extremum {f : E → ℝ} {x : E} {A : E →L[ℝ] ℝ}
    (he : IsLocalExtr f x) (hf : HasFDerivAt f A x) : A = 0 :=
  hf.fderiv.symm.trans he.fderiv_eq_zero

/-- At a constrained extremum, the total derivative vanishes on the velocity
of any differentiable feasible curve through the point. -/
theorem derivative_eq_zero_on_feasible_velocity {f : E → ℝ} {s : Set E}
    {γ : ℝ → E} {t : ℝ} {v : E} {A : E →L[ℝ] ℝ}
    (he : IsLocalExtrOn f s (γ t)) (hγ : HasDerivAt γ v t)
    (hmem : ∀ᶠ u in 𝓝 t, γ u ∈ s) (hf : HasFDerivAt f A (γ t)) :
    A v = 0 := by
  have hlocal : IsLocalExtr (fun u => f (γ u)) t := by
    rcases he with he | he
    · left
      exact (tendsto_nhdsWithin_iff.mpr ⟨hγ.continuousAt, hmem⟩).eventually he
    · right
      exact (tendsto_nhdsWithin_iff.mpr ⟨hγ.continuousAt, hmem⟩).eventually he
  exact (hf.comp_hasDerivAt t hγ).deriv.symm.trans hlocal.deriv_eq_zero

/-- The regular single-constraint Lagrange multiplier rule. Strict
differentiability is a sufficient regularity hypothesis for the rule. -/
theorem exists_lagrange_multiplier [CompleteSpace E] {f g : E → ℝ} {x : E}
    {A B : E →L[ℝ] ℝ} (he : IsLocalExtrOn f {y | g y = g x} x)
    (hf : HasStrictFDerivAt f A x) (hg : HasStrictFDerivAt g B x) (hB : B ≠ 0) :
    ∃ multiplier : ℝ, A = multiplier • B := by
  obtain ⟨a, b, hab, heq⟩ := he.exists_multipliers_of_hasStrictFDerivAt_1d hg hf
  have hb : b ≠ 0 := by
    intro hb
    have haB : a • B = 0 := by simpa [hb] using heq
    have ha : a = 0 := (smul_eq_zero.mp haB).resolve_right hB
    exact hab (by simp [ha, hb])
  refine ⟨-a / b, ?_⟩
  ext v
  have hv := congrArg (fun L : E →L[ℝ] ℝ => L v) heq
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.zero_apply, smul_eq_mul] at hv ⊢
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hb).2
  linear_combination hv

section CompactSets
omit [NormedSpace ℝ E] in
/-- A continuous scalar field attains both extrema on a nonempty compact set. -/
theorem exists_extrema_on_compact {f : E → ℝ} {s : Set E}
    (hs : IsCompact s) (hne : s.Nonempty) (hf : ContinuousOn f s) :
    (∃ xmin ∈ s, IsMinOn f s xmin) ∧ (∃ xmax ∈ s, IsMaxOn f s xmax) :=
  ⟨hs.exists_isMinOn hne hf, hs.exists_isMaxOn hne hf⟩

omit [NormedSpace ℝ E] in
/-- The metric estimate behind the small-span theorem: pairs of points of
the compact domain less than `δ` apart have values less than `ε` apart. -/
theorem small_oscillation_on_compact {f : E → ℝ} {s : Set E}
    (hs : IsCompact s) (hf : ContinuousOn f s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ s, ∀ y ∈ s, dist x y < δ → |f x - f y| < ε := by
  simpa only [Real.dist_eq] using
    (Metric.uniformContinuousOn_iff.mp (hs.uniformContinuousOn_of_continuous hf)) ε hε

end CompactSets

end Apostol.Chapter09.Extrema
