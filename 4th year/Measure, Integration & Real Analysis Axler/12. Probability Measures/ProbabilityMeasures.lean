import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Variance

/-! # Axler, Measure, Integration & Real Analysis, Chapter 12 -/

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal BigOperators Topology

namespace Axler.Chapter12

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Exercise 12.1. -/
theorem independent_complement_iff {A : Set Ω} (hA : MeasurableSet A) :
    IndepSet A Aᶜ μ ↔ μ A = 0 ∨ μ A = 1 := by
  have hsum : μ A + μ Aᶜ = 1 := by simpa using measure_add_measure_compl (μ := μ) hA
  rw [indepSet_iff_measure_inter_eq_mul hA hA.compl μ, inter_compl_self, measure_empty]
  constructor
  · intro h
    rcases mul_eq_zero.mp h.symm with ha | ha
    · exact Or.inl ha
    · exact Or.inr (by simpa [ha] using hsum)
  · rintro (ha | ha)
    · simp [ha]
    · have hz : μ Aᶜ = 0 := by
        rw [measure_compl hA (measure_ne_top μ A), measure_univ, ha, tsub_self]
      simp [hz]

/-- Exercise 12.7. -/
theorem independent_increasing_union {A : Set Ω} {B : ℕ → Set Ω}
    (hA : MeasurableSet A) (hB : ∀ n, MeasurableSet (B n)) (hm : Monotone B)
    (hi : ∀ n, IndepSet A (B n) μ) : IndepSet A (⋃ n, B n) μ := by
  apply (indepSet_iff_measure_inter_eq_mul hA (MeasurableSet.iUnion hB) μ).mpr
  have hm' : Monotone (fun n ↦ A ∩ B n) := fun _ _ h ↦ inter_subset_inter_right _ (hm h)
  rw [inter_iUnion, hm'.measure_iUnion, hm.measure_iUnion, ENNReal.mul_iSup]
  simp only [fun n ↦ (hi n).measure_inter_eq_mul]

/-- Theorem 12.21. -/
theorem chebyshev {X : Ω → ℝ} (hX : MemLp X 2 μ) {c : ℝ} (hc : 0 < c) :
    μ {ω | c ≤ |X ω - ∫ x, X x ∂μ|} ≤ ENNReal.ofReal (variance X μ / c ^ 2) :=
  meas_ge_le_variance_div_sq hX hc

/-- Theorem 12.22 for two independent square-integrable variables. -/
theorem variance_sum_independent {X Y : Ω → ℝ} (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) (hi : IndepFun X Y μ) :
    variance (X + Y) μ = variance X μ + variance Y μ :=
  hi.variance_add hX hY

omit [IsProbabilityMeasure μ] in
/-- The strong law for integrable, pairwise independent, identically distributed variables. -/
theorem strong_law (X : ℕ → Ω → ℝ) (hX : Integrable (X 0) μ)
    (hi : Pairwise ((IndepFun · · μ) on X))
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / n)
      atTop (𝓝 (∫ x, X 0 x ∂μ)) :=
  strong_law_ae_real X hX hi hd

end Axler.Chapter12
