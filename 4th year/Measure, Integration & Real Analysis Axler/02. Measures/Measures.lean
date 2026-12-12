import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Axler, Measure, Integration & Real Analysis, Chapter 2 -/

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Axler.Chapter02

/-- Continuity from below. -/
theorem measure_increasing_union {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {E : ℕ → Set X} (h : Monotone E) :
    μ (⋃ n, E n) = ⨆ n, μ (E n) :=
  h.measure_iUnion

/-- Continuity from above, provided at least one term has finite measure. -/
theorem measure_decreasing_intersection {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {E : ℕ → Set X} (h : Antitone E)
    (hm : ∀ n, MeasurableSet (E n)) (hfin : ∃ n, μ (E n) ≠ ∞) :
    μ (⋂ n, E n) = ⨅ n, μ (E n) :=
  h.measure_iInter (fun n ↦ (hm n).nullMeasurableSet) hfin

/-- Exercise 2B.7. Translation preserves Borel measurability. -/
theorem borel_translate {B : Set ℝ} (hB : MeasurableSet B) (t : ℝ) :
    MeasurableSet ((fun x ↦ t + x) '' B) := by
  have he : (fun x ↦ t + x) '' B = (fun x ↦ x - t) ⁻¹' B := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [add_comm] using hy
    · intro hx
      exact ⟨x - t, hx, by ring⟩
  rw [he]
  exact hB.preimage (measurable_id.sub measurable_const)

/-- Exercise 2C.10. All tails have infinite Lebesgue measure, but their
intersection is empty. -/
theorem infinite_measure_continuity_counterexample :
    ∃ E : ℕ → Set ℝ, Antitone E ∧ (∀ n, MeasurableSet (E n)) ∧
      volume (⋂ n, E n) ≠ ⨅ n, volume (E n) := by
  refine ⟨fun n ↦ Ioi (n : ℝ), ?_, fun _ ↦ measurableSet_Ioi, ?_⟩
  · intro i j hij
    exact Ioi_subset_Ioi (Nat.cast_le.mpr hij)
  · have h : (⋂ n : ℕ, Ioi (n : ℝ)) = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_gt x
      exact (not_lt_of_ge hn.le) (mem_iInter.mp hx n)
    simp [h, Real.volume_Ioi]

/-- Theorem 2.85, with a prescribed strict real bound on the exceptional set. -/
theorem egorov {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Set X, MeasurableSet t ∧ μ t < ENNReal.ofReal ε ∧
      TendstoUniformlyOn f g atTop tᶜ := by
  obtain ⟨t, ht, hm, huni⟩ := tendstoUniformlyOn_of_ae_tendsto'
    (fun n ↦ (hf n).stronglyMeasurable) hg.stronglyMeasurable hlim (half_pos hε)
  exact ⟨t, ht, hm.trans_lt (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (half_lt_self hε)), huni⟩

end Axler.Chapter02
