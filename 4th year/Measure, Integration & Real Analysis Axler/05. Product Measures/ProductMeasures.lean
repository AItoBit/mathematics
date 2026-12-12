import Mathlib.MeasureTheory.Integral.Prod

/-! # Axler, Measure, Integration & Real Analysis, Chapter 5 -/

open MeasureTheory Set
open scoped ENNReal

namespace Axler.Chapter05

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Exercise 5A.1. A nonempty measurable rectangle has measurable factors. -/
theorem measurable_rectangle_factors {A : Set X} {B : Set Y}
    (ha : A.Nonempty) (hb : B.Nonempty) (h : MeasurableSet (A ×ˢ B)) :
    MeasurableSet A ∧ MeasurableSet B := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  constructor
  · simpa [preimage, hb] using h.preimage (measurable_id.prodMk measurable_const :
      Measurable (fun x : X ↦ (x, b)))
  · simpa [preimage, ha] using h.preimage (measurable_const.prodMk measurable_id :
      Measurable (fun y : Y ↦ (a, y)))

/-- Exercise 5A.2. -/
theorem measurable_diagonal_preimage {E : Set (X × X)} (h : MeasurableSet E) :
    MeasurableSet {x | (x, x) ∈ E} :=
  h.preimage (measurable_id.prodMk measurable_id)

/-- Exercise 5A.4. -/
theorem measurable_separated_product {f : X → ℝ} {g : Y → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun p : X × Y ↦ f p.1 * g p.2) :=
  (hf.comp measurable_fst).mul (hg.comp measurable_snd)

/-- Exercise 5B.4. -/
theorem measurable_graph {f : X → ℝ} (hf : Measurable f) :
    MeasurableSet {p : X × ℝ | f p.1 = p.2} :=
  measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd

variable (μ : Measure X) (ν : Measure Y) [SFinite ν]

theorem rectangle_measure (A : Set X) (B : Set Y) :
    μ.prod ν (A ×ˢ B) = μ A * ν B :=
  Measure.prod_prod A B

/-- Tonelli's theorem. -/
theorem tonelli (f : X × Y → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f p ∂μ.prod ν) = ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ :=
  lintegral_prod f hf.aemeasurable

/-- Fubini's theorem. -/
theorem fubini [SFinite μ] (f : X × Y → ℝ) (hf : Integrable f (μ.prod ν)) :
    (∫ p, f p ∂μ.prod ν) = ∫ x, ∫ y, f (x, y) ∂ν ∂μ :=
  integral_prod f hf

end Axler.Chapter05
