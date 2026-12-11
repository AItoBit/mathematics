import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped BigOperators

namespace Ross.Chapter09

variable {Ω : Type*} [MeasurableSpace Ω]

def StochLE (μ : Measure Ω) (X Y : Ω → ℝ) : Prop :=
  ∀ t, μ {ω | t < X ω} ≤ μ {ω | t < Y ω}

theorem stochastic_trans {μ : Measure Ω} {X Y Z : Ω → ℝ}
    (h₁ : StochLE μ X Y) (h₂ : StochLE μ Y Z) : StochLE μ X Z :=
  fun t => (h₁ t).trans (h₂ t)

/-- An ordered coupling implies stochastic order. -/
theorem stochastic_of_coupling {μ : Measure Ω} {X Y : Ω → ℝ}
    (h : X ≤ᵐ[μ] Y) : StochLE μ X Y := by
  intro t
  apply measure_mono_ae
  filter_upwards [h] with ω hω
  exact fun hx => lt_of_lt_of_le hx hω

theorem increasing_test_of_coupling {μ : Measure Ω} {X Y : Ω → ℝ}
    (h : X ≤ᵐ[μ] Y) {f : ℝ → ℝ} (hf : Monotone f)
    (hi : Integrable (f ∘ X) μ) (hj : Integrable (f ∘ Y) μ) :
    (∫ ω, f (X ω) ∂μ) ≤ ∫ ω, f (Y ω) ∂μ :=
  integral_mono_ae hi hj (h.mono fun _ hw => hf hw)

theorem mean_le_of_stochastic {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (h : StochLE μ X Y) (hx : Integrable X μ) (hy : Integrable Y μ)
    (hx₀ : 0 ≤ᵐ[μ] X) (hy₀ : 0 ≤ᵐ[μ] Y)
    (hi : IntegrableOn (fun t => μ.real {ω | t < X ω}) (Ioi 0))
    (hj : IntegrableOn (fun t => μ.real {ω | t < Y ω}) (Ioi 0)) :
    (∫ ω, X ω ∂μ) ≤ ∫ ω, Y ω ∂μ := by
  rw [hx.integral_eq_integral_meas_lt hx₀, hy.integral_eq_integral_meas_lt hy₀]
  apply integral_mono hi hj
  exact fun t => ENNReal.toReal_mono (measure_ne_top _ _) (h t)

/-- Problem 9.2. The two pairs have identical marginals on a uniform
two-point space, yet their sums have crossing upper tails. -/
theorem marginal_order_does_not_order_sums :
    let X₁ : Fin 2 → ℕ := fun i => i.val
    let X₂ : Fin 2 → ℕ := fun i => 1 - i.val
    let Y₁ := X₁
    let Y₂ := X₁
    ((Finset.univ.filter (fun i => X₁ i = 1)).card =
      (Finset.univ.filter (fun i => Y₁ i = 1)).card) ∧
    ((Finset.univ.filter (fun i => X₂ i = 1)).card =
      (Finset.univ.filter (fun i => Y₂ i = 1)).card) ∧
    ((Finset.univ.filter (fun i => 0 < X₁ i + X₂ i)).card >
      (Finset.univ.filter (fun i => 0 < Y₁ i + Y₂ i)).card) ∧
    ((Finset.univ.filter (fun i => 1 < X₁ i + X₂ i)).card <
      (Finset.univ.filter (fun i => 1 < Y₁ i + Y₂ i)).card) := by decide

/-- Problem 9.6: the sum of the hazards of independent lifetimes is
increasing when each hazard is increasing. -/
theorem sum_hazards_monotone {ι : Type*} (s : Finset ι)
    (h : ι → ℝ → ℝ) (hm : ∀ i ∈ s, Monotone (h i)) :
    Monotone (fun t => ∑ i ∈ s, h i t) := by
  intro x y hxy
  exact Finset.sum_le_sum fun i hi => hm i hi hxy

/-- Problem 9.9: pathwise comparison in the common-uniform construction. -/
noncomputable def successes (U : ℕ → ℝ) (p : ℝ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if U i ≤ p then 1 else 0

theorem successes_mono_parameter (U : ℕ → ℝ) (n : ℕ) :
    Monotone (fun p => successes U p n) := by
  intro p q hpq
  apply Finset.sum_le_sum
  intro i _
  by_cases h : U i ≤ p
  · simp [h, h.trans hpq]
  · simp [h]

theorem successes_mono_trials (U : ℕ → ℝ) (p : ℝ) :
    Monotone (successes U p) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold successes
  rw [Finset.sum_range_succ]
  omega

end Ross.Chapter09
