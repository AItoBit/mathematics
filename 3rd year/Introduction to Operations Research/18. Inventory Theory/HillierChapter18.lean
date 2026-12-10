import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace HillierLieberman.Chapter18

/-- Cost per unit time under the basic EOQ model. -/
noncomputable def eoqCost (d K c h Q : ℝ) : ℝ :=
  d * K / Q + d * c + h * Q / 2

noncomputable def eoq (d K h : ℝ) : ℝ := Real.sqrt (2 * d * K / h)

/-- The cost gap is a positive multiple of the squared deviation from the EOQ. -/
theorem eoq_cost_gap {d K h Q : ℝ} (hd : 0 < d) (hK : 0 < K)
    (hh : 0 < h) (hQ : 0 < Q) (c : ℝ) :
    eoqCost d K c h Q - eoqCost d K c h (eoq d K h) =
      h * (Q - eoq d K h) ^ 2 / (2 * Q) := by
  let q := eoq d K h
  have hr : 0 < 2 * d * K / h := by positivity
  have hq : 0 < q := Real.sqrt_pos.2 hr
  have hsq : q ^ 2 = 2 * d * K / h := Real.sq_sqrt hr.le
  have hbalance : h * q ^ 2 = 2 * d * K := by
    rw [hsq]
    field_simp
  change eoqCost d K c h Q - eoqCost d K c h q = h * (Q - q) ^ 2 / (2 * Q)
  unfold eoqCost
  field_simp
  linear_combination (Q - q) * hbalance

theorem eoq_unique_optimum {d K h Q : ℝ} (hd : 0 < d) (hK : 0 < K)
    (hh : 0 < h) (hQ : 0 < Q) (c : ℝ) :
    eoqCost d K c h (eoq d K h) ≤ eoqCost d K c h Q ∧
      (eoqCost d K c h Q = eoqCost d K c h (eoq d K h) ↔ Q = eoq d K h) := by
  have hgap := eoq_cost_gap hd hK hh hQ c
  constructor
  · have h : 0 ≤ h * (Q - eoq d K h) ^ 2 / (2 * Q) := by positivity
    linarith
  · constructor
    · intro he
      have hz : h * (Q - eoq d K h) ^ 2 / (2 * Q) = 0 := by linarith
      have hsq : (Q - eoq d K h) ^ 2 = 0 :=
        (mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right (by positivity))).resolve_left hh.ne'
      nlinarith
    · intro he
      rw [he]

theorem speaker_eoq_exact :
    eoq 8000 12000 (3 / 10) = Real.sqrt 640000000 := by
  norm_num [eoq]

noncomputable def shortageCost (d K c h p Q S : ℝ) : ℝ :=
  d * K / Q + d * c + h * S ^ 2 / (2 * Q) + p * (Q - S) ^ 2 / (2 * Q)

noncomputable def effectiveHolding (h p : ℝ) : ℝ := h * p / (h + p)
noncomputable def shortageStock (h p Q : ℝ) : ℝ := p * Q / (h + p)

theorem shortage_cost_decomposition {h p Q : ℝ} (hh : 0 < h) (hp : 0 < p)
    (hQ : 0 < Q) (d K c S : ℝ) :
    shortageCost d K c h p Q S =
      eoqCost d K c (effectiveHolding h p) Q +
        (h + p) * (S - shortageStock h p Q) ^ 2 / (2 * Q) := by
  have hs : 0 < h + p := add_pos hh hp
  unfold shortageCost eoqCost effectiveHolding shortageStock
  field_simp
  ring

theorem planned_shortages_optimum {d K h p Q : ℝ} (hd : 0 < d) (hK : 0 < K)
    (hh : 0 < h) (hp : 0 < p) (hQ : 0 < Q) (c S : ℝ) :
    let q := eoq d K (effectiveHolding h p)
    let s := shortageStock h p q
    0 ≤ s ∧ s ≤ q ∧ shortageCost d K c h p q s ≤ shortageCost d K c h p Q S := by
  intro q s
  have he : 0 < effectiveHolding h p := by unfold effectiveHolding; positivity
  have hq : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hps : 0 < h + p := add_pos hh hp
  have hs₀ : 0 ≤ s := div_nonneg (mul_nonneg hp.le hq.le) hps.le
  have hs₁ : s ≤ q := by
    change p * q / (h + p) ≤ q
    apply (div_le_iff₀ hps).2
    nlinarith [mul_nonneg hh.le hq.le]
  refine ⟨hs₀, hs₁, ?_⟩
  rw [shortage_cost_decomposition hh hp hq, shortage_cost_decomposition hh hp hQ]
  have hmin := (eoq_unique_optimum hd hK he hQ c).1
  have hpos : 0 ≤ (h + p) * (S - shortageStock h p Q) ^ 2 / (2 * Q) := by positivity
  change eoqCost d K c (effectiveHolding h p) q ≤ _ at hmin
  simp only [show s = shortageStock h p q from rfl, sub_self, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_div, add_zero]
  linarith

/-- The bicycle example's exponential demand CDF on nonnegative demand levels. -/
noncomputable def bicycleCDF (S : ℝ) : ℝ := 1 - Real.exp (-S / 10000)

/-- The exact quantile corresponding to the textbook's rounded bicycle order. -/
theorem bicycle_critical_fractile :
    (450 - 200 : ℝ) / (450 - 90) = 25 / 36 ∧
    bicycleCDF (-10000 * Real.log (11 / 36)) = 25 / 36 := by
  refine ⟨by norm_num, ?_⟩
  unfold bicycleCDF
  rw [show -(-10000 * Real.log (11 / 36)) / 10000 = Real.log (11 / 36) by ring,
    Real.exp_log (by norm_num : (0 : ℝ) < 11 / 36)]
  norm_num

/-- Closed-form expected profit in the no-fixed-cost bicycle model. -/
noncomputable def bicycleProfit (S : ℝ) : ℝ := 360 * 10000 * bicycleCDF S - 110 * S

theorem bicycle_profit_optimum (S : ℝ) :
    bicycleProfit S ≤ bicycleProfit (-10000 * Real.log (11 / 36)) := by
  let q : ℝ := -10000 * Real.log (11 / 36)
  have hq : Real.exp (-q / 10000) = 11 / 36 := by
    dsimp [q]
    rw [show -(-10000 * Real.log (11 / 36)) / 10000 = Real.log (11 / 36) by ring,
      Real.exp_log (by norm_num : (0 : ℝ) < 11 / 36)]
  have hS : Real.exp (-S / 10000) = (11 / 36) * Real.exp ((q - S) / 10000) := by
    rw [← hq, ← Real.exp_add]
    congr 1
    ring
  change bicycleProfit S ≤ bicycleProfit q
  unfold bicycleProfit bicycleCDF
  rw [hS, hq]
  linarith [Real.add_one_le_exp ((q - S) / 10000)]

end HillierLieberman.Chapter18
