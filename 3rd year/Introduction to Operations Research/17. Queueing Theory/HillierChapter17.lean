import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HillierLieberman.Chapter17

/-- Stationary mass at occupancy n for an M/M/1 queue with utilization ρ. -/
noncomputable def occupancy (ρ : ℝ) (n : ℕ) : ℝ := (1 - ρ) * ρ ^ n

theorem occupancy_nonneg {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) (n : ℕ) :
    0 ≤ occupancy ρ n :=
  mul_nonneg (sub_nonneg.mpr h₁.le) (pow_nonneg h₀ n)

theorem occupancy_normalized {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) :
    HasSum (occupancy ρ) 1 := by
  have h := (hasSum_geometric_of_lt_one h₀ h₁).mul_left (1 - ρ)
  rwa [mul_inv_cancel₀ (sub_ne_zero.mpr (ne_of_gt h₁))] at h

/-- Equality of the stationary flow in both directions along adjacent states. -/
theorem occupancy_detailed_balance {arrival service : ℝ} (hs : service ≠ 0) (n : ℕ) :
    occupancy (arrival / service) n * arrival =
      occupancy (arrival / service) (n + 1) * service := by
  simp only [occupancy, pow_succ]
  field_simp

theorem occupancy_mean {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) :
    HasSum (fun n : ℕ => (n : ℝ) * occupancy ρ n) (ρ / (1 - ρ)) := by
  have hn : ‖ρ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg h₀]
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left (1 - ρ)
  convert h using 1
  · ext n
    unfold occupancy
    ring
  · have hne : 1 - ρ ≠ 0 := sub_ne_zero.mpr (ne_of_gt h₁)
    field_simp

/-- Number in system, number waiting, time in system, and time waiting. -/
noncomputable def mm1L (arrival service : ℝ) : ℝ := arrival / (service - arrival)
noncomputable def mm1Lq (arrival service : ℝ) : ℝ :=
  arrival ^ 2 / (service * (service - arrival))
noncomputable def mm1W (arrival service : ℝ) : ℝ := 1 / (service - arrival)
noncomputable def mm1Wq (arrival service : ℝ) : ℝ :=
  arrival / (service * (service - arrival))

theorem mm1_mean_formula {arrival service : ℝ} (ha : 0 ≤ arrival) (hs : arrival < service) :
    HasSum (fun n : ℕ => (n : ℝ) * occupancy (arrival / service) n) (mm1L arrival service) := by
  have hservice : 0 < service := ha.trans_lt hs
  have hρ : arrival / service < 1 := (div_lt_one hservice).2 hs
  convert occupancy_mean (div_nonneg ha hservice.le) hρ using 1
  unfold mm1L
  have hne : service - arrival ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs)
  have hnρ : 1 - arrival / service ≠ 0 := sub_ne_zero.mpr (ne_of_gt hρ)
  field_simp

/-- Little's identities for the explicit M/M/1 formulas in Section 17.6. -/
theorem mm1_little (arrival service : ℝ) :
    mm1L arrival service = arrival * mm1W arrival service ∧
    mm1Lq arrival service = arrival * mm1Wq arrival service := by
  simp [mm1L, mm1W, mm1Lq, mm1Wq, div_eq_mul_inv, pow_two, mul_assoc]

theorem county_hospital_one_doctor :
    occupancy (2 / 3) 0 = 1 / 3 ∧ mm1L 2 3 = 2 ∧ mm1Lq 2 3 = 4 / 3 ∧
    mm1W 2 3 = 1 ∧ mm1Wq 2 3 = 2 / 3 := by
  norm_num [occupancy, mm1L, mm1Lq, mm1W, mm1Wq]

/-- Specialization of the M/M/s empty-system formula to two servers. -/
noncomputable def mm2P0 (arrival service : ℝ) : ℝ :=
  let a := arrival / service
  let ρ := a / 2
  (1 + a + a ^ 2 / (2 * (1 - ρ)))⁻¹

noncomputable def mm2Lq (arrival service : ℝ) : ℝ :=
  let a := arrival / service
  let ρ := a / 2
  mm2P0 arrival service * a ^ 2 * ρ / (2 * (1 - ρ) ^ 2)

theorem county_hospital_two_doctors :
    mm2P0 2 3 = 1 / 2 ∧ mm2Lq 2 3 = 1 / 12 ∧
    mm2Lq 2 3 / 2 = 1 / 24 ∧ mm2Lq 2 3 / 2 + 1 / 3 = 3 / 8 := by
  norm_num [mm2P0, mm2Lq]

/-- Queue occupancy counts only those waiting, starting from system size n+1. -/
theorem mm1_queue_mean {arrival service : ℝ} (ha : 0 ≤ arrival) (hs : arrival < service) :
    HasSum (fun n : ℕ => (n : ℝ) * occupancy (arrival / service) (n + 1))
      (mm1Lq arrival service) := by
  have hservice : 0 < service := ha.trans_lt hs
  let ρ := arrival / service
  have hρ₀ : 0 ≤ ρ := div_nonneg ha hservice.le
  have hρ₁ : ρ < 1 := (div_lt_one hservice).2 hs
  have hn : ‖ρ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hρ₀]
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left ((1 - ρ) * ρ)
  convert h using 1
  · ext n
    change (n : ℝ) * occupancy ρ (n + 1) = _
    simp only [occupancy, pow_succ]
    ring
  · have hne : service - arrival ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs)
    have hnρ : 1 - arrival / service ≠ 0 := sub_ne_zero.mpr (ne_of_gt hρ₁)
    unfold mm1Lq
    dsimp [ρ]
    field_simp

/-- The Pollaczek–Khinchine queue-length formula as a function of service variance. -/
noncomputable def mg1Lq (arrival service variance : ℝ) : ℝ :=
  (arrival ^ 2 * variance + (arrival / service) ^ 2) / (2 * (1 - arrival / service))

theorem deterministic_service_halves_queue {arrival service : ℝ}
    (ha : 0 ≤ arrival) (hs : arrival < service) :
    mg1Lq arrival service 0 = mm1Lq arrival service / 2 := by
  have hservice : 0 < service := ha.trans_lt hs
  have hne : service - arrival ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs)
  have hnρ : 1 - arrival / service ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt ((div_lt_one hservice).2 hs))
  unfold mg1Lq mm1Lq
  field_simp
  simp

end HillierLieberman.Chapter17
