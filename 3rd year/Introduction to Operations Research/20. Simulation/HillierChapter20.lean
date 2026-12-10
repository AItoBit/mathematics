import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HillierLieberman.Chapter20

/-- Mixed congruential generator with natural-number state. -/
def congruential (a c m seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | n + 1 => (a * congruential a c m seed n + c) % m

theorem congruential_in_range (a c m seed n : ℕ) (hm : 0 < m) :
    congruential a c m seed (n + 1) < m := by
  exact Nat.mod_lt _ hm

/-- Table 20.4 returns to seed 4 for the first time after eight steps. -/
theorem table20_4_period :
    (List.range 9).map (congruential 5 7 8 4) = [4, 3, 6, 5, 0, 7, 2, 1, 4] ∧
    congruential 5 7 8 4 8 = 4 ∧
    ∀ n : Fin 7, congruential 5 7 8 4 (n.val + 1) ≠ 4 := by
  decide

def intervalMidpoint (m x : ℕ) : ℚ := ((x : ℚ) + 1 / 2) / m

theorem interval_midpoint_bounds {m x : ℕ} (hx : x < m) :
    (x : ℚ) / m < intervalMidpoint m x ∧
      intervalMidpoint m x < ((x : ℚ) + 1) / m ∧ intervalMidpoint m x < 1 := by
  have hm : (0 : ℚ) < m := by exact_mod_cast (Nat.zero_lt_of_lt hx)
  have hxm : (x : ℚ) + 1 ≤ m := by exact_mod_cast hx
  unfold intervalMidpoint
  refine ⟨(div_lt_div_iff_of_pos_right hm).2 (by linarith),
    (div_lt_div_iff_of_pos_right hm).2 (by linarith), ?_⟩
  apply (div_lt_iff₀ hm).2
  linarith

theorem table20_5_midpoints :
    ([3, 6, 5, 0, 7, 2, 1, 4] : List ℕ).map (intervalMidpoint 8) =
      [7 / 16, 13 / 16, 11 / 16, 1 / 16, 15 / 16, 5 / 16, 3 / 16, 9 / 16] := by
  norm_num [intervalMidpoint]

/-- Inverse transform for an exponential distribution with positive rate. -/
noncomputable def exponentialQuantile (rate u : ℝ) : ℝ := -Real.log (1 - u) / rate

theorem exponential_inverse_transform {rate u : ℝ} (hr : 0 < rate)
    (hu₀ : 0 ≤ u) (hu₁ : u < 1) :
    0 ≤ exponentialQuantile rate u ∧
      1 - Real.exp (-rate * exponentialQuantile rate u) = u := by
  have hlog : Real.log (1 - u) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  refine ⟨div_nonneg (neg_nonneg.mpr hlog) hr.le, ?_⟩
  unfold exponentialQuantile
  rw [show -rate * (-Real.log (1 - u) / rate) = Real.log (1 - u) by field_simp,
    Real.exp_log (by linarith : 0 < 1 - u)]
  ring

/-- FCFS single-server timing for an ordered list of (arrival, service duration)
pairs. Each output pair records service start and departure. -/
def fcfsSchedule (available : ℚ) : List (ℚ × ℚ) → List (ℚ × ℚ)
  | [] => []
  | (arrival, service) :: tail =>
      let start := max arrival available
      let finish := start + service
      (start, finish) :: fcfsSchedule finish tail

theorem fcfs_start_constraints (available arrival : ℚ) :
    arrival ≤ max arrival available ∧ available ≤ max arrival available :=
  ⟨le_max_left _ _, le_max_right _ _⟩

theorem fcfs_wait_identity (available arrival : ℚ) :
    max arrival available - arrival = max 0 (available - arrival) := by
  by_cases h : available ≤ arrival
  · rw [max_eq_left h, max_eq_left (by linarith)]
    ring
  · have ha : arrival ≤ available := le_of_not_ge h
    rw [max_eq_right ha, max_eq_right (by linarith)]

/-- Table 20.2's complete first two services, treating printed times as exact. -/
theorem table20_2_service_trace :
    fcfsSchedule 0 [(2019 / 1000, 13123 / 1000), (18852 / 1000, 22142 / 1000)] =
      [(2019 / 1000, 15142 / 1000), (18852 / 1000, 40994 / 1000)] ∧
    (2019 + 16833 : ℚ) / 1000 = 18852 / 1000 ∧
    (18852 + 28878 : ℚ) / 1000 = 47730 / 1000 := by
  norm_num [fcfsSchedule, max_def]

/-- Six-minute fixed-time increments, with draws in thousandths.
A departure is tested only when the interval begins with a customer present. -/
def fixedIncrement (occupancy arrivalDraw : ℕ) (departureDraw : Option ℕ) : ℕ :=
  let departure := if 0 < occupancy ∧ departureDraw.any (· < 393) then 1 else 0
  let arrival := if arrivalDraw < 259 then 1 else 0
  occupancy - departure + arrival

def fixedTrace (occupancy : ℕ) : List (ℕ × Option ℕ) → List ℕ
  | [] => []
  | (arrival, departure) :: tail =>
      let next := fixedIncrement occupancy arrival departure
      next :: fixedTrace next tail

theorem table20_1_fixed_trace :
    fixedTrace 0 [(96, none), (569, some 665), (764, some 842), (492, some 224),
      (950, none), (610, none), (145, none), (484, some 552), (350, some 590),
      (430, some 41)] = [1, 1, 1, 0, 0, 0, 1, 1, 1, 0] := by
  decide

end HillierLieberman.Chapter20
