import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation

namespace HillierLieberman.Chapter10

/-- A feasible trajectory with a fixed number of decisions remaining. -/
inductive Trajectory {S : Type*} (step : ℕ → S → S → ℕ → Prop) :
    ℕ → S → ℕ → Prop
  | stop (s : S) : Trajectory step 0 s 0
  | advance {n : ℕ} {s t : S} {c tail : ℕ} :
      step n s t c → Trajectory step n t tail → Trajectory step (n + 1) s (c + tail)

/-- Bellman lower inequalities certify a lower bound on every complete trajectory. -/
theorem bellman_lower_bound {S : Type*} {step : ℕ → S → S → ℕ → Prop}
    (value : ℕ → S → ℕ) (terminal : ∀ s, value 0 s = 0)
    (lower : ∀ n s t c, step n s t c → value (n + 1) s ≤ c + value n t)
    {n s cost} (path : Trajectory step n s cost) : value n s ≤ cost := by
  induction path with
  | stop s => rw [terminal]
  | @advance n s t c tail edge _ ih =>
    exact (lower n s t c edge).trans (Nat.add_le_add_left ih c)

/-- If there is a tight decision at each stage, the value is attainable. -/
theorem bellman_attainment {S : Type*} {step : ℕ → S → S → ℕ → Prop}
    (value : ℕ → S → ℕ) (terminal : ∀ s, value 0 s = 0)
    (tight : ∀ n s, ∃ t c, step n s t c ∧ value (n + 1) s = c + value n t)
    (n : ℕ) (s : S) : Trajectory step n s (value n s) := by
  induction n generalizing s with
  | zero => rw [terminal]; exact .stop s
  | succ n ih =>
    obtain ⟨t, c, edge, hv⟩ := tight n s
    rw [hv]
    exact .advance edge (ih t)

abbrev FirstStop := Fin 3
abbrev SecondStop := Fin 3
abbrev ThirdStop := Fin 2

def firstLeg : FirstStop → ℕ := ![2, 4, 3]
def secondLeg : FirstStop → SecondStop → ℕ := ![![7, 4, 6], ![3, 2, 4], ![4, 1, 5]]
def thirdLeg : SecondStop → ThirdStop → ℕ := ![![1, 4], ![6, 3], ![3, 3]]
def lastLeg : ThirdStop → ℕ := ![3, 4]

def stagecoachCost (i : FirstStop) (j : SecondStop) (k : ThirdStop) : ℕ :=
  firstLeg i + secondLeg i j + thirdLeg j k + lastLeg k

/-- Exactly the three routes listed in Section 10.1 attain 11. -/
theorem stagecoach_optimal_routes :
    ∀ i j k, 11 ≤ stagecoachCost i j k ∧
      (stagecoachCost i j k = 11 ↔
        (i = 1 ∧ j = 0 ∧ k = 0) ∨
        (i = 2 ∧ j = 0 ∧ k = 0) ∨
        (i = 2 ∧ j = 1 ∧ k = 1)) := by
  decide

abbrev TeamCount := Fin 6

def countryOne : TeamCount → ℕ := ![0, 45, 70, 90, 105, 120]
def countryTwo : TeamCount → ℕ := ![0, 20, 45, 75, 110, 150]
def countryThree : TeamCount → ℕ := ![0, 50, 70, 80, 100, 130]

def healthBenefit (i j k : TeamCount) : ℕ := countryOne i + countryTwo j + countryThree k

/-- The benefit is measured in thousands of additional person-years. -/
theorem world_health_optimum : healthBenefit 1 3 1 = 170 := by decide

theorem world_health_other_allocations :
    ∀ i j k : TeamCount, i.val + j.val + k.val = 5 →
      ¬ (i = 1 ∧ j = 3 ∧ k = 1) → healthBenefit i j k ≤ 165 := by
  decide

abbrev ScientistCount := Fin 3

def failureOne : ScientistCount → ℕ := ![40, 20, 15]
def failureTwo : ScientistCount → ℕ := ![60, 40, 20]
def failureThree : ScientistCount → ℕ := ![80, 50, 30]

/-- The product of the three failure probabilities, scaled by one million. -/
def scaledFailure (i j k : ScientistCount) : ℕ :=
  failureOne i * failureTwo j * failureThree k

theorem space_project_optimum :
    scaledFailure 1 0 1 = 60000 ∧
      (∀ i j k : ScientistCount, i.val + j.val + k.val = 2 →
        60000 ≤ scaledFailure i j k) := by
  decide

/-- The numerator of the success probability with denominator `3 ^ rounds`.
The feasible stakes range from zero to the current chip count. -/
def vegasValue : ℕ → ℕ → ℕ
  | 0, chips => if 5 ≤ chips then 1 else 0
  | rounds + 1, chips =>
      (List.range (chips + 1)).foldl (fun best stake =>
        max best (vegasValue rounds (chips - stake) + 2 * vegasValue rounds (chips + stake))) 0

def vegasFirstBet (stake : Fin 4) : ℕ :=
  vegasValue 2 (3 - stake.val) + 2 * vegasValue 2 (3 + stake.val)

theorem vegas_optimal_first_bet :
    vegasValue 3 3 = 20 ∧
      ∀ stake : Fin 4, vegasFirstBet stake ≤ 20 ∧ (vegasFirstBet stake = 20 ↔ stake = 1) := by
  decide

end HillierLieberman.Chapter10
