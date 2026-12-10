import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HillierLieberman.Chapter13

/-- Incumbent for minimization, initialized by a known trial value. -/
def bestSoFar (initial : ℕ) (trials : List ℕ) : ℕ :=
  trials.foldl min initial

theorem bestSoFar_append (initial next : ℕ) (trials : List ℕ) :
    bestSoFar initial (trials ++ [next]) = min (bestSoFar initial trials) next := by
  simp [bestSoFar, List.foldl_append]

theorem bestSoFar_never_worsens (initial next : ℕ) (trials : List ℕ) :
    bestSoFar initial (trials ++ [next]) ≤ bestSoFar initial trials := by
  rw [bestSoFar_append]
  exact min_le_left _ _

/-- The aspiration rule overrides tabu status only for strict improvement. -/
def admissible (tabu : Bool) (candidate incumbent : ℕ) : Prop :=
  tabu = false ∨ candidate < incumbent

theorem tabu_aspiration (candidate incumbent : ℕ) :
    admissible true candidate incumbent ↔ candidate < incumbent := by
  simp [admissible]

/-- Table 13.3 in row order. Each pair records the tabu flag and total cost.
The first row reverses the preceding move, returning to cost 75. -/
def thirdIteration : Fin 8 → Bool × ℕ :=
  ![(true, 75), (false, 100), (false, 95), (true, 160),
    (false, 95), (false, 90), (true, 70), (false, 105)]

theorem third_iteration_choice :
    admissible (thirdIteration 6).1 (thirdIteration 6).2 75 ∧
    (thirdIteration 6).2 = 70 ∧
    ∀ i : Fin 8, admissible (thirdIteration i).1 (thirdIteration i).2 75 →
      70 ≤ (thirdIteration i).2 ∧ ((thirdIteration i).2 = 70 ↔ i = 6) := by
  unfold admissible
  decide

/-- The acceptance probability for a maximization move. -/
noncomputable def annealingAcceptance (current candidate temperature : ℝ) : ℝ :=
  if current ≤ candidate then 1 else Real.exp ((candidate - current) / temperature)

theorem annealing_accepts_nonworsening {current candidate temperature : ℝ}
    (h : current ≤ candidate) : annealingAcceptance current candidate temperature = 1 := by
  simp [annealingAcceptance, h]

theorem annealing_probability_bounds {current candidate temperature : ℝ}
    (hT : 0 < temperature) :
    0 < annealingAcceptance current candidate temperature ∧
      annealingAcceptance current candidate temperature ≤ 1 := by
  by_cases h : current ≤ candidate
  · simp [annealingAcceptance, h]
  · rw [annealingAcceptance, ite_eq_right h]
    refine ⟨Real.exp_pos _, ?_⟩
    rw [← Real.exp_zero, Real.exp_le_exp]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge h)) hT.le

theorem annealing_cooling_reduces_worse_acceptance {current candidate cold hot : ℝ}
    (h : candidate < current) (hc : 0 < cold) (ht : cold < hot) :
    annealingAcceptance current candidate cold < annealingAcceptance current candidate hot := by
  simp only [annealingAcceptance, ite_eq_right (not_le.mpr h), Real.exp_lt_exp]
  apply (div_lt_div_iff₀ hc (hc.trans ht)).2
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr ht)]

/-- Gene-wise inheritance before mutation. The choice selects a parent at each locus. -/
def inherit {I : Type*} (parentOne parentTwo choice : I → Bool) (i : I) : Bool :=
  if choice i then parentOne i else parentTwo i

theorem agreed_gene_is_inherited {I : Type*} {p q choice : I → Bool} {i : I}
    (h : p i = q i) : inherit p q choice i = p i := by
  simp [inherit, h]

/-- Section 13.4 uses the Section 13.1 objective on 32 integer chromosomes. -/
def integerFitness (i : Fin 32) : ℤ :=
  let x : ℤ := i.val
  12 * x ^ 5 - 975 * x ^ 4 + 28000 * x ^ 3 - 345000 * x ^ 2 + 1800000 * x

theorem integer_fitness_optimum :
    integerFitness 20 = 4400000 ∧
    ∀ i : Fin 32, integerFitness i ≤ 4400000 ∧ (integerFitness i = 4400000 ↔ i = 20) := by
  decide

def firstGenerationChildren : Fin 6 → Fin 32 := ![5, 17, 19, 20, 11, 15]

theorem first_generation_contains_optimum :
    integerFitness (firstGenerationChildren 3) = 4400000 ∧
    ∀ i : Fin 6, integerFitness (firstGenerationChildren i) ≤ 4400000 := by
  exact ⟨by decide, fun i => (integer_fitness_optimum.2 (firstGenerationChildren i)).1⟩

def realFitness (x : ℝ) : ℝ :=
  12 * x ^ 5 - 975 * x ^ 4 + 28000 * x ^ 3 - 345000 * x ^ 2 + 1800000 * x

/-- The global maximum of the continuous objective plotted in Figure 13.1. -/
theorem continuous_fitness_optimum :
    realFitness 20 = 4400000 ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 31 → realFitness x ≤ 4400000 := by
  refine ⟨by norm_num [realFitness], ?_⟩
  intro x hx h31
  have hfactor : 0 ≤ x ^ 2 * (495 - 12 * x) - 3400 * x + 11000 := by
    by_cases h16 : x ≤ 16
    · nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 192 - 12 * x by linarith),
        sq_nonneg (303 * x - 1700)]
    · have hprod : 0 ≤ (x - 16) * (31 - x) :=
        mul_nonneg (sub_nonneg.mpr (le_of_not_ge h16)) (sub_nonneg.mpr h31)
      have hlin : 0 ≤ x * (495 - 12 * x) - 3400 := by nlinarith
      nlinarith [mul_nonneg hx hlin]
  have hid : 4400000 - realFitness x =
      (x - 20) ^ 2 * (x ^ 2 * (495 - 12 * x) - 3400 * x + 11000) := by
    unfold realFitness
    ring
  exact sub_nonneg.mp (hid.symm ▸ mul_nonneg (sq_nonneg (x - 20)) hfactor)

end HillierLieberman.Chapter13
