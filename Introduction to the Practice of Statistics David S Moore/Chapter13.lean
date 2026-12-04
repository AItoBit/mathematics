import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Introduction to the Practice of Statistics — Chapter 13
Moore, McCabe, and Craig, sixth edition, §§13.1–13.2.
Balanced two-way ANOVA with the same positive number of observations
in every cell. Critical values for the F tests are inputs.
-/

open scoped BigOperators

namespace Moore.Statistics.Chapter13

noncomputable section

variable {A B K : Type*} [Fintype A] [Fintype B] [Fintype K]

def avg {I : Type*} [Fintype I] (f : I → ℝ) : ℝ :=
  (∑ i, f i) / Fintype.card I

private theorem card_mul_avg {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) :
    (Fintype.card I : ℝ) * avg f = ∑ i, f i := by
  have h : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact mul_div_cancel₀ _ h

private theorem centered_sum {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) :
    ∑ i, (f i - avg f) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_mul_avg, sub_self]

private theorem sum_shift_sq {I : Type*} [Fintype I] (f : I → ℝ)
    (hf : ∑ i, f i = 0) (a : ℝ) :
    (∑ i, (f i + a) ^ 2) = (∑ i, f i ^ 2) + (Fintype.card I : ℝ) * a ^ 2 := by
  calc
    _ = ∑ i, (f i ^ 2 + (2 * a) * f i + a ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hf,
        mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

def cellMean (y : A → B → K → ℝ) (a : A) (b : B) : ℝ := avg (y a b)

def rowMean (m : A → B → ℝ) (a : A) : ℝ := avg (m a)

def columnMean (m : A → B → ℝ) (b : B) : ℝ := avg (fun a => m a b)

def grandMean (m : A → B → ℝ) : ℝ := avg (rowMean m)

def interaction (m : A → B → ℝ) (a : A) (b : B) : ℝ :=
  m a b - rowMean m a - (columnMean m b - grandMean m)

theorem grandMean_by_columns (m : A → B → ℝ) :
    grandMean m = avg (columnMean m) := by
  simp only [grandMean, rowMean, columnMean, avg, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm (Fintype.card B : ℝ)]

theorem interaction_column_sum [Nonempty A] (m : A → B → ℝ) (b : B) :
    ∑ a, interaction m a b = 0 := by
  simp only [interaction, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [show (∑ a, m a b) = (Fintype.card A : ℝ) * columnMean m b from
      (card_mul_avg (fun a => m a b)).symm,
    show (∑ a, rowMean m a) = (Fintype.card A : ℝ) * grandMean m from
      (card_mul_avg (rowMean m)).symm]
  ring

/-- The between-cell variation decomposes into the two main effects and
interaction. The factors here are equally weighted. -/
theorem cell_decomposition [Nonempty A] [Nonempty B] (m : A → B → ℝ) :
    (∑ a, ∑ b, (m a b - grandMean m) ^ 2) =
      (∑ a, (Fintype.card B : ℝ) * (rowMean m a - grandMean m) ^ 2) +
      (∑ b, (Fintype.card A : ℝ) * (columnMean m b - grandMean m) ^ 2) +
      ∑ a, ∑ b, interaction m a b ^ 2 := by
  have hrow (a : A) :
      (∑ b, (m a b - grandMean m) ^ 2) = (∑ b, (m a b - rowMean m a) ^ 2) +
        (Fintype.card B : ℝ) * (rowMean m a - grandMean m) ^ 2 := by
    convert sum_shift_sq (fun b => m a b - rowMean m a) (centered_sum (m a))
      (rowMean m a - grandMean m) using 1
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hcol (b : B) :
      (∑ a, (m a b - rowMean m a) ^ 2) = (∑ a, interaction m a b ^ 2) +
        (Fintype.card A : ℝ) * (columnMean m b - grandMean m) ^ 2 := by
    convert sum_shift_sq (fun a => interaction m a b) (interaction_column_sum m b)
      (columnMean m b - grandMean m) using 1
    apply Finset.sum_congr rfl
    intro a _
    unfold interaction
    ring
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun a b => (m a b - rowMean m a) ^ 2)]
  simp_rw [hcol]
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun b a => interaction m a b ^ 2)]
  ring

def sse (y : A → B → K → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ i, (y a b i - cellMean y a b) ^ 2

def ssa (y : A → B → K → ℝ) : ℝ :=
  (Fintype.card K : ℝ) * ∑ a,
    (Fintype.card B : ℝ) * (rowMean (cellMean y) a - grandMean (cellMean y)) ^ 2

def ssb (y : A → B → K → ℝ) : ℝ :=
  (Fintype.card K : ℝ) * ∑ b,
    (Fintype.card A : ℝ) * (columnMean (cellMean y) b - grandMean (cellMean y)) ^ 2

def ssab (y : A → B → K → ℝ) : ℝ :=
  (Fintype.card K : ℝ) * ∑ a, ∑ b, interaction (cellMean y) a b ^ 2

def sst (y : A → B → K → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ i, (y a b i - grandMean (cellMean y)) ^ 2

/-- §13.2. Balanced two-way ANOVA sum-of-squares identity. -/
theorem balanced_anova [Nonempty A] [Nonempty B] [Nonempty K]
    (y : A → B → K → ℝ) : sst y = ssa y + ssb y + ssab y + sse y := by
  have h (a : A) (b : B) :
      (∑ i, (y a b i - grandMean (cellMean y)) ^ 2) =
        (∑ i, (y a b i - cellMean y a b) ^ 2) +
          (Fintype.card K : ℝ) * (cellMean y a b - grandMean (cellMean y)) ^ 2 := by
    convert sum_shift_sq (fun i => y a b i - cellMean y a b) (centered_sum (y a b))
      (cellMean y a b - grandMean (cellMean y)) using 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [sst, h, Finset.sum_add_distrib, ← Finset.mul_sum, sse]
  rw [cell_decomposition (cellMean y)]
  unfold ssa ssb ssab
  ring

def interactionDF (a b : ℕ) : ℕ := (a - 1) * (b - 1)

def errorDF (a b repetitions : ℕ) : ℕ := a * b * repetitions - a * b

theorem degrees_add (a b repetitions : ℕ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < repetitions) :
    (a - 1) + (b - 1) + interactionDF a b + errorDF a b repetitions =
      a * b * repetitions - 1 := by
  cases a <;> cases b <;> cases repetitions <;> simp_all [interactionDF, errorDF, Nat.mul_succ, Nat.succ_mul, Nat.add_mul]
  all_goals omega

def fRatio (effectSS errorSS : ℝ) (effectDF residualDF : ℕ) : ℝ :=
  (effectSS / effectDF) / (errorSS / residualDF)

/-- Exercise 13.3: 2 × 3, six observations per cell. -/
theorem exercise_design_df :
    interactionDF 2 3 = 2 ∧ errorDF 2 3 6 = 30 := by decide

/-- Example 13.11: four cells, 200 subjects per cell. -/
theorem treadmill_design_df :
    interactionDF 2 2 = 1 ∧ errorDF 2 2 200 = 796 := by decide

/-- An interaction contrast compares the change across one factor at two
levels of the other factor. It vanishes for every additive cell-mean model. -/
def differenceInDifferences (m : A → B → ℝ) (a₁ a₂ : A) (b₁ b₂ : B) : ℝ :=
  (m a₂ b₂ - m a₂ b₁) - (m a₁ b₂ - m a₁ b₁)

omit [Fintype A] [Fintype B] in
theorem additive_profiles_parallel (baseline : ℝ) (mainA : A → ℝ) (mainB : B → ℝ)
    (a₁ a₂ : A) (b₁ b₂ : B) :
    differenceInDifferences (fun a b => baseline + mainA a + mainB b) a₁ a₂ b₁ b₂ = 0 := by
  unfold differenceInDifferences
  ring

/-- Example 13.8, published home and fast-food cell means for 1978, 1991, 1996.
The endpoint changes are 28 and 60 calories respectively. -/
theorem soft_drink_interaction_contrast :
    differenceInDifferences (![![130, 133, 158], ![131, 143, 191]] :
      Fin 2 → Fin 3 → ℝ) 0 1 0 2 = 32 := by
  change (191 : ℝ) - 131 - (158 - 130) = 32
  norm_num

end
end Moore.Statistics.Chapter13
