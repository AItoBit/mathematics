import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt

/-!
# Introduction to the Practice of Statistics — Chapter 11
Moore, McCabe, and Craig, sixth edition, §§11.1–11.2.
Finite least-squares algebra and selected numerical examples. The reference
quantiles and the coefficient standard errors used for inference are inputs.
-/

open scoped BigOperators

namespace Moore.Statistics.Chapter11

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

def predict (intercept : ℝ) (coeff predictor : J → ℝ) : ℝ :=
  intercept + ∑ j, coeff j * predictor j

theorem holding_other_predictors_fixed [DecidableEq J] (a : ℝ) (b x : J → ℝ)
    (j : J) (changeBy : ℝ) :
    predict a b (Function.update x j (x j + changeBy)) - predict a b x =
      b j * changeBy := by
  unfold predict
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · simp
    ring
  · intro i _ hi
    simp [Function.update_of_ne hi]
  · simp

def fitted (design : I → J → ℝ) (intercept : ℝ) (coeff : J → ℝ) (i : I) : ℝ :=
  predict intercept coeff (design i)

def residual (y fit : I → ℝ) (i : I) : ℝ := y i - fit i

def errorSS (y fit : I → ℝ) : ℝ := ∑ i, residual y fit i ^ 2

def mean (y : I → ℝ) : ℝ := (∑ i, y i) / Fintype.card I

def totalSS (y : I → ℝ) : ℝ := ∑ i, (y i - mean y) ^ 2

def modelSS (y fit : I → ℝ) : ℝ := ∑ i, (fit i - mean y) ^ 2

/-- Orthogonality to the intercept column and every predictor column. -/
def NormalEquations (design : I → J → ℝ) (y fit : I → ℝ) : Prop :=
  (∑ i, residual y fit i) = 0 ∧
    ∀ j, (∑ i, residual y fit i * design i j) = 0

theorem residual_orthogonal_to_fit (design : I → J → ℝ) (y fit : I → ℝ)
    (h : NormalEquations design y fit) (a : ℝ) (b : J → ℝ) :
    (∑ i, residual y fit i * fitted design a b i) = 0 := by
  simp only [fitted, predict, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h.1,
    zero_mul, zero_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hz (j : J) : (∑ i, residual y fit i * (b j * design i j)) = 0 := by
    simp_rw [show ∀ u v w : ℝ, u * (v * w) = v * (u * w) from fun u v w => by ring,
      ← Finset.mul_sum, h.2, mul_zero]
  exact Finset.sum_eq_zero fun j _ => hz j

private theorem cross_zero (y fit g : I → ℝ)
    (hfit : (∑ i, residual y fit i * fit i) = 0)
    (hg : (∑ i, residual y fit i * g i) = 0) :
    (∑ i, residual y fit i * (fit i - g i)) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, hfit, hg, sub_self]

theorem loss_decomposition (design : I → J → ℝ) (y : I → ℝ)
    (a a' : ℝ) (b b' : J → ℝ) (h : NormalEquations design y (fitted design a b)) :
    errorSS y (fitted design a' b') = errorSS y (fitted design a b) +
      ∑ i, (fitted design a b i - fitted design a' b' i) ^ 2 := by
  let f := fitted design a b
  let g := fitted design a' b'
  have hz := cross_zero y f g (residual_orthogonal_to_fit design y f h a b)
    (residual_orthogonal_to_fit design y f h a' b')
  change errorSS y g = errorSS y f + ∑ i, (f i - g i) ^ 2
  calc
    _ = ∑ i, (residual y f i ^ 2 + (f i - g i) ^ 2 +
        2 * (residual y f i * (f i - g i))) := by
      unfold errorSS
      apply Finset.sum_congr rfl
      intro i _
      unfold residual
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, add_zero,
        Finset.sum_add_distrib]
      rfl

/-- The normal equations give a least-squares solution. -/
theorem normal_equations_minimize (design : I → J → ℝ) (y : I → ℝ)
    (a a' : ℝ) (b b' : J → ℝ) (h : NormalEquations design y (fitted design a b)) :
    errorSS y (fitted design a b) ≤ errorSS y (fitted design a' b') := by
  rw [loss_decomposition design y a a' b b' h]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- With an intercept, the total, model, and error sums of squares satisfy
the ANOVA decomposition. -/
theorem anova_decomposition (design : I → J → ℝ) (y : I → ℝ)
    (a : ℝ) (b : J → ℝ) (h : NormalEquations design y (fitted design a b)) :
    totalSS y = modelSS y (fitted design a b) + errorSS y (fitted design a b) := by
  let f := fitted design a b
  have hz : (∑ i, residual y f i * (f i - mean y)) = 0 := by
    have hf : (∑ i, residual y f i * f i) = 0 :=
      residual_orthogonal_to_fit design y f h a b
    have hr : (∑ i, residual y f i) = 0 := h.1
    rw [show (∑ i, residual y f i * (f i - mean y)) =
      (∑ i, residual y f i * f i) - (∑ i, residual y f i) * mean y by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul],
      hf, hr, zero_mul, sub_self]
  change totalSS y = modelSS y f + errorSS y f
  calc
    _ = ∑ i, ((f i - mean y) ^ 2 + residual y f i ^ 2 +
        2 * (residual y f i * (f i - mean y))) := by
      unfold totalSS
      apply Finset.sum_congr rfl
      intro i _
      unfold residual
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, add_zero,
        Finset.sum_add_distrib]
      rfl

def residualDF (n p : ℕ) : ℕ := n - p - 1

theorem degrees_of_freedom_add (n p : ℕ) (h : p + 1 ≤ n) :
    p + residualDF n p = n - 1 := by
  unfold residualDF
  omega

def modelF (ssm sse : ℝ) (p errorDF : ℕ) : ℝ :=
  (ssm / p) / (sse / errorDF)

def determination (ssm sst : ℝ) : ℝ := ssm / sst

theorem determination_bounds (design : I → J → ℝ) (y : I → ℝ)
    (a : ℝ) (b : J → ℝ) (h : NormalEquations design y (fitted design a b))
    (ht : 0 < totalSS y) :
    0 ≤ determination (modelSS y (fitted design a b)) (totalSS y) ∧
      determination (modelSS y (fitted design a b)) (totalSS y) ≤ 1 := by
  unfold determination
  have hm : 0 ≤ modelSS y (fitted design a b) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : 0 ≤ errorSS y (fitted design a b) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨div_nonneg hm ht.le, (div_le_one ht).mpr
    (by rw [anova_decomposition design y a b h]; exact le_add_of_nonneg_right he)⟩

def coefficientT (coefficient se : ℝ) : ℝ := coefficient / se

def coefficientInterval (coefficient se critical : ℝ) : Set ℝ :=
  Set.Icc (coefficient - critical * se) (coefficient + critical * se)

theorem reject_zero_iff (coefficient se critical : ℝ) (hse : 0 < se) :
    critical < |coefficientT coefficient se| ↔
      0 ∉ coefficientInterval coefficient se critical := by
  rw [← not_le, abs_le, coefficientT, le_div_iff₀ hse, div_le_iff₀ hse, neg_mul]
  apply not_congr
  change (_ ≤ _ ∧ _ ≤ _) ↔ (_ ≤ _ ∧ _ ≤ _)
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- Exercise 11.2. -/
theorem prediction_exercise :
    predict (-14 / 10) (![26 / 10, -23 / 10] : Fin 2 → ℝ) ![4, 2] = 22 / 5 ∧
      predict (-14 / 10) (![26 / 10, -23 / 10] : Fin 2 → ℝ) ![6, 2] -
        predict (-14 / 10) (![26 / 10, -23 / 10] : Fin 2 → ℝ) ![4, 2] = 26 / 5 := by
  norm_num [predict, Fin.sum_univ_succ]

/-- Exercise 11.4. -/
theorem anova_exercise :
    modelF 175 (1015 - 175) 5 60 = 5 / 2 ∧ determination 175 1015 = 35 / 203 := by
  norm_num [modelF, determination]

/-- §11.2. The prediction from the printed, rounded GPA coefficients. -/
theorem gpa_prediction :
    predict (590 / 1000) (![169 / 1000, 34 / 1000, 45 / 1000] : Fin 3 → ℝ)
      ![9, 8, 7] = 1349 / 500 := by norm_num [predict, Fin.sum_univ_succ]

theorem gpa_anova_df :
    224 - 1 = (223 : ℕ) ∧ residualDF 224 3 = 220 := by decide

/-- The two-grade model explains more than three times the fraction
of variation reported for the SAT-only model. -/
theorem college_reported_rSquared_comparison :
    (3 : ℝ) * (634 / 10000) < 2016 / 10000 := by norm_num

end
end Moore.Statistics.Chapter11
