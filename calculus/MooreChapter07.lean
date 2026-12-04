import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Introduction to the Practice of Statistics — Chapter 7
Moore, McCabe, and Craig, sixth edition. Selected results and examples from
"Inference for Distributions", §§7.1–7.3. The Student t and F reference laws
are inputs to the tail calculations. Welch's approximation is not asserted
as an exact sampling law.
-/

open MeasureTheory Set

namespace Moore.Statistics.Chapter07

noncomputable section

def oneSampleSE (s : ℝ) (n : ℕ) : ℝ := s / Real.sqrt n

def tStatistic (estimate nullValue se : ℝ) : ℝ := (estimate - nullValue) / se

def tInterval (estimate se critical : ℝ) : Set ℝ :=
  Icc (estimate - critical * se) (estimate + critical * se)

theorem tInterval_iff (estimate target se critical : ℝ) (hse : 0 < se) :
    target ∈ tInterval estimate se critical ↔ |tStatistic estimate target se| ≤ critical := by
  rw [abs_le, tStatistic, le_div_iff₀ hse, div_le_iff₀ hse, neg_mul]
  change (_ ≤ target ∧ target ≤ _) ↔ _
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- A pivotal reference law transfers its central mass to interval coverage.
The standard error may vary with the observed sample. -/
theorem tInterval_coverage {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (reference : Measure ℝ) (estimate se : Ω → ℝ) (target critical : ℝ)
    (hse : ∀ ω, 0 < se ω)
    (hm : Measurable (fun ω => tStatistic (estimate ω) target (se ω)))
    (hlaw : P.map (fun ω => tStatistic (estimate ω) target (se ω)) = reference) :
    P {ω | target ∈ tInterval (estimate ω) (se ω) critical} = reference (Icc (-critical) critical) := by
  have he : {ω | target ∈ tInterval (estimate ω) (se ω) critical} =
      (fun ω => tStatistic (estimate ω) target (se ω)) ⁻¹' Icc (-critical) critical := by
    ext ω
    exact (tInterval_iff _ _ _ _ (hse ω)).trans abs_le
  rw [he, ← Measure.map_apply hm measurableSet_Icc, hlaw]

def upperTail (reference : Measure ℝ) (observed : ℝ) := reference (Ici observed)

def twoSidedTail (reference : Measure ℝ) (observed : ℝ) :=
  reference {x | |observed| ≤ |x|}

theorem twoSidedTail_antitone (reference : Measure ℝ) {x y : ℝ} (h : |x| ≤ |y|) :
    twoSidedTail reference y ≤ twoSidedTail reference x :=
  measure_mono (fun _ hx => h.trans hx)

/-- Example 7.2. The statistic computed from the book's rounded summary
lies between the two absolute t cutoffs used in the table. -/
theorem cell_phone_t_bracket :
    (2517 / 1000 : ℝ) < |tStatistic 5 (83 / 10) (oneSampleSE (363 / 100) 8)| ∧
      |tStatistic 5 (83 / 10) (oneSampleSE (363 / 100) 8)| < 2998 / 1000 := by
  have hs : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
  have hsq : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hlo : (14 / 5 : ℝ) < Real.sqrt 8 := by nlinarith
  have hhi : Real.sqrt 8 < (29 / 10 : ℝ) := by nlinarith
  simp only [tStatistic, oneSampleSE, Nat.cast_ofNat, div_div_eq_mul_div]
  rw [abs_of_neg (show (5 - 83 / 10 : ℝ) * Real.sqrt 8 * 100 / 363 < 0 by linarith)]
  constructor <;> linarith

/-- The table entries in Example 7.2 bound the two-sided P-value. -/
theorem cell_phone_p_bracket (reference : Measure ℝ)
    (hlo : twoSidedTail reference (2517 / 1000) = 4 / 100)
    (hhi : twoSidedTail reference (2998 / 1000) = 2 / 100) :
    let t := tStatistic 5 (83 / 10) (oneSampleSE (363 / 100) 8)
    2 / 100 ≤ twoSidedTail reference t ∧ twoSidedTail reference t ≤ 4 / 100 := by
  dsimp
  rw [← hhi, ← hlo]
  have h₁ : |(2517 / 1000 : ℝ)| ≤
      |tStatistic 5 (83 / 10) (oneSampleSE (363 / 100) 8)| := by
    rw [abs_of_pos (show (0 : ℝ) < 2517 / 1000 by norm_num)]
    exact cell_phone_t_bracket.1.le
  have h₂ : |tStatistic 5 (83 / 10) (oneSampleSE (363 / 100) 8)| ≤
      |(2998 / 1000 : ℝ)| := by
    rw [abs_of_pos (show (0 : ℝ) < 2998 / 1000 by norm_num)]
    exact cell_phone_t_bracket.2.le
  exact ⟨twoSidedTail_antitone reference h₂, twoSidedTail_antitone reference h₁⟩

section MatchedPairs

def pairedDifferences (xs : List (ℚ × ℚ)) : List ℚ := xs.map fun (x, y) => x - y

def nonzeroSigns (xs : List ℚ) : List Bool :=
  (xs.filter fun x => x != 0).map fun x => decide (0 < x)

theorem nonzeroSigns_length (xs : List ℚ) :
    (nonzeroSigns xs).length = (xs.filter fun x => x != 0).length := by
  simp [nonzeroSigns]

/-- Upper-tail sign-test probability under independent fair signs.
The caller supplies the count after dropping tied pairs. -/
def signTestUpper (n positive : ℕ) : ℚ :=
  (∑ k ∈ Finset.Icc positive n, (n.choose k : ℚ)) / (2 : ℚ) ^ n

/-- Example 7.12, 14 positive differences in 15 non-tied pairs. -/
theorem moon_days_sign_test : signTestUpper 15 14 = 1 / 2048 := by decide +kernel

end MatchedPairs

section TwoSample

def unpooledSE (s₁ s₂ : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  Real.sqrt (s₁ ^ 2 / n₁ + s₂ ^ 2 / n₂)

theorem unpooledSE_swap (s₁ s₂ : ℝ) (n₁ n₂ : ℕ) :
    unpooledSE s₁ s₂ n₁ n₂ = unpooledSE s₂ s₁ n₂ n₁ := by
  simp [unpooledSE, add_comm]

/-- Welch–Satterthwaite degrees of freedom from the two variance
contributions a=s₁²/n₁, b=s₂²/n₂ and individual degrees d₁,d₂. -/
def welchDF (a b d₁ d₂ : ℝ) : ℝ := (a + b) ^ 2 / (a ^ 2 / d₁ + b ^ 2 / d₂)

theorem welchDF_upper (a b d₁ d₂ : ℝ) (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (hden : 0 < a ^ 2 / d₁ + b ^ 2 / d₂) : welchDF a b d₁ d₂ ≤ d₁ + d₂ := by
  rw [welchDF, div_le_iff₀ hden]
  have he : (d₁ + d₂) * (a ^ 2 / d₁ + b ^ 2 / d₂) - (a + b) ^ 2 =
      (a * d₂ - b * d₁) ^ 2 / (d₁ * d₂) := by
    field_simp
    ring
  linarith [div_nonneg (sq_nonneg (a * d₂ - b * d₁)) (mul_nonneg h₁.le h₂.le)]

/-- Example 7.18 uses the reported standard deviations before rounding
the computed degrees of freedom. -/
theorem reading_assessment_welch :
    (378 / 10 : ℝ) < welchDF ((1101 / 100)^2 / 21) ((1715 / 100)^2 / 23) 20 22 ∧
      welchDF ((1101 / 100)^2 / 21) ((1715 / 100)^2 / 23) 20 22 < 38 := by
  norm_num [welchDF]

/-- The pooled variance uses degrees-of-freedom weights, with a common
population variance assumed when using the pooled t procedure. -/
def pooledVariance (v₁ v₂ : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  (((n₁ - 1 : ℕ) : ℝ) * v₁ + ((n₂ - 1 : ℕ) : ℝ) * v₂) /
    (((n₁ - 1 : ℕ) : ℝ) + ((n₂ - 1 : ℕ) : ℝ))

def pooledSE (s₁ s₂ : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  Real.sqrt (pooledVariance (s₁ ^ 2) (s₂ ^ 2) n₁ n₂ * ((n₁ : ℝ)⁻¹ + (n₂ : ℝ)⁻¹))

theorem pooledVariance_equal (v : ℝ) {n₁ n₂ : ℕ} (h₁ : 1 < n₁) :
    pooledVariance v v n₁ n₂ = v := by
  have hpos : 0 < n₁ - 1 := by omega
  have hp : 0 < ((n₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hpos
  have hn : ((n₁ - 1 : ℕ) : ℝ) + ((n₂ - 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [pooledVariance, ← add_mul, mul_div_cancel_left₀ _ hn]

theorem pooled_degrees_of_freedom (n₁ n₂ : ℕ) (h₁ : 1 ≤ n₁) (h₂ : 1 ≤ n₂) :
    (n₁ - 1) + (n₂ - 1) = n₁ + n₂ - 2 := by omega

end TwoSample

section Spread

/-- §7.3. The F statistic keeps the order of the numerator and denominator. -/
def fStatistic (v₁ v₂ : ℝ) : ℝ := v₁ / v₂

theorem fStatistic_swap (v₁ v₂ : ℝ) :
    fStatistic v₂ v₁ = (fStatistic v₁ v₂)⁻¹ := by simp [fStatistic]

/-- Example 7.22. The variance ratio is below the tabulated cutoff 2.35. -/
theorem calcium_f_comparison :
    (219 / 100 : ℝ) < fStatistic ((8743 / 1000)^2) ((5901 / 1000)^2) ∧
      fStatistic ((8743 / 1000)^2) ((5901 / 1000)^2) < 235 / 100 := by
  norm_num [fStatistic]

end Spread

end

end Moore.Statistics.Chapter07
