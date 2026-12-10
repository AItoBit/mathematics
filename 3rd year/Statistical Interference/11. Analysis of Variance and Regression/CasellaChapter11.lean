import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Selected results from Casella and Berger, *Statistical Inference*, Chapter 11. -/

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace CasellaBerger.Chapter11

variable {I G : Type*}

/-- Arithmetic mean of a finite vector. -/
noncomputable def mean [Fintype I] (x : I → ℝ) : ℝ :=
  (∑ i, x i) / (Fintype.card I : ℝ)

private theorem card_pos_real [Fintype I] [Nonempty I] : 0 < (Fintype.card I : ℝ) := by
  exact_mod_cast Fintype.card_pos

theorem sum_centered [Fintype I] [Nonempty I] (x : I → ℝ) :
    (∑ i, (x i - mean x)) = 0 := by
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mean, mul_comm,
    div_mul_cancel₀ _ (card_pos_real (I := I)).ne', sub_self]

theorem centered_square_decomposition [Fintype I] [Nonempty I] (x : I → ℝ) (a : ℝ) :
    (∑ i, (x i - a)^2) =
      (∑ i, (x i - mean x)^2) + (Fintype.card I : ℝ) * (mean x - a)^2 := by
  calc
    _ = ∑ i, ((x i - mean x)^2 + (2 * (mean x - a)) * (x i - mean x) +
        (mean x - a)^2) := sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_centered, mul_zero,
        add_zero, sum_const, card_univ, nsmul_eq_mul]

section ANOVA

variable [Fintype G] {N : G → Type*} [∀ g, Fintype (N g)]

/-- Grand mean weighted by the individual group sizes. -/
noncomputable def grandMean (y : ∀ g, N g → ℝ) : ℝ :=
  (∑ g, ∑ j, y g j) / (∑ g, (Fintype.card (N g) : ℝ))

noncomputable def withinSS (y : ∀ g, N g → ℝ) : ℝ :=
  ∑ g, ∑ j, (y g j - mean (y g))^2

noncomputable def betweenSS (y : ∀ g, N g → ℝ) : ℝ :=
  ∑ g, (Fintype.card (N g) : ℝ) * (mean (y g) - grandMean y)^2

noncomputable def totalSS (y : ∀ g, N g → ℝ) : ℝ :=
  ∑ g, ∑ j, (y g j - grandMean y)^2

/-- One-way ANOVA decomposition, including unequal group sizes. -/
theorem anova_sum_squares [∀ g, Nonempty (N g)] (y : ∀ g, N g → ℝ) :
    totalSS y = withinSS y + betweenSS y := by
  unfold totalSS withinSS betweenSS
  simp_rw [centered_square_decomposition _ (grandMean y)]
  rw [sum_add_distrib]

/-- A common shift leaves the treatment contrasts unchanged. -/
theorem contrast_shift_invariant (a μ : G → ℝ) (ha : ∑ i, a i = 0) (c : ℝ) :
    (∑ i, a i * (μ i + c)) = ∑ i, a i * μ i := by
  simp_rw [mul_add, sum_add_distrib, ← sum_mul, ha, zero_mul, add_zero]

/-- The one-way ANOVA null is equivalent to the vanishing of all zero-sum contrasts. -/
theorem equal_means_iff_all_contrasts_zero (μ : G → ℝ) :
    (∀ i j, μ i = μ j) ↔ ∀ a : G → ℝ, (∑ i, a i) = 0 → (∑ i, a i * μ i) = 0 := by
  classical
  constructor
  · intro h a ha
    by_cases hG : Nonempty G
    · let i := Classical.choice hG
      simp_rw [h _ i, ← sum_mul, ha, zero_mul]
    · have : IsEmpty G := not_nonempty_iff.mp hG
      simp
  · intro h i j
    let a : G → ℝ := fun k ↦ (if k = i then 1 else 0) - (if k = j then 1 else 0)
    have ha : ∑ k, a k = 0 := by simp [a, sum_sub_distrib]
    have hz := h a ha
    exact sub_eq_zero.mp (by simpa [a, sub_mul, sum_sub_distrib] using hz)

/-- The weighted center used in the maximum-contrast calculation. -/
noncomputable def weightedCenter (c v : G → ℝ) : ℝ :=
  (∑ i, c i * v i) / (∑ i, c i)

noncomputable def weightedSpread (c v : G → ℝ) : ℝ :=
  ∑ i, c i * (v i - weightedCenter c v)^2

private theorem weighted_center_zero (c v : G → ℝ) (hc : (∑ i, c i) ≠ 0) :
    (∑ i, c i * (v i - weightedCenter c v)) = 0 := by
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
  unfold weightedCenter
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc, sub_self]

/-- The cross-multiplied sharp bound in the ANOVA maximum-contrast lemma. -/
theorem contrast_cauchy_bound (c v a : G → ℝ) (hc : ∀ i, 0 < c i)
    (ha : ∑ i, a i = 0) :
    (∑ i, a i * v i)^2 ≤ (∑ i, (a i)^2 / c i) * weightedSpread c v := by
  have he : (∑ i, a i * (v i - weightedCenter c v)) = ∑ i, a i * v i := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, ha, zero_mul, sub_zero]
  rw [← he]
  unfold weightedSpread
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i _ ↦ div_nonneg (sq_nonneg _) (hc i).le
  · exact fun i _ ↦ mul_nonneg (hc i).le (sq_nonneg _)
  · intro i _
    apply le_of_eq
    field_simp [(hc i).ne']


/-- The canonical contrast attains the ratio bound whenever the weighted spread
is positive. -/
theorem contrast_bound_attained [Nonempty G] (c v : G → ℝ) (hc : ∀ i, 0 < c i)
    (hs : 0 < weightedSpread c v) :
    let a := fun i ↦ c i * (v i - weightedCenter c v)
    (∑ i, a i) = 0 ∧ (∑ i, (a i)^2 / c i) > 0 ∧
      (∑ i, a i * v i)^2 / (∑ i, (a i)^2 / c i) = weightedSpread c v := by
  let a := fun i ↦ c i * (v i - weightedCenter c v)
  have hcs : 0 < ∑ i, c i := sum_pos (fun i _ ↦ hc i) univ_nonempty
  have ha : ∑ i, a i = 0 := weighted_center_zero c v hcs.ne'
  have hd : (∑ i, (a i)^2 / c i) = weightedSpread c v := by
    unfold weightedSpread
    apply sum_congr rfl
    intro i _
    dsimp [a]
    field_simp [(hc i).ne']

  have hn : (∑ i, a i * v i) = weightedSpread c v := by
    calc
      _ = ∑ i, (c i * (v i - weightedCenter c v)^2 + a i * weightedCenter c v) :=
        sum_congr rfl fun _ _ ↦ by dsimp [a]; ring
      _ = _ := by rw [sum_add_distrib, ← sum_mul, ha, zero_mul, add_zero, weightedSpread]
  refine ⟨ha, hd.symm ▸ hs, ?_⟩
  change (∑ i, a i * v i)^2 / (∑ i, (a i)^2 / c i) = _
  rw [hd, hn]
  field_simp [hs.ne']

end ANOVA

section Regression

variable [Fintype I]

/-- Centered cross-product sum, with no sample-size divisor. -/
noncomputable def cross (x y : I → ℝ) : ℝ :=
  ∑ i, (x i - mean x) * (y i - mean y)

noncomputable def ss (x : I → ℝ) : ℝ := ∑ i, (x i - mean x)^2

noncomputable def slope (x y : I → ℝ) : ℝ := cross x y / ss x

noncomputable def intercept (x y : I → ℝ) : ℝ := mean y - slope x y * mean x

noncomputable def rss (x y : I → ℝ) (a b : ℝ) : ℝ :=
  ∑ i, (y i - (a + b * x i))^2

noncomputable def regressionSS (x y : I → ℝ) : ℝ :=
  ∑ i, (intercept x y + slope x y * x i - mean y)^2

theorem regression_profile [Nonempty I] (x y : I → ℝ) (a b : ℝ) :
    rss x y a b =
      ss y - 2 * b * cross x y + b^2 * ss x +
        (Fintype.card I : ℝ) * (mean y - b * mean x - a)^2 := by
  let z : I → ℝ := fun i ↦ y i - b * x i
  have hm : mean z = mean y - b * mean x := by
    unfold mean z
    rw [sum_sub_distrib, ← mul_sum, sub_div, mul_div_assoc]
  have hcen : (∑ i, (z i - mean z)^2) = ss y - 2 * b * cross x y + b^2 * ss x := by
    calc
      _ = ∑ i, ((y i - mean y)^2 - (2 * b) * ((x i - mean x) * (y i - mean y)) +
          b^2 * (x i - mean x)^2) := sum_congr rfl fun i _ ↦ by
        rw [hm]
        dsimp [z]
        ring
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ss, ss, cross]
  have he : rss x y a b = ∑ i, (z i - a)^2 := by
    unfold rss
    exact sum_congr rfl fun i _ ↦ by dsimp [z]; ring
  rw [he, centered_square_decomposition, hcen, hm]

/-- Completing both squares gives the exact excess RSS over the fitted line. -/
theorem regression_excess_rss [Nonempty I] (x y : I → ℝ) (hx : 0 < ss x) (a b : ℝ) :
    rss x y a b = rss x y (intercept x y) (slope x y) +
      ss x * (b - slope x y)^2 +
        (Fintype.card I : ℝ) * (mean y - b * mean x - a)^2 := by
  rw [regression_profile x y a b, regression_profile x y (intercept x y) (slope x y)]
  unfold intercept slope
  field_simp [hx.ne']
  ring

theorem least_squares_minimizes [Nonempty I] (x y : I → ℝ) (hx : 0 < ss x) (a b : ℝ) :
    rss x y (intercept x y) (slope x y) ≤ rss x y a b := by
  rw [regression_excess_rss x y hx a b]
  exact (le_add_of_nonneg_right (mul_nonneg hx.le (sq_nonneg _))).trans
    (le_add_of_nonneg_right (mul_nonneg (card_pos_real (I := I)).le (sq_nonneg _)))

theorem least_squares_unique [Nonempty I] (x y : I → ℝ) (hx : 0 < ss x) {a b : ℝ}
    (h : rss x y a b ≤ rss x y (intercept x y) (slope x y)) :
    a = intercept x y ∧ b = slope x y := by
  rw [regression_excess_rss x y hx] at h
  have ha : 0 ≤ (Fintype.card I : ℝ) * (mean y - b * mean x - a)^2 :=
    mul_nonneg (card_pos_real (I := I)).le (sq_nonneg _)
  have hb : 0 ≤ ss x * (b - slope x y)^2 := mul_nonneg hx.le (sq_nonneg _)
  have h₁ : ss x * (b - slope x y)^2 = 0 := le_antisymm (by linarith) hb
  have h₂ : (Fintype.card I : ℝ) * (mean y - b * mean x - a)^2 = 0 :=
    le_antisymm (by linarith) ha
  have hb' : b = slope x y := by
    have hz := (mul_eq_zero.mp h₁).resolve_left hx.ne'
    exact sub_eq_zero.mp (by simpa using hz)
  have ha' := (mul_eq_zero.mp h₂).resolve_left (card_pos_real (I := I)).ne'
  have hz : mean y - b * mean x - a = 0 := by simpa using ha'
  exact ⟨((sub_eq_zero.mp hz).symm).trans (by rw [hb', intercept]), hb'⟩

theorem regression_ss_formula (x y : I → ℝ) :
    regressionSS x y = (slope x y)^2 * ss x := by
  unfold regressionSS intercept ss
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Regression total sum of squares equals explained plus residual sum of squares. -/
theorem regression_sum_squares [Nonempty I] (x y : I → ℝ) (hx : 0 < ss x) :
    ss y = regressionSS x y + rss x y (intercept x y) (slope x y) := by
  rw [regression_ss_formula, regression_profile]
  unfold intercept slope
  field_simp [hx.ne']
  ring

theorem r_squared_eq [Nonempty I] (x y : I → ℝ) (hx : 0 < ss x) (hy : 0 < ss y) :
    regressionSS x y / ss y = (cross x y)^2 / (ss x * ss y) := by
  rw [regression_ss_formula]
  unfold slope
  field_simp [hx.ne', hy.ne']

theorem r_squared_range [Nonempty I] (x y : I → ℝ) (hx : 0 < ss x) (hy : 0 < ss y) :
    0 ≤ regressionSS x y / ss y ∧ regressionSS x y / ss y ≤ 1 := by
  refine ⟨div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) hy.le, ?_⟩
  apply (div_le_iff₀ hy).mpr
  rw [one_mul, regression_sum_squares x y hx]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The weights of the least-squares slope as a linear combination of responses. -/
noncomputable def slopeWeights (x : I → ℝ) (i : I) : ℝ :=
  (x i - mean x) / ss x

theorem slope_as_weighted_sum [Nonempty I] (x y : I → ℝ) :
    slope x y = ∑ i, slopeWeights x i * y i := by
  unfold slope slopeWeights cross
  simp_rw [div_mul_eq_mul_div, ← sum_div, mul_sub, sum_sub_distrib, ← sum_mul,
    sum_centered, zero_mul, sub_zero]

theorem slope_weights_properties [Nonempty I] (x : I → ℝ) (hx : 0 < ss x) :
    (∑ i, slopeWeights x i) = 0 ∧ (∑ i, slopeWeights x i * x i) = 1 ∧
      (∑ i, (slopeWeights x i)^2) = 1 / ss x := by
  have hss : (∑ i, (x i - mean x) * x i) = ss x := by
    calc
      _ = ∑ i, ((x i - mean x)^2 + (x i - mean x) * mean x) :=
        sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [sum_add_distrib, ← sum_mul, sum_centered, zero_mul, add_zero, ss]
  unfold slopeWeights
  refine ⟨by rw [← sum_div, sum_centered, zero_div], ?_, ?_⟩
  · simp_rw [div_mul_eq_mul_div, ← sum_div, hss, div_self hx.ne']
  · simp_rw [div_pow, ← sum_div]
    change ss x / (ss x)^2 = 1 / ss x
    field_simp [hx.ne']

/-- Any linear unbiased slope estimator has squared weight norm at least 1/Sxx. -/
theorem slope_weights_minimum (x d : I → ℝ) (hx : 0 < ss x)
    (h₀ : ∑ i, d i = 0) (h₁ : ∑ i, d i * x i = 1) :
    1 / ss x ≤ ∑ i, (d i)^2 := by
  have he : (∑ i, d i * (x i - mean x)) = 1 := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, h₀, zero_mul, sub_zero, h₁]
  have hc := sum_mul_sq_le_sq_mul_sq univ d (fun i ↦ x i - mean x)
  rw [he, one_pow] at hc
  exact (div_le_iff₀ hx).mpr hc

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Variance of a linear combination in the homoscedastic, uncorrelated model. -/
theorem regression_weighted_variance [IsProbabilityMeasure P]
    (Y : I → Ω → ℝ) (d : I → ℝ) (v : ℝ) (hY : ∀ i, MemLp (Y i) 2 P)
    (hv : ∀ i, Var[Y i; P] = v) (hc : ∀ i j, i ≠ j → cov[Y i, Y j; P] = 0) :
    Var[fun w ↦ ∑ i, d i * Y i w; P] = v * ∑ i, (d i)^2 := by
  classical
  rw [variance_fun_sum (fun i ↦ (hY i).const_mul (d i)), mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · rw [covariance_self ((hY i).const_mul (d i)).aemeasurable, variance_const_mul, hv, mul_comm]
  · intro j _ hj
    simp only [covariance_const_mul_left, covariance_const_mul_right, hc i j hj.symm, mul_zero]
  · simp

/-- The least-squares slope is unbiased in the fixed-design linear mean model. -/
theorem slope_unbiased [Nonempty I]
    (x : I → ℝ) (hx : 0 < ss x) (Y : I → Ω → ℝ) (a b : ℝ)
    (hY : ∀ i, Integrable (Y i) P) (hm : ∀ i, P[Y i] = a + b * x i) :
    (∫ w, slope x (fun i ↦ Y i w) ∂P) = b := by
  have hw := slope_weights_properties x hx
  simp_rw [slope_as_weighted_sum]
  rw [integral_finsetSum _ (fun i _ ↦ (hY i).const_mul (slopeWeights x i))]
  simp_rw [integral_const_mul, hm, mul_add, sum_add_distrib, ← sum_mul, hw.1, zero_mul, zero_add]
  calc
    _ = ∑ i, b * (slopeWeights x i * x i) := sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by rw [← mul_sum, hw.2.1, mul_one]

/-- The slope's model variance is the common error variance divided by Sxx. -/
theorem slope_variance [Nonempty I] [IsProbabilityMeasure P]
    (x : I → ℝ) (hx : 0 < ss x) (Y : I → Ω → ℝ) (v : ℝ)
    (hY : ∀ i, MemLp (Y i) 2 P)
    (hv : ∀ i, Var[Y i; P] = v) (hc : ∀ i j, i ≠ j → cov[Y i, Y j; P] = 0) :
    Var[fun w ↦ slope x (fun i ↦ Y i w); P] = v / ss x := by
  simp_rw [slope_as_weighted_sum]
  rw [regression_weighted_variance Y _ v hY hv hc, (slope_weights_properties x hx).2.2]
  simp [div_eq_mul_inv]

/-- Minimum variance among linear slope estimators satisfying the two
fixed-design unbiasedness constraints. -/
theorem slope_minimum_variance [Nonempty I] [IsProbabilityMeasure P]
    (x d : I → ℝ) (hx : 0 < ss x) (Y : I → Ω → ℝ) (v : ℝ) (hv₀ : 0 ≤ v)
    (hY : ∀ i, MemLp (Y i) 2 P)
    (hv : ∀ i, Var[Y i; P] = v) (hc : ∀ i j, i ≠ j → cov[Y i, Y j; P] = 0)
    (h₀ : ∑ i, d i = 0) (h₁ : ∑ i, d i * x i = 1) :
    Var[fun w ↦ slope x (fun i ↦ Y i w); P] ≤ Var[fun w ↦ ∑ i, d i * Y i w; P] := by
  rw [slope_variance x hx Y v hY hv hc, regression_weighted_variance Y d v hY hv hc]
  simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left (slope_weights_minimum x d hx h₀ h₁) hv₀

end Moments

end Regression

end CasellaBerger.Chapter11
