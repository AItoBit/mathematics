import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Spivak, Calculus, Chapter 11: Significance of the Derivative

The nine principal theorems, three corollaries, and selected exercises and
convexity appendix results. Statements are original Lean formulations rather
than transcriptions of the textbook. Real derivatives are represented by
Mathlib's `deriv` and `HasDerivAt`; `deriv` is totalized to zero at points
without a derivative, so differentiability hypotheses are retained where needed.
The exercise declarations preserve the original exercise numbering, but not
every exercise or subpart is covered.
-/

open Set Filter
open scoped Topology

namespace Spivak.Calculus.Chapter11

/-- Theorem 1: a differentiable interior extremum is stationary. -/
theorem theorem1_max {f : ℝ → ℝ} {a b x d : ℝ}
    (hx : x ∈ Ioo a b) (h : IsMaxOn f (Ioo a b) x)
    (hd : HasDerivAt f d x) : d = 0 := by
  rw [← hd.deriv]
  exact (h.isLocalMax (isOpen_Ioo.mem_nhds hx)).deriv_eq_zero

theorem theorem1_min {f : ℝ → ℝ} {a b x d : ℝ}
    (hx : x ∈ Ioo a b) (h : IsMinOn f (Ioo a b) x)
    (hd : HasDerivAt f d x) : d = 0 := by
  rw [← hd.deriv]
  exact (h.isLocalMin (isOpen_Ioo.mem_nhds hx)).deriv_eq_zero

/-- Theorem 2: Fermat's stationary point theorem. -/
theorem theorem2_max {f : ℝ → ℝ} {x d : ℝ}
    (h : IsLocalMax f x) (hd : HasDerivAt f d x) : d = 0 := by
  rw [← hd.deriv]
  exact h.deriv_eq_zero

theorem theorem2_min {f : ℝ → ℝ} {x d : ℝ}
    (h : IsLocalMin f x) (hd : HasDerivAt f d x) : d = 0 := by
  rw [← hd.deriv]
  exact h.deriv_eq_zero

/-- Theorem 3: Rolle's theorem. -/
theorem theorem3_rolle (f : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
    (he : f a = f b) : ∃ c ∈ Ioo a b, deriv f c = 0 := by
  obtain ⟨c, hm, h⟩ := exists_deriv_eq_slope f hab hc hd
  exact ⟨c, hm, by simpa [he] using h⟩

/-- Theorem 4: the mean value theorem. -/
theorem theorem4_mean_value (f : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ c ∈ Ioo a b, deriv f c = (f b - f a) / (b - a) :=
  exists_deriv_eq_slope f hab hc hd

theorem increasing_of_positive_deriv {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, 0 < deriv f x) :
    StrictMonoOn f (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) hc (by simpa only [interior_Icc] using hd)

theorem nondecreasing_of_nonnegative_deriv {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
    (hs : ∀ x ∈ Ioo a b, 0 ≤ deriv f x) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
    (by simpa only [interior_Icc] using hd) (by simpa only [interior_Icc] using hs)

/-- Corollary 1: zero derivative on an open interval implies constancy. -/
theorem constant_of_zero_deriv {f : ℝ → ℝ} {a b : ℝ}
    (hd : DifferentiableOn ℝ f (Ioo a b)) (hz : ∀ x ∈ Ioo a b, deriv f x = 0) :
    ∃ c : ℝ, ∀ x ∈ Ioo a b, f x = c :=
  isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected hd hz

/-- Corollary 2: functions with equal derivatives differ by a constant. -/
theorem difference_constant_of_equal_deriv {f g : ℝ → ℝ} {a b : ℝ}
    (hf : DifferentiableOn ℝ f (Ioo a b)) (hg : DifferentiableOn ℝ g (Ioo a b))
    (he : ∀ x ∈ Ioo a b, deriv f x = deriv g x) :
    ∃ c : ℝ, ∀ x ∈ Ioo a b, f x = g x + c :=
  isOpen_Ioo.exists_eq_add_of_deriv_eq (convex_Ioo a b).isPreconnected hf hg he

/-- Corollary 3: a negative derivative implies strict decrease. -/
theorem decreasing_of_negative_deriv {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, deriv f x < 0) :
    StrictAntiOn f (Icc a b) :=
  strictAntiOn_of_deriv_neg (convex_Icc a b) hc (by simpa only [interior_Icc] using hd)

/-- Theorem 5: the second derivative test. -/
theorem theorem5_min {f : ℝ → ℝ} {x : ℝ} (hc : ContinuousAt f x)
    (hd : deriv f x = 0) (hs : 0 < deriv (deriv f) x) : IsLocalMin f x :=
  isLocalMin_of_deriv_deriv_pos hs hd hc

theorem theorem5_max {f : ℝ → ℝ} {x : ℝ} (hc : ContinuousAt f x)
    (hd : deriv f x = 0) (hs : deriv (deriv f) x < 0) : IsLocalMax f x :=
  isLocalMax_of_deriv_deriv_neg hs hd hc

/-- Theorem 6: the necessary second derivative condition at a local minimum. -/
theorem theorem6_min {f : ℝ → ℝ} {a : ℝ} (h : IsLocalMin f a)
    (hd : DifferentiableAt ℝ f a) : 0 ≤ deriv (deriv f) a := by
  by_contra! hn
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_neg hn h.deriv_eq_zero
  have hr := deriv_neg_right_of_sign_deriv (nhdsWithin_le_nhds hs)
  have hm : ∀ᶠ x in 𝓝[>] a, f a ≤ f x := nhdsWithin_le_nhds h
  obtain ⟨b, hb, hh⟩ := (nhdsGT_basis a).eventually_iff.mp (hr.and hm)
  let c := (a+b)/2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hcf : ContinuousOn f (Icc a c) := by
    intro x hx
    by_cases he : x = a
    · subst x
      exact hd.continuousAt.continuousWithinAt
    · exact (differentiableAt_of_deriv_ne_zero (hh ⟨lt_of_le_of_ne hx.1 (Ne.symm he), hx.2.trans_lt hcb⟩).1.ne).continuousAt.continuousWithinAt
  have hs' : StrictAntiOn f (Icc a c) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc a c) hcf
    rw [interior_Icc]
    intro x hx
    exact (hh ⟨hx.1, hx.2.trans hcb⟩).1
  exact (not_lt_of_ge (hh ⟨hac, hcb⟩).2)
    (hs' ⟨le_rfl, hac.le⟩ ⟨hac.le, le_rfl⟩ hac)

theorem theorem6_max {f : ℝ → ℝ} {a : ℝ} (h : IsLocalMax f a)
    (hd : DifferentiableAt ℝ f a) : deriv (deriv f) a ≤ 0 := by
  have hn := theorem6_min h.neg hd.neg
  simpa [deriv.neg] using hn

/-- Theorem 7: extension of a derivative across a missing point. -/
theorem theorem7_derivative_limit {f : ℝ → ℝ} {a l : ℝ}
    (hc : ContinuousAt f a) (hd : ∀ᶠ x in 𝓝[≠] a, DifferentiableAt ℝ f x)
    (hl : Tendsto (deriv f) (𝓝[≠] a) (𝓝 l)) : HasDerivAt f l a := by
  have h1 : Tendsto (fun x => f x - f a) (𝓝[≠] a) (𝓝 0) := by
    have hf : Tendsto f (𝓝[≠] a) (𝓝 (f a)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    have hg : Tendsto (fun _ : ℝ => f a) (𝓝[≠] a) (𝓝 (f a)) := tendsto_const_nhds
    simpa using hf.sub hg
  have h2 : Tendsto (fun x : ℝ => x - a) (𝓝[≠] a) (𝓝 0) := by
    have hf : Tendsto (fun x : ℝ => x) (𝓝[≠] a) (𝓝 a) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hg : Tendsto (fun _ : ℝ => a) (𝓝[≠] a) (𝓝 a) := tendsto_const_nhds
    simpa using hf.sub hg
  have h3 : ∀ᶠ x in 𝓝[≠] a, DifferentiableAt ℝ (fun y => f y - f a) x :=
    hd.mono fun x hx => hx.sub_const _
  have h4 : ∀ᶠ x in 𝓝[≠] a, deriv (fun y : ℝ => y - a) x ≠ 0 := by
    filter_upwards with x
    simp
  have h5 : Tendsto (fun x => deriv (fun y => f y - f a) x /
    deriv (fun y : ℝ => y - a) x) (𝓝[≠] a) (𝓝 l) := by
    simpa using hl
  rw [hasDerivAt_iff_tendsto_slope]
  simpa only [slope_fun_def_field] using deriv.lhopital_zero_nhdsNE h3 h4 h1 h2 h5

/-- Theorem 8: Cauchy's mean value theorem. -/
theorem theorem8_cauchy (f g : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hfd : DifferentiableOn ℝ f (Ioo a b)) (hgd : DifferentiableOn ℝ g (Ioo a b)) :
    ∃ c ∈ Ioo a b, (g b - g a) * deriv f c = (f b - f a) * deriv g c :=
  exists_ratio_deriv_eq_ratio_slope f hab hf hfd g hg hgd

/-- Theorem 9: L'Hopital's rule for the zero-over-zero case. -/
theorem theorem9_lhopital {f g : ℝ → ℝ} {a l : ℝ}
    (hdf : ∀ᶠ x in 𝓝[≠] a, DifferentiableAt ℝ f x)
    (hdg : ∀ᶠ x in 𝓝[≠] a, deriv g x ≠ 0)
    (hf : Tendsto f (𝓝[≠] a) (𝓝 0)) (hg : Tendsto g (𝓝[≠] a) (𝓝 0))
    (hl : Tendsto (fun x => deriv f x / deriv g x) (𝓝[≠] a) (𝓝 l)) :
    Tendsto (fun x => f x / g x) (𝓝[≠] a) (𝓝 l) :=
  deriv.lhopital_zero_nhdsNE hdf hdg hf hg hl

end Spivak.Calculus.Chapter11

namespace Spivak.Calculus.Chapter11

open Set Filter
open scoped BigOperators Topology

/-! ## Problems 1–25: extrema and geometric optimization -/

/-- Problem 1(i): exact global extrema on the specified interval. -/
theorem problem01_i (x : ℝ) (hx : x ∈ Icc (-2:ℝ) 2) :
    -11 ≤ x^3-x^2-8*x+1 ∧ x^3-x^2-8*x+1 ≤ 203/27 := by
  have h1 : 0 ≤ (2-x)^2*(x+3) := mul_nonneg (sq_nonneg _) (by linarith [hx.1])
  have h2 : 0 ≤ (x+4/3)^2*(11/3-x) := mul_nonneg (sq_nonneg _) (by linarith [hx.2])
  constructor <;> nlinarith

theorem problem01_i_attained :
    (2:ℝ)^3-2^2-8*2+1 = -11 ∧
    (-4/3:ℝ)^3-(-4/3)^2-8*(-4/3)+1=203/27 := by norm_num

/-- Problem 1(ii): elementary bounds on the fifth power suffice. -/
theorem problem01_ii (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    -1 ≤ x^5+x+1 ∧ x^5+x+1 ≤ 3 := by
  have h : |x| ≤ 1 := abs_le.mpr hx
  have hp : |x^5| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) h
  obtain ⟨hl,hu⟩ := abs_le.mp hp
  constructor <;> linarith [hx.1,hx.2]

/-- Problem 1(iii): zero is the minimum and the left endpoint is the maximum. -/
theorem problem01_iii (x : ℝ) (hx : x ∈ Icc (-1/2:ℝ) (1/2)) :
    0 ≤ 3*x^4-8*x^3+6*x^2 ∧ 3*x^4-8*x^3+6*x^2 ≤ 43/16 := by
  have hsq : x^2 ≤ (1/2:ℝ)^2 := sq_le_sq' (by linarith [hx.1]) hx.2
  have h₁ : 0 ≤ 3*x^2-8*x+6 := by nlinarith [hx.2,sq_nonneg x]
  have h₂ : 3*x^2-8*x+6 ≤ 43/4 := by nlinarith [hx.1]
  have h₃ := mul_le_mul hsq h₂ h₁ (by norm_num : (0:ℝ) ≤ (1/2)^2)
  constructor
  · nlinarith [mul_nonneg (sq_nonneg x) h₁]
  · nlinarith only [h₃]

/-- Problem 1(iv): the denominator increases strictly and stays positive. -/
theorem problem01_iv (x : ℝ) (hx : x ∈ Icc (-1/2:ℝ) 1) :
    1/3 ≤ 1/(x^5+x+1) ∧ 1/(x^5+x+1) ≤ 32/15 := by
  have hm : StrictMono (fun y : ℝ => y^5) :=
    (show Odd (5:ℕ) by decide).strictMono_pow
  have hl := hm.monotone hx.1
  have hu := hm.monotone hx.2
  norm_num at hl hu
  have hd : 0 < x^5+x+1 := by linarith [hx.1]
  constructor
  · apply (le_div_iff₀ hd).mpr
    linarith [hx.2]
  · apply (div_le_iff₀ hd).mpr
    linarith [hx.1]

/-- Problem 1(v). The critical point is sqrt(2)-1. -/
theorem problem01_v (x : ℝ) (hx : x ∈ Icc (-1:ℝ) (1/2)) :
    0 ≤ (x+1)/(x^2+1) ∧ (x+1)/(x^2+1) ≤ (1+√2)/2 := by
  have h : 0 ≤ x+1 := by linarith [hx.1]
  have hden : 0 < x^2+1 := by positivity
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ 1+√(2:ℝ) := by positivity
  refine ⟨div_nonneg h hden.le, (div_le_iff₀ hden).mpr ?_⟩
  have he : (1+√(2:ℝ))*(x-(√2-1))^2 =
      (1+√2)*(x^2+1)-2*(x+1) := by
    linear_combination (√(2:ℝ)-1-2*x)*hs
  have hh := mul_nonneg hp (sq_nonneg (x-(√2-1)))
  rw [he] at hh
  linarith

/-- Problem 1(vi): the pole at x=1 admits arbitrarily large positive values
and arbitrarily negative values within the indicated interval. -/
theorem problem01_vi_right (M : ℝ) (hM : 0 ≤ M) :
    ∃ x ∈ Icc (0:ℝ) 5, x ≠ 1 ∧ M < x/(x^2-1) := by
  let t := 1/(4*(M+1))
  have hd : 0 < 4*(M+1) := by positivity
  have ht : 0 < t := one_div_pos.mpr hd
  have ht1 : t ≤ 1/4 := by
    dsimp [t]
    apply (div_le_iff₀ hd).mpr
    linarith
  have hEq : 4*(M+1)*t=1 := by
    dsimp [t]
    field_simp
  have hden : 0 < (1+t)^2-1 := by nlinarith [sq_nonneg t]
  refine ⟨1+t, ⟨by linarith,by linarith⟩,by linarith, (lt_div_iff₀ hden).mpr ?_⟩
  have h₁ := mul_nonneg hM (mul_nonneg ht.le (show 0 ≤ 1-t by linarith))
  nlinarith

theorem problem01_vi_left (M : ℝ) (hM : 0 ≤ M) :
    ∃ x ∈ Icc (0:ℝ) 5, x ≠ 1 ∧ x/(x^2-1) < -M := by
  let t := 1/(4*(M+1))
  have hd : 0 < 4*(M+1) := by positivity
  have ht : 0 < t := one_div_pos.mpr hd
  have ht1 : t ≤ 1/4 := by
    dsimp [t]
    apply (div_le_iff₀ hd).mpr
    linarith
  have hEq : 4*(M+1)*t=1 := by
    dsimp [t]
    field_simp
  have hden : (1-t)^2-1 < 0 := by nlinarith [mul_pos ht (show 0 < 2-t by linarith)]
  refine ⟨1-t, ⟨by linarith,by linarith⟩,by linarith, (div_lt_iff_of_neg hden).mpr ?_⟩
  nlinarith [mul_nonneg hM (sq_nonneg t)]

/-- Problems 3(i) and 14: reciprocal AM-GM. -/
theorem problem14 (x : ℝ) (hx : 0 < x) : 2 ≤ x+1/x := by
  have h : 0 ≤ (x-1)^2 := sq_nonneg _
  have h' : 2*x ≤ x*x+1 := by nlinarith
  have h'' : 2 ≤ (x*x+1)/x := (le_div_iff₀ hx).mpr h'
  calc
    2 ≤ (x*x+1)/x := h''
    _ = x+1/x := by field_simp

theorem problem03_i_negative (x : ℝ) (hx : x < 0) : x+1/x ≤ -2 := by
  have h := problem14 (-x) (by linarith)
  rw [div_neg] at h
  linarith

theorem problem03_iv (x : ℝ) :
    0 < 1/(1+x^2) ∧ 1/(1+x^2) ≤ 1 := by
  have hp : 0 < 1+x^2 := by positivity
  exact ⟨one_div_pos.mpr hp, (div_le_iff₀ hp).mpr (by nlinarith [sq_nonneg x])⟩

/-- Problem 3(ii): the positive branch has a minimum at the cube root of 6.
We parameterize the cube root by its defining positive equation. -/
theorem problem03_ii (x s : ℝ) (hx : 0 < x) (hs : 0 < s) (h6 : s^3=6) :
    s+3/s^2 ≤ x+3/x^2 := by
  have hx2 : 0 < x^2 := by positivity
  have h := mul_nonneg (sq_nonneg (x-s)) (show 0 ≤ 2*x+s by positivity)
  have hs2 : 0 < s^2 := by positivity
  have hs3 : s+3/s^2 = 3*s/2 := by
    field_simp
    nlinarith
  rw [hs3,show x+3/x^2=(x^3+3)/x^2 by field_simp]
  apply (le_div_iff₀ hx2).mpr
  nlinarith only [h,h6]

/-- Problem 3(iii): the branches lie on opposite sides of the horizontal
asymptote, and the interior branch is nonpositive. -/
theorem problem03_iii (x : ℝ) :
    (x^2 < 1 → x^2/(x^2-1) ≤ 0) ∧
    (1 < x^2 → 1 < x^2/(x^2-1)) := by
  constructor
  · intro hx
    exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
  · intro hx
    apply (lt_div_iff₀ (by linarith : 0 < x^2-1)).mpr
    linarith

/-- Problem 4(a): the mean minimizes the sum of squares. -/
theorem problem04_mean {ι : Type*} [Fintype ι] (a : ι → ℝ) (m x : ℝ)
    (hm : ∑ i, (m-a i)=0) :
    (∑ i, (x-a i)^2) = (∑ i, (m-a i)^2)+(Fintype.card ι:ℝ)*(x-m)^2 := by
  calc
    (∑ i, (x-a i)^2) = ∑ i, ((m-a i)^2+2*(x-m)*(m-a i)+(x-m)^2) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, hm]

theorem problem04_minimum {ι : Type*} [Fintype ι] (a : ι → ℝ) (m x : ℝ)
    (hm : ∑ i, (m-a i)=0) : (∑ i, (m-a i)^2) ≤ (∑ i, (x-a i)^2) := by
  rw [problem04_mean a m x hm]
  exact le_add_of_nonneg_right (by positivity)

/-- Problem 4(c): the two reciprocal terms attain their maximum at the endpoints. -/
theorem problem04_c (a x : ℝ) (ha : 0 < a) :
    1/(1+|x|)+1/(1+|x-a|) ≤ (2+a)/(1+a) := by
  let u := |x|
  let v := |x-a|
  have hu : 0 ≤ u := abs_nonneg _
  have hv : 0 ≤ v := abs_nonneg _
  have huv : a ≤ u+v := by
    have h' : a ≤ |x|+|x-a| := by
      calc
        a = |x-(x-a)| := by rw [show x-(x-a)=a by ring,abs_of_pos ha]
        _ ≤ |x|+|x-a| := by rw [sub_eq_add_neg, ← abs_neg (x-a)]; exact abs_add_le x (-(x-a))
    exact h'
  change 1/(1+u)+1/(1+v) ≤ (2+a)/(1+a)
  have hdu : 0 < 1+u := by linarith
  have hdv : 0 < 1+v := by linarith
  have hda : 0 < 1+a := by linarith
  rw [div_add_div _ _ hdu.ne' hdv.ne']
  apply (div_le_div_iff₀ (mul_pos hdu hdv) hda).mpr
  nlinarith [mul_nonneg hu hv,mul_nonneg (show 0 ≤ 2+a by linarith) (mul_nonneg hu hv)]

/-- Problem 6: orthogonal projection on a nonvertical line. -/
theorem problem06_distance_squared (x₀ y₀ m b x : ℝ) :
    let p := (x₀+m*(y₀-b))/(1+m^2)
    (x-x₀)^2+(m*x+b-y₀)^2 =
      (1+m^2)*(x-p)^2+(m*x₀+b-y₀)^2/(1+m^2) := by
  dsimp
  field_simp [show (1+m^2:ℝ) ≠ 0 by positivity]
  ring

theorem problem06_perpendicular (x₀ y₀ m b : ℝ) :
    let p := (x₀+m*(y₀-b))/(1+m^2)
    (p-x₀)+m*(m*p+b-y₀)=0 := by
  dsimp
  field_simp
  ring

theorem problem06_minimum (x₀ y₀ m b x : ℝ) :
    (m*x₀+b-y₀)^2/(1+m^2) ≤ (x-x₀)^2+(m*x+b-y₀)^2 := by
  rw [problem06_distance_squared]
  exact le_add_of_nonneg_left (by positivity)

/-- Problem 6(d): the squared perpendicular distance to an implicit line.
The absolute value is necessary for the unsquared distance. -/
theorem problem06_implicit (A B C x₀ y₀ x y : ℝ)
    (hAB : 0 < A^2+B^2) (hline : A*x+B*y+C=0) :
    (A*x₀+B*y₀+C)^2/(A^2+B^2) ≤ (x-x₀)^2+(y-y₀)^2 := by
  apply (div_le_iff₀ hAB).mpr
  have h : A*x₀+B*y₀+C = -(A*(x-x₀)+B*(y-y₀)) := by linarith
  rw [h]
  nlinarith [sq_nonneg (A*(y-y₀)-B*(x-x₀))]

/-- Problem 7: stationary points of f² are stationary points or zeros of f. -/
theorem problem07 {f : ℝ → ℝ} {x : ℝ} (h : DifferentiableAt ℝ f x) :
    deriv (fun t => f t^2) x=0 ↔ f x=0 ∨ deriv f x=0 := by
  rw [show deriv (fun t => f t^2) x = 2*f x * deriv f x from by
    convert (h.hasDerivAt.pow 2).deriv using 1; ring]
  simp

/-- Problem 8: the reflected straight path has the smallest total length. -/
theorem problem08 (x a b : ℝ) :
    √(1+(a+b)^2) ≤ √(x^2+a^2)+√((1-x)^2+b^2) := by
  let u := √(x^2+a^2)
  let v := √((1-x)^2+b^2)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hu2 : u^2=x^2+a^2 := Real.sq_sqrt (by positivity)
  have hv2 : v^2=(1-x)^2+b^2 := Real.sq_sqrt (by positivity)
  have hc : x*(1-x)+a*b ≤ u*v := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0 < x*(1-x)+a*b+u*v by nlinarith [mul_nonneg hu hv])
    have he : (u*v)^2=(x^2+a^2)*((1-x)^2+b^2) := by rw [mul_pow, hu2,hv2]
    nlinarith [sq_nonneg (x*b-a*(1-x))]
  change √(1+(a+b)^2) ≤ u+v
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by linarith, by nlinarith⟩

/-- Problem 9: the square maximizes area at fixed perimeter, with equality iff square. -/
theorem problem09 (a b : ℝ) : a*b ≤ ((a+b)/2)^2 := by nlinarith [sq_nonneg (a-b)]

theorem problem09_eq (a b : ℝ) : a*b = ((a+b)/2)^2 ↔ a=b := by
  constructor
  · intro h
    have hz : (a-b)^2=0 := by nlinarith
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp hz)
  · rintro rfl
    ring

/-- Problem 10: a cylinder of given positive volume has minimum area when h=2r.
Its reduced surface expression is r² + 2s³/r, where s is the optimum radius. -/
theorem problem10 (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    3*s^2 ≤ r^2+2*s^3/r := by
  have h := mul_nonneg (sq_nonneg (r-s)) (show 0 ≤ r+2*s by positivity)
  rw [show r^2+2*s^3/r=(r^3+2*s^3)/r by field_simp]
  apply (le_div_iff₀ hr).mpr
  nlinarith only [h]

/-- Problem 11: the maximum of h(a²-h²) is attained at h=a/√3. -/
theorem problem11 (a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h) :
    h*(a^2-h^2) ≤ 2*(a/√3)^3 := by
  let s := a/√(3:ℝ)
  have hs : 0 ≤ s := div_nonneg ha (by positivity)
  have hsq : a^2=3*s^2 := by
    dsimp [s]
    field_simp
    nlinarith [Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)]
  have hp := mul_nonneg (sq_nonneg (h-s)) (show 0 ≤ h+2*s by positivity)
  change _ ≤ 2*s^3
  nlinarith [congrArg (fun x : ℝ => x*h) hsq]

/-- Problem 13: fixed area A implies perimeter 2R+2A/R, minimized by R=√A. -/
theorem problem13 (R A : ℝ) (hR : 0 < R) (hA : 0 < A) :
    4*√A ≤ 2*R+2*A/R := by
  have hs := Real.sq_sqrt hA.le
  rw [show 2*R+2*A/R=(2*R^2+2*A)/R by field_simp]
  apply (le_div_iff₀ hR).mpr
  nlinarith [sq_nonneg (R-√A)]

/-- Problem 15: for lower half-width a, upper half-width x and height h,
the square of the area is at most 27a⁴/16. -/
theorem problem15 (a x h : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hc : x^2+h^2=a^2) :
    ((a+x)*h)^2 ≤ 27*a^4/16 := by
  have h₁ : 0 ≤ 11*a^2+12*a*x+4*x^2 := by positivity
  have h₂ := mul_nonneg (sq_nonneg (2*x-a)) h₁
  have h₃ := congrArg (fun t : ℝ => 16*(a+x)^2*t) hc
  nlinarith only [h₂,h₃]

/-- Problem 16: a vertical and horizontal ray starting at coordinate p
intercept lengths A and B on the circle. The largest sum is a(1+√2). -/
theorem problem16 (a p A : ℝ) (ha : 0 ≤ a) (_hA : 0 ≤ A)
    (hc : p^2+A^2=a^2) : A+(a-p) ≤ a*(1+√2) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have ht : 0 ≤ a*√(2:ℝ) := by positivity
  have hh : A-p ≤ a*√2 := by
    by_contra! hn
    have hmul := mul_pos (sub_pos.mpr hn)
      (show 0 < A-p+a*√2 by linarith)
    have hsq : (a*√2)^2=2*a^2 := by rw [mul_pow,hs]; ring
    nlinarith [sq_nonneg (A+p)]
  linarith

theorem problem16_attains (a : ℝ) (ha : 0 ≤ a) :
    let p := -a/√2
    let A := a/√2
    0 ≤ A ∧ p^2+A^2=a^2 ∧ A+(a-p)=a*(1+√2) := by
  dsimp
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp : 0 < √(2:ℝ) := Real.sqrt_pos.2 (by norm_num)
  refine ⟨by positivity, ?_, ?_⟩
  · field_simp
    rw [hs]
    ring
  · field_simp
    nlinarith [congrArg (fun t : ℝ => a*t) hs]

/-- Problem 23(a): a nonzero difference polynomial bounds the number of intersections.
Identical polynomials must be excluded. -/
theorem problem23 (p q : Polynomial ℝ) (_h : p ≠ q) :
    (p-q).roots.toFinset.card ≤ max p.natDegree q.natDegree := by
  exact (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (Polynomial.natDegree_sub_le p q))

theorem problem23_intersections (p q : Polynomial ℝ) (h : p ≠ q)
    (s : Finset ℝ) (hs : ∀ x ∈ s, p.eval x=q.eval x) :
    s.card ≤ max p.natDegree q.natDegree := by
  by_contra! hh
  exact h (Polynomial.eq_of_natDegree_lt_card_of_eval_eq' p q s hs hh)

/-- Endpoint and critical-point attainment for Problem 1. -/
theorem problem01_ii_attains :
    (-1:ℝ)^5+(-1)+1 = -1 ∧ (1:ℝ)^5+1+1=3 := by norm_num

theorem problem01_iii_attains :
    3*(0:ℝ)^4-8*0^3+6*0^2=0 ∧
    3*(-1/2:ℝ)^4-8*(-1/2)^3+6*(-1/2)^2=43/16 := by norm_num

theorem problem01_iv_attains :
    1/((1:ℝ)^5+1+1)=1/3 ∧
    1/((-1/2:ℝ)^5-1/2+1)=32/15 := by norm_num

theorem problem01_v_attains :
    ((-1:ℝ)+1)/((-1)^2+1)=0 ∧
    (√(2:ℝ)-1+1)/((√2-1)^2+1)=(1+√2)/2 := by
  constructor
  · norm_num
  · have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    apply (div_eq_iff (by positivity)).mpr
    linear_combination (1-√(2:ℝ))/2*hs

/-- The arithmetic mean satisfies the centering assumption in Problem 4(a). -/
theorem problem04_arithmetic_mean {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℝ) (x : ℝ) :
    let m := (∑ i, a i)/(Fintype.card ι:ℝ)
    (∑ i, (m-a i)^2) ≤ ∑ i, (x-a i)^2 := by
  dsimp
  apply problem04_minimum
  rw [Finset.sum_sub_distrib]
  simp
  field_simp <;> ring

theorem problem04_c_attains (a : ℝ) (ha : 0 < a) :
    1/(1+|(0:ℝ)|)+1/(1+|0-a|)=(2+a)/(1+a) := by
  simp [abs_of_pos ha]
  field_simp
  ring

/-- Problem 15: the extremal trapezoid has half-width a/2 and height √3 a/2. -/
theorem problem15_attains (a : ℝ) (_ha : 0 ≤ a) :
    let x := a/2
    let h := √3*a/2
    x^2+h^2=a^2 ∧ ((a+x)*h)^2=27*a^4/16 := by
  dsimp
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor
  · nlinarith [congrArg (fun t : ℝ => a^2*t) hs]
  · nlinarith [congrArg (fun t : ℝ => a^4*t) hs]

/-- Problem 25: lower and upper bounds on derivatives give slope bounds. -/
theorem problem25_a {f : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
    (hM : ∀ x ∈ Ioo a b, M ≤ deriv f x) :
    f a + M*(b-a) ≤ f b := by
  obtain ⟨c, hc', he⟩ := exists_deriv_eq_slope f hab hc hd
  have h := hM c hc'
  rw [he] at h
  have := (le_div_iff₀ (sub_pos.mpr hab)).mp h
  linarith

theorem problem25_b {f : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
    (hM : ∀ x ∈ Ioo a b, deriv f x ≤ M) :
    f b ≤ f a + M*(b-a) := by
  obtain ⟨c, hc', he⟩ := exists_deriv_eq_slope f hab hc hd
  have h := hM c hc'
  rw [he] at h
  have := (div_le_iff₀ (sub_pos.mpr hab)).mp h
  linarith

theorem problem25_c {f : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
    (hM : ∀ x ∈ Ioo a b, |deriv f x| ≤ M) :
    |f b-f a| ≤ M*(b-a) := by
  rw [abs_le]
  have hl := problem25_a hab hc hd (M := -M) (fun x hx => (abs_le.mp (hM x hx)).1)
  have hu := problem25_b hab hc hd (M := M) (fun x hx => (abs_le.mp (hM x hx)).2)
  constructor <;> linarith

end Spivak.Calculus.Chapter11

open Set Filter
open scoped Topology

namespace Spivak.Calculus.Chapter11

/-- Exercise 26: a uniform lower bound for the derivative forces a quarter interval
on which the absolute value is large. -/
theorem exercise26 {f : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hf : Differentiable ℝ f) (h : ∀ x ∈ Icc (0:ℝ) 1, M ≤ deriv f x) :
    ∃ a : ℝ, Icc a (a + 1/4) ⊆ Icc 0 1 ∧
      ∀ x ∈ Icc a (a + 1/4), M/4 ≤ |f x| := by
  have bound : ∀ x y : ℝ, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 →
      x ≤ y → M*(y-x) ≤ f y-f x := by
    intro x y hx hy hxy
    exact (convex_Icc (0:ℝ) 1).mul_sub_le_image_sub_of_le_deriv
      hf.continuous.continuousOn hf.differentiableOn (fun z hz => h z (interior_subset hz)) x hx y hy hxy
  by_cases hm : 0 ≤ f (1/2)
  · refine ⟨3/4, ?_, ?_⟩
    · intro x hx; constructor <;> linarith [hx.1,hx.2]
    · intro x hx
      have hb := bound (1/2) x (by norm_num) (by constructor <;> linarith [hx.1,hx.2]) (by linarith [hx.1])
      have hp : 0 ≤ M * (x-3/4) := mul_nonneg hM.le (by linarith [hx.1])
      exact le_trans (by linarith : M/4 ≤ f x) (le_abs_self _)
  · refine ⟨0, ?_, ?_⟩
    · intro x hx; constructor <;> linarith [hx.1,hx.2]
    · intro x hx
      have hb := bound x (1/2) (by constructor <;> linarith [hx.1,hx.2]) (by norm_num) (by linarith [hx.2])
      have hp : 0 ≤ M * (1/4-x) := mul_nonneg hM.le (by linarith [hx.2])
      exact le_trans (by linarith : M/4 ≤ -f x) (neg_le_abs _)

/-- Exercise 27(a). -/
theorem exercise27a {f g : ℝ → ℝ} {a : ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (hd : ∀ x, deriv g x < deriv f x) (ha : f a = g a) :
    (∀ x > a, g x < f x) ∧ (∀ x < a, f x < g x) := by
  have hm : StrictMono (fun x => f x-g x) := strictMono_of_deriv_pos (fun x => by
    rw [deriv_fun_sub (hf x) (hg x)]; exact sub_pos.mpr (hd x))
  constructor
  · intro x hx
    have := hm hx
    dsimp at this
    linarith
  · intro x hx
    have := hm hx
    dsimp at this
    linarith

/-- Exercise 27(b): unequal initial values invalidate the ordering conclusion. -/
theorem exercise27b :
    ∃ f g : ℝ → ℝ, Differentiable ℝ f ∧ Differentiable ℝ g ∧
      (∀ x, deriv g x < deriv f x) ∧ ∃ x < (0:ℝ), g x < f x := by
  refine ⟨fun x => x + 1, fun _ => 0, by fun_prop, by fun_prop, ?_, -1/2, by norm_num, by norm_num⟩
  intro x
  norm_num [deriv_add differentiableAt_id (differentiableAt_const _)]

private theorem sp11B_sameDerivative {f g : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (h : ∀ x, deriv f x = deriv g x) :
    ∃ c : ℝ, ∀ x, f x = g x + c := by
  refine ⟨f 0-g 0, fun x => ?_⟩
  have he := is_const_of_deriv_eq_zero (hf.sub hg) (fun x => by
    rw [deriv_sub (hf x) (hg x), h x, sub_self]) x 0
  dsimp at he
  linarith

/-- Exercise 28(a). -/
theorem exercise28a {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h : ∀ x, deriv f x = Real.sin x) :
    ∃ c : ℝ, ∀ x, f x = -Real.cos x + c := by
  apply sp11B_sameDerivative hf Real.differentiable_cos.neg
  intro x
  rw [h x]; exact ((Real.hasDerivAt_cos x).neg.deriv.trans (neg_neg _)).symm

/-- Exercise 28(b). -/
theorem exercise28b {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (h : ∀ x, deriv (deriv f) x = x^3) :
    ∃ A B : ℝ, ∀ x, f x = x^5/20 + A*x + B := by
  have d1 (x : ℝ) : HasDerivAt (fun x : ℝ => x^4/4) (x^3) x := by
    convert ((hasDerivAt_id x).pow 4).div_const 4 using 1 <;> (try simp only [id_eq]) <;> ring
  obtain ⟨A,hA⟩ := sp11B_sameDerivative hf' (fun x => (d1 x).differentiableAt)
    (fun x => by rw [h x, (d1 x).deriv])
  have d2 (x : ℝ) : HasDerivAt (fun x : ℝ => x^5/20+A*x) (x^4/4+A) x := by
    convert (((hasDerivAt_id x).pow 5).div_const 20).add ((hasDerivAt_id x).const_mul A) using 1 <;> (try simp only [id_eq]) <;> ring
  obtain ⟨B,hB⟩ := sp11B_sameDerivative hf (fun x => (d2 x).differentiableAt)
    (fun x => by rw [hA x, (d2 x).deriv])
  exact ⟨A,B,hB⟩

/-- Exercise 28(c). -/
theorem exercise28c {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (hf'' : Differentiable ℝ (deriv (deriv f)))
    (h : ∀ x, deriv (deriv (deriv f)) x = x+x^2) :
    ∃ A B C : ℝ, ∀ x, f x = x^4/24 + x^5/60 + A*x^2 + B*x + C := by
  have d1 (x : ℝ) : HasDerivAt (fun x : ℝ => x^2/2 + x^3/3) (x+x^2) x := by
    convert (((hasDerivAt_id x).pow 2).div_const 2).add (((hasDerivAt_id x).pow 3).div_const 3) using 1 <;> (try simp only [id_eq]) <;> ring
  obtain ⟨A,hA⟩ := sp11B_sameDerivative hf'' (fun x => (d1 x).differentiableAt)
    (fun x => by rw [h x, (d1 x).deriv])
  have d2 (x : ℝ) : HasDerivAt (fun x : ℝ => x^3/6+x^4/12+A*x) (x^2/2+x^3/3+A) x := by
    convert ((((hasDerivAt_id x).pow 3).div_const 6).add
      (((hasDerivAt_id x).pow 4).div_const 12)).add ((hasDerivAt_id x).const_mul A) using 1 <;> (try simp only [id_eq]) <;> ring
  obtain ⟨B,hB⟩ := sp11B_sameDerivative hf' (fun x => (d2 x).differentiableAt)
    (fun x => by rw [hA x, (d2 x).deriv])
  have d3 (x : ℝ) : HasDerivAt (fun x : ℝ => x^4/24+x^5/60+(A/2)*x^2+B*x)
      (x^3/6+x^4/12+A*x+B) x := by
    convert (((((hasDerivAt_id x).pow 4).div_const 24).add
      (((hasDerivAt_id x).pow 5).div_const 60)).add (((hasDerivAt_id x).pow 2).const_mul (A/2))).add
      ((hasDerivAt_id x).const_mul B) using 1 <;> (try simp only [id_eq]) <;> ring
  obtain ⟨C,hC⟩ := sp11B_sameDerivative hf (fun x => (d3 x).differentiableAt)
    (fun x => by rw [hB x, (d3 x).deriv])
  exact ⟨A/2,B,C,hC⟩

/-- Exercise 29(a,b): constant gravitational acceleration determines the trajectory. -/
theorem exercise29ab {s : ℝ → ℝ} (hs : Differentiable ℝ s)
    (hs' : Differentiable ℝ (deriv s)) (h : ∀ t, deriv (deriv s) t = -32) :
    ∀ t, s t = -16*t^2 + deriv s 0*t + s 0 := by
  have d1 (x : ℝ) : HasDerivAt (fun x : ℝ => -32*x) (-32) x := by
    convert (hasDerivAt_id x).const_mul (-32) using 1 <;> (try simp only [id_eq]) <;> ring
  obtain ⟨A,hA⟩ := sp11B_sameDerivative hs' (fun x => (d1 x).differentiableAt)
    (fun x => by rw [h x, (d1 x).deriv])
  have d2 (x : ℝ) : HasDerivAt (fun x : ℝ => -16*x^2 + A*x) (-32*x+A) x := by
    convert (((hasDerivAt_id x).pow 2).const_mul (-16)).add ((hasDerivAt_id x).const_mul A) using 1 <;> (try simp only [id_eq]) <;> ring
  obtain ⟨B,hB⟩ := sp11B_sameDerivative hs (fun x => (d2 x).differentiableAt)
    (fun x => by rw [hA x, (d2 x).deriv])
  intro t
  rw [hB t]
  have h0 := hA 0
  have h1 := hB 0
  norm_num at h0 h1
  rw [h0,h1]

/-- Exercise 29(c): maximum height, velocity at maximum, and return to ground. -/
theorem exercise29c (v : ℝ) (hv : 0 < v) :
    (∀ t : ℝ, -16*t^2+v*t ≤ v^2/64) ∧
    -16*(v/32)^2+v*(v/32) = v^2/64 ∧
    -32*(v/32)+v = 0 ∧
    (∀ t : ℝ, -16*t^2+v*t=0 ↔ t=0 ∨ t=v/16) ∧
    -32*(v/16)+v = -v := by
  refine ⟨fun t => ?_, by ring, by ring, fun t => ?_, by ring⟩
  · nlinarith [sq_nonneg (t-v/32)]
  · constructor
    · intro h
      have hz : t * (v-16*t) = 0 := by nlinarith
      rcases mul_eq_zero.mp hz with ht|ht
      · exact Or.inl ht
      · exact Or.inr (by linarith)
    · rintro (rfl|rfl) <;> (try simp only [id_eq]) <;> ring

/-- Exercise 30(a): horizontal and vertical positions satisfy a parabolic equation. -/
theorem exercise30a (v α t : ℝ) (h : v * Real.cos α ≠ 0) :
    let x := v*Real.cos α*t
    let y := -16*t^2 + v*Real.sin α*t
    y = -16*x^2/(v*Real.cos α)^2 + (Real.sin α/Real.cos α)*x := by
  dsimp
  field_simp [h, (mul_ne_zero_iff.mp h).1, (mul_ne_zero_iff.mp h).2]
  <;> (try simp only [id_eq]) <;> ring

/-- Exercise 30(b): the range is maximal at a launch angle of π/4. -/
theorem exercise30b (v α : ℝ) :
    v^2 * Real.sin α * Real.cos α /16 ≤
      v^2 * Real.sin (Real.pi/4) * Real.cos (Real.pi/4) /16 := by
  rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  have h : Real.sin α * Real.cos α ≤ 1/2 := by
    nlinarith [Real.sin_sq_add_cos_sq α, sq_nonneg (Real.sin α - Real.cos α)]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hm := mul_le_mul_of_nonneg_left h (sq_nonneg v)
  nlinarith

/-- Exercise 36: roots of the cubic are unique on the unit interval. -/
theorem exercise36 (m : ℝ) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (h1 : x^3-3*x+m=0) (h2 : y^3-3*y+m=0) : x=y := by
  have hm : StrictAntiOn (fun t : ℝ => t^3-3*t+m) (Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc (0:ℝ) 1) (by fun_prop)
    intro t ht
    rw [interior_Icc] at ht
    have hd : HasDerivAt (fun t : ℝ => t^3-3*t+m) (3*t^2-3) t := by
      convert (((hasDerivAt_id t).pow 3).sub ((hasDerivAt_id t).const_mul 3)).add_const m using 1 <;> (try simp only [id_eq]) <;> ring
    rw [hd.deriv]
    nlinarith [ht.1,ht.2, mul_pos ht.1 (sub_pos.mpr ht.2)]
  exact hm.injOn hx hy (h1.trans h2.symm)

/-- Exercise 37: fixed-point existence and uniqueness. -/
theorem exercise37 {f : ℝ → ℝ} (hc : ContinuousOn f (Icc (0:ℝ) 1))
    (hd : Differentiable ℝ f) (hm : MapsTo f (Icc (0:ℝ) 1) (Icc 0 1))
    (hne : ∀ x ∈ Icc (0:ℝ) 1, deriv f x ≠ 1) :
    ∃! x, x ∈ Icc (0:ℝ) 1 ∧ f x=x := by
  let g := fun x => f x - x
  have hgc : ContinuousOn g (Icc (0:ℝ) 1) := hc.sub continuousOn_id
  have hz : (0:ℝ) ∈ Icc (g 1) (g 0) := by
    have h0 := hm (by norm_num : (0:ℝ) ∈ Icc 0 1)
    have h1 := hm (by norm_num : (1:ℝ) ∈ Icc 0 1)
    constructor <;> dsimp [g] <;> linarith [h0.1,h1.2]
  obtain ⟨x,hx,hgx⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1) hgc hz
  have hxf : f x=x := by dsimp [g] at hgx; linarith
  refine ⟨x,⟨hx,hxf⟩,fun y hy => ?_⟩
  have huniq : ∀ a b : ℝ, a ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 →
      f a=a → f b=b → a<b → False := by
    intro a b ha hb hfa hfb hab
    obtain ⟨c,hc,hcd⟩ := exists_deriv_eq_zero hab
      (hgc.mono (Icc_subset_Icc ha.1 hb.2)) (show g a=g b by simp [g,hfa,hfb])
    have hder : deriv g c=deriv f c-1 := by
      exact ((hd c).hasDerivAt.sub (hasDerivAt_id c)).deriv
    exact hne c ⟨le_trans ha.1 hc.1.le,le_trans hc.2.le hb.2⟩ (by linarith)
  rcases lt_trichotomy y x with h|h|h
  · exact False.elim (huniq y x hy.1 hx hy.2 hxf h)
  · exact h
  · exact False.elim (huniq x y hx hy.1 hxf hy.2 h)

/-- Exercise 40: logarithmic addition follows from the derivative condition. -/
theorem exercise40 {f : ℝ → ℝ} (hf : ∀ x > 0, HasDerivAt f (1/x) x)
    (h1 : f 1=0) (x y : ℝ) (hx : 0<x) (hy : 0<y) :
    f (x*y)=f x+f y := by
  let g := fun t : ℝ => f t - Real.log t
  have hg (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : HasDerivAt g 0 t := by
    convert (hf t ht).sub (Real.hasDerivAt_log ht.ne') using 1
    simp [one_div]
  have he (t : ℝ) (ht : 0<t) : f t=Real.log t := by
    have hc := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht => (hg t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hg t ht).deriv) (show t ∈ Ioi 0 from ht) (show (1:ℝ) ∈ Ioi 0 by norm_num)
    dsimp [g] at hc
    rw [h1, Real.log_one] at hc
    linarith
  rw [he (x*y) (mul_pos hx hy), he x hx, he y hy, Real.log_mul hx.ne' hy.ne']

/-- Exercise 44: a rational enclosure of the radical. -/
theorem exercise44 : (1:ℝ)/9 < Real.sqrt 66-8 ∧ Real.sqrt 66-8 < 1/8 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 66)
  have hp := Real.sqrt_nonneg (66:ℝ)
  constructor
  · by_contra! H
    nlinarith [mul_nonneg (show 0 ≤ 8+1/9-Real.sqrt 66 by linarith)
      (show 0 ≤ 8+1/9+Real.sqrt 66 by linarith)]
  · by_contra! H
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 66-(8+1/8) by linarith)
      (show 0 ≤ Real.sqrt 66+(8+1/8) by linarith)]

/-- Exercise 45: mean value theorem with one-sided limits. -/
theorem exercise45 {f : ℝ → ℝ} {a b A B : ℝ} (hab : a<b)
    (hf : DifferentiableOn ℝ f (Ioo a b))
    (ha : Tendsto f (𝓝[>] a) (𝓝 A)) (hb : Tendsto f (𝓝[<] b) (𝓝 B)) :
    ∃ c ∈ Ioo a b, deriv f c = (B-A)/(b-a) := by
  obtain ⟨c,hc,he⟩ := exists_ratio_deriv_eq_ratio_slope' f hab id hf
    differentiable_id.differentiableOn ha continuous_id.continuousWithinAt hb continuous_id.continuousWithinAt
  refine ⟨c,hc,?_⟩
  apply (eq_div_iff (sub_ne_zero.mpr hab.ne')).2
  simpa [mul_comm] using he

/-- Exercise 46: quotient form of the Cauchy mean-value theorem. -/
theorem exercise46 {f g : ℝ → ℝ} {a b : ℝ} (hab : a<b)
    (hfc : ContinuousOn f (Icc a b)) (hfd : DifferentiableOn ℝ f (Ioo a b))
    (hgc : ContinuousOn g (Icc a b)) (hgd : DifferentiableOn ℝ g (Ioo a b))
    (hne : g b ≠ g a) (hn : ∀ x ∈ Ioo a b, deriv f x ≠ 0 ∨ deriv g x ≠ 0) :
    ∃ c ∈ Ioo a b, deriv g c ≠ 0 ∧
      (f b-f a)/(g b-g a)=deriv f c/deriv g c := by
  obtain ⟨c,hc,he⟩ := exists_ratio_deriv_eq_ratio_slope f hab hfc hfd g hgc hgd
  have hng : deriv g c ≠ 0 := by
    intro hh
    rw [hh,mul_zero,mul_eq_zero] at he
    rcases he with h|h
    · exact (sub_ne_zero.mpr hne) h
    · exact (hn c hc).elim (fun hn => hn h) (fun hn => hn hh)
  refine ⟨c,hc,hng,?_⟩
  apply (div_eq_div_iff (sub_ne_zero.mpr hne) hng).2
  linarith

/-- Exercise 47: a second quotient identity obtained from Rolle's theorem. -/
theorem exercise47 {f g : ℝ → ℝ} {a b : ℝ} (hab : a<b)
    (hfc : ContinuousOn f (Icc a b)) (hfd : DifferentiableOn ℝ f (Ioo a b))
    (hgc : ContinuousOn g (Icc a b)) (hgd : DifferentiableOn ℝ g (Ioo a b))
    (hn : ∀ x ∈ Ioo a b, deriv g x ≠ 0) :
    ∃ c ∈ Ioo a b, deriv g c ≠ 0 ∧ g b-g c ≠ 0 ∧
      deriv f c/deriv g c = (f c-f a)/(g b-g c) := by
  let G := fun x => (f x-f a)*(g b-g x)
  have hGc : ContinuousOn G (Icc a b) :=
    (hfc.sub continuousOn_const).mul (continuousOn_const.sub hgc)
  obtain ⟨c,hc,hder⟩ := exists_deriv_eq_zero hab hGc (show G a=G b by simp [G])
  have hng : g b-g c ≠ 0 := by
    intro h
    obtain ⟨d,hd,hzero⟩ := exists_deriv_eq_zero hc.2
      (hgc.mono (Icc_subset_Icc hc.1.le le_rfl)) (sub_eq_zero.mp h).symm
    exact hn d ⟨hc.1.trans hd.1, hd.2⟩ hzero
  have hdf := (hfd c hc).differentiableAt (Ioo_mem_nhds hc.1 hc.2)
  have hdg := (hgd c hc).differentiableAt (Ioo_mem_nhds hc.1 hc.2)
  have hG : HasDerivAt G (deriv f c*(g b-g c)+(f c-f a)*(-deriv g c)) c := by
    convert (hdf.hasDerivAt.sub_const (f a)).mul (hdg.hasDerivAt.const_sub (g b)) using 1 <;> (try simp only [id_eq]) <;> ring
  rw [hG.deriv] at hder
  refine ⟨c,hc,hn c hc,hng,?_⟩
  apply (div_eq_div_iff (hn c hc) hng).2
  linarith


/-- Exercise 31(b): finite function and derivative limits force a zero derivative limit. -/
theorem exercise31b {f : ℝ → ℝ} {L D : ℝ} (hf : Differentiable ℝ f)
    (hL : Tendsto f atTop (𝓝 L)) (hD : Tendsto (deriv f) atTop (𝓝 D)) :
    D = 0 := by
  have hbound := (hL.eventually_const_lt (show L-1<L by linarith)).and
    (hL.eventually_lt_const (show L<L+1 by linarith))
  obtain ⟨A,hA⟩ := eventually_atTop.1 hbound
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg|hpos
  · obtain ⟨B,hB⟩ := eventually_atTop.1
      (hD.eventually_lt_const (show D < D/2 by linarith))
    let a := max A B
    let b := a + 6/(-D)
    have hab : a<b := by dsimp [b]; apply lt_add_of_pos_right; apply div_pos (by norm_num); linarith
    obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope f hab hf.continuous.continuousOn hf.differentiableOn
    have ha := hA a (le_max_left _ _)
    have hb := hA b ((le_max_left _ _).trans hab.le)
    have hd := hB c ((le_max_right _ _).trans hc.1.le)
    rw [he, div_lt_iff₀ (sub_pos.mpr hab)] at hd
    have hd0 : (D/2)*(b-a) = -3 := by dsimp [b]; field_simp [hne]; ring
    linarith [ha.1,ha.2,hb.1,hb.2]
  · obtain ⟨B,hB⟩ := eventually_atTop.1
      (hD.eventually_const_lt (show D/2 < D by linarith))
    let a := max A B
    let b := a + 6/D
    have hab : a<b := by dsimp [b]; apply lt_add_of_pos_right; apply div_pos (by norm_num); linarith
    obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope f hab hf.continuous.continuousOn hf.differentiableOn
    have ha := hA a (le_max_left _ _)
    have hb := hA b ((le_max_left _ _).trans hab.le)
    have hd := hB c ((le_max_right _ _).trans hc.1.le)
    rw [he, lt_div_iff₀ (sub_pos.mpr hab)] at hd
    have hd0 : (D/2)*(b-a) = 3 := by dsimp [b]; field_simp [hne]; ring
    linarith [ha.1,ha.2,hb.1,hb.2]

/-- Exercise 33: a global superlinear Hölder bound forces a constant function. -/
theorem exercise33 {f : ℝ → ℝ} {n : ℝ} (hn : 1 < n)
    (h : ∀ x y : ℝ, |f x-f y| ≤ |x-y|^n) :
    ∀ x y, f x=f y := by
  have hd (x : ℝ) : HasDerivAt f 0 x := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hc : ContinuousAt (fun y : ℝ => |y-x|^(n-1)) x :=
      ((continuous_id.sub continuous_const).abs.continuousAt).rpow_const (Or.inr (by linarith))
    have ht : Tendsto (fun y : ℝ => |y-x|^(n-1)) (𝓝 x) (𝓝 (0:ℝ)) := by
      simpa [Real.zero_rpow (by linarith : n-1 ≠ 0)] using hc.tendsto
    filter_upwards [ht.eventually_lt_const hε] with y hy
    simp only [smul_zero, sub_zero, Real.norm_eq_abs]
    calc
      |f y - f x| ≤ |y-x|^n := h y x
      _ = |y-x|^(n-1) * |y-x| := by
        calc
          |y-x|^n = |y-x|^(n-1+1) := by congr 1 <;> ring
          _ = _ := by rw [Real.rpow_add' (abs_nonneg (y-x)) (by linarith : n-1+1 ≠ 0), Real.rpow_one]
      _ ≤ ε*|y-x| := mul_le_mul_of_nonneg_right hy.le (abs_nonneg _)
  exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv)

/-- Exercise 34(a): pointwise Hölder control implies continuity. -/
theorem exercise34a {f : ℝ → ℝ} {x α C : ℝ} (hα : 0<α)
    (h : ∀ᶠ y in 𝓝 x, |f y-f x| ≤ C*|y-x|^α) : ContinuousAt f x := by
  have hc : ContinuousAt (fun y : ℝ => C*|y-x|^α) x :=
    continuousAt_const.mul (((continuous_id.sub continuous_const).abs.continuousAt).rpow_const (Or.inr hα.le))
  have ht : Tendsto (fun y : ℝ => C*|y-x|^α) (𝓝 x) (𝓝 (0:ℝ)) := by
    simpa [Real.zero_rpow hα.ne'] using hc.tendsto
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [h,ht.eventually_lt_const hε] with y hy hy'
  rw [Real.dist_eq]
  exact hy.trans_lt hy'

/-- Exercise 34(c): differentiability gives the local first-order estimate. -/
theorem exercise34c {f : ℝ → ℝ} {x : ℝ} (h : DifferentiableAt ℝ f x) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, |f y-f x| ≤ C*|y-x| := by
  obtain ⟨C,hC⟩ := Asymptotics.isBigO_iff.1 h.hasDerivAt.isBigO_sub
  exact ⟨C, by simpa only [Real.norm_eq_abs] using hC⟩

/-- Exercise 34(c), converse fails even for the absolute value. -/
theorem exercise34c_counterexample :
    (∀ x y : ℝ, abs (abs x - abs y) ≤ |x-y|) ∧ ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  exact ⟨fun x y => abs_abs_sub_abs_le_abs_sub x y, not_differentiableAt_abs_zero⟩

/-- Exercise 35: the coefficient condition yields a root via Rolle's theorem. -/
theorem exercise35 (n : ℕ) (a : ℕ → ℝ)
    (h : ∑ i ∈ Finset.range (n+1), a i/(i+1:ℝ) = 0) :
    ∃ x ∈ Ioo (0:ℝ) 1, ∑ i ∈ Finset.range (n+1), a i*x^i=0 := by
  let F (x : ℝ) := ∑ i ∈ Finset.range (n+1), (a i/(i+1:ℝ))*x^(i+1)
  have hd (x : ℝ) : HasDerivAt F (∑ i ∈ Finset.range (n+1), a i*x^i) x := by
    apply HasDerivAt.fun_sum
    intro i hi
    convert ((hasDerivAt_id x).pow (i+1)).const_mul (a i/(i+1:ℝ)) using 1
    · push_cast
      simp
      field_simp
  have h0 : F 0 = 0 := by simp [F]
  have h1 : F 1 = 0 := by simpa [F] using h
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_zero (by norm_num : (0:ℝ)<1)
    (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).continuousOn (h0.trans h1.symm)
  exact ⟨x,hx,(hd x).deriv.symm.trans he⟩

/-- Exercise 42: repeated Rolle theorem for an increasing list of roots. -/
theorem exercise42 (n : ℕ) (f : ℝ → ℝ)
    (hf : ∀ k < n, Differentiable ℝ (iteratedDeriv k f))
    (x : Fin (n+1) → ℝ) (hx : StrictMono x) (hz : ∀ i, f (x i)=0) :
    ∃ c, iteratedDeriv n f c=0 := by
  induction n generalizing f with
  | zero => exact ⟨x 0, by simpa using hz 0⟩
  | succ n ih =>
    have hr (i : Fin (n+1)) : ∃ c ∈ Ioo (x i.castSucc) (x i.succ), deriv f c = 0 := by
      apply exists_deriv_eq_zero (hx Fin.castSucc_lt_succ)
      · exact (by simpa using hf 0 (by omega) : Differentiable ℝ f).continuous.continuousOn
      · rw [hz, hz]
    choose y hy hyz using hr
    have hmy : StrictMono y := by
      intro i j hij
      have hij' : i.succ ≤ j.castSucc := by
        change i.val+1 ≤ j.val
        omega
      exact (hy i).2.trans_le ((hx.monotone hij').trans (hy j).1.le)
    have hdf : ∀ k < n, Differentiable ℝ (iteratedDeriv k (deriv f)) := by
      intro k hk
      rw [← iteratedDeriv_succ']
      exact hf (k+1) (by omega)
    obtain ⟨c,hc⟩ := ih (deriv f) hdf y hmy hyz
    exact ⟨c, by rw [iteratedDeriv_succ']; exact hc⟩

/-- Exercise 32: zeros of two functions with vanishing Wronskian separate. -/
theorem exercise32 {f g : ℝ → ℝ} {a b : ℝ} (hab : a<b)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hw : ∀ x, f x*deriv g x-deriv f x*g x=0)
    (ha : f a=0) (hb : f b=0) (hn : ∀ x ∈ Ioo a b, f x≠0)
    (hends : g a≠0 ∨ g b≠0) :
    ∃ c ∈ Ioo a b, g c=0 := by
  by_contra! h
  let q := fun x => f x / g x
  have hqd (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt q 0 x := by
    convert (hf x).hasDerivAt.div (hg x).hasDerivAt (h x hx) using 1
    have hh := hw x
    rw [show deriv f x*g x-f x*deriv g x=0 by linarith, zero_div]
  obtain ⟨K,hK⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (hqd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hqd x hx).deriv)
  have he : Set.EqOn f (fun x => K*g x) (Ioo a b) := by
    intro x hx
    exact (div_eq_iff (h x hx)).mp (hK x hx)
  have hcl := he.closure hf.continuous (continuous_const.mul hg.continuous)
  rw [closure_Ioo hab.ne] at hcl
  have hA := hcl (left_mem_Icc.mpr hab.le)
  have hB := hcl (right_mem_Icc.mpr hab.le)
  have hK0 : K=0 := by
    rcases hends with hga|hgb
    · rw [ha] at hA
      exact (mul_eq_zero.mp hA.symm).resolve_right hga
    · rw [hb] at hB
      exact (mul_eq_zero.mp hB.symm).resolve_right hgb
  let c := (a+b)/2
  have hc : c ∈ Ioo a b := ⟨by dsimp [c]; linarith,by dsimp [c]; linarith⟩
  exact hn c hc (by simpa [hK0] using he hc)

/-- Exercise 34(b): a uniform Hölder estimate implies uniform continuity. -/
theorem exercise34b {f : ℝ → ℝ} {s : Set ℝ} {α C : ℝ} (hα : 0<α)
    (h : ∀ x ∈ s, ∀ y ∈ s, |f x-f y| ≤ C*|x-y|^α) :
    UniformContinuousOn f s := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  have hcont : ContinuousAt (fun z : ℝ => C*z^α) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 α (Or.inr hα.le))
  have ht : Tendsto (fun z : ℝ => C*z^α) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using hcont.tendsto
  obtain ⟨δ,hδ,hδ'⟩ := Metric.tendsto_nhds_nhds.1 ht ε hε
  refine ⟨δ,hδ,fun x hx y hy hxy => ?_⟩
  have hd := hδ' (show dist (|x-y|) 0 < δ by simpa [Real.dist_eq,abs_abs] using hxy)
  rw [Real.dist_eq] at *
  exact (h x hx y hy).trans_lt ((le_abs_self _).trans_lt (by simpa using hd))

end Spivak.Calculus.Chapter11

open Set Filter
open scoped Topology

namespace Spivak.Calculus.Chapter11

/-- Exercise 48: cancellation away from 1 explains the correct limit. -/
theorem ex48_cancel (x : ℝ) (hx : x ≠ 1) (hx2 : x ≠ 2) :
    (x^3+x-2)/(x^2-3*x+2) = (x^2+x+2)/(x-2) := by
  have hd : x^2-3*x+2 = (x-1)*(x-2) := by ring
  rw [hd]
  have hn : x^3+x-2 = (x-1)*(x^2+x+2) := by ring
  rw [hn]
  field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hx2]

theorem ex48_first_ratio_at_one :
    ((3*(1:ℝ)^2+1)/(2*1-3)) = -4 := by norm_num

theorem ex48_invalid_second_step :
    3*(1:ℝ)^2+1 ≠ 0 ∧ 2*(1:ℝ)-3 ≠ 0 := by norm_num

theorem ex48_second_ratio_at_one : (6*(1:ℝ))/2 = 3 := by norm_num

/-- Exercise 49: the sine quotient limit follows from the derivative at zero. -/
theorem ex49_sin_div :
    Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
    (Real.hasDerivAt_sin 0).tendsto_slope_zero

theorem ex49_cos_sq :
    Tendsto (fun x : ℝ => (Real.cos x ^ 2 - 1) / x^2) (𝓝[≠] 0) (𝓝 (-1)) := by
  have h := (ex49_sin_div.pow 2).neg
  convert h using 1
  · funext x
    rw [div_pow]
    have hs := Real.sin_sq_add_cos_sq x
    rw [← neg_div]
    congr 1
    linarith
  · norm_num

/-- Exercise 51(a): one-sided zero-over-zero rules. -/
theorem ex51_right {f g : ℝ → ℝ} {a L : ℝ}
    (hf : ∀ᶠ x in 𝓝[>] a, DifferentiableAt ℝ f x)
    (hg : ∀ᶠ x in 𝓝[>] a, deriv g x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0))
    (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (h : Tendsto (fun x => deriv f x / deriv g x) (𝓝[>] a) (𝓝 L)) :
    Tendsto (fun x => f x / g x) (𝓝[>] a) (𝓝 L) :=
  deriv.lhopital_zero_nhdsGT hf hg hfa hga h

theorem ex51_left {f g : ℝ → ℝ} {a L : ℝ}
    (hf : ∀ᶠ x in 𝓝[<] a, DifferentiableAt ℝ f x)
    (hg : ∀ᶠ x in 𝓝[<] a, deriv g x ≠ 0)
    (hfa : Tendsto f (𝓝[<] a) (𝓝 0))
    (hga : Tendsto g (𝓝[<] a) (𝓝 0))
    (h : Tendsto (fun x => deriv f x / deriv g x) (𝓝[<] a) (𝓝 L)) :
    Tendsto (fun x => f x / g x) (𝓝[<] a) (𝓝 L) :=
  deriv.lhopital_zero_nhdsLT hf hg hfa hga h

/-- Exercise 51(c): zero-over-zero at positive and negative infinity. -/
theorem ex51_atTop {f g : ℝ → ℝ} {L : ℝ}
    (hf : ∀ᶠ x : ℝ in atTop, DifferentiableAt ℝ f x)
    (hg : ∀ᶠ x : ℝ in atTop, deriv g x ≠ 0)
    (hfa : Tendsto f atTop (𝓝 0)) (hga : Tendsto g atTop (𝓝 0))
    (h : Tendsto (fun x => deriv f x / deriv g x) atTop (𝓝 L)) :
    Tendsto (fun x => f x / g x) atTop (𝓝 L) :=
  deriv.lhopital_zero_atTop hf hg hfa hga h

theorem ex51_atBot {f g : ℝ → ℝ} {L : ℝ}
    (hf : ∀ᶠ x : ℝ in atBot, DifferentiableAt ℝ f x)
    (hg : ∀ᶠ x : ℝ in atBot, deriv g x ≠ 0)
    (hfa : Tendsto f atBot (𝓝 0)) (hga : Tendsto g atBot (𝓝 0))
    (h : Tendsto (fun x => deriv f x / deriv g x) atBot (𝓝 L)) :
    Tendsto (fun x => f x / g x) atBot (𝓝 L) :=
  deriv.lhopital_zero_atBot hf hg hfa hga h

/-- Exercise 54(b,c): Darboux's theorem does not assume continuity of the derivative. -/
theorem ex54_darboux {f : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (h : Differentiable ℝ f) (ha : deriv f a < m) (hb : m < deriv f b) :
    ∃ c ∈ Ioo a b, deriv f c = m :=
  exists_hasDerivWithinAt_eq_of_gt_of_lt hab
    (fun x _ => (h x).hasDerivAt.hasDerivWithinAt) ha hb

theorem ex54_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : Differentiable ℝ f) (ha : deriv f a < 0) (hb : 0 < deriv f b) :
    ∃ c ∈ Ioo a b, deriv f c = 0 :=
  ex54_darboux hab h ha hb

/-- Exercise 59: a strictly increasing derivative places the graph strictly
above its tangent at all other points. -/
theorem ex59_tangent {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hm : StrictMono (deriv f)) {a x : ℝ} (hax : x ≠ a) :
    f a + deriv f a * (x-a) < f x := by
  rcases lt_or_gt_of_ne hax with h | h
  · obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f h
        hf.continuous.continuousOn hf.differentiableOn
    have H := hm hc.2
    rw [he, div_lt_iff₀ (sub_pos.mpr h)] at H
    linarith
  · obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f h
        hf.continuous.continuousOn hf.differentiableOn
    have H := hm hc.1
    rw [he, lt_div_iff₀ (sub_pos.mpr h)] at H
    linarith

/-- Exercise 60: a strictly increasing derivative makes positive secant slopes
from the origin strictly increasing. -/
theorem ex60_secants {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hzero : f 0 = 0) (hm : StrictMono (deriv f)) :
    StrictMonoOn (fun x => f x / x) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact hf.continuous.continuousOn.div continuous_id.continuousOn
      (fun x hx => ne_of_gt hx)
  · intro x hx
    rw [interior_Ioi] at hx
    have hp : 0 < x := hx
    obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f hp
        hf.continuous.continuousOn hf.differentiableOn
    have H := hm hc.2
    rw [he, hzero, sub_zero, sub_zero, div_lt_iff₀ hp] at H
    change 0 < deriv (f / id) x
    rw [((hf x).hasDerivAt.div (hasDerivAt_id x) (ne_of_gt hp)).deriv]
    simp only [id_eq, mul_one]
    exact div_pos (sub_pos.mpr H) (sq_pos_of_pos hp)

/-- Exercise 61: strict Bernoulli requires n ≥ 2, since n=1 gives equality. -/
theorem ex61_bernoulli (x : ℝ) (hx : -1 < x) (hnz : x ≠ 0)
    (n : ℕ) (hn : 2 ≤ n) : 1 + (n:ℝ)*x < (1+x)^n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    norm_num
    nlinarith [sq_pos_of_ne_zero hnz]
  | succ k ih =>
    have hp : 0 < 1+x := by linarith
    have H := mul_lt_mul_of_pos_right (ih (by omega)) hp
    have H' : 0 < ((2+k:ℕ):ℝ)*x^2 := by positivity
    push_cast at H H' ⊢
    rw [show 2 + (k+1) = (2+k)+1 by omega, pow_succ]
    nlinarith

/-- Exercise 62(a): a global, hence local, minimum. -/
noncomputable def ex62_oscillatory (x : ℝ) : ℝ := x^4 * Real.sin (1/x)^2

theorem ex62_minimum : IsLocalMin ex62_oscillatory 0 := by
  apply Filter.Eventually.of_forall
  intro x
  simp only [ex62_oscillatory, zero_pow (by decide : 4 ≠ 0), zero_mul]
  positivity

/-- Exercise 63(a): continuity of a positive derivative yields local increase. -/
theorem ex63_local_increasing {f : ℝ → ℝ} {a : ℝ}
    (hf : Differentiable ℝ f) (hc : ContinuousAt (deriv f) a)
    (hp : 0 < deriv f a) :
    ∃ r > 0, StrictMonoOn f (Ioo (a-r) (a+r)) := by
  have h : ∀ᶠ x in 𝓝 a, 0 < deriv f x :=
    hc.tendsto.eventually (Ioi_mem_nhds hp)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r, hr, strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    hf.continuous.continuousOn ?_⟩
  intro x hx
  rw [interior_Ioo] at hx
  apply hball
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Exercise 48: the original quotient tends to -4. -/
theorem ex48_limit :
    Tendsto (fun x : ℝ => (x^3+x-2)/(x^2-3*x+2)) (𝓝[≠] 1) (𝓝 (-4)) := by
  have h : Tendsto (fun x : ℝ => (x^2+x+2)/(x-2)) (𝓝 1) (𝓝 (-4)) := by
    have hcont : ContinuousAt (fun x : ℝ => (x^2+x+2)/(x-2)) 1 := by
      fun_prop (disch := norm_num)
    convert hcont.tendsto using 1
    norm_num
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [(@self_mem_nhdsWithin ℝ _ 1 ({1} : Set ℝ)ᶜ),
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_ne_nhds (by norm_num : (1:ℝ) ≠ 2))] with x hx hx2
  exact (ex48_cancel x (by simpa using hx) hx2).symm

theorem ex49_tan :
    Tendsto (fun x : ℝ => x / Real.tan x) (𝓝[≠] 0) (𝓝 1) := by
  have hc : Tendsto Real.cos (𝓝[≠] (0:ℝ)) (𝓝 1) := by
    simpa using (Real.continuous_cos.continuousAt (x := (0:ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hs := hc.div ex49_sin_div (by norm_num : (1:ℝ) ≠ 0)
  convert hs using 1
  · funext x
    change x / Real.tan x = Real.cos x / (Real.sin x / x)
    rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div, div_div_eq_mul_div, mul_comm]
  · norm_num

/-- Exercise 58: a nonconstant even power has strictly increasing derivative. -/
theorem ex58_even_power_tangent (n : ℕ) (hn : Even n) (h : n ≠ 0)
    {a x : ℝ} (hax : x ≠ a) :
    a^n + deriv (fun t : ℝ => t^n) a * (x-a) < x^n := by
  apply ex59_tangent (f := fun t : ℝ => t^n) (by fun_prop) _ hax
  change StrictMono (fun t : ℝ => deriv (fun x : ℝ => x^n) t)
  simp_rw [deriv_pow_field]
  exact StrictMono.const_mul (Odd.strictMono_pow <|
    Nat.Even.sub_odd (Nat.pos_of_ne_zero h) hn <| Nat.odd_iff.2 rfl)
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero h))

/-- Exercise 55(b): no infinite one-sided limit of a derivative at a
differentiability point is possible. -/
theorem ex55_no_infinite_limits {f : ℝ → ℝ} {a : ℝ}
    (hf : DifferentiableAt ℝ f a) :
    ¬ Tendsto (deriv f) (𝓝[>] a) atTop ∧
    ¬ Tendsto (deriv f) (𝓝[>] a) atBot ∧
    ¬ Tendsto (deriv f) (𝓝[<] a) atTop ∧
    ¬ Tendsto (deriv f) (𝓝[<] a) atBot := by
  exact ⟨fun h => not_differentiableWithinAt_of_deriv_tendsto_atTop_Ioi f h hf.differentiableWithinAt,
    fun h => not_differentiableWithinAt_of_deriv_tendsto_atBot_Ioi f h hf.differentiableWithinAt,
    fun h => not_differentiableWithinAt_of_deriv_tendsto_atTop_Iio f h hf.differentiableWithinAt,
    fun h => not_differentiableWithinAt_of_deriv_tendsto_atBot_Iio f h hf.differentiableWithinAt⟩

/-- Exercise 56: differentiability of the absolute value at a continuity point. -/
theorem ex56_differentiable_of_abs {f : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousAt f a) (hd : DifferentiableAt ℝ (fun x => |f x|) a) :
    DifferentiableAt ℝ f a := by
  rcases lt_trichotomy (f a) 0 with hn | hz | hp
  · apply hd.neg.congr_of_eventuallyEq
    filter_upwards [hc.tendsto.eventually (Iio_mem_nhds hn)] with x hx
    simp [abs_of_neg hx]
  · have hm : IsLocalMin (fun x => |f x|) a := by
      exact Filter.Eventually.of_forall (fun x => by simp [hz, abs_nonneg])
    have hder := hd.hasDerivAt
    rw [hm.hasDerivAt_eq_zero hder] at hder
    refine (((hasDerivAt_iff_tendsto_slope (f' := (0:ℝ))).mpr ?_)).differentiableAt
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := hder.tendsto_slope.norm
    simp only [slope_fun_def_field, hz, abs_zero, sub_zero, Real.norm_eq_abs,
      abs_div, abs_abs, norm_zero] at h ⊢
    exact h
  · apply hd.congr_of_eventuallyEq
    filter_upwards [hc.tendsto.eventually (Ioi_mem_nhds hp)] with x hx
    simp [abs_of_pos hx]

/-- Exercise 62(b), first derivative at the origin. -/
theorem ex62_deriv_zero : HasDerivAt ex62_oscillatory 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun x : ℝ => |x|^3) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => |x|^3) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [(@self_mem_nhdsWithin ℝ _ 0 ({0} : Set ℝ)ᶜ)] with x hx
  have hn : x ≠ 0 := by simpa using hx
  have he : x⁻¹ * (x^4 * Real.sin (1/x)^2) = x^3 * Real.sin (1/x)^2 := by
    field_simp
  simp only [zero_add, smul_eq_mul, ex62_oscillatory, zero_pow (by decide : 4 ≠ 0),
    zero_mul, sub_zero, he, Real.norm_eq_abs, abs_mul, abs_pow]
  have hs : |Real.sin (1/x)|^2 ≤ 1 := by
    nlinarith [Real.abs_sin_le_one (1/x), abs_nonneg (Real.sin (1/x))]
  calc
    |x|^3 * |Real.sin (1/x)|^2 ≤ |x|^3 * 1 :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = |x|^3 := mul_one _

/-- Exercise 54(a): endpoint minimum yields the appropriate derivative sign. -/
theorem ex54_min_at_left {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : DifferentiableAt ℝ f a) (hm : IsMinOn f (Icc a b) a) :
    0 ≤ deriv f a := by
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hab)
  have ht : b-a ∈ posTangentConeAt (Icc a b) a :=
    sub_mem_posTangentConeAt_of_segment_subset (segment_eq_Icc hab.le ▸ Subset.rfl)
  simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply] using
    hm.localize.hasFDerivWithinAt_nonneg hf.hasDerivAt.hasDerivWithinAt ht

theorem ex54_min_at_right {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : DifferentiableAt ℝ f b) (hm : IsMinOn f (Icc a b) b) :
    deriv f b ≤ 0 := by
  apply nonpos_of_mul_nonneg_right _ (sub_neg.mpr hab)
  have ht : a-b ∈ posTangentConeAt (Icc a b) b :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm, segment_eq_Icc hab.le])
  simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply] using
    hm.localize.hasFDerivWithinAt_nonneg hf.hasDerivAt.hasDerivWithinAt ht

/-- Exercise 57(a): equality of even powers is impossible unless x=0 or y=0. -/
theorem ex57_even (n : ℕ) (hn : Even n) (x y : ℝ) (hy : y ≠ 0)
    (he : x^n+y^n=(x+y)^n) : x = 0 := by
  by_contra hx
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    norm_num at he
  have hmono : StrictMono (fun t : ℝ => t^(n-1)) :=
    Odd.strictMono_pow (Nat.Even.sub_odd (Nat.pos_of_ne_zero hn0) hn (Nat.odd_iff.2 rfl))
  let f : ℝ → ℝ := fun t => t^n+y^n-(t+y)^n
  have hf : Differentiable ℝ f := by unfold f; fun_prop
  have hx0 : f x = 0 := sub_eq_zero.mpr he
  have h00 : f 0 = 0 := by simp [f, zero_pow hn0]
  have hne (c : ℝ) : deriv f c ≠ 0 := by
    have hD : HasDerivAt f ((n:ℝ)*c^(n-1)-(n:ℝ)*(c+y)^(n-1)) c := by
      unfold f
      convert ((hasDerivAt_pow n c).add (hasDerivAt_const c (y^n))).sub
        ((hasDerivAt_id c).add_const y |>.pow n) using 1 <;> simp [id]
    rw [hD.deriv, sub_ne_zero]
    intro h
    apply hy
    have H : c^(n-1) = (c+y)^(n-1) :=
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn0) h
    have := hmono.injective H
    linarith
  rcases lt_or_gt_of_ne hx with h | h
  · obtain ⟨c, hc, he'⟩ := exists_deriv_eq_slope f h
        hf.continuous.continuousOn hf.differentiableOn
    exact hne c (by simpa [h00, hx0] using he')
  · obtain ⟨c, hc, he'⟩ := exists_deriv_eq_slope f h
        hf.continuous.continuousOn hf.differentiableOn
    exact hne c (by simpa [h00, hx0] using he')

/-- Exercise 50: removing the zero singularity produces derivative 17/2. -/
theorem ex50_quotient_deriv {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hg0 : g 0 = 0) (hd0 : deriv g 0 = 0)
    (hdd : HasDerivAt (deriv g) 17 0) :
    HasDerivAt (fun x => g x / x) (17/2) 0 := by
  have hlim : Tendsto (fun x => deriv g x / x) (𝓝[≠] (0:ℝ)) (𝓝 17) := by
    simpa [slope_fun_def_field, hd0] using hdd.tendsto_slope
  have hdiv : Tendsto (fun x => deriv g x / deriv (fun t : ℝ => t^2) x)
      (𝓝[≠] (0:ℝ)) (𝓝 (17/2)) := by
    have h := hlim.div_const 2
    refine h.congr' (Filter.Eventually.of_forall (fun x => ?_))
    simp only [deriv_pow_field, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have h0 : Tendsto g (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa [hg0] using (hg 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun x : ℝ => x^2) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => x^2) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hne : ∀ᶠ x in 𝓝[≠] (0:ℝ), deriv (fun t : ℝ => t^2) x ≠ 0 := by
    filter_upwards [(@self_mem_nhdsWithin ℝ _ 0 ({0} : Set ℝ)ᶜ)] with x hx
    have hn : x ≠ 0 := by simpa using hx
    simp [deriv_pow_field, hn]
  have hq := deriv.lhopital_zero_nhdsNE (Filter.Eventually.of_forall hg) hne h0 hpow hdiv
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field]
  simp only [div_zero, sub_zero]
  refine hq.congr' (Filter.Eventually.of_forall (fun x => ?_))
  change g x / x^2 = g x / x / x
  rw [div_div, pow_two]

theorem ex62_deriv_formula (x : ℝ) (hx : x ≠ 0) :
    deriv ex62_oscillatory x =
      4*x^3*Real.sin (1/x)^2-2*x^2*Real.sin (1/x)*Real.cos (1/x) := by
  unfold ex62_oscillatory
  have hd := (hasDerivAt_pow 4 x).mul
    (((Real.hasDerivAt_sin (1/x)).comp x
       ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id x) hx)).pow 2)
  convert hd.deriv using 1
  simp [Function.comp_def]
  field_simp
  <;> ring

theorem ex62_second_deriv_zero : HasDerivAt (deriv ex62_oscillatory) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun x : ℝ => 4*|x|^2 + 2*|x|) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => 4*|x|^2 + 2*|x|) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [(@self_mem_nhdsWithin ℝ _ 0 ({0} : Set ℝ)ᶜ)] with x hx
  have hn : x ≠ 0 := by simpa using hx
  simp only [zero_add, smul_eq_mul, ex62_deriv_zero.deriv, sub_zero,
    ex62_deriv_formula x hn, Real.norm_eq_abs]
  have he : x⁻¹ * (4*x^3*Real.sin (1/x)^2-2*x^2*Real.sin (1/x)*Real.cos (1/x)) =
      4*x^2*Real.sin (1/x)^2-2*x*Real.sin (1/x)*Real.cos (1/x) := by
    field_simp
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
  norm_num
  have hs := Real.abs_sin_le_one (1/x)
  have hc := Real.abs_cos_le_one (1/x)
  have hs2 : |Real.sin (1/x)|^2 ≤ 1 := by
    nlinarith [abs_nonneg (Real.sin (1/x))]
  have h1 : 4*|x|^2*|Real.sin (1/x)|^2 ≤ 4*|x|^2 := by
    calc
      _ ≤ (4*|x|^2)*1 := mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ = _ := mul_one _
  have h2 : 2*|x| *|Real.sin (1/x)| *|Real.cos (1/x)| ≤ 2*|x| := by
    calc
      _ ≤ 2*|x| *|Real.sin (1/x)| *1 := mul_le_mul_of_nonneg_left hc (by positivity)
      _ ≤ 2*|x| *1 := by simpa using mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*|x| by positivity)
      _ = _ := mul_one _
  simpa [one_div] using add_le_add h1 h2

end Spivak.Calculus.Chapter11

/-! # Chapter 11 appendix: convex functions
The terminology "convex" in the text is represented by strict convexity.
Weak convexity uses the non-strict chord inequality. -/

namespace Spivak.Calculus.Chapter11.Convexity
open Set
open scoped BigOperators

variable {f g : ℝ → ℝ} {s : Set ℝ}

theorem strict_chord_iff : StrictConvexOn ℝ s f ↔
    Convex ℝ s ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ t : ℝ, 0 < t → t < 1 →
      f (t * x + (1-t) * y) < t * f x + (1-t) * f y := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro x hx y hy hxy t ht ht'
    simpa [smul_eq_mul] using h.2 hx hy hxy ht (sub_pos.mpr ht') (by ring : t + (1-t) = 1)
  · rintro ⟨hs, h⟩
    refine ⟨hs, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have hb' : b = 1-a := by linarith
    subst b
    simpa [smul_eq_mul] using h x hx y hy hxy a ha (by linarith)

theorem strict_secant_iff : StrictConvexOn ℝ s f ↔
    Convex ℝ s ∧ ∀ ⦃x y z : ℝ⦄, x ∈ s → z ∈ s → x < y → y < z →
      (f y - f x)/(y-x) < (f z-f y)/(z-y) :=
  strictConvexOn_iff_slope_strict_mono_adjacent

theorem strictly_increasing_derivative_convex (hs : Convex ℝ s)
    (h : ContinuousOn f s) (hd : StrictMonoOn (deriv f) (interior s)) :
    StrictConvexOn ℝ s f := hd.strictConvexOn_of_deriv hs h

theorem strictly_positive_second_derivative_convex (hs : Convex ℝ s)
    (h : ContinuousOn f s) (hd : ∀ x ∈ interior s, 0 < deriv (deriv f) x) :
    StrictConvexOn ℝ s f :=
  strictConvexOn_of_deriv2_pos hs h hd

theorem strictly_negative_second_derivative_concave (hs : Convex ℝ s)
    (h : ContinuousOn f s) (hd : ∀ x ∈ interior s, deriv (deriv f) x < 0) :
    StrictConcaveOn ℝ s f :=
  strictConcaveOn_of_deriv2_neg hs h hd

theorem derivative_strictly_increasing (h : StrictConvexOn ℝ s f)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) : StrictMonoOn (deriv f) s :=
  h.strictMonoOn_deriv hd

/-- Theorem 1: every tangent to a strictly convex graph is strictly below
all other points of the graph. -/
theorem strict_above_tangent (h : StrictConvexOn ℝ s f)
    {a x : ℝ} (ha : a ∈ s) (hx : x ∈ s) (hne : a ≠ x)
    (hd : DifferentiableAt ℝ f a) :
    f a + deriv f a * (x-a) < f x := by
  rcases lt_or_gt_of_ne hne with hax | hxa
  · have H := h.deriv_lt_slope ha hx hax hd
    rw [slope_def_field] at H
    have := (lt_div_iff₀ (sub_pos.mpr hax)).mp H
    linarith
  · have H := h.slope_lt_deriv hx ha hxa hd
    rw [slope_def_field] at H
    have := (div_lt_iff₀ (sub_pos.mpr hxa)).mp H
    linarith [show deriv f a * (a-x) = -(deriv f a * (x-a)) by ring]

/-- Theorem 3: strict tangent support implies strict convexity. -/
theorem strict_convex_of_above_tangents (hs : Convex ℝ s) (hc : ContinuousOn f s)
    (ht : ∀ a ∈ s, ∀ x ∈ s, a ≠ x → f a + deriv f a * (x-a) < f x) :
    StrictConvexOn ℝ s f := by
  apply strictly_increasing_derivative_convex hs hc
  intro a ha b hb hab
  have h1 := ht a (interior_subset ha) b (interior_subset hb) hab.ne
  have h2 := ht b (interior_subset hb) a (interior_subset ha) hab.ne'
  have HE : (deriv f b - deriv f a) * (b-a) =
      -(deriv f b * (a-b)) - deriv f a * (b-a) := by ring
  have h3 : 0 < (deriv f b - deriv f a) * (b-a) := by linarith
  rcases (mul_pos_iff.mp h3) with hp | hn
  · linarith [hp.1]
  · linarith [hn.2]

/-- Exercise 5: the composition needs no injectivity of the inner function. -/
theorem strict_convex_comp (h : StrictConvexOn ℝ s f)
    (hg : ConvexOn ℝ (Set.univ : Set ℝ) g) (hm : StrictMono g) :
    StrictConvexOn ℝ s (g ∘ f) := by
  refine ⟨h.1, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  exact (hm (h.2 hx hy hxy ha hb hab)).trans_le
    (hg.2 (mem_univ _) (mem_univ _) ha.le hb.le hab)

/-- Strict convexity of a quadratic with positive leading coefficient. -/
theorem strict_quadratic (A B C : ℝ) (hA : 0 < A) (hs : Convex ℝ s) :
    StrictConvexOn ℝ s (fun x => A*x^2+B*x+C) := by
  apply strict_chord_iff.mpr
  refine ⟨hs, ?_⟩
  intro x hx y hy hne t ht ht'
  have hpos : 0 < A * t * (1-t) * (x-y)^2 :=
    mul_pos (mul_pos (mul_pos hA ht) (sub_pos.mpr ht'))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  linarith [show
    t*(A*x^2+B*x+C)+(1-t)*(A*y^2+B*y+C) -
      (A*(t*x+(1-t)*y)^2+B*(t*x+(1-t)*y)+C) =
        A*t*(1-t)*(x-y)^2 by ring]

/-- The affine line joining two consecutive integer points of the parabola. -/
def integerChord (k : ℤ) (x : ℝ) : ℝ :=
  (2*(k:ℝ)+1)*x-(k:ℝ)*((k:ℝ)+1)

/-- Piecewise-linear interpolation of the integer values of the parabola. -/
noncomputable def integerInterpolant (x : ℝ) : ℝ := integerChord ⌊x⌋ x

theorem integerChord_le_interpolant (k : ℤ) (x : ℝ) :
    integerChord k x ≤ integerInterpolant x := by
  let n : ℤ := ⌊x⌋
  have hn : (n:ℝ) ≤ x := Int.floor_le x
  have hnx : x < (n:ℝ)+1 := Int.lt_floor_add_one x
  change integerChord k x ≤ integerChord n x
  have hp : 0 ≤ ((n:ℝ)-(k:ℝ)) * (2*x-((n:ℝ)+(k:ℝ)+1)) := by
    rcases lt_trichotomy k n with h | h | h
    · have hh : (k:ℝ)+1 ≤ (n:ℝ) := by
        exact_mod_cast (show k+1 ≤ n by omega)
      exact mul_nonneg (by linarith) (by linarith)
    · subst k
      simp
    · have hh : (n:ℝ)+1 ≤ (k:ℝ) := by
        exact_mod_cast (show n+1 ≤ k by omega)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  unfold integerChord
  linarith [show (2*(n:ℝ)+1)*x-(n:ℝ)*((n:ℝ)+1) -
      ((2*(k:ℝ)+1)*x-(k:ℝ)*((k:ℝ)+1)) =
      ((n:ℝ)-(k:ℝ))*(2*x-((n:ℝ)+(k:ℝ)+1)) by ring]

theorem integerInterpolant_convex : ConvexOn ℝ (univ : Set ℝ) integerInterpolant := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let n : ℤ := ⌊a*x+b*y⌋
  have hx := mul_le_mul_of_nonneg_left (integerChord_le_interpolant n x) ha
  have hy := mul_le_mul_of_nonneg_left (integerChord_le_interpolant n y) hb
  simp only [smul_eq_mul]
  change integerChord n (a*x+b*y) ≤ _
  unfold integerChord at *
  linarith [show (2*(n:ℝ)+1)*(a*x+b*y)-(n:ℝ)*((n:ℝ)+1) =
      a*((2*(n:ℝ)+1)*x-(n:ℝ)*((n:ℝ)+1))+
      b*((2*(n:ℝ)+1)*y-(n:ℝ)*((n:ℝ)+1)) by
        linear_combination ((n:ℝ)*((n:ℝ)+1))*hab]

/-- Exercise 3: two strictly convex functions meet exactly at the integers. -/
theorem convex_functions_meeting_at_integers :
    ∃ u v : ℝ → ℝ, StrictConvexOn ℝ univ u ∧ StrictConvexOn ℝ univ v ∧
      ∀ x, u x = v x ↔ ∃ k : ℤ, x = (k:ℝ) := by
  refine ⟨fun x => 2*x^2, fun x => x^2+integerInterpolant x, ?_, ?_, ?_⟩
  · simpa using strict_quadratic 2 0 0 (by norm_num) (convex_univ : Convex ℝ (univ : Set ℝ))
  · have hsq : StrictConvexOn ℝ (univ : Set ℝ) (fun x : ℝ => x^2) := by
      simpa using strict_quadratic 1 0 0 (by norm_num) (convex_univ : Convex ℝ (univ : Set ℝ))
    exact hsq.add_convexOn integerInterpolant_convex
  · intro x
    change 2*x^2 = x^2+integerInterpolant x ↔ _
    constructor
    · intro h
      have he : (x-(↑⌊x⌋:ℝ)) * ((↑⌊x⌋:ℝ)+1-x) = 0 := by
        unfold integerInterpolant integerChord at h
        linarith [show (x-(↑⌊x⌋:ℝ)) * ((↑⌊x⌋:ℝ)+1-x) =
          (2*(↑⌊x⌋:ℝ)+1)*x-(↑⌊x⌋:ℝ)*((↑⌊x⌋:ℝ)+1)-x^2 by ring]
      rcases mul_eq_zero.mp he with hz | hz
      · exact ⟨⌊x⌋, sub_eq_zero.mp hz⟩
      · have hh := Int.lt_floor_add_one x
        linarith
    · rintro ⟨k, rfl⟩
      unfold integerInterpolant integerChord
      rw [Int.floor_intCast]
      ring

/-- Exercise 5(b): reversing the composition order can destroy convexity. -/
theorem reversed_composition_counterexample :
    let u : ℝ → ℝ := fun x => x^2
    let v : ℝ → ℝ := fun x => x^2-2*x
    StrictConvexOn ℝ (Ici 0) u ∧ StrictConvexOn ℝ (Ici 0) v ∧
    StrictMonoOn u (Ici 0) ∧ ¬ ConvexOn ℝ (Icc 0 1) (v ∘ u) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using (strict_quadratic 1 0 0 (by norm_num) (convex_Ici (0:ℝ)))
  · simpa [sub_eq_add_neg, neg_mul] using
      (strict_quadratic 1 (-2) 0 (by norm_num) (convex_Ici (0:ℝ)))
  · intro x hx y hy hxy
    have hx' : 0 ≤ x := hx
    have hprod := mul_pos (sub_pos.mpr hxy) (show 0 < y+x by linarith)
    nlinarith
  · intro h
    have hh := h.2 (show (0:ℝ) ∈ Icc 0 1 by norm_num)
      (show (1:ℝ) ∈ Icc 0 1 by norm_num)
      (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num)
      (show (1/2:ℝ)+(1/2:ℝ)=1 by norm_num)
    norm_num [smul_eq_mul, Function.comp_def] at hh

/-- Exercise 6(c): a rising chord forces all later chords to rise. -/
theorem increasing_tail (h : StrictConvexOn ℝ s f) {a b : ℝ}
    (ha : a ∈ s) (hab : a < b) (hfab : f a < f b) :
    StrictMonoOn f (s ∩ Ici b) := by
  intro x hx y hy hxy
  have hax : a < x := lt_of_lt_of_le hab hx.2
  have hp : 0 < (f x-f a)/(x-a) := by
    rcases eq_or_lt_of_le (show b ≤ x from hx.2) with he | hl
    · subst x
      exact div_pos (sub_pos.mpr hfab) (sub_pos.mpr hab)
    · have h1 := h.slope_strict_mono_adjacent ha hx.1 hab hl
      have h2 : 0 < (f b-f a)/(b-a) := div_pos (sub_pos.mpr hfab) (sub_pos.mpr hab)
      have h3 : 0 < f x-f b := by
        have := (div_pos_iff.mp (h2.trans h1))
        rcases this with hpos | hneg
        · exact hpos.1
        · linarith [hneg.2]
      exact div_pos (by linarith) (sub_pos.mpr hax)
  have hm := h.slope_strict_mono_adjacent ha hy.1 hax hxy
  by_contra! hn
  have hn' : (f y-f x)/(y-x) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

/-- Exercise 6(c): a falling chord forces all earlier chords to fall. -/
theorem decreasing_head (h : StrictConvexOn ℝ s f) {a b : ℝ}
    (hb : b ∈ s) (hab : a < b) (hfab : f b < f a) :
    StrictAntiOn f (s ∩ Iic a) := by
  intro x hx y hy hxy
  have hyb : y < b := lt_of_le_of_lt hy.2 hab
  have hp : (f b-f y)/(b-y) < 0 := by
    rcases eq_or_lt_of_le (show y ≤ a from hy.2) with he | hl
    · subst y
      exact div_neg_of_neg_of_pos (sub_neg.mpr hfab) (sub_pos.mpr hab)
    · have h1 := h.slope_strict_mono_adjacent hy.1 hb hl hab
      have h2 : (f b-f a)/(b-a) < 0 :=
        div_neg_of_neg_of_pos (sub_neg.mpr hfab) (sub_pos.mpr hab)
      have h3 : f a-f y < 0 := by
        have := div_neg_iff.mp (h1.trans h2)
        rcases this with hp | hn
        · linarith [hp.2]
        · exact hn.1
      exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hyb)
  have hm := h.slope_strict_mono_adjacent hx.1 hb hxy hyb
  by_contra! hn
  have hn' : 0 ≤ (f y-f x)/(y-x) := div_nonneg (by linarith) (by linarith)
  linarith

/-- Exercise 7: a positive decreasing function, initially flat, has a
zero of its second derivative somewhere on the positive half-line. -/
theorem exists_zero_second_derivative (hd : Differentiable ℝ f)
    (hd2 : Differentiable ℝ (deriv f)) (hp : ∀ x ≥ 0, 0 < f x)
    (hm : StrictAntiOn f (Ici 0)) (h0 : deriv f 0 = 0) :
    ∃ x > 0, deriv (deriv f) x = 0 := by
  obtain ⟨x₀, hx₀, he⟩ := exists_deriv_eq_slope f (show (0:ℝ) < 1 by norm_num)
    hd.continuous.continuousOn hd.differentiableOn
  have hneg : deriv f x₀ < 0 := by
    rw [he]
    apply div_neg_of_neg_of_pos
    · exact sub_neg.mpr (hm (by simp) (by norm_num) (by norm_num))
    · norm_num
  let T := x₀ + f x₀ / (-deriv f x₀) + 1
  have hxpos := hp x₀ hx₀.1.le
  have hT : x₀ < T := by
    dsimp [T]
    have := div_pos hxpos (neg_pos.mpr hneg)
    linarith
  have hTpos : 0 < T := hx₀.1.trans hT
  obtain ⟨x₁, hx₁, he₁⟩ := exists_deriv_eq_slope f hT
    hd.continuous.continuousOn hd.differentiableOn
  have hbetter : deriv f x₀ < deriv f x₁ := by
    rw [he₁, lt_div_iff₀ (sub_pos.mpr hT)]
    have H : deriv f x₀ * (T-x₀) = -f x₀ + deriv f x₀ := by
      dsimp [T]
      field_simp [ne_of_lt hneg]
      ring
    linarith [hp T hTpos.le]
  have hx₁pos := hx₀.1.trans hx₁.1
  have hn : (Icc (0:ℝ) x₁).Nonempty := ⟨x₀, hx₀.1.le, hx₁.1.le⟩
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn hn hd2.continuous.continuousOn
  have hc0 : 0 < c := by
    have hh : deriv f c ≤ deriv f x₀ :=
      hmin (show x₀ ∈ Icc 0 x₁ from ⟨hx₀.1.le, hx₁.1.le⟩)
    rcases eq_or_lt_of_le hc.1 with hec | hlt
    · rw [← hec, h0] at hh
      linarith
    · exact hlt
  have hc1 : c < x₁ := by
    have hh : deriv f c ≤ deriv f x₀ :=
      hmin (show x₀ ∈ Icc 0 x₁ from ⟨hx₀.1.le, hx₁.1.le⟩)
    rcases eq_or_lt_of_le hc.2 with hec | hlt
    · rw [hec] at hh
      linarith
    · exact hlt
  exact ⟨c, hc0, (hmin.isLocalMin (Icc_mem_nhds hc0 hc1)).deriv_eq_zero⟩

/-- Exercise 8: the midpoint inequality at distinct arguments. -/
theorem strict_midpoint (h : StrictConvexOn ℝ s f)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    f ((x+y)/2) < (f x+f y)/2 := by
  have hh := (strict_chord_iff.mp h).2 x hx y hy hne (1/2) (by norm_num) (by norm_num)
  have he1 : (1/2:ℝ)*x + (1-1/2)*y = (x+y)/2 := by ring
  have he2 : (1/2:ℝ)*f x + (1-1/2)*f y = (f x+f y)/2 := by ring
  rwa [he1, he2] at hh

/-- Exercise 9: finite Jensen inequality, including zero weights. -/
theorem jensen {ι : Type*} {t : Finset ι} {w p : ι → ℝ}
    (h : ConvexOn ℝ s f) (hw : ∀ i ∈ t, 0 ≤ w i)
    (hsum : ∑ i ∈ t, w i = 1) (hp : ∀ i ∈ t, p i ∈ s) :
    f (∑ i ∈ t, w i * p i) ≤ ∑ i ∈ t, w i * f (p i) := by
  simpa [smul_eq_mul] using h.map_sum_le hw hsum hp

theorem strict_jensen {ι : Type*} {t : Finset ι} {w p : ι → ℝ}
    (h : StrictConvexOn ℝ s f) (hw : ∀ i ∈ t, 0 < w i)
    (hsum : ∑ i ∈ t, w i = 1) (hp : ∀ i ∈ t, p i ∈ s)
    (hne : ∃ j ∈ t, ∃ k ∈ t, p j ≠ p k) :
    f (∑ i ∈ t, w i * p i) < ∑ i ∈ t, w i * f (p i) := by
  simpa [smul_eq_mul] using h.map_sum_lt hw hsum hp hne

theorem jensen_equality_iff {ι : Type*} {t : Finset ι} {w p : ι → ℝ}
    (h : StrictConvexOn ℝ s f) (hw : ∀ i ∈ t, 0 < w i)
    (hsum : ∑ i ∈ t, w i = 1) (hp : ∀ i ∈ t, p i ∈ s) :
    f (∑ i ∈ t, w i * p i) = ∑ i ∈ t, w i * f (p i) ↔
      ∀ j ∈ t, p j = ∑ i ∈ t, w i * p i := by
  simpa [smul_eq_mul] using h.map_sum_eq_iff hw hsum hp

/-- Exercise 9(a): a weighted mean stays inside every common interval. -/
theorem weighted_mean_bounds {ι : Type*} {t : Finset ι} {w p : ι → ℝ}
    {a b : ℝ} (hw : ∀ i ∈ t, 0 ≤ w i)
    (hsum : ∑ i ∈ t, w i = 1) (hp : ∀ i ∈ t, a ≤ p i ∧ p i ≤ b) :
    a ≤ (∑ i ∈ t, w i * p i) ∧ (∑ i ∈ t, w i * p i) ≤ b := by
  constructor
  · calc
      a = (∑ i ∈ t, w i) * a := by rw [hsum, one_mul]
      _ = ∑ i ∈ t, w i * a := Finset.sum_mul _ _ _
      _ ≤ ∑ i ∈ t, w i * p i :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hp i hi).1 (hw i hi)
  · calc
      (∑ i ∈ t, w i * p i) ≤ ∑ i ∈ t, w i * b :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hp i hi).2 (hw i hi)
      _ = (∑ i ∈ t, w i) * b := (Finset.sum_mul _ _ _).symm
      _ = b := by rw [hsum, one_mul]

/-- The horizontal chord lemma. -/
theorem below_horizontal_chord (h : StrictConvexOn ℝ s f)
    {a x b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hax : a < x) (hxb : x < b)
    (he : f a = f b) : f x < f a := by
  have H := h.slope_strict_mono_adjacent ha hb hax hxb
  by_contra! hn
  have h1 : 0 ≤ (f x-f a)/(x-a) := div_nonneg (by linarith) (by linarith)
  have h2 : (f b-f x)/(b-x) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

/-- Exercise 10: one-sided derivatives exist at every interior point. -/
theorem one_sided_differentiable (h : ConvexOn ℝ s f) {x : ℝ} (hx : x ∈ interior s) :
    DifferentiableWithinAt ℝ f (Iio x) x ∧ DifferentiableWithinAt ℝ f (Ioi x) x :=
  ⟨h.differentiableWithinAt_Iio_of_mem_interior hx, h.differentiableWithinAt_Ioi_of_mem_interior hx⟩

theorem left_derivative_monotone (h : ConvexOn ℝ s f) :
    MonotoneOn (fun x ↦ derivWithin f (Iio x) x) (interior s) :=
  h.monotoneOn_leftDeriv

theorem right_derivative_monotone (h : ConvexOn ℝ s f) :
    MonotoneOn (fun x ↦ derivWithin f (Ioi x) x) (interior s) :=
  h.monotoneOn_rightDeriv

theorem left_derivative_le_right (h : ConvexOn ℝ s f) {x : ℝ} (hx : x ∈ interior s) :
    derivWithin f (Iio x) x ≤ derivWithin f (Ioi x) x :=
  h.leftDeriv_le_rightDeriv_of_mem_interior hx

/-- Exercise 11: convex real functions are continuous on the interior. -/
theorem convex_continuous_interior (h : ConvexOn ℝ s f) :
    ContinuousOn f (interior s) := h.continuousOn_interior

theorem convex_continuous_open (h : ConvexOn ℝ s f) (hs : IsOpen s) :
    ContinuousOn f s := by
  simpa [hs.interior_eq] using h.continuousOn_interior

/-- Exercise 12: a weakly convex graph is strictly convex precisely when
it contains no nontrivial affine segment. -/
theorem strict_iff_no_affine_segment (h : ConvexOn ℝ s f) :
    StrictConvexOn ℝ s f ↔ ¬ ∃ a ∈ s, ∃ b ∈ s, a < b ∧
      ∃ m c : ℝ, ∀ x ∈ Icc a b, f x = m*x+c := by
  constructor
  · intro hs ⟨a, ha, b, hb, hab, m, c, H⟩
    let y := (a+b)/2
    have hy : a < y ∧ y < b := by dsimp [y]; constructor <;> linarith
    have hmid := hs.slope_strict_mono_adjacent ha hb hy.1 hy.2
    rw [H a ⟨le_rfl, hab.le⟩, H b ⟨hab.le, le_rfl⟩, H y ⟨hy.1.le, hy.2.le⟩] at hmid
    have h1 : (m*y+c-(m*a+c))/(y-a) = m := by
      field_simp [sub_ne_zero.mpr hy.1.ne']; ring
    have h2 : (m*b+c-(m*y+c))/(b-y) = m := by
      field_simp [sub_ne_zero.mpr hy.2.ne']; ring
    linarith
  · intro hno
    apply strictConvexOn_iff_slope_strict_mono_adjacent.mpr
    refine ⟨h.1, ?_⟩
    intro a y b ha hb hay hyb
    by_contra! H
    have he := le_antisymm (h.slope_mono_adjacent ha hb hay hyb) H
    let m := (f y-f a)/(y-a)
    let c := f a-m*a
    have hya : f y = m*y+c := by
      have hm : m*(y-a) = f y-f a := by
        dsimp [m]
        field_simp [sub_ne_zero.mpr hay.ne']
      dsimp [c]
      linarith [show m*(y-a) = m*y-m*a by ring]
    have hyb' : f b = m*b+c := by
      have hm : m*(b-y) = f b-f y := by
        dsimp [m]
        rw [he]
        field_simp [sub_ne_zero.mpr hyb.ne']
      linarith [show m*(b-y) = m*b-m*y by ring]
    let r : ℝ → ℝ := fun x => f x-(m*x+c)
    have hr : ConvexOn ℝ s r := by
      refine ⟨h.1, ?_⟩
      intro p hp q hq u v hu hv huv
      have hf := h.2 hp hq hu hv huv
      simp only [smul_eq_mul] at hf ⊢
      dsimp [r]
      have Haff : m*(u*p+v*q)+c = u*(m*p+c)+v*(m*q+c) := by
        linear_combination -c*huv
      linarith
    have hra : r a = 0 := by dsimp [r,c]; ring
    have hry : r y = 0 := by dsimp [r]; rw [hya]; ring
    have hrb : r b = 0 := by dsimp [r]; rw [hyb']; ring
    have hys : y ∈ s := h.1.ordConnected.out ha hb ⟨hay.le, hyb.le⟩
    apply hno
    refine ⟨a, ha, b, hb, hay.trans hyb, m, c, ?_⟩
    intro x hx
    have hxs : x ∈ s := h.1.ordConnected.out ha hb hx
    have hrx : r x = 0 := by
      rcases eq_or_lt_of_le hx.1 with hax | hax
      · rw [← hax]; exact hra
      rcases eq_or_lt_of_le hx.2 with hxb | hxb
      · rw [hxb]; exact hrb
      have hup := hr.slope_mono_adjacent ha hb hax hxb
      rw [hra, hrb] at hup
      have hn : r x ≤ 0 := by
        by_contra! hp
        have h1 := div_pos (show 0 < r x-0 by linarith) (sub_pos.mpr hax)
        have h2 := div_neg_of_neg_of_pos (show 0-r x < 0 by linarith) (sub_pos.mpr hxb)
        linarith
      have hlo : 0 ≤ r x := by
        rcases lt_trichotomy x y with hxy | hxy | hyx
        · have Hs := hr.slope_mono_adjacent hxs hb hxy hyb
          rw [hry, hrb] at Hs
          rw [sub_self, zero_div, div_le_iff₀ (sub_pos.mpr hxy)] at Hs
          linarith
        · rw [hxy, hry]
        · have Hs := hr.slope_mono_adjacent ha hxs hay hyx
          rw [hra, hry] at Hs
          rw [sub_self, zero_div, le_div_iff₀ (sub_pos.mpr hyx)] at Hs
          linarith
      exact le_antisymm hn hlo
    change f x-(m*x+c)=0 at hrx
    linarith

theorem weak_derivative_monotone (h : ConvexOn ℝ s f)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) : MonotoneOn (deriv f) s :=
  h.monotoneOn_deriv hd

theorem weak_convex_of_derivative_monotone (hs : Convex ℝ s)
    (hc : ContinuousOn f s) (hd : DifferentiableOn ℝ f (interior s))
    (hm : MonotoneOn (deriv f) (interior s)) :
    ConvexOn ℝ s f := hm.convexOn_of_deriv hs hc hd

/-- Exercise 13: the epigraph of a weakly convex function is convex. -/
theorem convex_iff_epigraph : ConvexOn ℝ s f ↔
    Convex ℝ {p : ℝ × ℝ | p.1 ∈ s ∧ f p.1 ≤ p.2} :=
  convexOn_iff_convex_epigraph

end Spivak.Calculus.Chapter11.Convexity
