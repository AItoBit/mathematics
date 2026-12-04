import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow

/-!
# Spivak, Calculus, Chapter 20: Approximation by Polynomial Functions

This file treats the numbered results and selected exercises. The analytic
results use continuous differentiability hypotheses. The Cauchy and integral
remainders are stated for an evaluation point to the right of the center.
-/

open Filter Set
open scoped BigOperators Nat Topology Polynomial ContDiff

namespace Spivak.Calculus.Chapter20

/-- The Taylor polynomial, evaluated at `x`, using derivatives on the real line. -/
noncomputable def taylorPolynomial (f : ℝ → ℝ) (n : ℕ) (a x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f a / (k ! : ℝ) * (x - a) ^ k

private theorem within_eq_sum (f : ℝ → ℝ) (n : ℕ) (s : Set ℝ) (a x : ℝ) :
    taylorWithinEval f n s a x =
      ∑ k ∈ Finset.range (n + 1), iteratedDerivWithin k f s a / (k ! : ℝ) * (x - a) ^ k := by
  rw [taylor_within_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp [smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm]

private theorem within_eq_polynomial {f : ℝ → ℝ} {a b x : ℝ} {n : ℕ}
    (hab : a < b) (hf : ContDiffAt ℝ n f a) :
    taylorWithinEval f n (Icc a b) a x = taylorPolynomial f n a x := by
  rw [within_eq_sum, taylorPolynomial]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hab)
      (hf.of_le (by exact_mod_cast hkn)) ⟨le_rfl, hab.le⟩]

/-- Theorem 1, Peano's remainder, for a function with continuous derivatives through order `n`. -/
theorem peano_remainder {f : ℝ → ℝ} {n : ℕ} {a : ℝ} (hf : ContDiff ℝ n f) :
    Tendsto (fun x => (f x - taylorPolynomial f n a x) / (x - a) ^ n)
      (𝓝 a) (𝓝 0) := by
  have h := Real.taylor_tendsto (x₀ := a) convex_univ (mem_univ a) hf.contDiffOn
  simp only [nhdsWithin_univ, within_eq_sum, iteratedDerivWithin_univ] at h
  exact h

/-- Theorem 4(2), Lagrange's remainder, under continuous differentiability through order `n+1`. -/
theorem lagrange_remainder {f : ℝ → ℝ} {n : ℕ} {a x : ℝ} (hax : a < x)
    (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    ∃ t ∈ Ioo a x, f x - taylorPolynomial f n a x =
      iteratedDeriv (n + 1) f t * (x - a) ^ (n + 1) / ((n + 1)! : ℝ) := by
  rw [← within_eq_polynomial hax hf.of_succ.contDiffAt]
  exact taylor_mean_remainder_lagrange_iteratedDeriv hax (by exact_mod_cast hf.contDiffOn)

/-- Theorem 4(1), Cauchy's remainder, under continuous differentiability through order `n+1`. -/
theorem cauchy_remainder {f : ℝ → ℝ} {n : ℕ} {a x : ℝ} (hax : a < x)
    (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    ∃ t ∈ Ioo a x, f x - taylorPolynomial f n a x =
      iteratedDeriv (n + 1) f t * (x - t) ^ n / (n ! : ℝ) * (x - a) := by
  have h : ContDiffOn ℝ (n + 1) f (Icc a x) := by exact_mod_cast hf.contDiffOn
  have hd := h.differentiableOn_iteratedDerivWithin
    (by exact_mod_cast n.lt_succ_self) (uniqueDiffOn_Icc hax)
  obtain ⟨t, ht, he⟩ :=
    taylor_mean_remainder_cauchy hax h.of_succ (hd.mono Ioo_subset_Icc_self)
  refine ⟨t, ht, ?_⟩
  rw [← within_eq_polynomial hax hf.of_succ.contDiffAt, he,
    iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hax) hf.contDiffAt
      ⟨ht.1.le, ht.2.le⟩]

private theorem iteratedDeriv_exp (n : ℕ) : iteratedDeriv n Real.exp = Real.exp := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]

/-- The Taylor polynomial for the exponential at any center. -/
theorem taylor_exp (n : ℕ) (a x : ℝ) :
    taylorPolynomial Real.exp n a x =
      ∑ k ∈ Finset.range (n + 1), Real.exp a / (k ! : ℝ) * (x - a) ^ k := by
  simp [taylorPolynomial, iteratedDeriv_exp]

/-- Error bound for sine, valid for positive arguments. -/
theorem sin_error_bound {x : ℝ} (hx : 0 < x) (n : ℕ) :
    |Real.sin x - taylorPolynomial Real.sin n 0 x| ≤ x ^ (n + 1) / ((n + 1)! : ℝ) := by
  obtain ⟨t, _, ht⟩ := lagrange_remainder hx (Real.contDiff_sin (n := ↑(n + 1)))
  rw [ht, sub_zero, abs_div, abs_mul, abs_of_nonneg (pow_nonneg hx.le _),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1)! : ℝ))]
  gcongr
  simpa using mul_le_mul_of_nonneg_right (Real.abs_iteratedDeriv_sin_le_one (n + 1) t)
    (pow_nonneg hx.le (n + 1))


/-- Theorem 4(3), integral remainder, under continuous differentiability through order `n+1`. -/
theorem integral_remainder {f : ℝ → ℝ} {n : ℕ} {a x : ℝ} (hax : a < x)
    (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    f x - taylorPolynomial f n a x =
      ∫ t in a..x, iteratedDeriv (n + 1) f t / (n ! : ℝ) * (x - t) ^ n := by
  have h : ContDiffOn ℝ (n + 1) f (Icc a x) := by exact_mod_cast hf.contDiffOn
  have hu := uniqueDiffOn_Icc hax
  have hd := h.differentiableOn_iteratedDerivWithin (by exact_mod_cast n.lt_succ_self) hu
  have hd' (t : ℝ) (ht : t ∈ Icc a x) :
      HasDerivWithinAt (fun u => taylorWithinEval f n (Icc a x) u x)
        (iteratedDeriv (n + 1) f t / (n ! : ℝ) * (x - t) ^ n) (Icc a x) t := by
    have he := hasDerivWithinAt_taylorWithinEval_at_Icc x hax ht h.of_succ hd
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hu hf.contDiffAt ht,
      ← iteratedDeriv_eq_iteratedFDeriv] at he
    convert he using 1
    simp only [smul_eq_mul]
    ring
  have hc : Continuous (fun t => iteratedDeriv (n + 1) f t / (n ! : ℝ) * (x - t) ^ n) :=
    (hf.continuous_iteratedDeriv (n + 1) le_rfl).div_const _ |>.mul (by fun_prop)
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hax.le
    (continuousOn_taylorWithinEval hu h.of_succ)
    (fun t ht => ((hd' t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds_iff.mpr ht)).hasDerivWithinAt)
    (hc.intervalIntegrable a x)
  rw [taylorWithinEval_self, within_eq_polynomial hax hf.of_succ.contDiffAt] at he
  exact he.symm

private theorem polynomial_iteratedDeriv (p : ℝ[X]) (n : ℕ) :
    iteratedDeriv n p.eval = ((Polynomial.derivative : ℝ[X] → ℝ[X])^[n] p).eval := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext x
    exact Polynomial.deriv _

/-- The shifted coefficient of a polynomial is its normalized iterated derivative. -/
theorem shifted_coefficient (p : ℝ[X]) (a : ℝ) (k : ℕ) :
    iteratedDeriv k p.eval a = (k ! : ℝ) * (Polynomial.taylor a p).coeff k := by
  rw [polynomial_iteratedDeriv, ← Polynomial.factorial_smul_hasseDeriv,
    Polynomial.taylor_coeff]
  simp [nsmul_eq_mul]

/-- Polynomials of degree at most `n` are determined by their derivatives through order `n`. -/
theorem polynomial_eq_of_jet {p q : ℝ[X]} {n : ℕ} {a : ℝ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (h : ∀ k ≤ n, iteratedDeriv k p.eval a = iteratedDeriv k q.eval a) : p = q := by
  apply Polynomial.taylor_injective a
  ext k
  by_cases hk : k ≤ n
  · have he := h k hk
    rw [shifted_coefficient, shifted_coefficient] at he
    exact mul_left_cancel₀ (by positivity : (k ! : ℝ) ≠ 0) he
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, Polynomial.coeff_eq_zero_of_natDegree_lt]
    all_goals rw [Polynomial.natDegree_taylor]; omega

/-- Theorem 5. Euler's number is irrational.

Scale the Lagrange remainder at 1 by a factorial divisible by the proposed
denominator. Both the scaled rational value and the scaled Taylor sum are
integers, whereas the scaled remainder lies strictly between zero and one. -/
theorem irrational_e : Irrational (Real.exp 1) := by
  rw [irrational_iff_ne_rational]
  intro a b hb he
  let n := b.natAbs + 3
  have hn : (3 : ℝ) < (n : ℝ) + 1 := by
    have : 3 ≤ n := by dsimp [n]; omega
    exact_mod_cast (show 3 < n + 1 by omega)
  have hnf : 0 < (n ! : ℝ) := by positivity
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hd : b ∣ (n ! : ℤ) := by
    have h₁ : b.natAbs ∣ n ! :=
      (Nat.dvd_factorial (Int.natAbs_pos.mpr hb) (by dsimp [n]; omega))
    exact Int.natAbs_dvd_natAbs.mp (by simpa using h₁)
  obtain ⟨m, hm⟩ := hd
  have hscaled : (n ! : ℝ) * Real.exp 1 = ((m * a : ℤ) : ℝ) := by
    have hm' : (n ! : ℝ) = (b : ℝ) * (m : ℝ) := by exact_mod_cast hm
    rw [hm', he, Int.cast_mul]
    field_simp

  have hsum : (n ! : ℝ) * taylorPolynomial Real.exp n 0 1 =
      ((∑ k ∈ Finset.range (n + 1), n ! / k ! : ℕ) : ℝ) := by
    rw [taylor_exp, Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    obtain ⟨v, hv⟩ := Nat.factorial_dvd_factorial hkn
    simp only [Real.exp_zero, sub_zero, one_pow, mul_one]
    rw [hv, Nat.mul_div_cancel_left _ (Nat.factorial_pos k), Nat.cast_mul]
    field_simp

  obtain ⟨t, ht, hr⟩ := lagrange_remainder (n := n) (f := Real.exp)
    (show (0 : ℝ) < 1 by norm_num) Real.contDiff_exp
  simp only [iteratedDeriv_exp, sub_zero, one_pow, mul_one] at hr
  let z : ℤ := m * a - (∑ k ∈ Finset.range (n + 1), n ! / k ! : ℕ)
  have hz : (z : ℝ) = Real.exp t / ((n : ℝ) + 1) := by
    calc
      (z : ℝ) = (n ! : ℝ) * (Real.exp 1 - taylorPolynomial Real.exp n 0 1) := by
        simp only [z, Int.cast_sub, Int.cast_natCast, mul_sub, hscaled, hsum]
      _ = _ := by
        rw [hr, show (n + 1)! = (n + 1) * n ! from Nat.factorial_succ n,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp [ne_of_gt hnf]
  have hz₀ : (0 : ℝ) < z := by rw [hz]; positivity
  have hz₁ : (z : ℝ) < 1 := by
    rw [hz, div_lt_one (by positivity)]
    exact (Real.exp_lt_exp.mpr ht.2).trans (Real.exp_one_lt_three.trans hn)
  have hz₀' : 0 < z := by exact_mod_cast hz₀
  have hz₁' : z < 1 := by exact_mod_cast hz₁
  omega


private theorem leading_ratio {f : ℝ → ℝ} {n : ℕ} {a : ℝ}
    (hn : 0 < n) (hf : ContDiff ℝ n f)
    (hzero : ∀ k, 0 < k → k < n → iteratedDeriv k f a = 0) :
    Tendsto (fun x => (f x - f a) / (x - a) ^ n) (𝓝[≠] a)
      (𝓝 (iteratedDeriv n f a / (n ! : ℝ))) := by
  have hs (x : ℝ) : taylorPolynomial f n a x =
      f a + (iteratedDeriv n f a / (n ! : ℝ)) * (x - a) ^ n := by
    rw [taylorPolynomial, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
    · simp
    · intro k hk hk₀
      rw [hzero k (Nat.pos_of_ne_zero hk₀) (Finset.mem_range.mp hk), zero_div, zero_mul]
  have h := ((peano_remainder hf (a := a)).mono_left (nhdsWithin_le_nhds : 𝓝[≠] a ≤ 𝓝 a)).add_const
    (iteratedDeriv n f a / (n ! : ℝ))
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s := ({a} : Set ℝ)ᶜ) (a := a)] with x hx
  have hne : x ≠ a := by simpa using hx
  simp only [hs]
  field_simp [sub_ne_zero.mpr hne]
  ring

/-- Theorem 2(1–2), the even-order local extremum test. -/
theorem even_order_extremum {f : ℝ → ℝ} {n : ℕ} {a : ℝ}
    (hn : 0 < n) (hf : ContDiff ℝ n f) (he : Even n)
    (hzero : ∀ k, 0 < k → k < n → iteratedDeriv k f a = 0) :
    (0 < iteratedDeriv n f a → IsLocalMin f a) ∧
    (iteratedDeriv n f a < 0 → IsLocalMax f a) := by
  have ht := leading_ratio hn hf hzero
  constructor
  · intro h
    have hpos := ht.eventually (eventually_gt_nhds (show 0 < iteratedDeriv n f a / (n ! : ℝ) by positivity))
    have hle : ∀ᶠ x in 𝓝[≠] a, f a ≤ f x := hpos.mono fun x hx => by
      by_contra! hlt
      exact (not_lt_of_ge hx.le) (div_neg_of_neg_of_pos (sub_neg.mpr hlt)
        (lt_of_le_of_ne (he.pow_nonneg (x - a)) (by intro h; simp [← h] at hx)))
    filter_upwards [eventually_nhdsWithin_iff.mp hle] with x hx
    by_cases hxa : x = a
    · simp [hxa]
    · exact hx (by simpa using hxa)
  · intro h
    have hneg := ht.eventually (eventually_lt_nhds (div_neg_of_neg_of_pos h (by positivity)))
    have hle : ∀ᶠ x in 𝓝[≠] a, f x ≤ f a := hneg.mono fun x hx => by
      by_contra! hlt
      exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr hlt.le) (he.pow_nonneg (x - a)))) hx
    filter_upwards [eventually_nhdsWithin_iff.mp hle] with x hx
    by_cases hxa : x = a
    · simp [hxa]
    · exact hx (by simpa using hxa)

/-- Theorem 2(3), an odd first nonzero derivative rules out both local extrema. -/
theorem odd_order_no_extremum {f : ℝ → ℝ} {n : ℕ} {a : ℝ}
    (hn : 0 < n) (hf : ContDiff ℝ n f) (ho : Odd n)
    (hzero : ∀ k, 0 < k → k < n → iteratedDeriv k f a = 0)
    (h : iteratedDeriv n f a ≠ 0) :
    ¬ IsLocalMin f a ∧ ¬ IsLocalMax f a := by
  let ratio := fun x => (f x - f a) / (x - a) ^ n
  have ht := leading_ratio hn hf hzero
  have hl (x : ℝ) (hx : x ∈ Iio a) : (x - a) ^ n < 0 :=
    ho.pow_neg (sub_neg.mpr hx)
  have hr (x : ℝ) (hx : x ∈ Ioi a) : 0 < (x - a) ^ n :=
    pow_pos (sub_pos.mpr hx) n
  have left_le : 𝓝[<] a ≤ 𝓝[≠] a := by rw [← nhdsLT_sup_nhdsGT]; exact le_sup_left
  have right_le : 𝓝[>] a ≤ 𝓝[≠] a := by rw [← nhdsLT_sup_nhdsGT]; exact le_sup_right
  rcases lt_or_gt_of_ne h with hneg | hpos
  · have hs : ∀ᶠ x in 𝓝[≠] a, ratio x < 0 :=
      ht.eventually (eventually_lt_nhds (div_neg_of_neg_of_pos hneg (by positivity)))
    constructor
    · intro hm
      have hc : ∀ᶠ x in 𝓝[>] a, False := by
        filter_upwards [right_le hs, nhdsWithin_le_nhds hm, self_mem_nhdsWithin] with x hs hm hx
        exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr hm) (hr x hx).le)) hs
      exact hc.exists.choose_spec
    · intro hm
      have hc : ∀ᶠ x in 𝓝[<] a, False := by
        filter_upwards [left_le hs, nhdsWithin_le_nhds hm, self_mem_nhdsWithin] with x hs hm hx
        exact (not_lt_of_ge (div_nonneg_of_nonpos (sub_nonpos.mpr hm) (hl x hx).le)) hs
      exact hc.exists.choose_spec
  · have hs : ∀ᶠ x in 𝓝[≠] a, 0 < ratio x :=
      ht.eventually (eventually_gt_nhds (div_pos hpos (by positivity)))
    constructor
    · intro hm
      have hc : ∀ᶠ x in 𝓝[<] a, False := by
        filter_upwards [left_le hs, nhdsWithin_le_nhds hm, self_mem_nhdsWithin] with x hs hm hx
        exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm) (hl x hx).le)) hs
      exact hc.exists.choose_spec
    · intro hm
      have hc : ∀ᶠ x in 𝓝[>] a, False := by
        filter_upwards [right_le hs, nhdsWithin_le_nhds hm, self_mem_nhdsWithin] with x hs hm hx
        exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) (hr x hx).le)) hs
      exact hc.exists.choose_spec

/-- Equality up to order `n` uses the punctured limit in the chapter's definition. -/
def EqualUpToOrder (n : ℕ) (a : ℝ) (f g : ℝ → ℝ) : Prop :=
    Tendsto (fun x => (f x - g x) / (x - a) ^ n) (𝓝[≠] a) (𝓝 0)

private theorem coefficients_zero_of_order {a : ℝ} (n : ℕ) (c : ℕ → ℝ)
    (h : Tendsto (fun x => (∑ k ∈ Finset.range (n + 1), c k * (x - a) ^ k) /
      (x - a) ^ n) (𝓝[≠] a) (𝓝 0)) : ∀ k ≤ n, c k = 0 := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    have hc : Tendsto (fun _ : ℝ => c 0) (𝓝[≠] a) (𝓝 0) := by simpa using h
    exact tendsto_nhds_unique tendsto_const_nhds hc
  | succ n ih =>
    have hh := h.sub_const (c (n + 1))
    have hx : Tendsto (fun x => x - a) (𝓝[≠] a) (𝓝 0) := by
      simpa using (continuous_id.sub (continuous_const (y := a))).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] a ≤ 𝓝 a)
    have ht := hh.mul hx
    rw [mul_zero] at ht
    have hlow : Tendsto (fun x => (∑ k ∈ Finset.range (n + 1), c k * (x - a) ^ k) /
        (x - a) ^ n) (𝓝[≠] a) (𝓝 0) := by
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin (s := ({a} : Set ℝ)ᶜ) (a := a)] with x hx
      have hz : x ≠ a := by simpa using hx
      simp only [Finset.sum_range_succ (n := n + 1), pow_succ (n := n)]
      field_simp [sub_ne_zero.mpr hz]
      ring
    have hz := ih hlow
    intro k hk
    by_cases hkn : k ≤ n
    · exact hz k hkn
    · obtain rfl : k = n + 1 := by omega
      have hc : Tendsto (fun _ : ℝ => c (n + 1)) (𝓝[≠] a) (𝓝 0) := by
        apply h.congr'
        filter_upwards [self_mem_nhdsWithin (s := ({a} : Set ℝ)ᶜ) (a := a)] with x hx
        have hne : x ≠ a := by simpa using hx
        rw [Finset.sum_range_succ,
          Finset.sum_eq_zero (fun j hj => by rw [hz j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), zero_mul]),
          zero_add, mul_div_cancel_right₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hne))]
      exact tendsto_nhds_unique tendsto_const_nhds hc

/-- Theorem 3. Polynomials of degree at most `n` equal up to order `n` coincide. -/
theorem polynomial_eq_of_order {p q : ℝ[X]} {n : ℕ} {a : ℝ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (h : EqualUpToOrder n a p.eval q.eval) : p = q := by
  let r := Polynomial.taylor a (p - q)
  have hd : r.natDegree ≤ n := by
    rw [show r = Polynomial.taylor a (p - q) from rfl, Polynomial.natDegree_taylor]
    simpa using Polynomial.natDegree_sub_le_of_le hp hq
  have hc := coefficients_zero_of_order n r.coeff (a := a) (by
    unfold EqualUpToOrder at h
    convert h using 2 with x
    rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd),
      show r = Polynomial.taylor a (p - q) from rfl, Polynomial.taylor_eval_sub, Polynomial.eval_sub])
  have hr : r = 0 := by
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k ≤ n
    · exact hc k hk
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  exact sub_eq_zero.mp ((Polynomial.taylor_eq_zero a (p - q)).mp hr)

namespace Exercises

/-- Problem 2(i), recentering a quadratic at 3. -/
theorem recenter_quadratic (x : ℝ) :
    x ^ 2 - 4 * x - 9 = (x - 3) ^ 2 + 2 * (x - 3) - 12 := by ring

/-- Problem 2(ii), recentering a quartic at 3. -/
theorem recenter_quartic (x : ℝ) :
    x ^ 4 - 12 * x ^ 3 + 44 * x ^ 2 + 2 * x + 1 =
      (x - 3) ^ 4 - 10 * (x - 3) ^ 2 + 50 * (x - 3) + 160 := by ring

/-- Problem 3(i), sine at 1 to within the requested error. -/
theorem sine_one_accuracy :
    |Real.sin 1 - taylorPolynomial Real.sin 18 0 1| < (1 / 10 : ℝ) ^ 17 :=
  (sin_error_bound (by norm_num) 18).trans_lt (by norm_num [Nat.factorial])

/-- Problem 3(ii), sine at 2 to within the requested error. -/
theorem sine_two_accuracy :
    |Real.sin 2 - taylorPolynomial Real.sin 19 0 2| < (1 / 10 : ℝ) ^ 12 :=
  (sin_error_bound (by norm_num) 19).trans_lt (by norm_num [Nat.factorial])

/-- Problem 3(iii), sine at one half to within the requested error. -/
theorem sine_half_accuracy :
    |Real.sin (1 / 2) - taylorPolynomial Real.sin 17 0 (1 / 2)| < (1 / 10 : ℝ) ^ 20 :=
  (sin_error_bound (by norm_num) 17).trans_lt (by norm_num [Nat.factorial])

/-- Problem 3(iv), a finite sum approximating Euler's number. -/
theorem exp_one_accuracy :
    |Real.exp 1 - ∑ k ∈ Finset.range 9, (1 : ℝ) / (k ! : ℝ)| < (1 / 10 : ℝ) ^ 4 :=
  (by simpa using Real.exp_bound (x := 1) (n := 9) (by norm_num) (by decide) :
    |Real.exp 1 - ∑ k ∈ Finset.range 9, (1 : ℝ) / (k ! : ℝ)| ≤
      (1 : ℝ) ^ 9 * (10 / ((9 ! : ℝ) * 9))).trans_lt (by norm_num [Nat.factorial])

end Exercises


private theorem iteratedDeriv_sin_phase (n : ℕ) :
    iteratedDeriv n Real.sin = fun x => Real.sin (x + n * (Real.pi / 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have h := ((hasDerivAt_id x).add_const (n * (Real.pi / 2))).sin
    rw [show x + (↑(n + 1) : ℝ) * (Real.pi / 2) =
      (x + n * (Real.pi / 2)) + Real.pi / 2 by push_cast; ring, Real.sin_add_pi_div_two]
    simp at h
    exact h.deriv

private theorem iteratedDeriv_cos_phase (n : ℕ) :
    iteratedDeriv n Real.cos = fun x => Real.cos (x + n * (Real.pi / 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have h := ((hasDerivAt_id x).add_const (n * (Real.pi / 2))).cos
    rw [show x + (↑(n + 1) : ℝ) * (Real.pi / 2) =
      (x + n * (Real.pi / 2)) + Real.pi / 2 by push_cast; ring, Real.cos_add_pi_div_two]
    simp at h
    exact h.deriv

/-- Explicit Taylor coefficients for sine at any center. -/
theorem taylor_sin (n : ℕ) (a x : ℝ) :
    taylorPolynomial Real.sin n a x =
      ∑ k ∈ Finset.range (n + 1), Real.sin (a + k * (Real.pi / 2)) /
        (k ! : ℝ) * (x - a) ^ k := by
  simp [taylorPolynomial, iteratedDeriv_sin_phase]

/-- Explicit Taylor coefficients for cosine at any center. -/
theorem taylor_cos (n : ℕ) (a x : ℝ) :
    taylorPolynomial Real.cos n a x =
      ∑ k ∈ Finset.range (n + 1), Real.cos (a + k * (Real.pi / 2)) /
        (k ! : ℝ) * (x - a) ^ k := by
  simp [taylorPolynomial, iteratedDeriv_cos_phase]

/-- Positive-order derivatives of the logarithm. The chapter uses positive arguments. -/
theorem logarithm_derivative_succ (n : ℕ) {x : ℝ} (_hx : 0 < x) :
    iteratedDeriv (n + 1) Real.log x = (-1 : ℝ) ^ n * (n ! : ℝ) / x ^ (n + 1) := by
  have h := iteratedDerivWithin_one_div (𝕜 := ℝ) n isOpen_univ (mem_univ x)
  rw [iteratedDerivWithin_univ] at h
  rw [iteratedDeriv_succ', Real.deriv_log']
  rw [show (Inv.inv : ℝ → ℝ) = fun x => 1 / x by funext y; simp, h]
  dsimp only
  rw [show (-1 - (n : ℤ)) = -(↑(n + 1) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    div_eq_mul_inv]

namespace Exercises

/-- Problem 2(iii), recentering a fifth power at 3. -/
theorem recenter_fifth (x : ℝ) :
    x ^ 5 = (x - 3) ^ 5 + 15 * (x - 3) ^ 4 + 90 * (x - 3) ^ 3 +
      270 * (x - 3) ^ 2 + 405 * (x - 3) + 243 := by ring

/-- Problem 2(iv), recentering an arbitrary quadratic at 3. -/
theorem recenter_general_quadratic (a b c x : ℝ) :
    a * x ^ 2 + b * x + c =
      a * (x - 3) ^ 2 + (6 * a + b) * (x - 3) + (9 * a + 3 * b + c) := by ring

/-- Problem 3(v), a Taylor polynomial approximating the exponential at 2. -/
theorem exp_two_accuracy :
    |Real.exp 2 - taylorPolynomial Real.exp 13 0 2| < (1 / 10 : ℝ) ^ 5 := by
  obtain ⟨t, ht, he⟩ := lagrange_remainder (n := 13) (f := Real.exp)
    (show (0 : ℝ) < 2 by norm_num) Real.contDiff_exp
  have h₂ : Real.exp 2 < 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  rw [he, iteratedDeriv_exp, sub_zero, abs_of_nonneg (by positivity)]
  refine lt_of_le_of_lt ?_ (show (9 : ℝ) * 2 ^ 14 / (14 ! : ℝ) < (1 / 10 : ℝ) ^ 5 by
    norm_num [Nat.factorial])
  gcongr
  exact ((Real.exp_lt_exp.mpr ht.2).trans h₂).le

/-- Problem 6(a), the two arctangent identities. -/
theorem arctangent_identities :
    Real.pi / 4 = Real.arctan (1 / 2) + Real.arctan (1 / 3) ∧
    Real.pi / 4 = 4 * Real.arctan (1 / 5) - Real.arctan (1 / 239) := by
  exact ⟨by simpa [one_div] using Real.arctan_inv_2_add_arctan_inv_3.symm,
    by simpa [one_div] using Real.four_mul_arctan_inv_5_sub_arctan_inv_239.symm⟩

/-- Problem 6(b), the first five digits of pi after the decimal point. -/
theorem pi_five_decimals : 3.14159 < Real.pi ∧ Real.pi < 3.14160 :=
  ⟨(by norm_num : (3.14159 : ℝ) < 3.141592).trans Real.pi_gt_d6,
    Real.pi_lt_d6.trans (by norm_num)⟩

end Exercises


/-- A common bound on derivatives gives convergence of the Taylor polynomials
at a fixed point to the right of the center. -/
theorem tendsto_of_uniform_derivative_bound {f : ℝ → ℝ} {a x M : ℝ}
    (hax : a < x) (hf : ContDiff ℝ ∞ f)
    (hM : ∀ k : ℕ, ∀ t ∈ Ioo a x, |iteratedDeriv k f t| ≤ M) :
    Tendsto (fun n => taylorPolynomial f n a x) atTop (𝓝 (f x)) := by
  have hb (n : ℕ) :
      |taylorPolynomial f n a x - f x| ≤ M * ((x - a) ^ (n + 1) / ((n + 1)! : ℝ)) := by
    obtain ⟨t, ht, he⟩ :=
      lagrange_remainder hax (hf.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (n + 1 : ℕ) f)
    rw [abs_sub_comm, he, abs_div, abs_mul, abs_of_pos (pow_pos (sub_pos.mpr hax) _),
      abs_of_pos (by positivity : (0 : ℝ) < ((n + 1)! : ℝ)), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM _ _ ht) (pow_nonneg (sub_nonneg.mpr hax.le) _))
      (by positivity)
  have hlim := ((FloorSemiring.tendsto_pow_div_factorial_atTop (x - a)).comp
    (tendsto_add_atTop_nat 1)).const_mul M
  simp only [Function.comp_apply, mul_zero] at hlim
  rw [← tendsto_sub_nhds_zero_iff]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa [Real.norm_eq_abs] using hb n) hlim

private theorem reflect_pow (u v : ℝ) (k : ℕ) :
    (-1 : ℝ) ^ k * (-u - -v) ^ k = (u - v) ^ k := by
  rw [← mul_pow]
  congr 1
  ring

private theorem taylor_reflect (f : ℝ → ℝ) (n : ℕ) (a x : ℝ) :
    taylorPolynomial (fun t => f (-t)) n (-a) (-x) = taylorPolynomial f n a x := by
  apply Finset.sum_congr rfl
  intro k _
  rw [iteratedDeriv_comp_neg, neg_neg, smul_eq_mul]
  calc
    _ = iteratedDeriv k f a / (k ! : ℝ) *
        ((-1 : ℝ) ^ k * (-x - -a) ^ k) := by ring
    _ = _ := by rw [reflect_pow]

/-- Lagrange's remainder for an evaluation point to the left of its center. -/
theorem lagrange_remainder_left {f : ℝ → ℝ} {n : ℕ} {a x : ℝ} (hxa : x < a)
    (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    ∃ t ∈ Ioo x a, f x - taylorPolynomial f n a x =
      iteratedDeriv (n + 1) f t * (x - a) ^ (n + 1) / ((n + 1)! : ℝ) := by
  obtain ⟨t, ht, he⟩ := lagrange_remainder (n := n) (f := fun t => f (-t))
    (a := -a) (x := -x) (neg_lt_neg hxa) (hf.comp contDiff_neg)
  refine ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
  rw [taylor_reflect, iteratedDeriv_comp_neg, smul_eq_mul, neg_neg] at he
  calc
    _ = (-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) f (-t) *
        (-x - -a) ^ (n + 1) / ((n + 1)! : ℝ) := he
    _ = iteratedDeriv (n + 1) f (-t) *
        ((-1 : ℝ) ^ (n + 1) * (-x - -a) ^ (n + 1)) / ((n + 1)! : ℝ) := by ring
    _ = _ := by rw [reflect_pow]

end Spivak.Calculus.Chapter20
