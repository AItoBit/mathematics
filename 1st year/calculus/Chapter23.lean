import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Finite
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Analytic.Binomial

/-!
# Spivak, Calculus, Chapter 23: Infinite Series

Ordinary convergence is expressed through the ordered sequence of partial sums.
For absolute convergence, Mathlib's unordered sum agrees with this limit.
The file contains the chapter's numbered theorems and selected exercises.
-/

section

open Filter Set
open scoped Topology BigOperators

namespace Spivak.Calculus.Chapter23

/-- The first `n` terms, with natural-number indices beginning at zero. -/
def partialSums (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- Spivak's convergence, taken in the specified order of the terms. -/
def SeriesHasSum (a : ℕ → ℝ) (L : ℝ) : Prop :=
  Tendsto (partialSums a) atTop (𝓝 L)

/-- Convergence of the sequence of partial sums. -/
def SeriesConverges (a : ℕ → ℝ) : Prop := ∃ L, SeriesHasSum a L

/-- Absolute convergence, expressed using Mathlib's unordered summability. -/
def AbsolutelyConvergent (a : ℕ → ℝ) : Prop := Summable fun n => |a n|

/-- The Cauchy criterion for a series in its specified order. -/
theorem series_cauchy_criterion (a : ℕ → ℝ) :
    SeriesConverges a ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n →
        |∑ k ∈ Finset.Ico m n, a k| < ε := by
  constructor
  · rintro ⟨L, hL⟩ ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hL.cauchySeq ε hε
    refine ⟨N, fun m n hm hmn => ?_⟩
    rw [Finset.sum_Ico_eq_sub _ hmn]
    exact (Real.dist_eq _ _).symm ▸ hN n (hm.trans hmn) m hm
  · intro h
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total m n with hmn | hnm
    · have hh := hN m n hm hmn
      rwa [Finset.sum_Ico_eq_sub _ hmn, ← partialSums, ← partialSums, ← Real.dist_eq, dist_comm] at hh
    · have hh := hN n m hn hnm
      rwa [Finset.sum_Ico_eq_sub _ hnm, ← partialSums, ← partialSums, ← Real.dist_eq] at hh

/-- A nonnegative series converges exactly when its partial sums are bounded above. -/
theorem nonnegative_series_iff_bounded {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    SeriesConverges a ↔ BddAbove (range (partialSums a)) := by
  constructor
  · rintro ⟨L, hL⟩
    exact (Metric.isBounded_range_of_tendsto _ hL).bddAbove
  · rintro ⟨C, hC⟩
    have hs := summable_of_sum_range_le ha (fun n => hC (mem_range_self n))
    exact ⟨_, hs.tendsto_sum_tsum_nat⟩

/-- For nonnegative terms, unordered summability and ordinary series convergence agree. -/
theorem nonnegative_series_iff_summable {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    SeriesConverges a ↔ Summable a := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := (nonnegative_series_iff_bounded ha).mp h
    exact summable_of_sum_range_le ha (fun n => hC (mem_range_self n))
  · intro h
    exact ⟨_, h.tendsto_sum_tsum_nat⟩

/-- Theorem 1, the comparison test for nonnegative real series. -/
theorem comparison_test {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hab : ∀ n, a n ≤ b n) (hb : SeriesConverges b) : SeriesConverges a :=
  (nonnegative_series_iff_summable ha).mpr
    (Summable.of_nonneg_of_le ha hab
      ((nonnegative_series_iff_summable (fun n => (ha n).trans (hab n))).mp hb))

private theorem limit_comparison_one_way {a b : ℕ → ℝ} {c : ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (h : Tendsto (fun n => a n / b n) atTop (𝓝 c)) (hs : Summable b) :
    Summable a := by
  have hh := hs.mul_left (c + 1)
  apply hh.of_norm_bounded_eventually_nat
  filter_upwards [h.eventually_le_const (show c < c + 1 by linarith)] with n hn
  simpa only [Real.norm_eq_abs, abs_of_pos (ha n)] using (div_le_iff₀ (hb n)).mp hn

/-- Theorem 2, the limit comparison test for a nonzero limiting ratio. -/
theorem limit_comparison_test {a b : ℕ → ℝ} {c : ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (hc : c ≠ 0)
    (h : Tendsto (fun n => a n / b n) atTop (𝓝 c)) :
    SeriesConverges a ↔ SeriesConverges b := by
  rw [nonnegative_series_iff_summable (fun n => (ha n).le),
    nonnegative_series_iff_summable (fun n => (hb n).le)]
  have hinv : Tendsto (fun n => b n / a n) atTop (𝓝 c⁻¹) := by
    simpa using h.inv₀ hc
  exact ⟨limit_comparison_one_way hb ha hinv, limit_comparison_one_way ha hb h⟩

/-- Theorem 3, convergence when the limiting ratio is less than one. -/
theorem ratio_test_converges {a : ℕ → ℝ} {r : ℝ}
    (ha : ∀ n, 0 < a n) (hr : r < 1)
    (h : Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 r)) :
    SeriesConverges a := by
  apply (nonnegative_series_iff_summable (fun n => (ha n).le)).mpr
  apply summable_of_ratio_test_tendsto_lt_one hr (Eventually.of_forall fun n => (ha n).ne')
  simpa only [Real.norm_eq_abs, abs_of_pos (ha _)] using h

/-- Theorem 3, divergence to infinity of the terms when the limiting ratio exceeds one. -/
theorem ratio_test_terms_to_infinity {a : ℕ → ℝ} {r : ℝ}
    (ha : ∀ n, 0 < a n) (hr : 1 < r)
    (h : Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 r)) :
    Tendsto a atTop atTop := by
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually_const_le hsr)
  apply (tendsto_add_atTop_iff_nat N).mp
  apply tendsto_atTop_of_geom_le (ha (0 + N)) hs
  intro n
  have hnn := (le_div_iff₀ (ha (n + N))).mp (hN (n + N) (Nat.le_add_left _ _))
  simpa only [Nat.add_right_comm n N 1] using hnn

/-- The divergence conclusion of the ratio test. -/
theorem ratio_test_diverges {a : ℕ → ℝ} {r : ℝ}
    (ha : ∀ n, 0 < a n) (hr : 1 < r)
    (h : Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 r)) :
    ¬ SeriesConverges a := by
  rw [nonnegative_series_iff_summable (fun n => (ha n).le)]
  intro hs
  exact not_tendsto_atTop_of_tendsto_nhds hs.tendsto_atTop_zero
    (ratio_test_terms_to_infinity ha hr h)

/-- Theorem 5, absolute convergence implies convergence in the given order. -/
theorem absolute_convergence_implies_convergence {a : ℕ → ℝ}
    (ha : AbsolutelyConvergent a) : SeriesConverges a := by
  have h : Summable a :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using ha)
  exact ⟨_, h.tendsto_sum_tsum_nat⟩

private theorem abs_eq_signed_parts (x : ℝ) : |x| = max x 0 + max (-x) 0 := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add]

/-- Theorem 5, positive and negative parts of an absolutely convergent series. -/
theorem absolute_convergence_iff_signed_parts (a : ℕ → ℝ) :
    AbsolutelyConvergent a ↔ SeriesConverges (fun n => max (a n) 0) ∧
      SeriesConverges (fun n => max (-(a n)) 0) := by
  rw [nonnegative_series_iff_summable (fun _ => le_max_right _ _),
    nonnegative_series_iff_summable (fun _ => le_max_right _ _)]
  unfold AbsolutelyConvergent
  simp_rw [abs_eq_signed_parts]
  constructor
  · intro h
    exact ⟨Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
      (fun _ => le_add_of_nonneg_right (le_max_right _ _)) h,
      Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
        (fun _ => le_add_of_nonneg_left (le_max_right _ _)) h⟩
  · exact fun ⟨hp, hn⟩ => hp.add hn

/-- Theorem 6, Leibniz's alternating-series test. -/
theorem leibniz_test {a : ℕ → ℝ} (ha : Antitone a) (h : Tendsto a atTop (𝓝 0)) :
    SeriesConverges (fun n => (-1 : ℝ) ^ n * a n) :=
  ha.tendsto_alternating_series_of_tendsto_zero h

/-- The alternating partial sums bracket the limit in even and odd positions. -/
theorem leibniz_brackets {a : ℕ → ℝ} {L : ℝ} (ha : Antitone a)
    (h : SeriesHasSum (fun n => (-1 : ℝ) ^ n * a n) L) (k : ℕ) :
    partialSums (fun n => (-1 : ℝ) ^ n * a n) (2 * k) ≤ L ∧
      L ≤ partialSums (fun n => (-1 : ℝ) ^ n * a n) (2 * k + 1) :=
  ⟨ha.alternating_series_le_tendsto h k, ha.tendsto_le_alternating_series h k⟩


/-- The terms of a convergent series tend to zero. -/
theorem series_terms_tendsto_zero {a : ℕ → ℝ} (ha : SeriesConverges a) :
    Tendsto a atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := ha
  have hs := hL.comp (tendsto_add_atTop_nat 1)
  have hd := hs.sub hL
  simpa [partialSums, Function.comp_def, Finset.sum_range_succ, add_sub_cancel_left] using hd

private theorem signed_parts_difference (a : ℕ → ℝ) (n : ℕ) :
    partialSums (fun k => max (a k) 0) n - partialSums (fun k => max (-(a k)) 0) n =
      partialSums a n := by
  rw [partialSums, partialSums, partialSums, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rcases le_total 0 (a k) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

/-- The positive and negative parts of a conditionally convergent series
both have partial sums tending to positive infinity. -/
theorem conditional_signed_parts_diverge {a : ℕ → ℝ} (hc : SeriesConverges a)
    (ha : ¬ AbsolutelyConvergent a) :
    Tendsto (partialSums (fun n => max (a n) 0)) atTop atTop ∧
      Tendsto (partialSums (fun n => max (-(a n)) 0)) atTop atTop := by
  let p := fun k => max (a k) 0
  let q := fun k => max (-(a k)) 0
  obtain ⟨L, hL⟩ := hc
  have hdiff (n : ℕ) : partialSums p n - partialSums q n = partialSums a n :=
    signed_parts_difference a n
  have hnot : ¬ (SeriesConverges p ∧ SeriesConverges q) := fun h =>
    ha ((absolute_convergence_iff_signed_parts a).mpr h)
  have hP : ¬ SeriesConverges p := by
    rintro ⟨P, hP⟩
    refine hnot ⟨⟨P, hP⟩, P - L, ?_⟩
    exact (hP.sub hL).congr fun n => sub_eq_of_eq_add (by linarith [hdiff n])
  have hQ : ¬ SeriesConverges q := by
    rintro ⟨Q, hQ⟩
    refine hnot ⟨⟨L + Q, ?_⟩, Q, hQ⟩
    exact (hL.add hQ).congr fun n => by linarith [hdiff n]
  have hp := nonnegative_series_iff_summable (a := p) (fun _ => le_max_right _ _)
  have hq := nonnegative_series_iff_summable (a := q) (fun _ => le_max_right _ _)
  exact ⟨(not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => le_max_right _ _)).mp
      (mt hp.mpr hP),
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => le_max_right _ _)).mp
      (mt hq.mpr hQ)⟩

/-- Leibniz's error bound applies also to conditional convergence. -/
theorem leibniz_error_bound {a : ℕ → ℝ} {L : ℝ} (ha : Antitone a)
    (h : SeriesHasSum (fun n => (-1 : ℝ) ^ n * a n) L) (n : ℕ) :
    |L - partialSums (fun n => (-1 : ℝ) ^ n * a n) n| ≤ a n := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp he
    obtain ⟨hl, hu⟩ := leibniz_brackets ha h k
    have heq : partialSums (fun n => (-1 : ℝ) ^ n * a n) (2 * k + 1) =
        partialSums (fun n => (-1 : ℝ) ^ n * a n) (2 * k) + a (2 * k) := by
      simp [partialSums, Finset.sum_range_succ]
    rw [heq] at hu
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith
  · obtain ⟨k, rfl⟩ := odd_iff_exists_bit1.mp ho
    have hu := (leibniz_brackets ha h k).2
    have hl := (leibniz_brackets ha h (k + 1)).1
    have heq : partialSums (fun n => (-1 : ℝ) ^ n * a n) (2 * (k + 1)) =
        partialSums (fun n => (-1 : ℝ) ^ n * a n) (2 * k + 1) - a (2 * k + 1) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, partialSums, Finset.sum_range_succ, partialSums]
      simp [pow_add, sub_eq_add_neg]
    rw [heq] at hl
    rw [abs_of_nonpos (sub_nonpos.mpr hu)]
    linarith

end Spivak.Calculus.Chapter23

end

section

open Filter Set MeasureTheory intervalIntegral
open scoped Topology BigOperators Interval

namespace Spivak.Calculus.Chapter23

/-- The two rectangle comparisons in the proof of the integral test. -/
theorem integral_test_rectangles {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 1)) (n : ℕ) :
    (∑ i ∈ Finset.range n, f ((i : ℝ) + 2)) ≤ (∫ x in (1 : ℝ)..1 + (n : ℝ), f x) ∧
    (∫ x in (1 : ℝ)..1 + (n : ℝ), f x) ≤ ∑ i ∈ Finset.range n, f ((i : ℝ) + 1) := by
  have hmono : AntitoneOn f (Icc 1 (1 + (n : ℝ))) := hf.mono Icc_subset_Ici_self
  exact ⟨by simpa [Nat.cast_add, add_comm, add_left_comm, add_assoc, one_add_one_eq_two] using hmono.sum_le_integral,
    by simpa [add_comm] using hmono.integral_le_sum⟩

/-- Theorem 4, with nonnegative nonincreasing integrands. A sequence on
`ℕ` samples the integrand at the positive integers, starting at one. -/
theorem integral_test {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 1))
    (h₀ : ∀ x ∈ Ici (1 : ℝ), 0 ≤ f x) :
    Summable (fun n : ℕ => f ((n : ℝ) + 1)) ↔
      ∃ l : ℝ, Tendsto (fun a : ℝ => ∫ x in (1 : ℝ)..a, f x) atTop (𝓝 l) := by
  let F : ℝ → ℝ := fun a => ∫ x in (1 : ℝ)..a, f x
  have hmono : MonotoneOn F (Ici 1) := by
    intro a ha b hb hab
    have hInt (s t : ℝ) (hs : 1 ≤ s) (hst : s ≤ t) : IntervalIntegrable f volume s t := by
      apply AntitoneOn.intervalIntegrable
      rw [uIcc_of_le hst]
      exact hf.mono (fun _ hx => hs.trans hx.1)
    have hnonneg : 0 ≤ ∫ x in a..b, f x :=
      integral_nonneg hab (fun x hx => h₀ x (ha.trans hx.1))
    have hadd := integral_add_adjacent_intervals (hInt 1 a le_rfl ha) (hInt a b ha hab)
    change (∫ x in (1 : ℝ)..a, f x) ≤ (∫ x in (1 : ℝ)..b, f x)
    linarith
  constructor
  · intro hs
    let G : ℝ → ℝ := fun a => F (max 1 a)
    have hG : Monotone G := fun a b hab =>
      hmono (show max 1 a ∈ Ici (1 : ℝ) from mem_Ici.mpr (le_max_left _ _))
        (show max 1 b ∈ Ici (1 : ℝ) from mem_Ici.mpr (le_max_left _ _)) (max_le_max le_rfl hab)
    have hB : BddAbove (range G) := by
      refine ⟨∑' n : ℕ, f ((n : ℝ) + 1), ?_⟩
      rintro _ ⟨a, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (max 1 a)
      calc
        G a ≤ F (1 + (n : ℝ)) :=
          hmono (show max 1 a ∈ Ici (1 : ℝ) from mem_Ici.mpr (le_max_left _ _))
            (by change 1 ≤ 1 + (n : ℝ); exact le_add_of_nonneg_right (Nat.cast_nonneg _))
            (by linarith)
        _ ≤ ∑ i ∈ Finset.range n, f ((i : ℝ) + 1) :=
          (integral_test_rectangles hf n).2
        _ ≤ _ := hs.sum_le_tsum _ fun i _ => h₀ _ (by simp)
    refine ⟨_, (tendsto_atTop_ciSup hG hB).congr' ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
    exact congrArg F (max_eq_right ha)
  · rintro ⟨l, hl⟩
    have hshift : Tendsto (fun n : ℕ => 1 + (n : ℝ)) atTop atTop := by
      rw [tendsto_atTop]
      intro x
      obtain ⟨N, hN⟩ := exists_nat_ge x
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hlim := hl.comp hshift
    have hm : Monotone (fun n : ℕ => F (1 + (n : ℝ))) := by
      intro m n hmn
      exact hmono (by simp) (by simp) (by exact_mod_cast (Nat.add_le_add_left hmn 1))
    apply (summable_nat_add_iff 1).mp
    apply summable_of_sum_range_le (c := l)
    · intro n
      exact h₀ _ (by change (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1; exact le_add_of_nonneg_left (Nat.cast_nonneg _))
    · intro n
      exact (by simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using (integral_test_rectangles hf n).1 :
        (∑ i ∈ Finset.range n, f ((((i + 1 : ℕ) : ℝ)) + 1)) ≤ F (1 + (n : ℝ))).trans
          (hm.ge_of_tendsto hlim n)

/-- The chapter's `p`-series example, with its first term at the integer one. -/
theorem p_series_summable_iff (p : ℝ) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ p) ↔ 1 < p := by
  rw [← Real.summable_nat_rpow_inv (p := p)]
  simpa only [Nat.cast_add, Nat.cast_one, one_div] using
    (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ p)⁻¹) 1)

/-- The harmonic series diverges. -/
theorem harmonic_series_not_summable :
    ¬ Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
  intro h
  exact (lt_irrefl (1 : ℝ)) ((p_series_summable_iff 1).mp (by simpa using h))

end Spivak.Calculus.Chapter23

end

section

open Filter Set MeasureTheory intervalIntegral
open scoped Topology BigOperators Interval

namespace Spivak.Calculus.Chapter23

/-- The integral test with an arbitrary starting point. -/
theorem integral_test_from (b : ℝ) {f : ℝ → ℝ} (hf : AntitoneOn f (Ici b))
    (h₀ : ∀ x ∈ Ici b, 0 ≤ f x) :
    Summable (fun n : ℕ => f (b + (n : ℝ))) ↔
      ∃ l : ℝ, Tendsto (fun a : ℝ => ∫ x in b..a, f x) atTop (𝓝 l) := by
  let g : ℝ → ℝ := fun x => f (x + (b - 1))
  have hmem (x : ℝ) (hx : x ∈ Ici (1 : ℝ)) : x + (b - 1) ∈ Ici b := by
    simp only [mem_Ici] at hx ⊢
    linarith
  have hg : AntitoneOn g (Ici 1) := fun x hx y hy hxy =>
    hf (hmem x hx) (hmem y hy) (by gcongr)
  have hg₀ (x : ℝ) (hx : x ∈ Ici (1 : ℝ)) : 0 ≤ g x := h₀ _ (hmem x hx)
  have heq (n : ℕ) : g ((n : ℝ) + 1) = f (b + (n : ℝ)) := by
    dsimp [g]
    congr 1
    ring
  have hint (a : ℝ) : (∫ x in (1 : ℝ)..a, g x) = ∫ x in b..a + (b - 1), f x := by
    dsimp [g]
    rw [integral_comp_add_right, show (1 : ℝ) + (b - 1) = b by ring]
  rw [← show (fun n : ℕ => g ((n : ℝ) + 1)) = _ from funext heq, integral_test hg hg₀]
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l, ((show Tendsto (fun a : ℝ => ∫ x in 1..a, g x) atTop (𝓝 l) from hl).comp
      (tendsto_atTop_add_const_right _ (-(b - 1)) tendsto_id)).congr ?_⟩
    intro a
    change (∫ x in (1 : ℝ)..a + -(b - 1), g x) = ∫ x in b..a, f x
    rw [hint, neg_add_cancel_right]
  · rintro ⟨l, hl⟩
    refine ⟨l, (hl.comp
      (tendsto_atTop_add_const_right _ (b - 1) tendsto_id)).congr ?_⟩
    intro a
    exact (hint a).symm

private theorem logDenom_antitone (k : ℕ) :
    AntitoneOn (fun x : ℝ => 1 / (x * Real.log x ^ k)) (Ici 2) := by
  intro x hx y hy hxy
  have hx₁ : 1 < x := (by norm_num : (1 : ℝ) < 2).trans_le hx
  have hy₁ : 1 < y := hx₁.trans_le hxy
  have hlog := Real.log_le_log (zero_lt_one.trans hx₁) hxy
  have hxlog := Real.log_pos hx₁
  exact one_div_le_one_div_of_le (mul_pos (zero_lt_one.trans hx₁) (pow_pos hxlog _))
    (mul_le_mul hxy (pow_le_pow_left₀ hxlog.le hlog _) (pow_nonneg hxlog.le _)
      (zero_lt_one.trans hy₁).le)

private theorem logDenom_nonneg (k : ℕ) (x : ℝ) (hx : x ∈ Ici (2 : ℝ)) :
    0 ≤ 1 / (x * Real.log x ^ k) := by
  have hx₁ : 1 < x := (by norm_num : (1 : ℝ) < 2).trans_le hx
  exact (one_div_pos.mpr (mul_pos (zero_lt_one.trans hx₁) (pow_pos (Real.log_pos hx₁) _))).le

private theorem integral_inv_mul_log {a : ℝ} (ha : 2 ≤ a) :
    (∫ x in (2 : ℝ)..a, 1 / (x * Real.log x)) =
      Real.log (Real.log a) - Real.log (Real.log 2) := by
  have h₁ (x : ℝ) (hx : x ∈ uIcc (2 : ℝ) a) : 1 < x := by
    rw [uIcc_of_le ha] at hx
    exact (by norm_num : (1 : ℝ) < 2).trans_le hx.1
  refine integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => Real.log (Real.log x))
    (fun x hx => ?_) ?_
  · have h := (Real.hasDerivAt_log (ne_of_gt (Real.log_pos (h₁ x hx)))).comp x
      (Real.hasDerivAt_log (ne_of_gt (zero_lt_one.trans (h₁ x hx))))
    simpa only [Function.comp_def, mul_inv_rev, one_div] using h
  · have hh := (logDenom_antitone 1).mono
        (show uIcc (2 : ℝ) a ⊆ Ici 2 by rw [uIcc_of_le ha]; exact Icc_subset_Ici_self)
    simpa only [pow_one] using hh.intervalIntegrable (μ := volume)

private theorem integral_inv_mul_log_sq {a : ℝ} (ha : 2 ≤ a) :
    (∫ x in (2 : ℝ)..a, 1 / (x * (Real.log x) ^ 2)) =
      (Real.log 2)⁻¹ - (Real.log a)⁻¹ := by
  have h₁ (x : ℝ) (hx : x ∈ uIcc (2 : ℝ) a) : 1 < x := by
    rw [uIcc_of_le ha] at hx
    exact (by norm_num : (1 : ℝ) < 2).trans_le hx.1
  have hderiv (x : ℝ) (hx : x ∈ uIcc (2 : ℝ) a) :
      HasDerivAt (fun y : ℝ => -(Real.log y)⁻¹) (1 / (x * (Real.log x) ^ 2)) x := by
    have hx0 := ne_of_gt (zero_lt_one.trans (h₁ x hx))
    have hlog := ne_of_gt (Real.log_pos (h₁ x hx))
    convert ((Real.hasDerivAt_log hx0).inv hlog).neg using 1
    rw [neg_div, neg_neg, one_div, mul_inv_rev, div_eq_mul_inv, mul_comm]
  have hint := ((logDenom_antitone 2).mono
    (show uIcc (2 : ℝ) a ⊆ Ici 2 by rw [uIcc_of_le ha]; exact Icc_subset_Ici_self)).intervalIntegrable (μ := volume)
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Exercise 1(xv), starting at the integer two. -/
theorem inv_nat_mul_log_not_summable :
    ¬ Summable (fun n : ℕ => 1 / (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2))) := by
  intro hs
  obtain ⟨l, hl⟩ := (integral_test_from 2 (logDenom_antitone 1) (logDenom_nonneg 1)).mp
    (by simpa only [pow_one, add_comm] using hs)
  have hlog := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have hsub := tendsto_atTop_add_const_right _ (-(Real.log (Real.log 2))) hlog
  apply not_tendsto_nhds_of_tendsto_atTop hsub l
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with a ha
  simpa only [pow_one, sub_eq_add_neg] using integral_inv_mul_log ha

/-- Exercise 1(xvi), starting at the integer two. -/
theorem inv_nat_mul_log_sq_summable :
    Summable (fun n : ℕ => 1 / (((n : ℝ) + 2) * (Real.log ((n : ℝ) + 2)) ^ 2)) := by
  suffices h : Summable (fun n : ℕ => 1 / ((2 + (n : ℝ)) * (Real.log (2 + (n : ℝ))) ^ 2)) by
    simpa only [add_comm] using h
  apply (integral_test_from 2 (logDenom_antitone 2) (logDenom_nonneg 2)).mpr
  refine ⟨(Real.log 2)⁻¹, ?_⟩
  have hinv : Tendsto (fun a : ℝ => (Real.log a)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have h := (tendsto_const_nhds (x := (Real.log 2)⁻¹)).sub hinv
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with a ha
  exact (integral_inv_mul_log_sq ha).symm

end Spivak.Calculus.Chapter23

end

section

open Filter
open scoped Topology

namespace Spivak.Calculus.Chapter23.Exercises

/-- Problem 1(viii): the logarithmic numerator eventually dominates one. -/
theorem not_summable_log_div_nat :
    ¬ Summable (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) := by
  intro hs
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  apply hs.of_norm_bounded_eventually_nat
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  filter_upwards [hlog.eventually_ge_atTop 1] with n hn
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  simpa only [Nat.cast_add, Nat.cast_one, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos)]
    using div_le_div_of_nonneg_right hn hpos.le

/-- Problem 1(x): every fixed real power of the logarithm grows too slowly. -/
theorem not_summable_reciprocal_fixed_log_power (k : ℝ) :
    ¬ Summable (fun n : ℕ => 1 / (Real.log ((n : ℝ) + 2)) ^ k) := by
  intro hs
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 2).mp
  apply hs.of_norm_bounded_eventually_nat
  have hcast : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hpow := (Asymptotics.isLittleO_iff.mp
    (isLittleO_log_rpow_rpow_atTop k (show 0 < (1 : ℝ) by norm_num))) (show 0 < (1 : ℝ) by norm_num)
  filter_upwards [hcast.eventually hpow] with n hn
  have hn₁ : 1 < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog := Real.log_pos hn₁
  have hpos : 0 < (n : ℝ) + 2 := by positivity
  have hpowpos := Real.rpow_pos_of_pos hlog k
  have hbound : Real.log ((n : ℝ) + 2) ^ k ≤ (n : ℝ) + 2 := by
    simpa only [Real.norm_eq_abs, abs_of_pos hpowpos, Real.rpow_one, abs_of_pos hpos, one_mul] using hn
  simpa only [Nat.cast_add, Nat.cast_ofNat, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos)]
    using one_div_le_one_div_of_le hpowpos hbound

/-- Problem 1(xvii): the square factor makes the logarithm-weighted series summable. -/
theorem summable_inv_nat_sq_mul_log :
    Summable (fun n : ℕ => 1 / (((n : ℝ) + 2) ^ 2 * Real.log ((n : ℝ) + 2))) := by
  have hg : Summable (fun n : ℕ => 1 / ((n : ℝ) + 2)^2) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply hg.of_norm_bounded_eventually_nat
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  filter_upwards [hlog.eventually_ge_atTop 1] with n hn
  have hpos : 0 < (n : ℝ) + 2 := by positivity
  have hlogpos : 0 < Real.log ((n : ℝ) + 2) := zero_lt_one.trans_le hn
  have hd : 0 < ((n : ℝ) + 2)^2 * Real.log ((n : ℝ) + 2) :=
    mul_pos (pow_pos hpos _) hlogpos
  rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd)]
  apply one_div_le_one_div_of_le (pow_pos hpos _)
  exact le_mul_of_one_le_right (pow_nonneg hpos.le _) hn

/-- Problem 4: the extra exponent tends to zero too quickly to ensure convergence. -/
theorem not_summable_reciprocal_nat_pow_one_add_inv :
    ¬ Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (1 + 1 / ((n : ℝ) + 1))) := by
  intro hs
  have hh : Summable (fun n : ℕ => (1 / ((n : ℝ) + 1)) / 2) := by
    apply hs.of_norm_bounded_eventually_nat
    have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 / ((n : ℝ) + 1))) atTop (𝓝 1) :=
      tendsto_rpow_div.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    filter_upwards [ht.eventually_le_const (show (1 : ℝ) < 2 by norm_num)] with n hn
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (one_div_pos.mpr hpos) (by norm_num)),
      div_div, Real.rpow_add hpos, Real.rpow_one]
    exact one_div_le_one_div_of_le (mul_pos hpos (Real.rpow_pos_of_pos hpos _))
      (mul_le_mul_of_nonneg_left hn hpos.le)
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hh.mul_right 2

/-- Problem 22: the terms of a summable decreasing nonnegative sequence
are little-oh of the reciprocal index. -/
theorem tendsto_nat_mul_of_antitone_summable {a : ℕ → ℝ} (ha : Antitone a)
    (hn : ∀ n, 0 ≤ a n) (hs : Summable a) :
    Tendsto (fun n : ℕ => (n : ℝ) * a n) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
    rw [tendsto_atTop]
    intro N
    filter_upwards [eventually_ge_atTop (2 * N)] with n hn'
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
  have hpartial := hs.tendsto_sum_tsum_nat
  have htail : Tendsto (fun n : ℕ => ∑ i ∈ Finset.Ico (n / 2) n, a i) atTop (𝓝 0) := by
    have h := hpartial.sub (hpartial.comp hhalf)
    rw [sub_self] at h
    exact h.congr (fun n => (Finset.sum_Ico_eq_sub _ (Nat.div_le_self n 2)).symm)
  have hbound (n : ℕ) : (n : ℝ) * a n ≤ 2 * ∑ i ∈ Finset.Ico (n / 2) n, a i := by
    have hle : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 2 * (n - n / 2) by omega)
    have hs' : ∑ i ∈ Finset.Ico (n / 2) n, a n ≤ ∑ i ∈ Finset.Ico (n / 2) n, a i :=
      Finset.sum_le_sum (fun i hi => ha (Finset.mem_Ico.mp hi).2.le)
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hs'
    calc
      (n : ℝ) * a n ≤ (2 * ((n - n / 2 : ℕ) : ℝ)) * a n :=
        mul_le_mul_of_nonneg_right hle (hn n)
      _ ≤ 2 * ∑ i ∈ Finset.Ico (n / 2) n, a i := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hs' (by norm_num)
  refine squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg n) (hn n)) hbound ?_
  simpa only [mul_zero] using htail.const_mul (2 : ℝ)

end Spivak.Calculus.Chapter23.Exercises

end

section

open Filter Finset Function
open scoped Topology BigOperators

namespace Spivak.Calculus.Chapter23

/-- The nonnegative positive part of a real term. -/
private def positive (x : ℝ) := max x 0

/-- The nonnegative magnitude of the negative part of a real term. -/
private def negative (x : ℝ) := max (-x) 0

private theorem pos_sub_neg (x : ℝ) : positive x - negative x = x := by
  by_cases h : 0 ≤ x
  · simp [positive, negative, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · have hn := le_of_not_ge h
    simp [positive, negative, max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]

private theorem pos_nonneg (x : ℝ) : 0 ≤ positive x := le_max_right _ _
private theorem neg_nonneg (x : ℝ) : 0 ≤ negative x := le_max_right _ _

private theorem unbounded_positive_negative {a : ℕ → ℝ} {S : ℝ}
    (hS : Tendsto (fun N => ∑ n ∈ range N, a n) atTop (𝓝 S))
    (ha : ¬ Summable (fun n => |a n|)) :
    (∀ B : ℝ, ∃ s : Finset ℕ, B < ∑ i ∈ s, positive (a i)) ∧
      (∀ B : ℝ, ∃ s : Finset ℕ, B < ∑ i ∈ s, negative (a i)) := by
  obtain ⟨hp, hn⟩ := conditional_signed_parts_diverge (a := a) ⟨S, hS⟩ ha
  exact ⟨fun B => by
    obtain ⟨n, -, hn⟩ := exists_lt_of_tendsto_atTop hp 0 B
    exact ⟨range n, hn⟩,
    fun B => by
      obtain ⟨n, -, hn⟩ := exists_lt_of_tendsto_atTop hn 0 B
      exact ⟨range n, hn⟩⟩

/-- The input for the least-unused-index construction. -/
private structure RearrangementInput where
  a : ℕ → ℝ
  target : ℝ
  positive_unbounded : ∀ B : ℝ, ∃ s : Finset ℕ, B < ∑ i ∈ s, positive (a i)
  negative_unbounded : ∀ B : ℝ, ∃ s : Finset ℕ, B < ∑ i ∈ s, negative (a i)

namespace RearrangementInput

variable (d : RearrangementInput)

private def want (s : Finset ℕ) (i : ℕ) : Prop :=
  if (∑ j ∈ s, d.a j) ≤ d.target then 0 ≤ d.a i else d.a i < 0

private theorem exists_unused_positive (s : Finset ℕ) : ∃ i ∉ s, 0 < d.a i := by
  by_contra! h
  obtain ⟨t, ht⟩ := d.positive_unbounded (∑ i ∈ s, positive (d.a i))
  have hle : ∑ i ∈ t, positive (d.a i) ≤ ∑ i ∈ s, positive (d.a i) := by
    classical
    rw [← sum_subset (s₁ := t ∩ s) (s₂ := t) inter_subset_left (fun i hit hi => by
      have his : i ∉ s := fun his => hi (mem_inter.mpr ⟨hit, his⟩)
      exact max_eq_right (h i his))]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => pos_nonneg _)
  exact (not_le_of_gt ht) hle

private theorem exists_unused_negative (s : Finset ℕ) : ∃ i ∉ s, d.a i < 0 := by
  by_contra! h
  obtain ⟨t, ht⟩ := d.negative_unbounded (∑ i ∈ s, negative (d.a i))
  have hle : ∑ i ∈ t, negative (d.a i) ≤ ∑ i ∈ s, negative (d.a i) := by
    classical
    rw [← sum_subset (s₁ := t ∩ s) (s₂ := t) inter_subset_left (fun i hit hi => by
      have his : i ∉ s := fun his => hi (mem_inter.mpr ⟨hit, his⟩)
      exact max_eq_right (neg_nonpos.mpr (h i his)))]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => neg_nonneg _)
  exact (not_le_of_gt ht) hle

private theorem exists_wanted (s : Finset ℕ) : ∃ i, i ∉ s ∧ d.want s i := by
  by_cases h : (∑ j ∈ s, d.a j) ≤ d.target
  · obtain ⟨i, hi, ha⟩ := d.exists_unused_positive s
    exact ⟨i, hi, by simpa [want, h] using ha.le⟩
  · obtain ⟨i, hi, ha⟩ := d.exists_unused_negative s
    exact ⟨i, hi, by simpa [want, h] using ha⟩

private noncomputable def pick (s : Finset ℕ) : ℕ := by
  classical
  exact Nat.find (d.exists_wanted s)

private theorem pick_spec (s : Finset ℕ) : d.pick s ∉ s ∧ d.want s (d.pick s) := by
  classical
  exact Nat.find_spec (d.exists_wanted s)

private theorem pick_le {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) (hw : d.want s i) :
    d.pick s ≤ i := by
  classical
  exact Nat.find_min' (d.exists_wanted s) ⟨hi, hw⟩

private noncomputable def used (d : RearrangementInput) : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => insert (d.pick (used d n)) (used d n)

private noncomputable def order (n : ℕ) : ℕ := d.pick (d.used n)

private theorem used_succ (n : ℕ) :
    d.used (n + 1) = insert (d.order n) (d.used n) := rfl

private theorem used_mono : Monotone d.used := by
  apply monotone_nat_of_le_succ
  intro n
  rw [d.used_succ]
  exact subset_insert _ _

private theorem order_injective : Injective d.order := by
  apply Function.Injective.of_lt_imp_ne
  intro m n hlt he
  have hn : d.order n ∉ d.used n := (d.pick_spec _).1
  apply hn
  rw [← he]
  exact d.used_mono (Nat.succ_le_iff.mpr hlt) (by rw [d.used_succ]; exact mem_insert_self _ _)

private theorem used_mem_iff (n i : ℕ) : i ∈ d.used n ↔ ∃ m < n, d.order m = i := by
  induction n with
  | zero => simp [used]
  | succ n ih =>
    rw [d.used_succ, mem_insert, ih]
    constructor
    · rintro (rfl | ⟨m, hm, rfl⟩)
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · exact ⟨m, hm.trans (Nat.lt_succ_self n), rfl⟩
    · rintro ⟨m, hm, rfl⟩
      rcases (Nat.lt_succ_iff_lt_or_eq.mp hm) with hlt | rfl
      · exact Or.inr ⟨m, hlt, rfl⟩
      · exact Or.inl rfl

private theorem eventually_used_of_frequently_wanted (i : ℕ)
    (hi : ∃ᶠ n in atTop, d.want (d.used n) i) : ∀ᶠ n in atTop, i ∈ d.used n := by
  have he : ∀ᶠ n in atTop, i < d.order n :=
    (d.order_injective.nat_tendsto_atTop.eventually (eventually_gt_atTop i))
  obtain ⟨n, hn, hi'⟩ := (he.and_frequently hi).exists
  have hm : i ∈ d.used n := by
    by_contra h
    exact (not_le_of_gt hn) (d.pick_le h hi')
  exact (eventually_ge_atTop n).mono fun _ hn' => d.used_mono hn' hm

private noncomputable def total (n : ℕ) : ℝ := ∑ i ∈ d.used n, d.a i

private theorem total_def (n : ℕ) : d.total n = ∑ i ∈ d.used n, d.a i := rfl

private theorem total_succ (n : ℕ) : d.total (n + 1) = d.a (d.order n) + d.total n := by
  rw [total, d.used_succ, sum_insert (show d.order n ∉ d.used n from (d.pick_spec _).1)]
  rfl

private theorem total_eq_partial (n : ℕ) : d.total n = ∑ i ∈ range n, d.a (d.order i) := by
  induction n with
  | zero => simp [total, used]
  | succ n ih => rw [d.total_succ, sum_range_succ, ih, add_comm]

private theorem total_eq_positive_sub_negative (n : ℕ) :
    d.total n = (∑ i ∈ d.used n, positive (d.a i)) - (∑ i ∈ d.used n, negative (d.a i)) := by
  rw [total, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => (pos_sub_neg (d.a i)).symm

private theorem sum_eventually_constant (b : ℕ → ℝ)
    (hb : ∀ᶠ n in atTop, b (d.order n) = 0) :
    ∃ C : ℝ, ∀ᶠ n in atTop, (∑ i ∈ d.used n, b i) = C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  refine ⟨∑ i ∈ d.used N, b i, eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [d.used_succ, sum_insert (show d.order n ∉ d.used n from (d.pick_spec _).1),
      hN n hn, zero_add, ih]

private theorem sum_eventually_ge (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (huse : ∀ i, b i ≠ 0 → ∀ᶠ n in atTop, i ∈ d.used n) (s : Finset ℕ) :
    ∀ᶠ n in atTop, (∑ i ∈ s, b i) ≤ ∑ i ∈ d.used n, b i := by
  classical
  have hsubset : ∀ᶠ n in atTop, s.filter (fun i => b i ≠ 0) ⊆ d.used n :=
    (eventually_all_finset (s.filter (fun i => b i ≠ 0))).mpr
      (fun i hi => huse i (mem_filter.mp hi).2)
  filter_upwards [hsubset] with n hn
  have he : (∑ i ∈ s.filter (fun i => b i ≠ 0), b i) = ∑ i ∈ s, b i :=
    sum_subset (filter_subset _ _) (fun i hs hi => by simpa [hs] using hi)
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg hn (fun i _ _ => hb i)

private theorem frequently_above : ∃ᶠ n in atTop, d.target < d.total n := by
  by_contra h
  have hl : ∀ᶠ n in atTop, d.total n ≤ d.target :=
    (not_frequently.mp h).mono fun _ hn => le_of_not_gt hn
  have hzero : ∀ᶠ n in atTop, negative (d.a (d.order n)) = 0 := hl.mono fun n hn => by
    have hp : 0 ≤ d.a (d.order n) := by
      have hw := (d.pick_spec (d.used n)).2
      simpa [want, ← total_def, hn, order] using hw
    exact max_eq_right (neg_nonpos.mpr hp)
  obtain ⟨C, hC⟩ := d.sum_eventually_constant (fun i => negative (d.a i)) hzero
  obtain ⟨s, hs⟩ := d.positive_unbounded (d.target + C)
  have hlarge := d.sum_eventually_ge (fun i => positive (d.a i)) (fun _ => pos_nonneg _)
    (fun i hi => d.eventually_used_of_frequently_wanted i
      (hl.frequently.mono fun n hn => by
        have hp : 0 ≤ d.a i := by
          by_contra! hp
          exact hi (max_eq_right hp.le)
        simp [want, ← total_def, hn, hp])) s
  obtain ⟨n, hn, hnC, hns⟩ := (hl.and (hC.and hlarge)).exists
  linarith [d.total_eq_positive_sub_negative n]

private theorem frequently_at_most : ∃ᶠ n in atTop, d.total n ≤ d.target := by
  by_contra h
  have hl : ∀ᶠ n in atTop, d.target < d.total n :=
    (not_frequently.mp h).mono fun _ hn => lt_of_not_ge hn
  have hzero : ∀ᶠ n in atTop, positive (d.a (d.order n)) = 0 := hl.mono fun n hn => by
    have hp : d.a (d.order n) < 0 := by
      have hw := (d.pick_spec (d.used n)).2
      simpa [want, ← total_def, not_le_of_gt hn, order] using hw
    exact max_eq_right hp.le
  obtain ⟨C, hC⟩ := d.sum_eventually_constant (fun i => positive (d.a i)) hzero
  obtain ⟨s, hs⟩ := d.negative_unbounded (C - d.target)
  have hlarge := d.sum_eventually_ge (fun i => negative (d.a i)) (fun _ => neg_nonneg _)
    (fun i hi => d.eventually_used_of_frequently_wanted i
      (hl.frequently.mono fun n hn => by
        have hp : d.a i < 0 := by
          by_contra! hp
          exact hi (max_eq_right (neg_nonpos.mpr hp))
        simp [want, ← total_def, not_le_of_gt hn, hp])) s
  obtain ⟨n, hn, hnC, hns⟩ := (hl.and (hC.and hlarge)).exists
  linarith [d.total_eq_positive_sub_negative n]

private theorem order_surjective : Surjective d.order := by
  intro i
  have h : ∃ᶠ n in atTop, d.want (d.used n) i := by
    by_cases hi : 0 ≤ d.a i
    · exact d.frequently_at_most.mono fun n hn => by simp [want, ← total_def, hn, hi]
    · exact d.frequently_above.mono fun n hn => by
        simp [want, ← total_def, not_le_of_gt hn, lt_of_not_ge hi]
  obtain ⟨n, hn⟩ := (d.eventually_used_of_frequently_wanted i h).exists
  obtain ⟨m, _, hm⟩ := (d.used_mem_iff n i).mp hn
  exact ⟨m, hm⟩

private theorem total_tendsto (ha : Tendsto d.a atTop (𝓝 0)) :
    Tendsto d.total atTop (𝓝 d.target) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hterms := ha.comp d.order_injective.nat_tendsto_atTop
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hterms ε hε
  have hsmall (n : ℕ) (hn : N ≤ n) : |d.a (d.order n)| < ε := by
    simpa [Real.dist_eq, Function.comp_def] using hN n hn
  obtain ⟨lo, hlo, hLo⟩ := frequently_atTop.mp d.frequently_at_most N
  have hex : ∃ n, lo ≤ n ∧ d.target < d.total n := frequently_atTop.mp d.frequently_above lo
  let k := Nat.find hex
  have hk : lo ≤ k ∧ d.target < d.total k := Nat.find_spec hex
  have hk₀ : lo < k := lt_of_le_of_ne hk.1 (fun h => (not_le_of_gt hk.2) (h ▸ hLo))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hk₀)
  have hmlo : lo ≤ m := by omega
  have hmTarget : d.total m ≤ d.target := by
    by_contra! hh
    exact Nat.find_min hex (by omega : m < Nat.find hex) ⟨hmlo, hh⟩
  have hkNear : |d.total k - d.target| < ε := by
    have hsmall' := abs_lt.mp (hsmall m (hlo.trans hmlo))
    rw [abs_of_pos (sub_pos.mpr hk.2), hm, d.total_succ]
    linarith
  refine ⟨k, fun n hn => ?_⟩
  simp only [Real.dist_eq]
  induction n, hn using Nat.le_induction with
  | base => exact hkNear
  | succ n hn ih =>
    have hb := abs_lt.mp ih
    have ht := abs_lt.mp (hsmall n (hlo.trans (hk.1.trans hn)))
    rw [d.total_succ, abs_lt]
    by_cases h : d.total n ≤ d.target
    · have hp : 0 ≤ d.a (d.order n) := by
        have hw := (d.pick_spec (d.used n)).2
        simpa [want, ← total_def, h, order] using hw
      constructor <;> linarith
    · have hp : d.a (d.order n) < 0 := by
        have hw := (d.pick_spec (d.used n)).2
        simpa [want, ← total_def, h, order] using hw
      have h' := lt_of_not_ge h
      constructor <;> linarith

end RearrangementInput

/-- Theorem 7 (Riemann rearrangement): a conditionally convergent real series
can be permuted so its ordinary partial sums approach any prescribed target. -/
theorem conditional_rearrangement_to_target {a : ℕ → ℝ} {S : ℝ}
    (hS : Tendsto (fun N => ∑ n ∈ range N, a n) atTop (𝓝 S))
    (ha : ¬ Summable (fun n => |a n|)) (target : ℝ) :
    ∃ e : Equiv.Perm ℕ, Tendsto (fun N => ∑ n ∈ range N, a (e n)) atTop (𝓝 target) := by
  classical
  obtain ⟨hp, hn⟩ := unbounded_positive_negative hS ha
  let d : RearrangementInput := ⟨a, target, hp, hn⟩
  have hzero : Tendsto a atTop (𝓝 0) := series_terms_tendsto_zero ⟨S, hS⟩
  let e : Equiv.Perm ℕ := Equiv.ofBijective d.order ⟨d.order_injective, d.order_surjective⟩
  refine ⟨e, (d.total_tendsto hzero).congr fun n => ?_⟩
  exact d.total_eq_partial n

/-- Theorem 8: an absolutely convergent series has the same sum after every
permutation, which also preserves absolute convergence. -/
theorem absolutely_convergent_rearrangement {a : ℕ → ℝ} (ha : Summable (fun n => |a n|))
    (e : Equiv.Perm ℕ) :
    Summable (fun n => |a (e n)|) ∧
      Tendsto (fun N => ∑ n ∈ range N, a (e n)) atTop (𝓝 (∑' n, a n)) := by
  have hsum : Summable a := Summable.of_norm (by simpa only [Real.norm_eq_abs] using ha)
  exact ⟨e.summable_iff.mpr ha, (e.hasSum_iff.mpr hsum.hasSum).tendsto_sum_nat⟩

end Spivak.Calculus.Chapter23

end

section

open Filter Finset
open scoped BigOperators Topology

namespace Spivak.Calculus.Chapter23

/-- Theorem 9: every enumeration of the product array converges absolutely to the
product of the two sums. The enumeration is a bijection of index pairs, so equal
numerical values in the array are counted with their multiplicities. -/
theorem product_series_of_bijection {a b : ℕ → ℝ} {A B : ℝ}
    (ha : Summable (fun n => |a n|)) (hb : Summable (fun n => |b n|))
    (hA : HasSum a A) (hB : HasSum b B) (e : ℕ ≃ ℕ × ℕ) :
    HasSum (fun n => a (e n).1 * b (e n).2) (A * B) ∧
      Summable (fun n => |a (e n).1 * b (e n).2|) := by
  have ha' : Summable (fun n => ‖a n‖) := by simpa only [Real.norm_eq_abs] using ha
  have hb' : Summable (fun n => ‖b n‖) := by simpa only [Real.norm_eq_abs] using hb
  exact ⟨e.hasSum_iff.mpr (hA.mul hB (summable_mul_of_summable_norm ha' hb')),
    by simpa only [Real.norm_eq_abs] using e.summable_iff.mpr (ha'.mul_norm hb')⟩

/-- Chapter 23, Problem 8: the diagonal Cauchy product. -/
def diagonalProduct (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2

/-- Absolute convergence permits grouping the array along its finite diagonals. -/
theorem cauchy_product_of_absolute_convergence {a b : ℕ → ℝ} {A B : ℝ}
    (ha : Summable (fun n => |a n|)) (hb : Summable (fun n => |b n|))
    (hA : HasSum a A) (hB : HasSum b B) :
    HasSum (diagonalProduct a b) (A * B) ∧
      Summable (fun n => |diagonalProduct a b n|) := by
  have ha' : Summable (fun n => ‖a n‖) := by simpa only [Real.norm_eq_abs] using ha
  have hb' : Summable (fun n => ‖b n‖) := by simpa only [Real.norm_eq_abs] using hb
  have hab : Summable (fun n => ‖diagonalProduct a b n‖) :=
    summable_norm_sum_mul_antidiagonal_of_summable_norm ha' hb'
  refine ⟨?_, by simpa only [Real.norm_eq_abs] using hab⟩
  have h := hab.of_norm.hasSum
  rw [← hA.tsum_eq, ← hB.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha' hb']
  exact h

namespace Exercises

/-- The alternating reciprocal-square-root sequence, indexed from zero.
This shifts the signs of both input sequences in Problem 8 without changing
their diagonal product. -/
noncomputable def alternatingSqrtReciprocal (n : ℕ) : ℝ :=
  (-1) ^ n * (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹

/-- The partial sums of the input sequence in Problem 8 converge. -/
theorem alternating_sqrt_reciprocal_converges :
    ∃ L : ℝ, Tendsto (fun n => ∑ i ∈ range n, alternatingSqrtReciprocal i) atTop (𝓝 L) := by
  have hmono : Antitone (fun n : ℕ => (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹) := by
    intro i j hij
    refine inv_anti₀ (by positivity) (Real.sqrt_le_sqrt ?_)
    exact_mod_cast Nat.succ_le_succ hij
  have ht : Tendsto (fun n : ℕ => Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  exact hmono.tendsto_alternating_series_of_tendsto_zero ht.inv_tendsto_atTop

/-- Problem 8: each diagonal term has magnitude at least one. -/
theorem alternating_sqrt_cauchy_product_abs_ge_one (n : ℕ) :
    1 ≤ |diagonalProduct alternatingSqrtReciprocal alternatingSqrtReciprocal n| := by
  let r (k : ℕ) : ℝ := Real.sqrt ((k + 1 : ℕ) : ℝ)
  have hrep :
      diagonalProduct alternatingSqrtReciprocal alternatingSqrtReciprocal n =
        (-1 : ℝ) ^ n * ∑ p ∈ Finset.antidiagonal n, (r p.1 * r p.2)⁻¹ := by
    rw [diagonalProduct, mul_sum]
    apply sum_congr rfl
    rintro ⟨i, j⟩ hij
    rw [Finset.mem_antidiagonal] at hij
    rw [← hij, pow_add]
    simp only [alternatingSqrtReciprocal, r, mul_inv_rev]
    ring
  have hnonneg : 0 ≤ ∑ p ∈ Finset.antidiagonal n, (r p.1 * r p.2)⁻¹ :=
    sum_nonneg (fun _ _ => by dsimp [r]; positivity)
  rw [hrep, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hnonneg]
  calc
    (1 : ℝ) = ∑ _p ∈ Finset.antidiagonal n, ((n + 1 : ℕ) : ℝ)⁻¹ := by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      simp [Finset.Nat.card_antidiagonal, Nat.cast_add, hn.ne']
    _ ≤ _ := by
      apply sum_le_sum
      rintro ⟨i, j⟩ hij
      rw [Finset.mem_antidiagonal] at hij
      have hi : r i ≤ r n := by
        dsimp [r]
        apply Real.sqrt_le_sqrt
        exact_mod_cast (show i + 1 ≤ n + 1 by omega)
      have hj : r j ≤ r n := by
        dsimp [r]
        apply Real.sqrt_le_sqrt
        exact_mod_cast (show j + 1 ≤ n + 1 by omega)
      apply inv_anti₀ (by dsimp [r]; positivity)
      calc
        r i * r j ≤ r n * r n := by
          exact mul_le_mul hi hj (by dsimp [r]; positivity) (by dsimp [r]; positivity)
        _ = _ := by dsimp [r]; rw [← pow_two, Real.sq_sqrt (by positivity)]

/-- Thus the Cauchy product in Problem 8 is divergent, even though each input
series converges. -/
theorem alternating_sqrt_cauchy_product_diverges :
    ¬ ∃ L : ℝ, Tendsto (fun n => ∑ i ∈ range n,
      diagonalProduct alternatingSqrtReciprocal alternatingSqrtReciprocal i) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hzero := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
  have ht : Tendsto (diagonalProduct alternatingSqrtReciprocal alternatingSqrtReciprocal)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Finset.sum_range_succ, add_sub_cancel_left, sub_self] using hzero
  obtain ⟨n, hn⟩ := ((tendsto_zero_iff_norm_tendsto_zero.mp ht).eventually
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  exact (not_lt_of_ge (alternating_sqrt_cauchy_product_abs_ge_one n))
    (by simpa only [Real.norm_eq_abs] using hn)

end Exercises
end Spivak.Calculus.Chapter23

end

section

open Filter Finset
open scoped BigOperators Topology

namespace Spivak.Calculus.Chapter23

/-- The exponential series from the chapter's concluding examples. -/
theorem exp_series (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- The sine series from the chapter's concluding examples. -/
theorem sin_series (x : ℝ) :
    HasSum (fun n : ℕ => (-1) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))
      (Real.sin x) :=
  Real.hasSum_sin x

/-- The cosine series from the chapter's concluding examples. -/
theorem cos_series (x : ℝ) :
    HasSum (fun n : ℕ => (-1) ^ n * x ^ (2 * n) / ((2 * n).factorial : ℝ))
      (Real.cos x) :=
  Real.hasSum_cos x

/-- The arctangent series, including the conditionally convergent endpoints. -/
theorem arctan_series {x : ℝ} (hx : |x| ≤ 1) :
    Tendsto (fun k => ∑ n ∈ range k, (-1 : ℝ) ^ n * x ^ (2 * n + 1) /
      ((2 * n + 1 : ℕ) : ℝ)) atTop (𝓝 (Real.arctan x)) := by
  rcases lt_or_eq_of_le hx with h | h
  · exact (Real.hasSum_arctan (by simpa [Real.norm_eq_abs] using h)).tendsto_sum_nat
  rcases (abs_eq (show (0 : ℝ) ≤ 1 by norm_num)).1 h with rfl | rfl
  · simpa [Real.arctan_one] using Real.tendsto_sum_pi_div_four
  · simpa [Real.arctan_neg, Real.arctan_one, pow_add, pow_mul, ← Finset.sum_neg_distrib, neg_div]
      using Real.tendsto_sum_pi_div_four.neg

private theorem log_series_interior {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun k => ∑ n ∈ range k, (-1 : ℝ) ^ n * x ^ (n + 1) /
      ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (Real.log (1 + x))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hp : Tendsto (fun n : ℕ => |x| ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg x) hx
  have hp' : Tendsto (fun n : ℕ => |x| ^ (n + 1) / (1 - |x|)) atTop (𝓝 0) := by
    simpa only [zero_div, Function.comp_apply] using
      (hp.comp (tendsto_add_atTop_nat 1)).div_const (1 - |x|)
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hp'
  have he := Real.abs_log_sub_add_sum_range_le (x := -x) (by simpa only [abs_neg] using hx) k
  have hsign (n : ℕ) :
      (-x) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) =
        -((-1 : ℝ) ^ n * x ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
    rw [neg_eq_neg_one_mul x, mul_pow, pow_succ (-1 : ℝ)]
    ring
  simp only [Nat.cast_add, Nat.cast_one] at hsign
  simp_rw [hsign, Finset.sum_neg_distrib, sub_neg_eq_add, abs_neg] at he
  rw [Real.dist_eq, ← abs_neg, neg_sub, sub_eq_add_neg, add_comm]
  simpa only [Nat.cast_add, Nat.cast_one] using he

/-- The logarithm series, with the alternating endpoint (x = 1). -/
theorem log_one_add_series {x : ℝ} (hlo : -1 < x) (hhi : x ≤ 1) :
    Tendsto (fun k => ∑ n ∈ range k, (-1 : ℝ) ^ n * x ^ (n + 1) /
      ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (Real.log (1 + x))) := by
  rcases lt_or_eq_of_le hhi with h | rfl
  · exact log_series_interior (abs_lt.mpr ⟨hlo, h⟩)
  let f (n : ℕ) : ℝ := (-1) ^ n / ((n + 1 : ℕ) : ℝ)
  have hm : Antitone (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    intro i j hij
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.succ_le_succ hij
  obtain ⟨L, hL⟩ := hm.tendsto_alternating_series_of_tendsto_zero
    (by simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat)
  have hpart : Tendsto (fun k => ∑ i ∈ range k, f i) atTop (𝓝 L) := by
    simpa only [f, mul_one_div] using hL
  have hab := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hpart
  have hmul := hab.mul (nhdsWithin_le_nhds : Tendsto id (𝓝[<] (1 : ℝ)) (𝓝 1))
  rw [mul_one] at hmul
  have hlog : Tendsto (fun y : ℝ => Real.log (1 + y)) (𝓝[<] (1 : ℝ)) (𝓝 L) := by
    apply hmul.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with y hy
    have hterm (n : ℕ) :
        f n * y ^ n * y = (-1 : ℝ) ^ n * y ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
      rw [pow_succ]
      simp only [f, div_eq_mul_inv]
      ring
    have hsum : Summable (fun n : ℕ => (-1 : ℝ) ^ n * y ^ (n + 1) /
        ((n + 1 : ℕ) : ℝ)) := by
      have hgeom : Summable (fun n : ℕ => |y| ^ n) :=
        summable_geometric_of_lt_one (abs_nonneg y) (abs_lt.mpr hy)
      refine (hgeom.mul_right |y|).of_norm_bounded ?_
      intro n
      have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_of_nonneg hn.le, pow_succ]
      exact div_le_self (mul_nonneg (pow_nonneg (abs_nonneg y) _) (abs_nonneg y))
        (by exact_mod_cast Nat.succ_pos n)
    rw [← tsum_mul_right]
    simp_rw [hterm]
    exact tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat (log_series_interior (abs_lt.mpr hy))
  have hc : Tendsto (fun y : ℝ => Real.log (1 + y)) (𝓝[<] (1 : ℝ)) (𝓝 (Real.log (1 + 1))) :=
    ((Real.continuousAt_log (by norm_num)).comp (continuousAt_const.add continuousAt_id)).tendsto.mono_left
      nhdsWithin_le_nhds
  rw [tendsto_nhds_unique hlog hc] at hpart
  simpa [f] using hpart

end Spivak.Calculus.Chapter23

end

section

open Filter Set
open scoped BigOperators Nat Topology

namespace Spivak.Calculus.Chapter23.Exercises

/-- Problem 1(i): the trigonometric series is absolutely convergent. -/
theorem summable_abs_sin_div_sq (θ : ℝ) :
    Summable (fun n : ℕ => |Real.sin ((n + 1 : ℕ) * θ) / ((n + 1 : ℕ) : ℝ)^2|) := by
  have h : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)^2) :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by decide))
  refine h.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => ?_
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)^2)]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

/-- Problem 1(ii): the alternating reciprocals of odd numbers sum to π/4. -/
theorem alternating_odd_reciprocals_limit :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (-1 : ℝ)^i / (2 * i + 1))
      atTop (𝓝 (Real.pi / 4)) := Real.tendsto_sum_pi_div_four

/-- Problem 1(vii): a factorial denominator dominates the quadratic numerator. -/
theorem summable_sq_div_factorial :
    Summable (fun n : ℕ => (n : ℝ)^2 / (n ! : ℝ)) := by
  apply summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num)
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hf : 0 < (n ! : ℝ) := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hnp : 0 < (n : ℝ) + 1 := by positivity
  rw [show ((n : ℝ) + 1)^2 / (((n : ℝ) + 1) * (n ! : ℝ)) =
      ((n : ℝ) + 1) / (n ! : ℝ) by field_simp,
    ← mul_div_assoc, div_le_div_iff_of_pos_right hf]
  nlinarith

/-- Problem 1(ix): the reciprocal of the
logarithm does not define a convergent series. -/
theorem not_summable_reciprocal_log :
    ¬ Summable (fun n : ℕ => 1 / Real.log ((n + 2 : ℕ) : ℝ)) := by
  intro h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 2).1
  refine h.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  have hn : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < n + 2 by omega)
  exact one_div_le_one_div_of_le (Real.log_pos hn)
    ((Real.log_le_sub_one_of_pos (by linarith : 0 < ((n + 2 : ℕ) : ℝ))).trans (by linarith))

/-- Problem 1(xi): logarithms to growing powers dominate a geometric series. -/
theorem summable_reciprocal_log_pow :
    Summable (fun n : ℕ => 1 / (Real.log ((n + 2 : ℕ) : ℝ)) ^ (n + 2)) := by
  have hg : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2)) :=
    (summable_nat_add_iff 2).2 summable_geometric_two
  apply hg.of_norm_bounded_eventually_nat
  have hl : Tendsto (fun n : ℕ => Real.log ((n + 2 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  filter_upwards [hl.eventually_ge_atTop 2] with n hn
  have hpos : 0 < Real.log ((n + 2 : ℕ) : ℝ) := by linarith
  rw [Real.norm_of_nonneg (by positivity), ← one_div_pow]
  exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hn) _

/-- Problem 1(xiii): a harmonic lower bound proves divergence. -/
theorem not_summable_sq_div_cube_add_one :
    ¬ Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ)^2 / (((n + 1 : ℕ) : ℝ)^3 + 1)) := by
  intro h
  have hc : Summable (fun n : ℕ => (1 / 2 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ))) := by
    refine h.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    have hx : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
    have hp : 0 < ((n + 1 : ℕ) : ℝ) := by linarith
    have hcube : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)^3 := by
      simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hx 3
    field_simp
    nlinarith
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp
    (by simpa [← mul_assoc] using hc.mul_left (2 : ℝ)))

/-- Problem 5(a): a decimal digit stream converges to a number in [0,1]. -/
theorem decimal_digits_hasSum (d : ℕ → Fin 10) :
    ∃ x ∈ Icc (0 : ℝ) 1, HasSum (fun n => (d n : ℕ) / (10 : ℝ) ^ (n + 1)) x := by
  refine ⟨Real.ofDigits d, ⟨Real.ofDigits_nonneg d, Real.ofDigits_le_one d⟩, ?_⟩
  simpa [Real.ofDigitsTerm, Real.ofDigits, div_eq_mul_inv, inv_pow, mul_comm] using
    (Real.summable_ofDigitsTerm (digits := d)).hasSum

/-- Problem 5(b): every point of the unit interval admits a decimal digit stream. -/
theorem exists_decimal_digits_of_mem_unit_interval {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ d : ℕ → Fin 10, HasSum (fun n => (d n : ℕ) / (10 : ℝ) ^ (n + 1)) x := by
  obtain ⟨d, _, rfl⟩ := Real.ofDigits_SurjOn (b := 10) (by decide) hx
  refine ⟨d, ?_⟩
  simpa [Real.ofDigitsTerm, Real.ofDigits, div_eq_mul_inv, inv_pow, mul_comm] using
    (Real.summable_ofDigitsTerm (digits := d)).hasSum

/-- Problem 12(a): an injectively indexed subsequence preserves absolute convergence. -/
theorem summable_abs_subsequence {u : ℕ → ℝ} (h : Summable (fun n => |u n|))
    {index : ℕ → ℕ} (hindex : StrictMono index) : Summable (fun n => |u (index n)|) :=
  h.comp_injective hindex.injective

/-- Problem 13: the triangle inequality for an absolutely convergent series. -/
theorem abs_tsum_le_tsum_abs {u : ℕ → ℝ} (h : Summable (fun n => |u n|)) :
    |∑' n, u n| ≤ ∑' n, |u n| := by
  simpa only [Real.norm_eq_abs] using
    (norm_tsum_le_tsum_norm (f := u) (by simpa only [Real.norm_eq_abs] using h))

/-- Problem 21(a): the product of two square-summable sequences is absolutely summable. -/
theorem summable_abs_mul_of_summable_sq {u v : ℕ → ℝ}
    (hu : Summable (fun n => u n ^ 2)) (hv : Summable (fun n => v n ^ 2)) :
    Summable (fun n => |u n * v n|) := by
  refine ((hu.add hv).mul_left (1 / 2 : ℝ)).of_nonneg_of_le
    (fun _ => abs_nonneg _) fun n => ?_
  rw [abs_mul]
  nlinarith [sq_nonneg (|u n| - |v n|), sq_abs (u n), sq_abs (v n)]

/-- Problem 25(b): positive-factor products and sums of logarithms. -/
theorem tendsto_products_iff_logs {u : ℕ → ℝ} (hu : ∀ n, 0 < u n) {l : ℝ} (hl : 0 < l) :
    Tendsto (fun n => ∏ k ∈ Finset.range n, u k) atTop (𝓝 l) ↔
      Tendsto (fun n => ∑ k ∈ Finset.range n, Real.log (u k)) atTop (𝓝 (Real.log l)) := by
  have hp n : Real.log (∏ k ∈ Finset.range n, u k) =
      ∑ k ∈ Finset.range n, Real.log (u k) :=
    Real.log_prod (fun k _ => (hu k).ne')
  constructor
  · intro h
    exact ((Real.continuousAt_log hl.ne').tendsto.comp h).congr hp
  · intro h
    have hlim := Real.continuous_exp.continuousAt.tendsto.comp h
    rw [Real.exp_log hl] at hlim
    refine hlim.congr fun n => ?_
    change Real.exp (∑ k ∈ Finset.range n, Real.log (u k)) = _
    rw [← hp, Real.exp_log (Finset.prod_pos fun k _ => hu k)]


/-- The roots used in the root test. Index zero represents the first term. -/
noncomputable def seriesRoot (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  u n ^ (1 / ((n + 1 : ℕ) : ℝ))

private theorem seriesRoot_pow {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (n : ℕ) :
    seriesRoot u n ^ (n + 1) = u n := by
  rw [seriesRoot, ← Real.rpow_natCast, ← Real.rpow_mul (hu n),
    one_div_mul_cancel (by positivity), Real.rpow_one]

/-- Problem 7: the root test proves absolute convergence below one. -/
theorem summable_of_root_limit_lt_one {u : ℕ → ℝ} {r : ℝ} (hu : ∀ n, 0 ≤ u n)
    (hr : r < 1) (h : Tendsto (seriesRoot u) atTop (𝓝 r)) : Summable u := by
  let q : ℝ := (max r 0 + 1) / 2
  have hq₀ : 0 ≤ q := by dsimp [q]; linarith [le_max_right r 0]
  have hq₁ : q < 1 := by dsimp [q]; linarith [max_lt hr zero_lt_one]
  have hrq : r < q := by dsimp [q]; linarith [le_max_left r 0, max_lt hr zero_lt_one]
  apply ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hq₀ hq₁)).of_norm_bounded_eventually_nat
  filter_upwards [h.eventually_lt_const hrq] with n hn
  rw [Real.norm_of_nonneg (hu n), ← seriesRoot_pow hu n]
  exact pow_le_pow_left₀ (Real.rpow_nonneg (hu n) _) hn.le _

/-- Problem 7: a root limit larger than one prevents convergence of the terms to zero. -/
theorem not_summable_of_one_lt_root_limit {u : ℕ → ℝ} {r : ℝ} (hu : ∀ n, 0 ≤ u n)
    (hr : 1 < r) (h : Tendsto (seriesRoot u) atTop (𝓝 r)) : ¬ Summable u := by
  intro hs
  have hl : ∀ᶠ n in atTop, u n < 1 := hs.tendsto_atTop_zero.eventually_lt_const zero_lt_one
  have hg : ∀ᶠ n in atTop, 1 < seriesRoot u n := h.eventually_const_lt hr
  obtain ⟨n, hlt, hgt⟩ := (hl.and hg).exists
  have hp := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hgt.le (n + 1)
  rw [one_pow, seriesRoot_pow hu n] at hp
  exact hlt.not_ge hp

/-- Problem 21(b): a square-summable sequence remains summable after p-series weighting. -/
theorem summable_abs_div_rpow_of_summable_sq {u : ℕ → ℝ} {a : ℝ}
    (hu : Summable (fun n => u n ^ 2)) (ha : 1 / 2 < a) :
    Summable (fun n => |u n / ((n + 1 : ℕ) : ℝ)^a|) := by
  have hs : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ (a * 2)) :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 (by linarith))
  have he (n : ℕ) : (1 / ((n + 1 : ℕ) : ℝ)^a)^2 =
      1 / ((n + 1 : ℕ) : ℝ)^(a * 2) := by
    rw [div_pow, one_pow, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hv : Summable (fun n : ℕ => (1 / ((n + 1 : ℕ) : ℝ)^a)^2) := by
    simpa only [he] using hs
  simpa only [div_eq_mul_inv, one_mul] using summable_abs_mul_of_summable_sq hu hv


/-- Problem 9: Grandi's series has distinct limits along the even and odd partial sums. -/
theorem grandi_partial_sum_parities (m : ℕ) :
    (∑ i ∈ Finset.range (2 * m), (-1 : ℝ) ^ i) = 0 ∧
      (∑ i ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ i) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      have he : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
      have ho : (-1 : ℝ) ^ (2 * (m + 1)) = 1 := by simp [pow_mul]
      constructor
      · rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, ih.2, he]
        norm_num
      · rw [Finset.sum_range_succ, show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
          Finset.sum_range_succ, ih.2, he, ← show 2 * (m + 1) = 2 * m + 1 + 1 by omega, ho]
        norm_num

/-- Problem 9: the partial sums of Grandi's series do not converge. -/
theorem grandi_not_convergent :
    ¬ ∃ l : ℝ, Tendsto (fun n => ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i) atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have he : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2 * n; omega) tendsto_id
  have ho : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2 * n + 1; omega) tendsto_id
  have hl0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 l) :=
    (hl.comp he).congr (fun n => (grandi_partial_sum_parities n).1)
  have hl1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 l) :=
    (hl.comp ho).congr (fun n => (grandi_partial_sum_parities n).2)
  have h0 := tendsto_nhds_unique hl0 tendsto_const_nhds
  have h1 := tendsto_nhds_unique hl1 tendsto_const_nhds
  linarith

private theorem grandi_average_numerator (m : ℕ) :
    (∑ k ∈ Finset.range (2 * m), ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i) = m ∧
      (∑ k ∈ Finset.range (2 * m + 1), ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i) = m + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      have h_even := (grandi_partial_sum_parities (m + 1)).1
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega] at h_even
      have h_num :
          (∑ k ∈ Finset.range (2 * (m + 1)), ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i) =
            ((m + 1 : ℕ) : ℝ) := by
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, ih.2, h_even]
        simp
      exact ⟨h_num, by rw [Finset.sum_range_succ, h_num, (grandi_partial_sum_parities (m + 1)).2]⟩

/-- Problem 9: the Cesàro averages of Grandi's partial sums tend to one half. -/
theorem grandi_cesaro_limit :
    Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n, ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i) / n)
      atTop (𝓝 (1 / 2)) := by
  let a : ℕ → ℝ := fun n =>
    (∑ k ∈ Finset.range n, ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i) / n
  have hlow : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ a n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    obtain hn' | hn' := Nat.even_or_odd n
    · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hn'
      dsimp only [a]
      rw [(grandi_average_numerator k).1]
      rw [le_div_iff₀ (by positivity)]
      push_cast
      ring_nf
      exact le_rfl
    · obtain ⟨k, rfl⟩ := odd_iff_exists_bit1.mp hn'
      dsimp only [a]
      rw [(grandi_average_numerator k).2]
      rw [le_div_iff₀ (by positivity)]
      push_cast
      linarith
  have hhigh : ∀ᶠ n : ℕ in atTop, a n ≤ 1 / 2 + 1 / n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hp : (0 : ℝ) < n := by positivity
    obtain hn' | hn' := Nat.even_or_odd n
    · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hn'
      dsimp only [a]
      rw [(grandi_average_numerator k).1]
      rw [div_le_iff₀ hp, add_mul, one_div_mul_cancel hp.ne']
      push_cast
      linarith
    · obtain ⟨k, rfl⟩ := odd_iff_exists_bit1.mp hn'
      dsimp only [a]
      rw [(grandi_average_numerator k).2]
      rw [div_le_iff₀ hp, add_mul, one_div_mul_cancel hp.ne']
      push_cast
      linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (1 / 2)) hlow hhigh


/-- Problem 1(xii): adding alternating signs to the series in 1(xi)
preserves absolute convergence. -/
theorem summable_abs_alternating_reciprocal_log_pow :
    Summable (fun n : ℕ => |(-1 : ℝ) ^ (n + 2) / (Real.log ((n + 2 : ℕ) : ℝ)) ^ (n + 2)|) := by
  apply summable_reciprocal_log_pow.congr
  intro n
  have hcast : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < n + 2 by omega)
  have hlog : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos hcast
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (pow_pos hlog _)]

end Spivak.Calculus.Chapter23.Exercises

end

section

open Filter Set
open scoped Topology BigOperators

namespace Spivak.Calculus.Chapter23.Exercises

/-- Problem 7: the elementary form of the root test with an eventual upper bound. -/
theorem root_test_eventually_le {a : ℕ → ℝ} {r : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ᶠ n in atTop, a n ^ (1 / (n : ℝ)) ≤ r) : Summable a := by
  apply (summable_geometric_of_lt_one hr hr').of_norm_bounded_eventually_nat
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
  rw [Real.norm_eq_abs, abs_of_nonneg (ha n)]
  calc
    a n = (a n ^ (1 / (n : ℝ))) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (ha n), one_div_mul_cancel hn'.ne', Real.rpow_one]
    _ ≤ r ^ n := pow_le_pow_left₀ (Real.rpow_nonneg (ha n) _) hn _

/-- Problem 7: if infinitely many roots are at least one, the series diverges. -/
theorem root_test_frequently_one {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (h : ∃ᶠ n in atTop, 1 ≤ a n ^ (1 / (n : ℝ))) : ¬ Summable a := by
  intro hs
  have hh := hs.tendsto_atTop_zero.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  have hbad : ∃ᶠ n in atTop, False := h.mp (by
    filter_upwards [hh, eventually_gt_atTop (0 : ℕ)] with n hn hn₀ hroot
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have he := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hroot n
    rw [one_pow, ← Real.rpow_natCast, ← Real.rpow_mul (ha n), one_div_mul_cancel hn'.ne',
      Real.rpow_one] at he
    exact (not_le_of_gt hn) he)
  exact hbad (Eventually.of_forall fun _ h => h)

/-- Problem 7: convergence in the root test when the limiting root is below one. -/
theorem root_test_converges {a : ℕ → ℝ} {r : ℝ} (ha : ∀ n, 0 ≤ a n) (hr : r < 1)
    (h : Tendsto (fun n => a n ^ (1 / (n : ℝ))) atTop (𝓝 r)) : SeriesConverges a := by
  have hr₀ := ge_of_tendsto h (Eventually.of_forall fun n => Real.rpow_nonneg (ha n) _)
  obtain ⟨s, hs, hs'⟩ := exists_between hr
  exact (nonnegative_series_iff_summable ha).mpr
    (root_test_eventually_le ha (hr₀.trans hs.le) hs' (h.eventually_le_const hs))

/-- Problem 7: divergence in the root test when the limiting root exceeds one. -/
theorem root_test_diverges {a : ℕ → ℝ} {r : ℝ} (ha : ∀ n, 0 ≤ a n) (hr : 1 < r)
    (h : Tendsto (fun n => a n ^ (1 / (n : ℝ))) atTop (𝓝 r)) : ¬ SeriesConverges a := by
  rw [nonnegative_series_iff_summable ha]
  exact root_test_frequently_one ha (h.eventually_const_le hr).frequently

/-- Problem 19(a): Dirichlet's test for real sequences. -/
theorem dirichlet_test {a b : ℕ → ℝ} (hb : Antitone b)
    (hzero : Tendsto b atTop (𝓝 0)) {M : ℝ} (hM : ∀ n, |partialSums a n| ≤ M) :
    SeriesConverges (fun n => a n * b n) := by
  apply cauchySeq_tendsto_of_complete
  have hc := hb.cauchySeq_series_mul_of_tendsto_zero_of_bounded hzero
    (z := a) (by simpa only [partialSums, Real.norm_eq_abs] using hM)
  simpa only [partialSums, smul_eq_mul, mul_comm] using hc

/-- Problem 19(d): Abel's test for a convergent series with monotone convergent weights. -/
theorem abel_test_of_weight_limit {a b : ℕ → ℝ} {B : ℝ} (ha : SeriesConverges a)
    (hb : Monotone b ∨ Antitone b) (hB : Tendsto b atTop (𝓝 B)) :
    SeriesConverges (fun n => a n * b n) := by
  obtain ⟨L, hL⟩ := ha
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ hL).subset_closedBall (0 : ℝ)
  have hbound (n : ℕ) : |partialSums a n| ≤ M := by
    have hm := hM (mem_range_self n)
    simpa [Metric.mem_closedBall, Real.dist_eq] using hm
  have hsmall : Tendsto (fun n => b n - B) atTop (𝓝 0) := by simpa using hB.sub_const B
  have hs : CauchySeq (partialSums fun n => a n * (b n - B)) := by
    rcases hb with hm | hm
    · have hf : Monotone (fun n => b n - B) := fun _ _ h => sub_le_sub_right (hm h) _
      simpa only [partialSums, smul_eq_mul, mul_comm] using
        hf.cauchySeq_series_mul_of_tendsto_zero_of_bounded hsmall
          (z := a) (by simpa [partialSums, Real.norm_eq_abs] using hbound)
    · have hf : Antitone (fun n => b n - B) := fun _ _ h => sub_le_sub_right (hm h) _
      simpa only [partialSums, smul_eq_mul, mul_comm] using
        hf.cauchySeq_series_mul_of_tendsto_zero_of_bounded hsmall
          (z := a) (by simpa [partialSums, Real.norm_eq_abs] using hbound)
  obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete hs
  refine ⟨S + L * B, (hS.add (hL.mul_const B)).congr fun n => ?_⟩
  simp only [partialSums]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Problem 20: Cauchy's condensation test, in both directions. -/
theorem condensation_test {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hm : Antitone a) :
    Summable (fun n => (2 : ℝ) ^ n * a (2 ^ n)) ↔ Summable a :=
  summable_condensed_iff_of_nonneg ha (fun _ _ _ h => hm h)

/-- Problem 24 and its converse for nonnegative terms. -/
theorem summable_div_one_add_iff {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    Summable (fun n => a n / (1 + a n)) ↔ Summable a := by
  have hp (n : ℕ) : 0 < 1 + a n := by linarith [ha n]
  constructor
  · intro h
    have htail := h.tendsto_atTop_zero.eventually_lt_const
      (show (0 : ℝ) < 1 / 2 by norm_num)
    apply (h.mul_left 2).of_norm_bounded_eventually_nat
    filter_upwards [htail] with n hn
    have hal : a n < 1 := by
      rw [div_lt_iff₀ (hp n)] at hn
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (ha n), ← mul_div_assoc, le_div_iff₀ (hp n)]
    nlinarith [mul_nonneg (ha n) (sub_nonneg.mpr hal.le)]
  · intro h
    refine Summable.of_nonneg_of_le (fun n => div_nonneg (ha n) (hp n).le) (fun n => ?_) h
    rw [div_le_iff₀ (hp n)]
    nlinarith [sq_nonneg (a n)]

end Spivak.Calculus.Chapter23.Exercises

end

section

open Filter Set
open scoped Topology BigOperators

namespace Spivak.Calculus.Chapter23.Exercises

/-- The finite products in the original order. -/
def partialProducts (f : ℕ → ℝ) (n : ℕ) : ℝ := ∏ k ∈ Finset.range n, f k

/-- Spivak requires the product limit to be nonzero. -/
def ProductConverges (f : ℕ → ℝ) : Prop :=
  ∃ P : ℝ, P ≠ 0 ∧ Tendsto (partialProducts f) atTop (𝓝 P)

/-- Problem 25(a): factors of a convergent product with nonzero limit tend to one. -/
theorem factors_tendsto_one {f : ℕ → ℝ} (hf : ∀ n, f n ≠ 0) (h : ProductConverges f) :
    Tendsto f atTop (𝓝 1) := by
  obtain ⟨P, hP, hp⟩ := h
  have hratio := (hp.comp (tendsto_add_atTop_nat 1)).div hp hP
  rw [div_self hP] at hratio
  apply hratio.congr
  intro n
  have hn : partialProducts f n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hf k
  change partialProducts f (n + 1) / partialProducts f n = f n
  rw [show partialProducts f (n + 1) = partialProducts f n * f n from Finset.prod_range_succ _ _]
  exact mul_div_cancel_left₀ _ hn

/-- Problem 25(b) for positive factors, so that the real logarithm can recover them. -/
theorem product_converges_iff_log_converges {f : ℕ → ℝ} (hf : ∀ n, 0 < f n) :
    ProductConverges f ↔ SeriesConverges (fun n => Real.log (f n)) := by
  have hlog (n : ℕ) : Real.log (partialProducts f n) = partialSums (fun n => Real.log (f n)) n :=
    Real.log_prod (fun k _ => (hf k).ne')
  constructor
  · rintro ⟨P, hP, h⟩
    refine ⟨Real.log P, ?_⟩
    exact ((Real.continuousAt_log hP).tendsto.comp h).congr hlog
  · rintro ⟨L, hL⟩
    refine ⟨Real.exp L, (Real.exp_pos L).ne', ?_⟩
    apply ((Real.continuous_exp.tendsto L).comp hL).congr
    intro n
    change Real.exp (partialSums (fun n => Real.log (f n)) n) = _
    rw [← hlog]
    apply Real.exp_log
    exact Finset.prod_pos fun k _ => hf k

/-- The printed logarithmic product equivalence fails for general nonzero
real factors. All factors equal to minus one give a counterexample. -/
theorem negative_factor_log_counterexample :
    SeriesConverges (fun _ : ℕ => Real.log (-1 : ℝ)) ∧
      ¬ ProductConverges (fun _ : ℕ => (-1 : ℝ)) := by
  constructor
  · refine ⟨0, ?_⟩
    change Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, Real.log (-1 : ℝ)) atTop (𝓝 0)
    simpa only [Real.log_neg_eq_log, Real.log_one, Finset.sum_const_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · intro h
    have h₁ := factors_tendsto_one (f := fun _ : ℕ => (-1 : ℝ)) (fun _ => by norm_num) h
    have he := tendsto_nhds_unique tendsto_const_nhds h₁
    norm_num at he

/-- Problem 25(c): for nonnegative increments, convergence of the product
of one plus the increments is equivalent to convergence of their series. -/
theorem product_one_add_converges_iff {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    ProductConverges (fun n => 1 + a n) ↔ SeriesConverges a := by
  rw [product_converges_iff_log_converges (fun n => by linarith [ha n]),
    nonnegative_series_iff_summable ha,
    nonnegative_series_iff_summable (fun n => Real.log_nonneg (by linarith [ha n]))]
  have hb (n : ℕ) : 0 < 1 + a n := by linarith [ha n]
  have hupper (n : ℕ) : Real.log (1 + a n) ≤ a n := by
    linarith [Real.log_le_sub_one_of_pos (hb n)]
  have hlower (n : ℕ) : a n / (1 + a n) ≤ Real.log (1 + a n) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (hb n))
    rw [Real.log_inv] at h
    have he : a n / (1 + a n) = 1 - (1 + a n)⁻¹ := by
      field_simp [(hb n).ne']
      ring
    linarith
  constructor
  · intro h
    exact (summable_div_one_add_iff ha).mp
      (Summable.of_nonneg_of_le (fun n => div_nonneg (ha n) (hb n).le) hlower h)
  · intro h
    exact Summable.of_nonneg_of_le (fun n => Real.log_nonneg (by linarith [ha n])) hupper h

end Spivak.Calculus.Chapter23.Exercises

end

section

open Filter
open scoped BigOperators Topology

namespace Spivak.Calculus.Chapter23.Exercises

/-- The finite telescoping identity underlying Problem 26(a). -/
theorem product_one_sub_reciprocal_square (n : ℕ) :
    (∏ k ∈ Finset.range n, (1 - 1 / ((k : ℝ) + 2)^2)) =
      ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      push_cast
      have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
      have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring

/-- Problem 26(a): the product beginning at integer 2 tends to one half. -/
theorem product_one_sub_reciprocal_square_limit :
    Tendsto (fun n : ℕ => ∏ k ∈ Finset.range n, (1 - 1 / ((k : ℝ) + 2)^2))
      atTop (𝓝 (1 / 2)) := by
  have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).div_const 2
  simp only [add_zero] at h
  refine h.congr fun n => ?_
  rw [product_one_sub_reciprocal_square]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private theorem product_one_add_dyadic_power_aux (x : ℝ) (n : ℕ) :
    (1 - x) * (∏ k ∈ Finset.range n, (1 + x ^ (2 ^ k : ℕ))) = 1 - x ^ (2 ^ n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih, pow_succ (a := (2 : ℕ)), pow_mul]
      ring

/-- Problem 26(b): the dyadic-power product beginning with `1+x²`. -/
theorem product_one_add_dyadic_power_limit {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun n : ℕ => ∏ k ∈ Finset.range n, (1 + x ^ (2 ^ (k + 1) : ℕ)))
      atTop (𝓝 (1 / (1 - x ^ 2))) := by
  have hx₂ : |x ^ 2| < 1 := by
    rw [abs_pow]
    simpa using pow_lt_pow_left₀ hx (abs_nonneg _) (by decide : 2 ≠ 0)
  have hx₂' : 1 - x ^ 2 ≠ 0 := (sub_pos.mpr ((le_abs_self _).trans_lt hx₂)).ne'
  have hseq : Tendsto (fun n : ℕ => 2 ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)
  have hz : Tendsto (fun n : ℕ => (x ^ 2) ^ (2 ^ n : ℕ)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg x) ((le_abs_self _).trans_lt hx₂)).comp hseq
  have hl := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hz).div_const (1 - x ^ 2)
  simp only [sub_zero] at hl
  refine hl.congr fun n => ?_
  change (1 - (x ^ 2) ^ (2 ^ n : ℕ)) / (1 - x ^ 2) = _
  rw [← product_one_add_dyadic_power_aux, mul_comm, mul_div_cancel_right₀ _ hx₂']
  apply Finset.prod_congr rfl
  intro k _
  rw [← pow_mul, pow_succ', Nat.mul_comm]

end Spivak.Calculus.Chapter23.Exercises

end

section

open scoped BigOperators

namespace Spivak.Calculus.Chapter23.Exercises

/-- The generalized binomial coefficient is the descending product divided
by the factorial, with the empty product equal to one. -/
theorem real_binomial_coefficient (a : ℝ) (n : ℕ) :
    Ring.choose a n = (∏ k ∈ Finset.range n, (a - (k : ℝ))) / (n.factorial : ℝ) := by
  rw [Ring.choose_eq_smul, ← Polynomial.eval₂_smulOneHom_eq_smeval,
    Polynomial.eval₂_eq_eval_map, descPochhammer_map, descPochhammer_eval_eq_prod_range]
  rw [smul_eq_mul, div_eq_inv_mul]

/-- Chapter 23, Problem 18: the generalized binomial series for real exponents
and `|x| < 1`. -/
theorem generalized_binomial_series (a : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => Ring.choose a n * x ^ n) ((1 + x) ^ a) := by
  have hball : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, ← ofReal_norm_eq_enorm, Real.norm_eq_abs]
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr hx
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum hball
  simpa only [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using h

end Spivak.Calculus.Chapter23.Exercises

end

section

open Filter
open scoped Topology

namespace Spivak.Calculus.Chapter23.Exercises

/-- Exercise 6's strict bound need not hold when the magnitudes are merely
nonincreasing. The alternating series with magnitudes 1, 1, 0, 0, … attains
equality after the first term. -/
theorem strict_leibniz_bound_counterexample :
    ∃ a : ℕ → ℝ, Antitone a ∧ Tendsto a atTop (𝓝 0) ∧
      SeriesHasSum (fun n => (-1 : ℝ) ^ n * a n) 0 ∧
      |0 - partialSums (fun n => (-1 : ℝ) ^ n * a n) 1| = a 0 := by
  let a : ℕ → ℝ := fun n => if n < 2 then 1 else 0
  let b : ℕ → ℝ := fun n => (-1 : ℝ) ^ n * a n
  have hz (n : ℕ) (h : 2 ≤ n) : a n = 0 := if_neg (not_lt_of_ge h)
  have ht : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hsum (n : ℕ) : partialSums b (n + 2) = 0 := by
    induction n with
    | zero => norm_num [partialSums, Finset.sum_range_succ, b, a]
    | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, partialSums, Finset.sum_range_succ]
      change partialSums b (n + 2) + (-1 : ℝ) ^ (n + 2) * a (n + 2) = 0
      rw [ih, hz _ (by omega), mul_zero, add_zero]
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro m n hm
    by_cases hn : n < 2
    · simp [a, hn, hm.trans_lt hn]
    · simp [a, hn]; split <;> norm_num
  · exact ht.congr' ((eventually_ge_atTop 2).mono fun n hn => (hz n hn).symm)
  · change Tendsto (partialSums b) atTop (𝓝 0)
    exact (tendsto_add_atTop_iff_nat 2).mp (ht.congr fun n => (hsum n).symm)
  · norm_num [partialSums, a]

end Spivak.Calculus.Chapter23.Exercises

end
