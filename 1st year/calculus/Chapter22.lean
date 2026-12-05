import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Spivak, Calculus, Chapter 22: Infinite Sequences

The numbered theorems, the monotone-subsequence lemma, the
Bolzano–Weierstrass corollary, and selected exercises.
Lean indices start at zero; `StrictMono` index maps encode subsequences.
-/

section

open Filter Set
open scoped Topology

namespace Spivak.Calculus.Chapter22

/-- Theorem 1: the sequential criterion for a punctured limit on the domain `s`. -/
theorem punctured_limit_iff_sequences (f : ℝ → ℝ) (s : Set ℝ) (c L : ℝ) :
    Tendsto f (𝓝[s \ {c}] c) (𝓝 L) ↔
      ∀ u : ℕ → ℝ, (∀ n, u n ∈ s) → (∀ n, u n ≠ c) →
        Tendsto u atTop (𝓝 c) → Tendsto (f ∘ u) atTop (𝓝 L) := by
  constructor
  · intro h u hu hn ht
    exact h.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ht, Eventually.of_forall fun n => ⟨hu n, by simpa using hn n⟩⟩)
  · intro h
    apply tendsto_iff_seq_tendsto.mpr
    intro u hu
    obtain ⟨ht, hmem⟩ := tendsto_nhdsWithin_iff.mp hu
    obtain ⟨N, hN⟩ := eventually_atTop.mp hmem
    have hshift := h (fun n => u (n + N))
      (fun n => (hN _ (Nat.le_add_left _ _)).1)
      (fun n => by simpa using (hN _ (Nat.le_add_left _ _)).2)
      (ht.comp (tendsto_add_atTop_nat N))
    exact (tendsto_add_atTop_iff_nat N).mp hshift

/-- Theorem 2: a nondecreasing bounded sequence converges to its supremum. -/
theorem monotone_limit {u : ℕ → ℝ} (hu : Monotone u) (hb : BddAbove (range u)) :
    Tendsto u atTop (𝓝 (⨆ n, u n)) :=
  tendsto_atTop_ciSup hu hb

/-- The decreasing counterpart of Theorem 2. -/
theorem antitone_limit {u : ℕ → ℝ} (hu : Antitone u) (hb : BddBelow (range u)) :
    Tendsto u atTop (𝓝 (⨅ n, u n)) :=
  tendsto_atTop_ciInf hu hb

/-- The monotone subsequence lemma, following the chapter's peak-index proof. -/
theorem exists_monotone_subsequence (u : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (Monotone (u ∘ φ) ∨ Antitone (u ∘ φ)) := by
  classical
  let peak (n : ℕ) : Prop := ∀ m > n, u m < u n
  by_cases h : ∀ N, ∃ n > N, peak n
  · obtain ⟨φ, hφ, hp⟩ := Nat.exists_strictMono_subsequence h
    exact ⟨φ, hφ, Or.inr (show StrictAnti (u ∘ φ) from
      fun i j hij => hp i (φ j) (hφ hij)).antitone⟩
  · push_neg at h
    obtain ⟨N, hN⟩ := h
    have hstep (i : {i : ℕ // N < i}) : ∃ j, i.val < j ∧ u i.val ≤ u j := by
      have hi := hN i.val i.property
      dsimp [peak] at hi
      push_neg at hi
      exact hi
    let next (i : {i : ℕ // N < i}) : {i : ℕ // N < i} :=
      ⟨(hstep i).choose, i.property.trans (hstep i).choose_spec.1⟩
    let it : ℕ → {i : ℕ // N < i} := fun n =>
      Nat.rec ⟨N + 1, Nat.lt_succ_self N⟩ (fun _ i => next i) n
    let φ : ℕ → ℕ := fun n => (it n).val
    have hφ (n : ℕ) : φ n < φ (n + 1) := (hstep (it n)).choose_spec.1
    have hmono (n : ℕ) : u (φ n) ≤ u (φ (n + 1)) := (hstep (it n)).choose_spec.2
    exact ⟨φ, strictMono_nat_of_lt_succ hφ, Or.inl (monotone_nat_of_le_succ hmono)⟩

/-- The Bolzano–Weierstrass corollary for bounded real sequences. -/
theorem bolzano_weierstrass {u : ℕ → ℝ} (ha : BddAbove (range u)) (hb : BddBelow (range u)) :
    ∃ (φ : ℕ → ℕ) (L : ℝ), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 L) := by
  obtain ⟨φ, hs, hm | hm⟩ := exists_monotone_subsequence u
  · exact ⟨φ, _, hs, monotone_limit hm (ha.mono (range_comp_subset_range _ _))⟩
  · exact ⟨φ, _, hs, antitone_limit hm (hb.mono (range_comp_subset_range _ _))⟩

/-- Exercise 4(a): a Cauchy sequence shares the limit of a convergent subsequence. -/
theorem cauchy_limit_of_subsequence {u : ℕ → ℝ} {φ : ℕ → ℕ} {L : ℝ}
    (hc : CauchySeq u) (hφ : StrictMono φ) (hl : Tendsto (u ∘ φ) atTop (𝓝 L)) :
    Tendsto u atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hl ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc (ε / 2) (by positivity)
  obtain ⟨K, hK⟩ := hl (ε / 2) (by positivity)
  let k := max K N
  have hk : N ≤ φ k := (le_max_right K N).trans (hφ.id_le k)
  refine ⟨N, fun n hn => ?_⟩
  exact (dist_triangle (u n) (u (φ k)) L).trans_lt
    (by
      have hclose : dist (u (φ k)) L < ε / 2 := hK k (le_max_left K N)
      linarith [hN n hn (φ k) hk])

/-- Exercise 4(b): a subsequence of a convergent sequence has the same limit. -/
theorem convergent_subsequence {u : ℕ → ℝ} {φ : ℕ → ℕ} {L : ℝ}
    (hu : Tendsto u atTop (𝓝 L)) (hφ : StrictMono φ) :
    Tendsto (u ∘ φ) atTop (𝓝 L) :=
  hu.comp hφ.tendsto_atTop

/-- Theorem 3: a real sequence converges if and only if it is Cauchy. -/
theorem convergent_iff_cauchy (u : ℕ → ℝ) :
    (∃ L : ℝ, Tendsto u atTop (𝓝 L)) ↔ CauchySeq u := by
  constructor
  · rintro ⟨L, hL⟩
    exact hL.cauchySeq
  · intro hu
    obtain ⟨R, _, hR⟩ := cauchySeq_bdd hu
    have hbound (n : ℕ) := abs_lt.mp (by simpa [Real.dist_eq] using hR n 0)
    have ha : BddAbove (range u) := ⟨u 0 + R, by
      rintro _ ⟨n, rfl⟩
      linarith [(hbound n).2]⟩
    have hb : BddBelow (range u) := ⟨u 0 - R, by
      rintro _ ⟨n, rfl⟩
      linarith [(hbound n).1]⟩
    obtain ⟨φ, L, hφ, hL⟩ := bolzano_weierstrass ha hb
    exact ⟨L, cauchy_limit_of_subsequence hu hφ hL⟩

/-- The chapter's strict-index epsilon formulation of the Cauchy condition. -/
theorem cauchy_iff_tail (u : ℕ → ℝ) :
    CauchySeq u ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m > N, ∀ n > N, |u m - u n| < ε := by
  rw [Metric.cauchySeq_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun m hm n hn => by simpa [Real.dist_eq] using hN m hm.le n hn.le⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N + 1, ?_⟩
    intro m hm n hn
    simpa [Real.dist_eq] using hN m (Nat.lt_of_succ_le hm) n (Nat.lt_of_succ_le hn)

end Spivak.Calculus.Chapter22

end

section

open Filter
open scoped Topology Nat

namespace Spivak.Calculus.Chapter22.Exercises

/-- Problem 1(i). -/
theorem tendsto_n_div_n_add_one :
    Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
  tendsto_natCast_div_add_atTop (1 : ℝ)

/-- Problem 1(ii). -/
theorem tendsto_n_add_three_div_cube_add_four :
    Tendsto (fun n : ℕ => ((n : ℝ) + 3) / ((n : ℝ)^3 + 4)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (4 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    ((n : ℝ) + 3) * n ≤ (4 * (n : ℝ)) * n := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 4 * ((n : ℝ)^3 + 4) := by nlinarith [mul_nonneg (show 0 ≤ (n : ℝ)^2 by positivity) (sub_nonneg.mpr hn')]

/-- Problem 1(iv). -/
theorem tendsto_factorial_ratio :
    Tendsto (fun n : ℕ => (n ! : ℝ) / (n : ℝ)^n) atTop (𝓝 0) :=
  tendsto_factorial_div_pow_self_atTop

/-- Problems 1(v) and 10(c,d). Positive integral roots are represented by real powers. -/
theorem tendsto_nth_root_constant {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => a ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  simpa using (Real.continuousAt_const_rpow (b := 0) ha.ne').tendsto.comp
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- Problems 1(vi) and 10(e). -/
theorem tendsto_nth_root_self :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1) :=
  tendsto_rpow_div.comp tendsto_natCast_atTop_atTop

/-- Problem 1(vii). -/
theorem tendsto_nth_root_square_add_self :
    Tendsto (fun n : ℕ => ((n : ℝ)^2 + n) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  have hu := tendsto_nth_root_self.mul tendsto_nth_root_self
  have h2 := (tendsto_nth_root_constant (a := 2) (by norm_num)).mul hu
  have h2' : Tendsto (fun n : ℕ => (2 * (n : ℝ)^2) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    simp only [one_mul] at h2
    refine h2.congr (fun n => ?_)
    rw [Real.mul_rpow (by positivity) (by positivity)]
    rw [pow_two, Real.mul_rpow (by positivity) (by positivity)]
  have hl : Tendsto (fun n : ℕ => ((n : ℝ)^2) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    simpa only [one_mul, pow_two, Real.mul_rpow (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)] using hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h2'
    (Eventually.of_forall fun n => Real.rpow_le_rpow (by positivity)
      (le_add_of_nonneg_right (Nat.cast_nonneg n)) (by positivity)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact Real.rpow_le_rpow (by positivity)
    (by nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by positivity) (sub_nonneg.mpr hn')])
    (by positivity)

/-- Problem 2(i). -/
theorem tendsto_difference_of_reciprocal_ratios :
    Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1) - ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_n_div_n_add_one.sub (tendsto_n_div_n_add_one.inv₀ one_ne_zero)
  simpa [Function.comp_def, inv_div] using h

/-- Problem 2(vi). -/
theorem tendsto_self_mul_geometric {c : ℝ} (hc : |c| < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * c^n) atTop (𝓝 0) :=
  tendsto_self_mul_const_pow_of_abs_lt_one hc

/-- Problem 10(a). -/
theorem tendsto_geometric_atTop {a : ℝ} (ha : 1 < a) :
    Tendsto (fun n : ℕ => a^n) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt ha

/-- Problem 10(b). -/
theorem tendsto_positive_geometric_zero {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    Tendsto (fun n : ℕ => a^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha'


/-- Problem 1(viii). -/
theorem tendsto_nth_root_sum_of_powers {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun n : ℕ => (a^n + b^n) ^ (1 / (n : ℝ))) atTop (𝓝 (max a b)) := by
  let m := max a b
  have hm : 0 ≤ m := ha.trans (le_max_left _ _)
  have hpow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : n ≠ 0) :
      (x^n) ^ (1 / (n : ℝ)) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_one_div_cancel (Nat.cast_ne_zero.mpr hn),
      Real.rpow_one]
  have hu := (tendsto_nth_root_constant (a := 2) (by norm_num)).mul_const m
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hu) ?_ ?_
  · filter_upwards [eventually_ne_atTop 0] with n hn
    change m ≤ _
    rw [← hpow m hm n hn]
    refine Real.rpow_le_rpow (pow_nonneg hm _) ?_ (by positivity)
    rcases le_total a b with h | h
    · rw [show m = b from max_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg ha _)
    · rw [show m = a from max_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg hb _)
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have h : a^n + b^n ≤ 2 * m^n := by
      have h₁ : a^n ≤ m^n := pow_le_pow_left₀ ha (le_max_left _ _) _
      have h₂ : b^n ≤ m^n := pow_le_pow_left₀ hb (le_max_right _ _) _
      linarith
    calc
      _ ≤ (2 * m ^ n) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (by positivity) h (by positivity)
      _ = _ := by
        simp only [one_div, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg hm _)]
        rw [← one_div, hpow m hm n hn]

/-- Problem 2(iii). -/
theorem tendsto_alternating_exponential_ratio :
    Tendsto (fun n : ℕ => ((2 : ℝ)^n + (-1)^n) / (2^(n+1) + (-1)^(n+1)))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have ht : Tendsto (fun n : ℕ => (-(1 / 2) : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have h := (ht.const_add 1).div ((ht.const_mul (-1)).const_add 2)
    (by norm_num : (2 : ℝ) + -1 * 0 ≠ 0)
  simp only [mul_zero, add_zero] at h
  refine h.congr (fun n => ?_)
  have hf : (-(1 / 2) : ℝ)^n * 2^n = (-1)^n := by
    rw [← mul_pow]
    norm_num
  rw [pow_succ, pow_succ (-1)]
  rw [← hf]
  field_simp
  rfl

/-- Problem 2(iv). A uniform bound for sine controls the oscillatory term. -/
theorem tendsto_alternating_sine_ratio :
    Tendsto (fun n : ℕ => (-1 : ℝ)^n * Real.sqrt (n : ℝ) * Real.sin ((n : ℝ)^n)
      / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have hs := (tendsto_rpow_atTop (y := 1/2) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Real.sqrt_eq_rpow, Function.comp_def, one_div] using hs.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsq := Real.sq_sqrt hn'.le
  simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  apply (div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 hn')).2
  calc
    Real.sqrt (n : ℝ) * |Real.sin ((n : ℝ)^n)| * Real.sqrt (n : ℝ) ≤
        Real.sqrt (n : ℝ) * 1 * Real.sqrt (n : ℝ) := by gcongr; exact Real.abs_sin_le_one _
    _ ≤ 1 * ((n : ℝ) + 1) := by nlinarith

/-- Problem 2(v), when the first base has larger absolute value. -/
theorem tendsto_power_difference_ratio_of_abs_lt {a b : ℝ} (h : |b| < |a|) :
    Tendsto (fun n : ℕ => (a^n - b^n) / (a^n + b^n)) atTop (𝓝 1) := by
  have ha : a ≠ 0 := abs_pos.mp ((abs_nonneg b).trans_lt h)
  have hab : |b / a| < 1 := by rw [abs_div, div_lt_one (abs_pos.mpr ha)]; exact h
  have ht := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hab
  have hquot := (ht.const_sub 1).div (ht.const_add 1) (by norm_num : (1 : ℝ) + 0 ≠ 0)
  simp only [sub_zero, add_zero, div_one] at hquot
  refine hquot.congr (fun n => ?_)
  change (1 - (b/a)^n) / (1 + (b/a)^n) = _
  rw [div_pow]
  field_simp [pow_ne_zero n ha]

/-- Problem 2(v), when the second base has larger absolute value. -/
theorem tendsto_power_difference_ratio_of_abs_gt {a b : ℝ} (h : |a| < |b|) :
    Tendsto (fun n : ℕ => (a^n - b^n) / (a^n + b^n)) atTop (𝓝 (-1)) := by
  refine (tendsto_power_difference_ratio_of_abs_lt h).neg.congr (fun n => ?_)
  rw [← neg_div, neg_sub, add_comm]


/-- Problem 2(vii). This sequence diverges to positive infinity. -/
theorem tendsto_two_pow_square_div_factorial :
    Tendsto (fun n : ℕ => (2 : ℝ)^(n^2) / (n ! : ℝ)) atTop atTop := by
  have hpow (n : ℕ) : 2 * n ≤ 2^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      cases n with
      | zero => decide
      | succ n =>
        rw [pow_succ]
        omega
  apply tendsto_atTop_mono' atTop ?_
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hfac : (n ! : ℝ) ≤ (n : ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  have h2n : (2 : ℝ) * n ≤ (2 : ℝ)^n := by exact_mod_cast hpow n
  apply (le_div_iff₀ (by positivity)).2
  calc
    (2 : ℝ)^n * (n ! : ℝ) ≤ (2 : ℝ)^n * (n : ℝ)^n :=
      mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = ((2 : ℝ) * n)^n := (mul_pow _ _ _).symm
    _ ≤ ((2 : ℝ)^n)^n := pow_le_pow_left₀ (by positivity) h2n _
    _ = _ := by rw [← pow_mul, pow_two]

/-- Problem 2(ii). Rationalizing gives the limit even when the two shifts are arbitrary reals. -/
theorem tendsto_difference_of_square_root_product (a b : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) - Real.sqrt ((n : ℝ) + a) * Real.sqrt ((n : ℝ) + b))
      atTop (𝓝 (-(a+b)/2)) := by
  have ha := (tendsto_const_div_atTop_nhds_zero_nat a).const_add 1
  have hb := (tendsto_const_div_atTop_nhds_zero_nat b).const_add 1
  rw [add_zero] at ha hb
  have has := (Real.continuous_sqrt.tendsto (1 : ℝ)).comp ha
  have hbs := (Real.continuous_sqrt.tendsto (1 : ℝ)).comp hb
  rw [Real.sqrt_one] at has hbs
  have hd := (has.mul hbs).const_add 1
  simp only [mul_one] at hd
  have hc := (tendsto_const_div_atTop_nhds_zero_nat (a*b)).const_sub (-(a+b))
  rw [sub_zero] at hc
  have ht := hc.div hd (by norm_num : (1 : ℝ)+1 ≠ 0)
  rw [show ((1 : ℝ) + 1) = 2 by norm_num] at ht
  refine ht.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (max (-a) (-b))),
    eventually_ge_atTop 1] with n hbound hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha' : 0 ≤ (n : ℝ) + a := by linarith [le_max_left (-a) (-b)]
  have hb' : 0 ≤ (n : ℝ) + b := by linarith [le_max_right (-a) (-b)]
  have hna : (1 : ℝ) + a/n = ((n : ℝ) + a)/n := by field_simp
  have hnb : (1 : ℝ) + b/n = ((n : ℝ) + b)/n := by field_simp
  have hden' : (1 : ℝ) + Real.sqrt (((n : ℝ) + a)/n) * Real.sqrt (((n : ℝ) + b)/n) ≠ 0 :=
    (by positivity)
  change (-(a+b) - a*b/n) /
    (1 + Real.sqrt (1 + a/n) * Real.sqrt (1 + b/n)) = _
  rw [hna, hnb]
  apply (div_eq_iff hden').2
  rw [Real.sqrt_div ha', Real.sqrt_div hb', div_mul_div_comm,
    ← pow_two (Real.sqrt (n : ℝ)), Real.sq_sqrt hn'.le]
  have hsa := Real.sq_sqrt ha'
  have hsb := Real.sq_sqrt hb'
  field_simp [hn'.ne']
  ring_nf
  simp only [add_comm a (n : ℝ), add_comm b (n : ℝ)]
  rw [hsa, hsb]
  ring

end Spivak.Calculus.Chapter22.Exercises

end

section

open Filter
open scoped Topology

namespace Spivak.Calculus.Chapter22.Exercises

private theorem fourth_power_fourth_root {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

/-- Problem 1(iii), using a fourth-power difference to bound the error. -/
theorem tendsto_difference_of_eighth_and_fourth_roots :
    Tendsto (fun n : ℕ => (((n : ℝ)^2 + 1) ^ (1 / 8 : ℝ)) -
      ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 / 4 : ℝ))).comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ => 1 / (((n : ℝ) ^ (1 / 4 : ℝ)) ^ (3 : ℕ))) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp ht).inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let x := (n : ℝ) ^ (1 / 4 : ℝ)
  let y := ((n : ℝ) + 1) ^ (1 / 4 : ℝ)
  let z := ((n : ℝ)^2 + 1) ^ (1 / 8 : ℝ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hxy : x ≤ y := by dsimp [x, y]; gcongr; linarith
  have hxz : x ≤ z := by
    have he : ((n : ℝ)^ (2 : ℕ)) ^ (1 / 8 : ℝ) = x := by
      dsimp [x]
      rw [← Real.rpow_natCast_mul hp.le]
      norm_num
    rw [← he]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hzy : z ≤ y := by
    have he : (((n : ℝ) + 1)^ (2 : ℕ)) ^ (1 / 8 : ℝ) = y := by
      dsimp [y]
      rw [← Real.rpow_natCast_mul (by positivity)]
      norm_num
    rw [← he]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
  change ‖z - y‖ ≤ 1 / x ^ (3 : ℕ)
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hzy), neg_sub]
  apply (sub_le_sub_left hxz _).trans
  apply (le_div_iff₀ (by positivity)).2
  have hpos : 0 ≤ y * (y - x) * (x^2 + x*y + y^2) := by
    have hy : 0 ≤ y := hx.le.trans hxy
    exact mul_nonneg (mul_nonneg hy (sub_nonneg.mpr hxy)) (by positivity)
  calc
    (y - x) * x ^ 3 ≤ y ^ 4 - x ^ 4 := by
      nlinarith only [hpos, show y^4 - x^4 - (y-x)*x^3 = y*(y-x)*(x^2+x*y+y^2) by ring]
    _ = 1 := by
      change (((n : ℝ) + 1) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) -
        ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 1
      rw [fourth_power_fourth_root (by positivity), fourth_power_fourth_root hp.le]
      ring

/-- Problem 1(ix). The number of distinct prime divisors is bounded by a logarithm. -/
theorem tendsto_distinct_prime_factors_ratio :
    Tendsto (fun n : ℕ => (n.primeFactors.card : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have ht1 := (Real.tendsto_pow_log_div_mul_add_atTop (a := 1) (b := 0) 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) / Real.log 2) atTop (𝓝 0) := by
    simpa using ht1.div_const (Real.log 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < n := by omega
  have hprod : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hpow : 2 ^ n.primeFactors.card ≤ n :=
    hprod.trans (Nat.le_of_dvd hn' (Nat.prod_primeFactors_dvd n))
  have hpow' : (2 : ℝ) ^ n.primeFactors.card ≤ n := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hpow'
  rw [Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn'
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ hlog2).2 hlog) hnReal.le

end Spivak.Calculus.Chapter22.Exercises

end

section

open Filter
open scoped Topology

namespace Spivak.Calculus.Chapter22.Exercises

/-- Problem 3(a). A convergent sequence of integers is eventually constant. -/
theorem integer_sequence_eventually_constant {u : ℕ → ℤ} {l : ℝ}
    (h : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 l)) :
    ∃ c : ℤ, (∀ᶠ n in atTop, u n = c) ∧ l = (c : ℝ) := by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp h.cauchySeq 1 zero_lt_one
  have he : ∀ᶠ n in atTop, u n = u N := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hd := hN n hn
    rw [Real.dist_eq, ← Int.cast_sub, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt,
      Int.abs_lt_one_iff, sub_eq_zero] at hd
    exact hd
  have hu : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (u N : ℝ)) :=
    tendsto_const_nhds.congr' (he.mono fun _ hn => congrArg (fun z : ℤ => (z : ℝ)) hn.symm)
  exact ⟨u N, he, tendsto_nhds_unique h hu⟩

/-- The alternating sequence in Problem 3(b), indexed from zero. -/
def alternatingSigns (n : ℕ) : ℤ := if Even n then 1 else -1

/-- A subsequence of alternating signs converges precisely when its signs are
eventually constant, with the corresponding limit. -/
theorem alternating_subsequence_converges_iff (φ : ℕ → ℕ) (l : ℝ) :
    Tendsto (fun n => (alternatingSigns (φ n) : ℝ)) atTop (𝓝 l) ↔
      (l = 1 ∧ ∀ᶠ n in atTop, Even (φ n)) ∨
      (l = -1 ∧ ∀ᶠ n in atTop, ¬ Even (φ n)) := by
  constructor
  · intro h
    obtain ⟨c, hc, hl⟩ := integer_sequence_eventually_constant h
    obtain ⟨n, hn⟩ := hc.exists
    by_cases he : Even (φ n)
    · have hc₁ : c = 1 := by simpa [alternatingSigns, he] using hn.symm
      left
      refine ⟨by simp [hl, hc₁], hc.mono ?_⟩
      intro k hk
      by_contra hke
      simp [alternatingSigns, hke, hc₁] at hk
    · have hc₁ : c = -1 := by simpa [alternatingSigns, he] using hn.symm
      right
      refine ⟨by simp [hl, hc₁], hc.mono ?_⟩
      intro k hk hke
      simp [alternatingSigns, hke, hc₁] at hk
  · rintro (⟨rfl, he⟩ | ⟨rfl, ho⟩)
    · exact tendsto_const_nhds.congr' (he.mono fun _ h => by simp [alternatingSigns, h])
    · exact tendsto_const_nhds.congr' (ho.mono fun _ h => by simp [alternatingSigns, h])

/-- Both and only the two signs occur as subsequential limits. -/
theorem alternating_subsequential_limits (l : ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => (alternatingSigns (φ n) : ℝ)) atTop (𝓝 l)) ↔ l = 1 ∨ l = -1 := by
  constructor
  · rintro ⟨φ, _, h⟩
    rcases (alternating_subsequence_converges_iff φ l).mp h with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  · rintro (rfl | rfl)
    · refine ⟨fun n => 2 * n, fun _ _ h => by dsimp; omega, ?_⟩
      exact (alternating_subsequence_converges_iff _ _).mpr
        (Or.inl ⟨rfl, Eventually.of_forall even_two_mul⟩)
    · refine ⟨fun n => 2 * n + 1, fun _ _ h => by dsimp; omega, ?_⟩
      exact (alternating_subsequence_converges_iff _ _).mpr
        (Or.inr ⟨rfl, Eventually.of_forall Nat.not_even_two_mul_add_one⟩)

/-- Problem 4(a). A convergent subsequence identifies the limit of a Cauchy sequence. -/
theorem cauchy_tendsto_of_subsequence {u : ℕ → ℝ} {φ : ℕ → ℕ} {l : ℝ}
    (hu : CauchySeq u) (hφ : StrictMono φ) (h : Tendsto (u ∘ φ) atTop (𝓝 l)) :
    Tendsto u atTop (𝓝 l) :=
  tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop h

/-- Problem 4(b). Every subsequence of a convergent sequence has the same limit. -/
theorem tendsto_subsequence {u : ℕ → ℝ} {φ : ℕ → ℕ} {l : ℝ}
    (hu : Tendsto u atTop (𝓝 l)) (hφ : StrictMono φ) :
    Tendsto (u ∘ φ) atTop (𝓝 l) :=
  hu.comp hφ.tendsto_atTop


open scoped Nat Classical

/-- The inner limit in Problem 8 is the indicator of the factorial grid. -/
noncomputable def factorialGridIndicator (x : ℝ) (n : ℕ) : ℝ :=
  if ∃ m : ℤ, (m : ℝ) = (n ! : ℝ) * x then 1 else 0

theorem factorial_cosine_inner_limit (x : ℝ) (n : ℕ) :
    Tendsto (fun k : ℕ => Real.cos ((n ! : ℝ) * Real.pi * x) ^ (2 * k))
      atTop (𝓝 (factorialGridIndicator x n)) := by
  classical
  let y := (n ! : ℝ) * Real.pi * x
  have hiff : |Real.cos y| = 1 ↔ ∃ m : ℤ, (m : ℝ) = (n ! : ℝ) * x := by
    rw [Real.abs_cos_eq_one_iff]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      change (m : ℝ) * Real.pi = (n ! : ℝ) * Real.pi * x at hm
      exact mul_right_cancel₀ Real.pi_ne_zero (by linarith only [hm,
        show (n ! : ℝ) * x * Real.pi = (n ! : ℝ) * Real.pi * x by ring])
    · rintro ⟨m, hm⟩
      exact ⟨m, by dsimp [y]; rw [hm]; ring⟩
  unfold factorialGridIndicator
  split_ifs with h
  · have ha := hiff.mpr h
    have he (k : ℕ) : Real.cos y ^ (2 * k) = 1 := by
      calc
        _ = |Real.cos y ^ (2 * k)| := (abs_of_nonneg ((even_two_mul k).pow_nonneg _)).symm
        _ = 1 := by rw [abs_pow, ha, one_pow]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun k => (he k).symm)
  · have ha : |Real.cos y| < 1 :=
      lt_of_le_of_ne (Real.abs_cos_le_one y) fun h' => h (hiff.mp h')
    have hp : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
      (show StrictMono fun k : ℕ => 2 * k by intro a b hab; dsimp; omega).tendsto_atTop
    exact (tendsto_pow_atTop_nhds_zero_of_abs_lt_one ha).comp hp

/-- Problem 8. The outer limit is the indicator of the rational numbers. -/
theorem factorial_cosine_outer_limit (x : ℝ) :
    Tendsto (factorialGridIndicator x) atTop (𝓝 (if Irrational x then 0 else 1)) := by
  classical
  unfold factorialGridIndicator
  split_ifs with hx
  · apply tendsto_const_nhds.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    rw [if_neg]
    rintro ⟨m, hm⟩
    have hn : (n ! : ℝ) ≠ 0 := by positivity
    apply hx
    refine ⟨(m : ℚ) / (n ! : ℚ), ?_⟩
    push_cast
    exact (div_eq_iff hn).mpr (by linarith only [hm, mul_comm ((n ! : ℝ)) x])
  · have ⟨r, hr⟩ : ∃ r : ℚ, (r : ℝ) = x := by
      simpa [Irrational, Set.mem_range] using hx
    subst x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop r.den] with n hn
    rw [if_pos]
    obtain ⟨d, hd⟩ := Nat.dvd_factorial r.den_pos hn
    refine ⟨(d : ℤ) * r.num, ?_⟩
    rw [Rat.cast_def, hd]
    push_cast
    have hden : (r.den : ℝ) ≠ 0 := by positivity
    field_simp

end Spivak.Calculus.Chapter22.Exercises

end

section

open Filter Set
open scoped Topology

namespace Spivak.Calculus.Chapter22.Exercises

/-- Exercise 5(a): the square-root step increases points of the open interval. -/
theorem nestedRadical_step {a : ℝ} (ha : 0 < a) (ha' : a < 2) :
    a < Real.sqrt (2 * a) ∧ Real.sqrt (2 * a) < 2 := by
  have hn : 0 ≤ 2 * a := by positivity
  have hs := Real.sq_sqrt hn
  have hp := Real.sqrt_nonneg (2 * a)
  constructor <;> by_contra! h
  · have := (sq_le_sq₀ hp ha.le).mpr h
    nlinarith [mul_pos ha (sub_pos.mpr ha')]
  · have := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) hp).mpr h
    nlinarith

/-- The nested radicals in Exercise 5, indexed from zero. -/
noncomputable def nestedRadical : ℕ → ℝ
  | 0 => Real.sqrt 2
  | n + 1 => Real.sqrt (2 * nestedRadical n)

/-- Exercises 5(b,c): the nested radicals converge to 2. -/
theorem nestedRadical_tendsto : Tendsto nestedRadical atTop (𝓝 2) := by
  have hmem (n : ℕ) : 0 < nestedRadical n ∧ nestedRadical n < 2 := by
    induction n with
    | zero =>
      constructor
      · exact Real.sqrt_pos.2 (by norm_num)
      · have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        by_contra! h
        nlinarith [(sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg 2)).mpr h]
    | succ n ih =>
      have h := nestedRadical_step ih.1 ih.2
      exact ⟨ih.1.trans h.1, h.2⟩
  have hm : Monotone nestedRadical := monotone_nat_of_le_succ fun n =>
    (nestedRadical_step (hmem n).1 (hmem n).2).1.le
  have hb : BddAbove (range nestedRadical) := ⟨2, by
    rintro _ ⟨n, rfl⟩
    exact (hmem n).2.le⟩
  let L := ⨆ n, nestedRadical n
  have ht : Tendsto nestedRadical atTop (𝓝 L) := tendsto_atTop_ciSup hm hb
  have hs : Tendsto (fun n => nestedRadical (n + 1)) atTop (𝓝 L) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have hf : Tendsto (fun n => Real.sqrt (2 * nestedRadical n)) atTop
      (𝓝 (Real.sqrt (2 * L))) :=
    (Real.continuous_sqrt.tendsto _).comp (ht.const_mul 2)
  have he : L = Real.sqrt (2 * L) := tendsto_nhds_unique hs hf
  have hp : 0 < L := (hmem 0).1.trans_le (le_ciSup hb 0)
  have hsq : L ^ 2 = 2 * L := by
    calc
      L ^ 2 = Real.sqrt (2 * L) ^ 2 := congrArg (fun x : ℝ => x ^ 2) he
      _ = _ := Real.sq_sqrt (by positivity)
  have hL : L = 2 := by
    have hprod : L * (L - 2) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hp.ne')
  rwa [hL] at ht

/-- The arithmetic–geometric iteration of Exercise 6. -/
noncomputable def agmIterate (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | n + 1 =>
    let p := agmIterate a b n
    (Real.sqrt (p.1 * p.2), (p.1 + p.2) / 2)

private theorem agm_step {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b := by
  have hb := ha.le.trans hab
  have hs := Real.sq_sqrt (mul_nonneg ha.le hb)
  have hp := Real.sqrt_nonneg (a * b)
  have hav : 0 ≤ (a + b) / 2 := by positivity
  refine ⟨?_, ?_, by linarith⟩
  · apply (sq_le_sq₀ ha.le hp).mp
    rw [hs, pow_two]
    exact mul_le_mul_of_nonneg_left hab ha.le
  · apply (sq_le_sq₀ hp hav).mp
    rw [hs]
    nlinarith [sq_nonneg (a - b)]

/-- Both iterations converge to a common positive limit. -/
theorem agmIterate_tendsto {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun n => (agmIterate a b n).1) atTop (𝓝 L) ∧
      Tendsto (fun n => (agmIterate a b n).2) atTop (𝓝 L) := by
  let u := fun n => (agmIterate a b n).1
  let v := fun n => (agmIterate a b n).2
  have hmem (n : ℕ) : 0 < u n ∧ u n ≤ v n := by
    induction n with
    | zero => exact ⟨ha, hab⟩
    | succ n ih =>
      have hs := agm_step ih.1 ih.2
      exact ⟨ih.1.trans_le hs.1, hs.2.1⟩
  have hu : Monotone u := monotone_nat_of_le_succ fun n =>
    (agm_step (hmem n).1 (hmem n).2).1
  have hv : Antitone v := antitone_nat_of_succ_le fun n =>
    (agm_step (hmem n).1 (hmem n).2).2.2
  have huB : BddAbove (range u) := ⟨b, by
    rintro _ ⟨n, rfl⟩
    exact (hmem n).2.trans (hv (Nat.zero_le n))⟩
  have hvB : BddBelow (range v) := ⟨a, by
    rintro _ ⟨n, rfl⟩
    exact (hu (Nat.zero_le n)).trans (hmem n).2⟩
  have huL := tendsto_atTop_ciSup hu huB
  have hvL := tendsto_atTop_ciInf hv hvB
  have hshift : Tendsto (fun n => v (n + 1)) atTop (𝓝 (⨅ n, v n)) :=
    hvL.comp (tendsto_add_atTop_nat 1)
  have hav := (huL.add hvL).div_const 2
  have he : (⨅ n, v n) = ((⨆ n, u n) + (⨅ n, v n)) / 2 :=
    tendsto_nhds_unique hshift hav
  have he' : (⨆ n, u n) = (⨅ n, v n) := by linarith
  refine ⟨⨆ n, u n, ha.trans_le (le_ciSup huB 0), huL, ?_⟩
  rwa [← he'] at hvL

/-- The rational update in Exercise 7(a) is the displayed continued-fraction step. -/
theorem sqrtTwo_fraction_step {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    (m + 2 * n) / (m + n) = 1 + 1 / (1 + m / n) := by
  have hmn : m + n ≠ 0 := by positivity
  have hdiv : 1 + m / n ≠ 0 := by positivity
  field_simp [hn.ne', hmn, hdiv]
  ring

/-- Successive convergents in Exercise 7(b), starting at 1. -/
noncomputable def sqrtTwoConvergent : ℕ → ℝ
  | 0 => 1
  | n + 1 => 1 + 1 / (1 + sqrtTwoConvergent n)

/-- The continued-fraction convergents approach the positive square root of 2. -/
theorem sqrtTwoConvergent_tendsto :
    Tendsto sqrtTwoConvergent atTop (𝓝 (Real.sqrt 2)) := by
  let r := Real.sqrt 2
  have hr2 : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr : 1 ≤ r := by
    apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hr0).mp
    rw [hr2]
    norm_num
  have hmem (n : ℕ) : 1 ≤ sqrtTwoConvergent n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change 1 ≤ 1 + 1 / (1 + sqrtTwoConvergent n)
      have : 0 ≤ 1 / (1 + sqrtTwoConvergent n) := by positivity
      linarith
  have hfix : 1 + 1 / (1 + r) = r := by
    have hden : 1 + r ≠ 0 := by positivity
    field_simp [hden]
    nlinarith
  have hstep (n : ℕ) :
      |sqrtTwoConvergent (n + 1) - r| ≤ |sqrtTwoConvergent n - r| * (1 / 2 : ℝ) := by
    let x := sqrtTwoConvergent n
    change |1 + 1 / (1 + x) - r| ≤ |x - r| * (1 / 2 : ℝ)
    have hx : 1 ≤ x := hmem n
    have hdx : 0 < 1 + x := by linarith
    have hdr : 0 < 1 + r := by linarith
    have he : 1 + 1 / (1 + x) - r = -(x - r) / ((1 + x) * (1 + r)) := by
      conv_lhs => rw [← hfix]
      field_simp [hdx.ne', hdr.ne']
      ring
    rw [he, abs_div, abs_neg, abs_of_pos (mul_pos hdx hdr)]
    have hden : (2 : ℝ) ≤ (1 + x) * (1 + r) := by nlinarith [mul_nonneg (show 0 ≤ x by linarith) hr0]
    calc
      _ ≤ |x - r| / 2 := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden
      _ = _ := by ring
  have hbound (n : ℕ) :
      |sqrtTwoConvergent n - r| ≤ |1 - r| * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp [sqrtTwoConvergent]
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      exact (hstep n).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  have ht : Tendsto (fun n : ℕ => |1 - r| * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul |1 - r|
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq] using squeeze_zero (fun n => abs_nonneg _) hbound ht

/-- Finite truncations of the continued fraction in Exercise 7(c). -/
noncomputable def radicalConvergent (a b : ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 => a + b / (a + radicalConvergent a b n)

/-- Exercise 7(c) with positive leading term and nonnegative numerator. -/
theorem radicalConvergent_tendsto {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Tendsto (radicalConvergent a b) atTop (𝓝 (Real.sqrt (a ^ 2 + b))) := by
  let r := Real.sqrt (a ^ 2 + b)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = a ^ 2 + b := Real.sq_sqrt (by positivity)
  let u := radicalConvergent a b
  have hu (n : ℕ) : a ≤ u n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change a ≤ a + b / (a + u n)
      exact le_add_of_nonneg_right (div_nonneg hb (by linarith))
  let q := (a - r) / (a + r)
  have hq : |q| < 1 := by
    rw [abs_lt]
    exact ⟨(lt_div_iff₀ (by positivity)).2 (by linarith),
      (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  let w := fun n => (u n - r) / (u n + r)
  have hwStep (n : ℕ) : w (n + 1) = q * w n := by
    let x := u n
    have hx : 0 < x := ha.trans_le (hu n)
    have hax : 0 < a + x := by positivity
    have hsub : a + b / (a + x) - r = (a - r) * (x - r) / (a + x) := by
      field_simp [hax.ne']
      linear_combination -hr2
    have hadd : a + b / (a + x) + r = (a + r) * (x + r) / (a + x) := by
      field_simp [hax.ne']
      linear_combination -hr2
    show (a + b / (a + x) - r) / (a + b / (a + x) + r) = q * ((x - r) / (x + r))
    rw [hsub, hadd]
    simp only [q]
    have har : 0 < a + r := by positivity
    have hxr : 0 < x + r := by positivity
    field_simp [hax.ne', har.ne', hxr.ne']
  have hw (n : ℕ) : w n = q ^ n * w 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [hwStep, ih, pow_succ']; ring
  have hwLim : Tendsto w atTop (𝓝 0) := by
    rw [show w = fun n => q ^ n * w 0 from funext hw]
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_iff.mpr hq).mul_const (w 0)
  have hrecover (n : ℕ) : r * (1 + w n) / (1 - w n) = u n := by
    have hun : 0 < u n := ha.trans_le (hu n)
    have hden : 0 < u n + r := by positivity
    have hwden : 1 - w n ≠ 0 := by
      change 1 - (u n - r) / (u n + r) ≠ 0
      rw [sub_ne_zero]
      exact ((div_lt_one hden).mpr (by linarith)).ne'
    rw [div_eq_iff hwden]
    dsimp only [w]
    field_simp [hden.ne']
    ring
  have hplus : Tendsto (fun n => 1 + w n) atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using hwLim.const_add 1
  have hminus : Tendsto (fun n => 1 - w n) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hwLim
  have ht : Tendsto (fun n => r * (1 + w n) / (1 - w n)) atTop (𝓝 (r * 1 / 1)) :=
    (hplus.const_mul r).div hminus one_ne_zero
  simpa only [hrecover, mul_one, div_one] using ht

/-- Numerators and denominators obtained by repeated rational updates in Exercise 7(a). -/
def sqrtTwoNumeratorDenominator : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 =>
      let p := sqrtTwoNumeratorDenominator n
      (p.1 + 2 * p.2, p.1 + p.2)

/-- Exercise 7(a): the rational updates give exactly the continued-fraction convergents. -/
theorem sqrtTwoNumeratorDenominator_ratio (n : ℕ) :
    let p := sqrtTwoNumeratorDenominator n
    (p.1 : ℝ) / (p.2 : ℝ) = sqrtTwoConvergent n := by
  have hpos (n : ℕ) :
      0 < (sqrtTwoNumeratorDenominator n).1 ∧ 0 < (sqrtTwoNumeratorDenominator n).2 := by
    induction n with
    | zero => decide
    | succ n ih =>
      simp only [sqrtTwoNumeratorDenominator]
      omega
  induction n with
  | zero => norm_num [sqrtTwoNumeratorDenominator, sqrtTwoConvergent]
  | succ n ih =>
    simp only [sqrtTwoNumeratorDenominator, sqrtTwoConvergent, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [sqrtTwo_fraction_step (by exact_mod_cast (hpos n).1) (by exact_mod_cast (hpos n).2), ih]

end Spivak.Calculus.Chapter22.Exercises

end

section

open Filter Set
open scoped Topology Interval BigOperators

namespace Spivak.Calculus.Chapter22.Exercises

/-- Right-endpoint sums for the uniform subdivision into `n` intervals. -/
noncomputable def uniformRightSum (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, ((b - a) / n) * f (a + ((b - a) / n) * (j + 1 : ℕ))

private theorem uniformRightSum_error {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hm : MonotoneOn f (Icc a b))
    {n : ℕ} (hn : 0 < n) :
    0 ≤ uniformRightSum f a b n - (∫ x in a..b, f x) ∧
    uniformRightSum f a b n - (∫ x in a..b, f x) ≤
      ((b - a) / n) * (f b - f a) := by
  let d : ℝ := (b - a) / n
  let t (j : ℕ) : ℝ := a + d * j
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have ht : Monotone t := by
    intro i j hij
    dsimp [t]
    gcongr
  have ht0 : t 0 = a := by simp [t]
  have htn : t n = b := by
    dsimp [t, d]
    rw [div_mul_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
    ring
  have hstep (j : ℕ) : t (j + 1) - t j = d := by
    simp [t, Nat.cast_add]
    ring
  have hmem {j : ℕ} (hj : j ≤ n) : t j ∈ Icc a b :=
    ⟨ht0 ▸ ht (Nat.zero_le j), htn ▸ ht hj⟩
  have hinter {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
      IntervalIntegrable f MeasureTheory.volume (t i) (t j) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (ht hij)]
    exact hc.mono (Icc_subset_Icc (hmem (hij.trans hj)).1 (hmem hj).2)
  let I (j : ℕ) := ∫ x in t j..t (j + 1), f x
  have hsplit (k : ℕ) (hk : k ≤ n) :
      ∑ j ∈ Finset.range k, I j = ∫ x in t 0..t k, f x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
      change (∫ x in t 0..t k, f x) + (∫ x in t k..t (k + 1), f x) = _
      exact intervalIntegral.integral_add_adjacent_intervals
        (hinter (Nat.zero_le k) (Nat.le_of_succ_le hk))
        (hinter (Nat.le_succ k) hk)
  have hwhole : ∑ j ∈ Finset.range n, I j = ∫ x in a..b, f x := by
    rw [hsplit n le_rfl, ht0, htn]
  have hsandwich {j : ℕ} (hj : j ∈ Finset.range n) :
      d * f (t j) ≤ I j ∧ I j ≤ d * f (t (j + 1)) := by
    have hjn := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have hi := hinter (Nat.le_succ j) hjn
    have hinterval := ht (Nat.le_succ j)
    have hsub := Icc_subset_Icc (hmem (Nat.le_of_succ_le hjn)).1 (hmem hjn).2
    have h₁ := intervalIntegral.integral_mono_on hinterval intervalIntegrable_const hi
        (fun x hx => hm (hmem (Nat.le_of_succ_le hjn)) (hsub hx) hx.1)
    have h₂ := intervalIntegral.integral_mono_on hinterval hi intervalIntegrable_const
        (fun x hx => hm (hsub hx) (hmem hjn) hx.2)
    refine ⟨?_, ?_⟩
    · simpa only [intervalIntegral.integral_const, smul_eq_mul, hstep] using h₁
    · simpa only [intervalIntegral.integral_const, smul_eq_mul, hstep] using h₂
  have hlow := Finset.sum_le_sum (fun j hj => (hsandwich hj).1)
  have hupp := Finset.sum_le_sum (fun j hj => (hsandwich hj).2)
  change (∑ j ∈ Finset.range n, d * f (t j)) ≤ (∑ j ∈ Finset.range n, I j) at hlow
  change (∑ j ∈ Finset.range n, I j) ≤ (∑ j ∈ Finset.range n, d * f (t (j + 1))) at hupp
  have htel :
      (∑ j ∈ Finset.range n, d * f (t (j + 1))) -
        (∑ j ∈ Finset.range n, d * f (t j)) = d * (f b - f a) := by
    let g (j : ℕ) := d * f (t j)
    change (∑ j ∈ Finset.range n, g (j + 1)) - (∑ j ∈ Finset.range n, g j) = _
    have h := (Finset.sum_range_succ' g n).symm.trans (Finset.sum_range_succ g n)
    change _ + d * f (t 0) = _ + d * f (t n) at h
    rw [ht0, htn] at h
    linarith
  rw [hwhole] at hlow hupp
  change 0 ≤ (∑ j ∈ Finset.range n, d * f (t (j + 1))) - _ ∧
    (∑ j ∈ Finset.range n, d * f (t (j + 1))) - _ ≤ _
  exact ⟨sub_nonneg.mpr hupp, by linarith⟩

/-- The upper and lower uniform sums differ by at most the mesh times the
endpoint variation. In particular the right sums converge to the integral. -/
theorem tendsto_uniformRightSum_of_monotone {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) (hm : MonotoneOn f (Icc a b)) :
    Tendsto (uniformRightSum f a b) atTop (𝓝 (∫ x in a..b, f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmesh : Tendsto (fun n : ℕ => ((b - a) / n) * (f b - f a)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_const_div_atTop_nhds_zero_nat (b - a)).mul_const (f b - f a)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmesh.eventually (eventually_lt_nhds hε))
  refine ⟨max N 1, fun n hn => ?_⟩
  have hh := uniformRightSum_error hab hc hm (lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_right N 1).trans hn))
  rw [Real.dist_eq, abs_of_nonneg hh.1]
  exact hh.2.trans_lt (hN n ((le_max_left N 1).trans hn))

/-- The same convergence statement applies to right-endpoint sums for decreasing functions. -/
theorem tendsto_uniformRightSum_of_antitone {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) (hm : AntitoneOn f (Icc a b)) :
    Tendsto (uniformRightSum f a b) atTop (𝓝 (∫ x in a..b, f x)) := by
  have hn : MonotoneOn (fun x => -f x) (Icc a b) := fun _ hx _ hy hxy =>
    neg_le_neg (hm hx hy hxy)
  have h := (tendsto_uniformRightSum_of_monotone hab hc.neg hn).neg
  simpa only [uniformRightSum, mul_neg, Finset.sum_neg_distrib, intervalIntegral.integral_neg,
    neg_neg] using h


private theorem tendsto_exp_rightSum (b : ℝ) (hb : 0 ≤ b) :
    Tendsto (uniformRightSum Real.exp 0 b) atTop (𝓝 (Real.exp b - 1)) := by
  simpa only [integral_exp, Real.exp_zero] using
    tendsto_uniformRightSum_of_monotone hb Real.continuous_exp.continuousOn
      (Real.exp_monotone.monotoneOn _)

/-- Exercise 9(i). The positive roots in the book are written as `exp ((j+1)/n)`. -/
theorem exponential_mean_limit :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, Real.exp ((j + 1 : ℕ) / (n : ℝ))) / n)
      atTop (𝓝 (Real.exp 1 - 1)) := by
  have h := tendsto_exp_rightSum 1 zero_le_one
  apply h.congr
  intro n
  rw [uniformRightSum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp [div_eq_inv_mul]

/-- Exercise 9(ii). There are `2*n` summands and the denominator is `n`. -/
theorem exponential_double_mean_limit :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range (2 * n),
      Real.exp ((j + 1 : ℕ) / (n : ℝ))) / n) atTop (𝓝 (Real.exp 2 - 1)) := by
  have ht : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2 * n; omega : ∀ n : ℕ, id n ≤ 2 * n) tendsto_id
  have h := (tendsto_exp_rightSum 2 (by norm_num)).comp ht
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [Function.comp_apply, uniformRightSum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have hd : (2 - 0 : ℝ) / ((2 * n : ℕ) : ℝ) = 1 / (n : ℝ) := by
    push_cast
    field_simp [show (n : ℝ) ≠ 0 by positivity]
    norm_num
  rw [hd]
  simp [div_eq_inv_mul]

private theorem tendsto_uniform_reciprocal :
    Tendsto (uniformRightSum (fun x => 1 / x) 1 2) atTop (𝓝 (Real.log 2)) := by
  have hc : ContinuousOn (fun x : ℝ => 1 / x) (Icc 1 2) :=
    continuousOn_const.div continuousOn_id (fun _ hx => by linarith [hx.1])
  have hm : AntitoneOn (fun x : ℝ => 1 / x) (Icc 1 2) := fun _ hx _ _ hxy =>
    one_div_le_one_div_of_le (by linarith [hx.1]) hxy
  simpa only [integral_one_div_of_pos (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 2), div_one] using
    tendsto_uniformRightSum_of_antitone (by norm_num) hc hm

/-- Exercise 9(iii), the tail of the harmonic sum over `n+1, ..., 2*n`. -/
theorem harmonic_block_limit :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, 1 / (n + (j + 1 : ℕ) : ℝ))
      atTop (𝓝 (Real.log 2)) := by
  apply tendsto_uniform_reciprocal.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [uniformRightSum]
  apply Finset.sum_congr rfl
  intro j _
  have hp : (0 : ℝ) < n := by positivity
  have hq : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  have hs : (0 : ℝ) < 1 + (1 / (n : ℝ)) * (j + 1 : ℕ) := by positivity
  norm_num
  field_simp [hp.ne', hs.ne', (add_pos hp hq).ne']

private theorem tendsto_uniform_inverse_square :
    Tendsto (uniformRightSum (fun x => 1 / x ^ 2) 1 2) atTop (𝓝 (1 / 2)) := by
  have hc : ContinuousOn (fun x : ℝ => 1 / x ^ 2) (Icc 1 2) :=
    continuousOn_const.div (continuousOn_id.pow _) (fun _ hx => pow_ne_zero _ (by linarith [hx.1]))
  have hm : AntitoneOn (fun x : ℝ => 1 / x ^ 2) (Icc 1 2) := by
    intro x hx y _ hxy
    apply one_div_le_one_div_of_le (sq_pos_of_pos (by linarith [hx.1]))
    exact pow_le_pow_left₀ (by linarith [hx.1]) hxy _
  have hi : (∫ x in (1 : ℝ)..2, 1 / x ^ 2) = (1 / 2 : ℝ) := by
    have hz : (0 : ℝ) ∉ [[1, 2]] := by norm_num [uIcc_of_le]
    have hh := integral_zpow (a := (1 : ℝ)) (b := 2) (n := -2) (Or.inr ⟨by norm_num, hz⟩)
    have he (x : ℝ) : 1 / x ^ 2 = x ^ (-2 : ℤ) := by
      rw [show (-2 : ℤ) = -(↑(2 : ℕ)) by norm_num, zpow_neg, zpow_natCast, one_div]
    simp_rw [he]
    rw [hh]
    norm_num
  rw [← hi]
  exact tendsto_uniformRightSum_of_antitone (by norm_num) hc hm

/-- Exercise 9(v), the scaled inverse-square block. -/
theorem inverse_square_block_scaled_limit :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, (n : ℝ) / ((n : ℝ) + (j + 1 : ℕ)) ^ 2)
      atTop (𝓝 (1 / 2)) := by
  apply tendsto_uniform_inverse_square.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [uniformRightSum]
  apply Finset.sum_congr rfl
  intro j _
  have hp : (0 : ℝ) < n := by positivity
  have hq : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  have hs : (0 : ℝ) < 1 + (1 / (n : ℝ)) * (j + 1 : ℕ) := by positivity
  norm_num
  field_simp [hp.ne', hs.ne', (add_pos hp hq).ne']

/-- Exercise 9(iv), the unscaled inverse-square block begins at `n`. -/
theorem inverse_square_block_limit :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), 1 / ((n : ℝ) + j) ^ 2)
      atTop (𝓝 0) := by
  have h₀ := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have hh := (h₀.pow 2).add (h₀.mul inverse_square_block_scaled_limit)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [Finset.sum_range_succ', Finset.mul_sum, Nat.cast_zero, add_zero,
    add_comm (∑ j ∈ Finset.range n, 1 / ((n : ℝ) + (j + 1 : ℕ)) ^ 2)]
  rw [div_pow, one_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hp : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- Exercise 9(vi), the arctangent sum at one. -/
theorem arctangent_sum_limit :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
      (n : ℝ) / ((n : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 (Real.pi / 4)) := by
  let f (x : ℝ) := 1 / (1 + x ^ 2)
  have hc : Continuous f := continuous_const.div
    (continuous_const.add (continuous_id.pow _)) (fun _ => by positivity)
  have hm : AntitoneOn f (Icc 0 1) := by
    intro x hx y _ hxy
    apply one_div_le_one_div_of_le (show 0 < 1 + x ^ 2 by positivity)
    exact add_le_add_right (pow_le_pow_left₀ hx.1 hxy _) _
  have h := tendsto_uniformRightSum_of_antitone zero_le_one hc.continuousOn hm
  change Tendsto (uniformRightSum f 0 1) atTop (𝓝 (∫ x in (0 : ℝ)..1, 1 / (1 + x ^ 2))) at h
  rw [integral_one_div_one_add_sq, Real.arctan_zero, sub_zero, Real.arctan_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [uniformRightSum]
  apply Finset.sum_congr rfl
  intro j _
  have hp : (n : ℝ) ≠ 0 := by positivity
  have hs : (0 : ℝ) < (n : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2 := by positivity
  simp only [sub_zero, zero_add, f]
  field_simp [hp, hs.ne']

private theorem exp_div_eq_root (n k : ℕ) :
    Real.exp ((k : ℝ) / n) = (Real.exp 1 ^ k) ^ (1 / (n : ℝ)) := by
  rw [← Real.exp_nat_mul, mul_one, ← Real.exp_mul, mul_one_div]

/-- Exercise 9(i) in the original positive-root notation. -/
theorem exponential_roots_mean_limit :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n,
      (Real.exp 1 ^ (j + 1)) ^ (1 / (n : ℝ))) / n) atTop (𝓝 (Real.exp 1 - 1)) := by
  simpa only [exp_div_eq_root] using exponential_mean_limit

/-- Exercise 9(ii) in the original positive-root notation. -/
theorem exponential_roots_double_mean_limit :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range (2 * n),
      (Real.exp 1 ^ (j + 1)) ^ (1 / (n : ℝ))) / n) atTop (𝓝 (Real.exp 2 - 1)) := by
  simpa only [exp_div_eq_root] using exponential_double_mean_limit

end Spivak.Calculus.Chapter22.Exercises

end

section

open Filter Set
open scoped Topology BigOperators

namespace Spivak.Calculus.Chapter22.Exercises

/-- Problem 1(x): normalized sums of natural powers on the unit interval. -/
theorem normalized_power_sum_limit (p : ℕ) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ p) /
      (n : ℝ) ^ (p + 1)) atTop (𝓝 (1 / ((p : ℝ) + 1))) := by
  have ht := tendsto_uniformRightSum_of_monotone (f := fun x : ℝ => x ^ p)
    (a := 0) (b := 1) (by norm_num) (by fun_prop)
    (fun x hx y _ hxy => pow_le_pow_left₀ hx.1 hxy _)
  rw [integral_pow] at ht
  simp only [zero_pow (Nat.succ_ne_zero p), one_pow, sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [uniformRightSum, sub_zero, zero_add, mul_comm (1 / (n : ℝ))]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_succ, mul_pow]
  simp only [div_eq_mul_inv, one_mul, inv_pow, mul_inv_rev]
  ring

end Spivak.Calculus.Chapter22.Exercises

end

section

open Filter Set Function
open scoped Topology BigOperators NNReal

namespace Spivak.Calculus.Chapter22.Exercises

/-- Problem 11(a): the range of a convergent real sequence is bounded. -/
theorem convergent_sequence_bounded {a : ℕ → ℝ} {l : ℝ}
    (h : Tendsto a atTop (𝓝 l)) : Bornology.IsBounded (range a) :=
  Metric.isBounded_range_of_tendsto a h

/-- Problem 11(b): a positive sequence tending to zero attains its maximum. -/
theorem exists_maximum_of_positive_tendsto_zero {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (h : Tendsto a atTop (𝓝 0)) :
    ∃ n, ∀ j, a j ≤ a n := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually (eventually_lt_nhds (ha 0)))
  have hmem : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
  obtain ⟨n, hn, hnmax⟩ := Finset.exists_max_image (Finset.range (N + 1)) a ⟨0, hmem⟩
  refine ⟨n, fun j => ?_⟩
  by_cases hj : j ∈ Finset.range (N + 1)
  · exact hnmax j hj
  · have hNj : N + 1 ≤ j := by simpa [Finset.mem_range, not_lt] using hj
    exact (hN j (Nat.le_of_succ_le hNj)).le.trans (hnmax 0 hmem)

/-- Problem 12(a): two bounds on the increment of the logarithm. -/
theorem log_increment_bounds (x : ℝ) (hx : 0 < x) :
    1 / (x + 1) < Real.log (x + 1) - Real.log x ∧
      Real.log (x + 1) - Real.log x < 1 / x := by
  have h₁ := Real.log_lt_sub_one_of_pos (div_pos hx (by positivity : 0 < x + 1))
    (by intro h; have := (div_eq_iff (by positivity : x + 1 ≠ 0)).mp h; linarith)
  have h₂ := Real.log_lt_sub_one_of_pos (div_pos (by positivity : 0 < x + 1) hx)
    (by intro h; have := (div_eq_iff hx.ne').mp h; linarith)
  rw [Real.log_div hx.ne' (by positivity)] at h₁
  rw [Real.log_div (by positivity) hx.ne'] at h₂
  constructor
  · linarith [show x / (x + 1) - 1 = -(1 / (x + 1)) by field_simp; ring]
  · linarith [show (x + 1) / x - 1 = 1 / x by field_simp; ring]

/-- Problem 12(b): the harmonic-logarithm sequence decreases, starting at index one. -/
theorem harmonic_sub_log_strictAnti : StrictAnti
    (fun n : ℕ => (harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)) := by
  intro m n hmn
  have h := Real.strictAnti_eulerMascheroniSeq' (Nat.succ_lt_succ hmn)
  simpa [Real.eulerMascheroniSeq'] using h

/-- A lower bound for the harmonic-logarithm sequence in Problem 12(b). -/
theorem harmonic_sub_log_nonneg (n : ℕ) :
    0 ≤ (harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniSeq' 0 (n + 1)
  simpa [Real.eulerMascheroniSeq_zero, Real.eulerMascheroniSeq'] using h.le

/-- The unshifted harmonic-logarithm sequence tends to Euler's constant. -/
theorem harmonic_sub_log_limit : Tendsto
    (fun n : ℕ => (harmonic n : ℝ) - Real.log n) atTop (𝓝 Real.eulerMascheroniConstant) :=
  Real.tendsto_harmonic_sub_log

/-- Problem 16: taking arithmetic means preserves a limit. -/
theorem cesaro_limit {a : ℕ → ℝ} {l : ℝ} (h : Tendsto a atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, a k) / (n : ℝ)) atTop (𝓝 l) := by
  simpa only [div_eq_mul_inv, mul_comm] using h.cesaro

/-- Problem 19(a): a limit of terms in the closed unit interval stays in the interval. -/
theorem limit_mem_closed_unit_interval {a : ℕ → ℝ} {l : ℝ}
    (h : Tendsto a atTop (𝓝 l)) (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) : l ∈ Icc 0 1 :=
  isClosed_Icc.mem_of_tendsto h (Eventually.of_forall ha)

/-- Problem 19(b): the open unit interval need not contain the limit. -/
theorem exists_open_unit_sequence_with_limit_zero :
    ∃ a : ℕ → ℝ, (∀ n, a n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto a atTop (𝓝 0) := by
  refine ⟨fun n => 1 / ((n : ℝ) + 2), fun n => ⟨by positivity, ?_⟩, ?_⟩
  · exact (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

/-- Problem 20: the limit of an orbit of a continuous map is a fixed point. -/
theorem fixed_point_of_iterate_tendsto {f : ℝ → ℝ} {x l : ℝ}
    (hf : ContinuousAt f l) (h : Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝 l)) : f l = l := by
  apply tendsto_nhds_unique (hf.tendsto.comp h)
  simpa only [Function.comp_def, iterate_succ_apply'] using h.comp (tendsto_add_atTop_nat 1)

/-- Problem 21(a): iterates of a monotone continuous self-map of the
closed unit interval converge to a fixed point. -/
theorem monotone_interval_iterates_converge {f : ℝ → ℝ} {x : ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hm : MonotoneOn f (Icc (0 : ℝ) 1))
    (hs : MapsTo f (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ l ∈ Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝 l) ∧ f l = l := by
  let a : ℕ → ℝ := fun n => f^[n] x
  have ha (n : ℕ) : a (n + 1) = f (a n) := iterate_succ_apply' f n x
  have ha_mem (n : ℕ) : a n ∈ Icc (0 : ℝ) 1 := (hs.iterate n) hx
  have hlim : ∃ l, Tendsto a atTop (𝓝 l) := by
    rcases le_total x (f x) with h | h
    · have hm' : Monotone a := monotone_nat_of_le_succ fun n => by
        induction n with
        | zero => exact h
        | succ n ih => simpa only [ha (n + 1), ha n] using hm (ha_mem n) (ha_mem (n + 1)) ih
      have hb : BddAbove (range a) := ⟨1, fun _ ⟨n, hn⟩ => hn ▸ (ha_mem n).2⟩
      exact ⟨_, tendsto_atTop_ciSup hm' hb⟩
    · have hm' : Antitone a := antitone_nat_of_succ_le fun n => by
        induction n with
        | zero => exact h
        | succ n ih => simpa only [ha (n + 1), ha n] using hm (ha_mem (n + 1)) (ha_mem n) ih
      have hb : BddBelow (range a) := ⟨0, fun _ ⟨n, hn⟩ => hn ▸ (ha_mem n).1⟩
      exact ⟨_, tendsto_atTop_ciInf hm' hb⟩
  obtain ⟨l, hl⟩ := hlim
  have hl_mem := limit_mem_closed_unit_interval hl ha_mem
  have hl_within : Tendsto a atTop (𝓝[Icc (0 : ℝ) 1] l) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hl (Eventually.of_forall ha_mem)
  refine ⟨l, hl_mem, hl, tendsto_nhds_unique ((hf l hl_mem).tendsto.comp hl_within) ?_⟩
  simpa only [Function.comp_def, ha] using hl.comp (tendsto_add_atTop_nat 1)

/-- Problem 22(c): geometric control of successive differences gives a Cauchy sequence. -/
theorem cauchy_of_geometric_increments {a : ℕ → ℝ} {c : ℝ} (hc : c < 1)
    (h : ∀ n, |a n - a (n + 1)| ≤ c ^ n) : CauchySeq a :=
  cauchySeq_of_le_geometric c 1 hc (by simpa [Real.dist_eq, abs_sub_comm] using h)

/-- Problem 23: a real contraction is continuous and its iterates converge to
its unique fixed point. -/
theorem contraction_converges_to_unique_fixed_point {f : ℝ → ℝ} {c : ℝ≥0}
    (hc : c < 1) (h : ∀ x y, |f x - f y| ≤ (c : ℝ) * |x - y|) :
    Continuous f ∧ ∃ l, f l = l ∧ (∀ x, f x = x → x = l) ∧
      ∀ x, Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝 l) := by
  have hf : ContractingWith c f := ⟨hc, LipschitzWith.of_dist_le_mul (by simpa [Real.dist_eq] using h)⟩
  exact ⟨hf.2.continuous, hf.fixedPoint, hf.fixedPoint_isFixedPt,
    fun _ hx => hf.fixedPoint_unique hx, hf.tendsto_iterate_fixedPoint⟩

/-- Problem 21(b): commuting continuous self-maps of the unit interval
have a common fixed point if one of them is monotone. -/
theorem common_fixed_point_of_commuting_interval_maps {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hm : MonotoneOn f (Icc (0 : ℝ) 1))
    (hfs : MapsTo f (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1))
    (hgs : MapsTo g (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1))
    (hfg : ∀ x ∈ Icc (0 : ℝ) 1, f (g x) = g (f x)) :
    ∃ l ∈ Icc (0 : ℝ) 1, f l = l ∧ g l = l := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hmid : (0 : ℝ) ∈ Icc (0 - g 0) (1 - g 1) :=
    ⟨sub_nonpos.mpr (hgs h0).1, sub_nonneg.mpr (hgs h1).2⟩
  obtain ⟨x, hx, hex⟩ :=
    intermediate_value_Icc zero_le_one (continuousOn_id.sub hg) hmid
  have hgx : g x = x := (sub_eq_zero.mp hex).symm
  obtain ⟨l, hl, hc, hfl⟩ := monotone_interval_iterates_converge hf hm hfs hx
  have hmem (n : ℕ) : f^[n] x ∈ Icc (0 : ℝ) 1 := (hfs.iterate n) hx
  have hfix (n : ℕ) : g (f^[n] x) = f^[n] x := by
    induction n with
    | zero => exact hgx
    | succ n ih => rw [iterate_succ_apply', ← hfg _ (hmem n), ih]
  have hc' : Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝[Icc (0 : ℝ) 1] l) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hc (Eventually.of_forall hmem)
  refine ⟨l, hl, hfl, tendsto_nhds_unique ((hg l hl).tendsto.comp hc') ?_⟩
  simpa only [Function.comp_def, hfix] using hc

/-- Problem 22(a): a finite geometric sum with lower index `m` and upper index `n`. -/
theorem geometric_sum_segment (c : ℝ) (hc : c ≠ 1) {m n : ℕ} (hmn : m ≤ n + 1) :
    (∑ k ∈ Finset.Ico m (n + 1), c ^ k) = (c ^ m - c ^ (n + 1)) / (1 - c) :=
  geom_sum_Ico' hc hmn

/-- Problem 24(b): a uniform derivative bound below one yields a fixed point. -/
theorem fixed_point_of_derivative_bound {f : ℝ → ℝ} {c : ℝ≥0}
    (hd : Differentiable ℝ f) (hc : c < 1) (hb : ∀ x, |deriv f x| ≤ (c : ℝ)) :
    ∃ l, f l = l := by
  have hb' (x y : ℝ) : |f x - f y| ≤ (c : ℝ) * |x - y| := by
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z _ => hd z) (fun z _ => by simpa only [Real.norm_eq_abs] using hb z)
        (mem_univ y) (mem_univ x)
  obtain ⟨_, l, hl, _, _⟩ := contraction_converges_to_unique_fixed_point hc hb'
  exact ⟨l, hl⟩

/-- Problem 24(c): the derivative bound one permits a translation without fixed points. -/
theorem derivative_bound_one_without_fixed_point :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ (∀ x, |deriv f x| ≤ 1) ∧ ∀ x, f x ≠ x := by
  refine ⟨fun x => x + 1, differentiable_id.add (differentiable_const 1), fun x => ?_, fun x h => ?_⟩
  · simp
  · linarith


/-- Problem 14(a): the zero of the tangent line at a point with nonzero derivative. -/
theorem tangent_intercept {f : ℝ → ℝ} {x₀ x₁ : ℝ} (hd : deriv f x₀ ≠ 0) :
    f x₀ + deriv f x₀ * (x₁ - x₀) = 0 ↔ x₁ = x₀ - f x₀ / deriv f x₀ := by
  constructor
  · intro h
    have heq : x₀ - x₁ = f x₀ / deriv f x₀ := by
      apply (eq_div_iff hd).mpr
      linarith [show (x₀ - x₁) * deriv f x₀ = -(deriv f x₀ * (x₁ - x₀)) by ring]
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- Problem 14(e): the Newton step for a square root is an arithmetic mean. -/
theorem newton_step_square_root (A x : ℝ) (hx : x ≠ 0) :
    x - (x ^ 2 - A) / deriv (fun y : ℝ => y ^ 2 - A) x = (x + A / x) / 2 := by
  rw [show deriv (fun y : ℝ => y ^ 2 - A) x = 2 * x by simp]
  field_simp
  ring

/-- Problem 22(b): the geometric sums over segments tend to zero as both endpoints
tend to infinity. The segment is empty when its lower endpoint exceeds its upper endpoint. -/
theorem geometric_segment_tends_to_zero {c : ℝ} (hc : |c| < 1) :
    Tendsto (fun mn : ℕ × ℕ => ∑ k ∈ Finset.Ico mn.1 (mn.2 + 1), c ^ k)
      (atTop ×ˢ atTop) (𝓝 0) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hc
  have hp₁ := hp.comp (tendsto_fst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) (atTop ×ˢ atTop) atTop)
  have hp₂ := hp.comp ((tendsto_add_atTop_nat 1).comp
    (tendsto_snd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) (atTop ×ˢ atTop) atTop))
  have ht : Tendsto (fun mn : ℕ × ℕ => (c ^ mn.1 - c ^ (mn.2 + 1)) / (1 - c))
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa [Function.comp_def] using (hp₁.sub hp₂).div_const (1 - c)
  have hc' : c ≠ 1 := by rintro rfl; norm_num at hc
  have heq (mn : ℕ × ℕ) :
      (∑ k ∈ Finset.Ico mn.1 (mn.2 + 1), c ^ k) =
        if mn.1 ≤ mn.2 + 1 then (c ^ mn.1 - c ^ (mn.2 + 1)) / (1 - c) else 0 := by
    split
    · exact geometric_sum_segment c hc' ‹_›
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
  simpa only [heq] using
    ((ht.mono_left inf_le_left).if (p := fun mn : ℕ × ℕ => mn.1 ≤ mn.2 + 1) tendsto_const_nhds)

/-- Problem 24(a): if the derivative has absolute value strictly less than one at
every point, there cannot be two distinct fixed points. -/
theorem fixed_points_equal_of_derivative_lt_one {f : ℝ → ℝ}
    (hd : Differentiable ℝ f) (hb : ∀ x, |deriv f x| < 1)
    {x y : ℝ} (hx : f x = x) (hy : f y = y) : x = y := by
  have aux {a b : ℝ} (hab : a < b) (ha : f a = a) (hb' : f b = b) : False := by
    obtain ⟨z, _, hz⟩ := exists_deriv_eq_slope f hab hd.continuous.continuousOn hd.differentiableOn
    rw [ha, hb', div_self (sub_ne_zero.mpr hab.ne')] at hz
    have h := hb z
    rw [hz, abs_one] at h
    exact (lt_irrefl (1 : ℝ)) h
  rcases lt_trichotomy x y with h | h | h
  · exact (aux h hx hy).elim
  · exact h
  · exact (aux h hy hx).elim


/-- Problem 14(b): for an increasing function with increasing positive derivative
to the right of a root, one Newton step stays between the root and the current point. -/
theorem newton_step_bounds {f : ℝ → ℝ} {c x : ℝ}
    (hd : Differentiable ℝ f) (hc : f c = 0)
    (hp : ∀ y ∈ Ici c, 0 < deriv f y)
    (hm : MonotoneOn (deriv f) (Ici c)) (hx : c ≤ x) :
    c ≤ x - f x / deriv f x ∧ x - f x / deriv f x ≤ x := by
  rcases hx.eq_or_lt with rfl | hlt
  · simp [hc]
  obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope f hlt hd.continuous.continuousOn hd.differentiableOn
  have hzx : z ≤ x := hz.2.le
  have hzmem : z ∈ Ici c := hz.1.le
  have hfx : f x = deriv f z * (x - c) := by
    rw [hc, sub_zero] at he
    exact ((eq_div_iff (sub_pos.mpr hlt).ne').mp he).symm
  constructor
  · have hle : f x / deriv f x ≤ x - c := by
      apply (div_le_iff₀ (hp x hx)).mpr
      rw [hfx, mul_comm (x - c)]
      exact mul_le_mul_of_nonneg_right (hm hzmem hx hzx) (sub_nonneg.mpr hx)
    linarith
  · have hnonneg : 0 ≤ f x / deriv f x := by
      rw [hfx]
      exact div_nonneg (mul_nonneg (hp z hzmem).le (sub_nonneg.mpr hx)) (hp x hx).le
    linarith

/-- Problem 14(b), iterated form: the Newton sequence is decreasing and stays above the root. -/
theorem newton_iterates_bounded_antitone {f : ℝ → ℝ} {c x : ℝ}
    (hd : Differentiable ℝ f) (hc : f c = 0)
    (hp : ∀ y ∈ Ici c, 0 < deriv f y)
    (hm : MonotoneOn (deriv f) (Ici c)) (hx : c ≤ x) :
    (∀ n : ℕ, c ≤ (fun y => y - f y / deriv f y)^[n] x) ∧
      Antitone (fun n : ℕ => (fun y => y - f y / deriv f y)^[n] x) := by
  let step := fun y => y - f y / deriv f y
  have hb (n : ℕ) : c ≤ step^[n] x := by
    induction n with
    | zero => exact hx
    | succ n ih =>
        rw [iterate_succ_apply']
        exact (newton_step_bounds hd hc hp hm ih).1
  exact ⟨hb, antitone_nat_of_succ_le fun n => by
    rw [iterate_succ_apply']
    exact (newton_step_bounds hd hc hp hm (hb n)).2⟩


/-- Under a continuous positive derivative and the monotonicity hypotheses of
Problem 14(b), the Newton orbit converges to the given root. -/
theorem newton_iterates_tendsto_root {f : ℝ → ℝ} {c x : ℝ}
    (hd : Differentiable ℝ f) (hcd : Continuous (deriv f)) (hc : f c = 0)
    (hp : ∀ y ∈ Ici c, 0 < deriv f y)
    (hm : MonotoneOn (deriv f) (Ici c)) (hx : c ≤ x) :
    Tendsto (fun n : ℕ => (fun y => y - f y / deriv f y)^[n] x) atTop (𝓝 c) := by
  let step := fun y => y - f y / deriv f y
  let a := fun n : ℕ => step^[n] x
  obtain ⟨hab, ham⟩ := newton_iterates_bounded_antitone hd hc hp hm hx
  have hb : BddBelow (range a) := ⟨c, fun _ ⟨n, hn⟩ => hn ▸ hab n⟩
  let l := ⨅ n, a n
  have hl : Tendsto a atTop (𝓝 l) := tendsto_atTop_ciInf ham hb
  have hcl : c ≤ l := isClosed_Ici.mem_of_tendsto hl (Eventually.of_forall hab)
  have hdpos := hp l hcl
  have hstep : ContinuousAt step l :=
    continuousAt_id.sub (hd.continuous.continuousAt.div hcd.continuousAt hdpos.ne')
  have hfix := fixed_point_of_iterate_tendsto hstep hl
  have hval : f l = 0 := by
    change l - f l / deriv f l = l at hfix
    have hdiv : f l / deriv f l = 0 := by linarith
    exact (div_eq_zero_iff.mp hdiv).resolve_right hdpos.ne'
  have heq : l = c := by
    rcases hcl.eq_or_lt with he | hlt
    · exact he.symm
    · obtain ⟨z, hz, hze⟩ := exists_deriv_eq_slope f hlt hd.continuous.continuousOn hd.differentiableOn
      have hzpos := hp z (show z ∈ Ici c from hz.1.le)
      rw [hval, hc, sub_self, zero_div] at hze
      linarith
  simpa only [heq] using hl

end Spivak.Calculus.Chapter22.Exercises

end

section

open Filter Set
open scoped Topology

namespace Spivak.Calculus.Chapter22.Exercises

/-- The supremum of the tail beginning at index `n`. -/
noncomputable def tailSup (u : ℕ → ℝ) (n : ℕ) : ℝ := sSup (u '' Ici n)

/-- The infimum of the tail beginning at index `n`. -/
noncomputable def tailInf (u : ℕ → ℝ) (n : ℕ) : ℝ := sInf (u '' Ici n)

private theorem tail_nonempty (u : ℕ → ℝ) (n : ℕ) : (u '' Ici n).Nonempty :=
  ⟨u n, n, mem_Ici.mpr le_rfl, rfl⟩

private theorem range_bounds {u : ℕ → ℝ} (hu : BddAbove (range u)) (hl : BddBelow (range u)) :
    atTop.IsBoundedUnder (· ≤ ·) u ∧ atTop.IsBoundedUnder (· ≥ ·) u := by
  obtain ⟨b, hb⟩ := hu
  obtain ⟨a, ha⟩ := hl
  exact ⟨⟨b, eventually_map.mpr (Eventually.of_forall fun n => hb (mem_range_self n))⟩,
    ⟨a, eventually_map.mpr (Eventually.of_forall fun n => ha (mem_range_self n))⟩⟩

/-- Problem 27(a): the tail suprema of a bounded sequence converge to its limit superior. -/
theorem tendsto_tailSup {u : ℕ → ℝ} (hu : BddAbove (range u)) (hl : BddBelow (range u)) :
    Tendsto (tailSup u) atTop (𝓝 (limsup u atTop)) := by
  have hmono : Antitone (tailSup u) := by
    intro n m h
    exact csSup_le_csSup (hu.mono (image_subset_range _ _)) (tail_nonempty u m)
      (image_mono (Ici_subset_Ici.mpr h))
  obtain ⟨a, ha⟩ := hl
  have hb : BddBelow (range (tailSup u)) := by
    refine ⟨a, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (ha (mem_range_self n)).trans (le_csSup (hu.mono (image_subset_range _ _))
      ⟨n, mem_Ici.mpr le_rfl, rfl⟩)
  have ht := tendsto_atTop_ciInf hmono hb
  have he : (⨅ n, tailSup u n) = limsup u atTop := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨c, hcl, hcu⟩ := exists_between h
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (eventually_lt_of_limsup_lt hcl (range_bounds hu ⟨a, ha⟩).1)
      have hs : tailSup u N ≤ c := by
        apply csSup_le (tail_nonempty u N)
        rintro _ ⟨j, hj, rfl⟩
        exact (hN j hj).le
      exact (not_le_of_gt hcu) ((ciInf_le hb N).trans hs)
    · have hbound : BddAbove (range (tailSup u)) := by
        obtain ⟨b, hB⟩ := hu
        refine ⟨b, ?_⟩
        rintro _ ⟨n, rfl⟩
        exact csSup_le (tail_nonempty u n) (by rintro _ ⟨j, _, rfl⟩; exact hB (mem_range_self j))
      rw [← ht.limsup_eq]
      apply limsup_le_limsup _ _ (range_bounds hbound hb).1
      · exact Eventually.of_forall fun n => le_csSup (hu.mono (image_subset_range _ _))
          ⟨n, mem_Ici.mpr le_rfl, rfl⟩
      · exact (range_bounds hu ⟨a, ha⟩).2.isCoboundedUnder_le
  rwa [← he]

/-- Problem 27(c): the tail infima converge to the limit inferior. -/
theorem tendsto_tailInf {u : ℕ → ℝ} (hu : BddAbove (range u)) (hl : BddBelow (range u)) :
    Tendsto (tailInf u) atTop (𝓝 (liminf u atTop)) := by
  have hmono : Monotone (tailInf u) := by
    intro n m h
    exact csInf_le_csInf (hl.mono (image_subset_range _ _)) (tail_nonempty u m)
      (image_mono (Ici_subset_Ici.mpr h))
  obtain ⟨b, hb⟩ := hu
  have ha : BddAbove (range (tailInf u)) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (csInf_le (hl.mono (image_subset_range _ _)) ⟨n, mem_Ici.mpr le_rfl, rfl⟩).trans (hb (mem_range_self n))
  have ht := tendsto_atTop_ciSup hmono ha
  have he : (⨆ n, tailInf u n) = liminf u atTop := by
    apply le_antisymm
    · have hbound : BddBelow (range (tailInf u)) := by
        obtain ⟨a, hA⟩ := hl
        refine ⟨a, ?_⟩
        rintro _ ⟨n, rfl⟩
        exact le_csInf (tail_nonempty u n) (by rintro _ ⟨j, _, rfl⟩; exact hA (mem_range_self j))
      rw [← ht.liminf_eq]
      apply liminf_le_liminf _ (range_bounds ha hbound).2 _
      · exact Eventually.of_forall fun n => csInf_le (hl.mono (image_subset_range _ _))
          ⟨n, mem_Ici.mpr le_rfl, rfl⟩
      · exact (range_bounds ⟨b, hb⟩ hl).1.isCoboundedUnder_ge
    · by_contra! h
      obtain ⟨c, hcl, hcu⟩ := exists_between h
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (eventually_lt_of_lt_liminf hcu (range_bounds ⟨b, hb⟩ hl).2)
      have hs : c ≤ tailInf u N := by
        apply le_csInf (tail_nonempty u N)
        rintro _ ⟨j, hj, rfl⟩
        exact (hN j hj).le
      exact (not_le_of_gt hcl) (hs.trans (le_ciSup ha N))
  rwa [← he]

/-- Problem 27(c): the limit inferior is at most the limit superior. -/
theorem liminf_le_limsup_of_bounded {u : ℕ → ℝ} (hu : BddAbove (range u))
    (hl : BddBelow (range u)) : liminf u atTop ≤ limsup u atTop :=
  liminf_le_limsup (range_bounds hu hl).1 (range_bounds hu hl).2

/-- Problem 27(d): a bounded sequence tends to `L` exactly when both limits equal `L`. -/
theorem tendsto_iff_liminf_limsup {u : ℕ → ℝ} {L : ℝ} (hu : BddAbove (range u))
    (hl : BddBelow (range u)) :
    Tendsto u atTop (𝓝 L) ↔ liminf u atTop = L ∧ limsup u atTop = L := by
  exact ⟨fun h => ⟨h.liminf_eq, h.limsup_eq⟩, fun ⟨hi, hs⟩ =>
    tendsto_of_liminf_eq_limsup hi hs (range_bounds hu hl).1 (range_bounds hu hl).2⟩

/-- Problems 29(a,d): the real exponential with base greater than one is strictly increasing. -/
theorem exponential_monotone_of_base_gt_one {a : ℝ} (ha : 1 < a) :
    StrictMono (fun x : ℝ => a ^ x) :=
  Real.strictMono_rpow_of_base_gt_one ha

/-- Problem 29(b): continuity at zero, also applicable to rational exponents. -/
theorem exponential_tendsto_at_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => a ^ x) (𝓝 0) (𝓝 1) := by
  simpa using (Real.continuous_const_rpow ha.ne').tendsto (0 : ℝ)

/-- The factorization used in Problem 29(c) involves the exponent difference. -/
theorem exponential_difference {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    a ^ x - a ^ y = a ^ y * (a ^ (x - y) - 1) := by
  rw [Real.rpow_sub ha]
  have hne := (Real.rpow_pos_of_pos ha y).ne'
  field_simp


/-- Uniform continuity on compact intervals, as used in Problems 29 and 31. -/
theorem exponential_uniformContinuousOn {a : ℝ} (ha : 0 < a) (l r : ℝ) :
    UniformContinuousOn (fun x : ℝ => a ^ x) (Icc l r) :=
  isCompact_Icc.uniformContinuousOn_of_continuous
    (Real.continuous_const_rpow ha.ne').continuousOn

/-- Problem 30: an infinite subset of a closed bounded interval has a limit point there. -/
theorem bounded_infinite_set_has_limit_point {s : Set ℝ} {a b : ℝ}
    (hs : s.Infinite) (hb : s ⊆ Icc a b) : ∃ x ∈ Icc a b, AccPt x (𝓟 s) :=
  hs.exists_accPt_of_subset_isCompact isCompact_Icc hb

/-- Problem 31(a): a continuous function on a closed bounded interval is bounded above. -/
theorem continuous_image_bddAbove {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) : BddAbove (f '' Icc a b) :=
  (isCompact_Icc.image_of_continuousOn hf).bddAbove

/-- Problem 31(b): continuity on a closed bounded interval implies uniform continuity. -/
theorem continuousOn_Icc_uniformContinuousOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) : UniformContinuousOn f (Icc a b) :=
  isCompact_Icc.uniformContinuousOn_of_continuous hf


/-- Problem 28: a uniformly continuous function on a subset extends to its
closure, with the value determined by every approximating sequence. This
applies in particular to the rational points of an interval. -/
theorem uniform_extension_to_closure {s : Set ℝ} {f : s → ℝ} (hf : UniformContinuous f) :
    ∃ g : closure s → ℝ, UniformContinuous g ∧
      (∀ x : s, g (inclusion subset_closure x) = f x) ∧
      ∀ (u : ℕ → s) (x : closure s),
        Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (x : ℝ)) →
          Tendsto (f ∘ u) atTop (𝓝 (g x)) := by
  let i : s → closure s := inclusion subset_closure
  have hi : IsUniformInducing i := (isUniformEmbedding_set_inclusion subset_closure).isUniformInducing
  have hd : DenseRange i := (denseRange_inclusion_iff subset_closure).2 subset_rfl
  let h := hi.isDenseInducing hd
  refine ⟨h.extend f, uniformContinuous_uniformly_extend hi hd hf, ?_, ?_⟩
  · intro x
    exact h.extend_eq_at hf.continuous.continuousAt
  · intro u x hu
    have hu' : Tendsto (i ∘ u) atTop (𝓝 x) := tendsto_subtype_rng.mpr hu
    have hg := (uniformContinuous_uniformly_extend hi hd hf).continuous.tendsto x
    exact (hg.comp hu').congr (fun n => h.extend_eq_at hf.continuous.continuousAt)


/-- Problem 25 needs a nonstationarity hypothesis: the orbit starting at zero
under doubling stays at zero even though the derivative is 2. -/
theorem stationary_orbit_counterexample :
    ∃ f : ℝ → ℝ, Tendsto (fun n : ℕ => (f^[n]) 0) atTop (𝓝 (0 : ℝ)) ∧
      ContinuousAt (deriv f) 0 ∧ 1 < |deriv f 0| := by
  let f : ℝ → ℝ := fun x => 2 * x
  have hder : deriv f = fun _ => 2 := by
    funext x
    exact ((hasDerivAt_id x).const_mul (2 : ℝ)).deriv.trans (by simp)
  have hzero (n : ℕ) : (f^[n]) 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ih, f]
  refine ⟨f, ?_, ?_, ?_⟩
  · simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · rw [hder]
    exact continuousAt_const
  · rw [hder]
    norm_num

/-- Problem 26(a): a finite limit of a positive-base power tower is a fixed
point of exponentiation by the base. -/
theorem power_tower_limit_fixed {a L : ℝ} (ha : 0 < a)
    (h : Tendsto (fun n : ℕ => ((fun x : ℝ => a ^ x)^[n]) a) atTop (𝓝 L)) :
    a ^ L = L := by
  let f := fun x : ℝ => a ^ x
  have hf := (Real.continuous_const_rpow ha.ne').tendsto L
  have hs := h.comp (tendsto_add_atTop_nat 1)
  have hc := hf.comp h
  apply tendsto_nhds_unique hc
  simpa only [Function.comp_def, Function.iterate_succ_apply'] using hs


/-- Corrected Problem 25: if a convergent orbit never reaches its limit, the
derivative at that limit has absolute value at most one. -/
theorem derivative_at_nonstationary_orbit_limit {f : ℝ → ℝ} {u : ℕ → ℝ} {L : ℝ}
    (hf : Differentiable ℝ f) (hc : ContinuousAt (deriv f) L)
    (hstep : ∀ n, u (n + 1) = f (u n)) (hu : Tendsto u atTop (𝓝 L))
    (hne : ∀ n, u n ≠ L) : |deriv f L| ≤ 1 := by
  have hshift := hu.comp (tendsto_add_atTop_nat 1)
  have hcomp := (hf.continuous.tendsto L).comp hu
  have hfix : f L = L := tendsto_nhds_unique (hcomp.congr (fun n => (hstep n).symm)) hshift
  by_contra! h
  have hlocal : ∀ᶠ x in 𝓝 L, 1 < |deriv f x| :=
    hc.abs.tendsto.eventually (eventually_gt_nhds h)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hlocal
  have hexpand {a b : ℝ} (ha : dist a L < r) (hb : dist b L < r) (hab : a < b) :
      |b - a| < |f b - f a| := by
    obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_slope f hab
      hf.continuous.continuousOn hf.differentiableOn
    have htball : dist t L < r := by
      rw [Real.dist_eq, abs_lt] at ha hb ⊢
      exact ⟨by linarith [ht.1, ha.1], by linarith [ht.2, hb.2]⟩
    have htbig := hball htball
    have hp : 0 < b - a := sub_pos.mpr hab
    rw [ht', abs_div, abs_of_pos hp, lt_div_iff₀ hp, one_mul] at htbig
    simpa [abs_of_pos hp] using htbig
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu r hr
  have hgrow (n : ℕ) (hn : N ≤ n) : |u n - L| < |u (n + 1) - L| := by
    rw [hstep, ← hfix]
    rcases lt_or_gt_of_ne (hne n) with hlt | hgt
    · simpa only [hfix, abs_sub_comm L (u n), abs_sub_comm L (f (u n))] using
        (hexpand (hN n hn) (by simpa using hr) hlt)
    · simpa only [hfix] using (hexpand (by simpa using hr) (hN n hn) hgt)
  have hmono : Monotone (fun k => |u (N + k) - L|) := monotone_nat_of_le_succ fun k => by
    simpa [Nat.add_assoc] using (hgrow (N + k) (Nat.le_add_right _ _)).le
  have ht : Tendsto (fun k => |u (N + k) - L|) atTop (𝓝 0) := by
    have htail := hu.comp (tendsto_add_atTop_nat N)
    simpa [Function.comp_def, Nat.add_comm] using (htail.sub_const L).abs
  have hle : |u N - L| ≤ 0 :=
    ge_of_tendsto ht (Eventually.of_forall fun k => by simpa using hmono (Nat.zero_le k))
  exact (abs_pos.mpr (sub_ne_zero.mpr (hne N))).not_ge hle

end Spivak.Calculus.Chapter22.Exercises

end
