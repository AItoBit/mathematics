import Mathlib.Topology.Instances.CantorSet
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Cardinality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Strogatz, Nonlinear Dynamics and Chaos, Chapter 11: Fractals -/

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Strogatz.Chapter11

/-- Exercise 11.1.2. Odd integers form a countable set. -/
theorem odd_integers_countable : {z : ℤ | Odd z}.Countable :=
  Set.to_countable _

/-- Exercise 11.1.3. Removing the countable rationals leaves uncountably many reals. -/
theorem irrationals_uncountable : ¬ (range ((↑) : ℚ → ℝ))ᶜ.Countable := by
  intro h
  have hu := (countable_range ((↑) : ℚ → ℝ)).union h
  rw [union_compl_self] at hu
  exact (not_countable (α := ℝ)) (Set.countable_univ_iff.mp hu)

/-- Exercise 11.1.5. The three-dimensional integer lattice is countable. -/
theorem integer_lattice_countable : (univ : Set (ℤ × ℤ × ℤ)).Countable :=
  Set.to_countable _

/-- Exercise 11.2.3. Countable subsets of the real line are Lebesgue null. -/
theorem countable_null {s : Set ℝ} (hs : s.Countable) : volume s = 0 :=
  hs.measure_zero volume

/-- Exercise 11.2.2. Rational numbers embedded in the real line have measure zero. -/
theorem rationals_null : volume (range ((↑) : ℚ → ℝ)) = 0 :=
  countable_null (countable_range _)

/-- Stage n of the symmetric two-branch Cantor construction. The retained
intervals are obtained by scaling by c and translating one copy by 1-c. -/
def middleStage (c : ℝ) : ℕ → Set ℝ
  | 0 => Icc 0 1
  | n + 1 => (fun x ↦ c * x) '' middleStage c n ∪
      (fun x ↦ (1 - c) + c * x) '' middleStage c n

def middleSet (c : ℝ) : Set ℝ := ⋂ n, middleStage c n

private theorem volume_scale {c : ℝ} (hc : 0 < c) (s : Set ℝ) :
    volume ((fun x ↦ c * x) '' s) = ENNReal.ofReal c * volume s := by
  have he : (fun x ↦ c * x) '' s = (fun x ↦ c⁻¹ * x) ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [← mul_assoc, hc.ne'] using hy
    · intro hx
      exact ⟨c⁻¹ * x, hx, by simp [← mul_assoc, hc.ne']⟩
  rw [he, Real.volume_preimage_mul_left (inv_ne_zero hc.ne'), inv_inv, abs_of_pos hc]

private theorem volume_translate (a : ℝ) (s : Set ℝ) :
    volume ((fun x ↦ a + x) '' s) = volume s := by
  have he : (fun x ↦ a + x) '' s = (fun x ↦ -a + x) ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [← add_assoc] using hy
    · intro hx
      exact ⟨-a + x, hx, by simp [← add_assoc]⟩
  rw [he, measure_preimage_add]

/-- The finite stages have length at most (2c)^n. -/
theorem middleStage_volume_le {c : ℝ} (hc : 0 < c) (n : ℕ) :
    volume (middleStage c n) ≤ (ENNReal.ofReal (2 * c)) ^ n := by
  induction n with
  | zero => simp [middleStage, Real.volume_Icc]
  | succ n ih =>
    have he : (fun x ↦ (1 - c) + c * x) '' middleStage c n =
        (fun x ↦ (1 - c) + x) '' ((fun x ↦ c * x) '' middleStage c n) := by
      rw [Set.image_image]
    rw [middleStage, he]
    refine (measure_union_le _ _).trans ?_
    rw [volume_translate, volume_scale hc, ← add_mul, pow_succ']
    have hsum : ENNReal.ofReal c + ENNReal.ofReal c = ENNReal.ofReal (2 * c) := by
      rw [← ENNReal.ofReal_add hc.le hc.le, two_mul]
    rw [hsum]
    exact mul_le_mul_left' ih _

/-- The limiting Cantor construction is null if the two retained pieces occupy
strictly less than the length of their parent. -/
theorem middleSet_null {c : ℝ} (hc : 0 < c) (hhalf : c < 1 / 2) :
    volume (middleSet c) = 0 := by
  have hlt : ENNReal.ofReal (2 * c) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.mpr (by linarith)
  have hle (n : ℕ) : volume (middleSet c) ≤ ENNReal.ofReal (2 * c) ^ n :=
    (measure_mono (iInter_subset _ n)).trans (middleStage_volume_le hc n)
  have hz := ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt)
    (Eventually.of_forall hle)
  exact le_antisymm hz bot_le

/-- The general construction at scale 1/3 agrees with Mathlib's ternary stages. -/
theorem middleStage_thirds (n : ℕ) : middleStage (1 / 3) n = preCantorSet n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [middleStage, preCantorSet_succ, ih]
    congr 1 <;> funext x <;> ring

/-- Exercise 11.2.1. The middle-thirds Cantor set has Lebesgue measure zero. -/
theorem cantor_null : volume cantorSet = 0 := by
  have he : middleSet (1 / 3) = cantorSet := by
    simp only [middleSet, cantorSet, middleStage_thirds]
  rw [← he]
  exact middleSet_null (by norm_num) (by norm_num)

/-- Exercise 11.3.6. No nonempty open interval lies inside the Cantor set. -/
theorem cantor_no_interval {a b : ℝ} (hab : a < b) : ¬ Ioo a b ⊆ cantorSet := by
  intro h
  have hm := measure_mono (μ := volume) h
  rw [cantor_null, Real.volume_Ioo] at hm
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))) hm

/-- Section 11.3. For N copies with magnification M, the similarity equation
M^d = N has exactly the logarithmic solution. -/
theorem similarity_exponent {M N : ℝ} (hM : 1 < M) (hN : 0 < N) (d : ℝ) :
    M ^ d = N ↔ d = Real.log N / Real.log M := by
  have hlog := (Real.log_pos hM).ne'
  rw [Real.rpow_def_of_pos (by linarith : 0 < M) d, ← Real.exp_log hN, Real.exp_eq_exp,
    Real.log_exp, eq_div_iff hlog, mul_comm d]

/-- Exercise 11.3.1. The middle-halves construction is null and its similarity
exponent is one half. -/
theorem middle_halves :
    volume (middleSet (1 / 4)) = 0 ∧
      ∀ d : ℝ, (4 : ℝ) ^ d = 2 ↔ d = 1 / 2 := by
  refine ⟨middleSet_null (by norm_num) (by norm_num), fun d ↦ ?_⟩
  rw [similarity_exponent (by norm_num : (1 : ℝ) < 4) (by norm_num : (0 : ℝ) < 2),
    show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [show Real.log 2 / ((2 : ℕ) * Real.log 2) = 1 / 2 by push_cast; field_simp; ring]

/-- Exercise 11.3.2. The magnification when the open middle fraction a
is removed is 2/(1-a). -/
theorem generalized_cantor_similarity {a : ℝ} (ha : 0 < a) (ha' : a < 1) (d : ℝ) :
    (2 / (1 - a)) ^ d = 2 ↔ d = Real.log 2 / Real.log (2 / (1 - a)) := by
  have h : 1 < 2 / (1 - a) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  exact similarity_exponent h (by norm_num) d

end Strogatz.Chapter11
