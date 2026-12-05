import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Hartshorne §29 — The regular 17-sided polygon

The Gauss period splittings, expressed as polynomial identities.
-/

namespace Hartshorne.Section29

variable {K : Type*} [Field K]

def residuePeriod (z : K) : K :=
  z ^ 1 + z ^ 2 + z ^ 4 + z ^ 8 + z ^ 9 + z ^ 13 + z ^ 15 + z ^ 16

def nonresiduePeriod (z : K) : K :=
  z ^ 3 + z ^ 5 + z ^ 6 + z ^ 7 + z ^ 10 + z ^ 11 + z ^ 12 + z ^ 14

def firstQuarterPeriod (z : K) : K :=
  z ^ 1 + z ^ 4 + z ^ 13 + z ^ 16

def secondQuarterPeriod (z : K) : K :=
  z ^ 2 + z ^ 8 + z ^ 9 + z ^ 15

def thirdQuarterPeriod (z : K) : K :=
  z ^ 3 + z ^ 5 + z ^ 12 + z ^ 14

def fourthQuarterPeriod (z : K) : K :=
  z ^ 6 + z ^ 7 + z ^ 10 + z ^ 11

private theorem full_period (z : K) (hz : IsPrimitiveRoot z 17) :
    z ^ 1 + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5 + z ^ 6 + z ^ 7 + z ^ 8 + z ^ 9 + z ^ 10 + z ^ 11 + z ^ 12 + z ^ 13 + z ^ 14 + z ^ 15 + z ^ 16 = -1 := by
  have h := hz.geom_sum_eq_zero (by decide : 1 < 17)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero] at h
  linear_combination h

theorem periods_add (z : K) (hz : IsPrimitiveRoot z 17) :
    residuePeriod z + nonresiduePeriod z = -1 := by
  unfold residuePeriod nonresiduePeriod
  linear_combination full_period z hz

private theorem reduce_power (z : K) (hz : IsPrimitiveRoot z 17) (k : ℕ) :
    z ^ (17 + k) = z ^ k := by
  rw [pow_add, hz.pow_eq_one, one_mul]

theorem periods_mul (z : K) (hz : IsPrimitiveRoot z 17) :
    residuePeriod z * nonresiduePeriod z = -4 := by
  calc
    residuePeriod z * nonresiduePeriod z = z ^ 4 + z ^ 5 + z ^ 6 + 3 * z ^ 7 + 2 * z ^ 8 + 2 * z ^ 9 +
        z ^ 10 + 3 * z ^ 11 + 3 * z ^ 12 + 3 * z ^ 13 + 4 * z ^ 14 + 4 * z ^ 15 +
        4 * z ^ 16 + 4 * z ^ 18 + 4 * z ^ 19 + 4 * z ^ 20 + 3 * z ^ 21 + 3 * z ^ 22 +
        3 * z ^ 23 + z ^ 24 + 2 * z ^ 25 + 2 * z ^ 26 + 3 * z ^ 27 + z ^ 28 +
        z ^ 29 + z ^ 30 := by
      unfold residuePeriod nonresiduePeriod
      ring
    _ = -4 := by
      rw [show z ^ 18 = z ^ 1 from reduce_power z hz 1,
        show z ^ 19 = z ^ 2 from reduce_power z hz 2,
        show z ^ 20 = z ^ 3 from reduce_power z hz 3,
        show z ^ 21 = z ^ 4 from reduce_power z hz 4,
        show z ^ 22 = z ^ 5 from reduce_power z hz 5,
        show z ^ 23 = z ^ 6 from reduce_power z hz 6,
        show z ^ 24 = z ^ 7 from reduce_power z hz 7,
        show z ^ 25 = z ^ 8 from reduce_power z hz 8,
        show z ^ 26 = z ^ 9 from reduce_power z hz 9,
        show z ^ 27 = z ^ 10 from reduce_power z hz 10,
        show z ^ 28 = z ^ 11 from reduce_power z hz 11,
        show z ^ 29 = z ^ 12 from reduce_power z hz 12,
        show z ^ 30 = z ^ 13 from reduce_power z hz 13]
      linear_combination 4 * full_period z hz

theorem quarter_periods_mul (z : K) (hz : IsPrimitiveRoot z 17) :
    firstQuarterPeriod z * secondQuarterPeriod z = -1 := by
  calc
    firstQuarterPeriod z * secondQuarterPeriod z = z ^ 3 + z ^ 6 + z ^ 9 + z ^ 10 + z ^ 12 + z ^ 13 +
        z ^ 15 + z ^ 16 + z ^ 18 + z ^ 19 + z ^ 21 + z ^ 22 +
        z ^ 24 + z ^ 25 + z ^ 28 + z ^ 31 := by
      unfold firstQuarterPeriod secondQuarterPeriod
      ring
    _ = -1 := by
      rw [show z ^ 18 = z ^ 1 from reduce_power z hz 1,
        show z ^ 19 = z ^ 2 from reduce_power z hz 2,
        show z ^ 21 = z ^ 4 from reduce_power z hz 4,
        show z ^ 22 = z ^ 5 from reduce_power z hz 5,
        show z ^ 24 = z ^ 7 from reduce_power z hz 7,
        show z ^ 25 = z ^ 8 from reduce_power z hz 8,
        show z ^ 28 = z ^ 11 from reduce_power z hz 11,
        show z ^ 31 = z ^ 14 from reduce_power z hz 14]
      linear_combination 1 * full_period z hz

theorem nonresidue_quarter_periods_mul (z : K) (hz : IsPrimitiveRoot z 17) :
    thirdQuarterPeriod z * fourthQuarterPeriod z = -1 := by
  calc
    thirdQuarterPeriod z * fourthQuarterPeriod z = z ^ 9 + z ^ 10 + z ^ 11 + z ^ 12 + z ^ 13 + z ^ 14 +
        z ^ 15 + z ^ 16 + z ^ 18 + z ^ 19 + z ^ 20 + z ^ 21 +
        z ^ 22 + z ^ 23 + z ^ 24 + z ^ 25 := by
      unfold thirdQuarterPeriod fourthQuarterPeriod
      ring
    _ = -1 := by
      rw [show z ^ 18 = z ^ 1 from reduce_power z hz 1,
        show z ^ 19 = z ^ 2 from reduce_power z hz 2,
        show z ^ 20 = z ^ 3 from reduce_power z hz 3,
        show z ^ 21 = z ^ 4 from reduce_power z hz 4,
        show z ^ 22 = z ^ 5 from reduce_power z hz 5,
        show z ^ 23 = z ^ 6 from reduce_power z hz 6,
        show z ^ 24 = z ^ 7 from reduce_power z hz 7,
        show z ^ 25 = z ^ 8 from reduce_power z hz 8]
      linear_combination 1 * full_period z hz

theorem residue_period_quadratic (z : K) (hz : IsPrimitiveRoot z 17) :
    residuePeriod z ^ 2 + residuePeriod z - 4 = 0 := by
  linear_combination residuePeriod z * periods_add z hz - periods_mul z hz

theorem quarter_period_quadratic (z : K) (hz : IsPrimitiveRoot z 17) :
    firstQuarterPeriod z ^ 2 - residuePeriod z * firstQuarterPeriod z - 1 = 0 := by
  have h : firstQuarterPeriod z + secondQuarterPeriod z = residuePeriod z := by
    unfold firstQuarterPeriod secondQuarterPeriod residuePeriod
    ring
  linear_combination firstQuarterPeriod z * h - quarter_periods_mul z hz

theorem third_quarter_period_quadratic (z : K) (hz : IsPrimitiveRoot z 17) :
    thirdQuarterPeriod z ^ 2 - nonresiduePeriod z * thirdQuarterPeriod z - 1 = 0 := by
  have h : thirdQuarterPeriod z + fourthQuarterPeriod z = nonresiduePeriod z := by
    unfold thirdQuarterPeriod fourthQuarterPeriod nonresiduePeriod
    ring
  linear_combination thirdQuarterPeriod z * h - nonresidue_quarter_periods_mul z hz

/-- The last splitting isolates the pair of powers corresponding to twice the cosine. -/
theorem final_period_quadratic (z : K) (hz : IsPrimitiveRoot z 17) :
    (z + z ^ 16) ^ 2 - firstQuarterPeriod z * (z + z ^ 16) + thirdQuarterPeriod z = 0 := by
  have h : (z + z ^ 16) * (z ^ 4 + z ^ 13) = thirdQuarterPeriod z := by
    calc
      _ = z ^ 5 + z ^ 14 + z ^ 20 + z ^ 29 := by ring
      _ = _ := by
        rw [show z ^ 20 = z ^ 3 from reduce_power z hz 3,
            show z ^ 29 = z ^ 12 from reduce_power z hz 12]
        unfold thirdQuarterPeriod
        ring
  unfold firstQuarterPeriod
  linear_combination -h

end Hartshorne.Section29
