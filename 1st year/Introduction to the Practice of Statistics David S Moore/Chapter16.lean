import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Introduction to the Practice of Statistics — Chapter 16
Moore, McCabe, and Craig, sixth edition, §§16.1–16.5.
Exact finite resampling, bootstrap means, interval formulas, and selected
exercises. Exact permutation tails assume exchangeable labels under the null.
Bootstrap interval formulas do not assert exact coverage.
-/

namespace Moore.Statistics.Chapter16

def average (xs : List ℚ) : ℚ := xs.sum / xs.length

/-- Enumerate ordered draw sums with replacement. Equal observed values
at distinct positions contribute with their multiplicities. -/
def bootstrapSums (xs : List ℚ) : ℕ → List ℚ
  | 0 => [0]
  | n + 1 => xs.flatMap fun x => (bootstrapSums xs n).map (x + ·)

theorem bootstrap_count (xs : List ℚ) (n : ℕ) :
    (bootstrapSums xs n).length = xs.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bootstrapSums, List.length_flatMap, ih, pow_succ, Nat.mul_comm]

private theorem sum_shift (xs : List ℚ) (x : ℚ) :
    (xs.map (x + ·)).sum = x * xs.length + xs.sum := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

private theorem sum_extend (xs totals : List ℚ) :
    (xs.flatMap fun x => totals.map (x + ·)).sum =
      xs.sum * totals.length + (xs.length : ℚ) * totals.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.sum_append, List.sum_cons, sum_shift, ih,
      List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

def bootstrapMeans (xs : List ℚ) (n : ℕ) : List ℚ :=
  (bootstrapSums xs n).map (· / n)

private theorem sum_divide (xs : List ℚ) (d : ℚ) :
    (xs.map (· / d)).sum = xs.sum / d := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, add_div]

/-- The exact bootstrap distribution of the mean is centered at the
original mean. A simulated finite subsample need not have this center. -/
theorem bootstrap_mean_center (xs : List ℚ) (n : ℕ) (hx : 0 < xs.length) (hn : 0 < n) :
    average (bootstrapMeans xs n) = average xs := by
  have hsum (k : ℕ) :
      (xs.length : ℚ) * (bootstrapSums xs k).sum =
        (k : ℚ) * xs.sum * (xs.length : ℚ) ^ k := by
    induction k with
    | zero => simp [bootstrapSums]
    | succ k ih =>
      rw [bootstrapSums, sum_extend, bootstrap_count, Nat.cast_pow, Nat.cast_succ, pow_succ]
      calc
        _ = xs.sum * (xs.length : ℚ) ^ k * xs.length +
            (xs.length : ℚ) * ((xs.length : ℚ) * (bootstrapSums xs k).sum) := by ring
        _ = _ := by rw [ih]; ring
  have hx' : (xs.length : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold average bootstrapMeans
  rw [sum_divide, List.length_map, bootstrap_count, Nat.cast_pow]
  field_simp
  linarith [hsum n]

def bootstrapBias (observed : ℚ) (resampledStatistics : List ℚ) : ℚ :=
  average resampledStatistics - observed

theorem bootstrap_mean_bias_zero (xs : List ℚ) (n : ℕ) (hx : 0 < xs.length) (hn : 0 < n) :
    bootstrapBias (average xs) (bootstrapMeans xs n) = 0 := by
  rw [bootstrapBias, bootstrap_mean_center xs n hx hn, sub_self]

/-- Equal-tailed percentile probabilities for confidence level C.
This specifies levels; an empirical quantile convention supplies endpoints. -/
def percentileLevels (C : ℚ) : ℚ × ℚ := ((1 - C) / 2, (1 + C) / 2)

theorem percentile_central_mass (C : ℚ) :
    (percentileLevels C).2 - (percentileLevels C).1 = C := by
  unfold percentileLevels
  ring

theorem exercise_16_30 :
    percentileLevels (9 / 10) = (1 / 20, 19 / 20) ∧
      percentileLevels (98 / 100) = (1 / 100, 99 / 100) := by
  norm_num [percentileLevels]

noncomputable def bootstrapTInterval (estimate se critical : ℝ) : Set ℝ :=
  Set.Icc (estimate - critical * se) (estimate + critical * se)

/-- Enumerate allocations to a group of k positions without replacement. -/
def groupSums : ℕ → List ℚ → List ℚ
  | 0, _ => [0]
  | _ + 1, [] => []
  | k + 1, x :: xs => (groupSums k xs).map (x + ·) ++ groupSums (k + 1) xs

theorem allocation_count (k : ℕ) (xs : List ℚ) :
    (groupSums k xs).length = xs.length.choose k := by
  induction xs generalizing k with
  | nil => cases k <;> simp [groupSums]
  | cons x xs ih =>
    cases k with
    | zero => simp [groupSums]
    | succ k => simp [groupSums, ih, Nat.choose_succ_succ]

def permutationMeanDifferences (k : ℕ) (pool : List ℚ) : List ℚ :=
  (groupSums k pool).map fun s => s / k - (pool.sum - s) / (pool.length - k : ℕ)

def exactUpperTail (statistics : List ℚ) (observed : ℚ) : ℚ :=
  ((statistics.filter fun t => decide (observed ≤ t)).length : ℚ) / statistics.length

/-- Exercise 16.53(a,e). There are choose(6,2) = 15 allocations of the six
cases to a treatment group of two. The printed denominator 16 in (e)
does not agree with this allocation count. -/
theorem exercise_16_53 :
    average [57, 53] - average [19, 37, 41, 42] = 81 / 4 ∧
    (permutationMeanDifferences 2 [57, 53, 19, 37, 41, 42]).length = 15 ∧
    exactUpperTail (permutationMeanDifferences 2 [57, 53, 19, 37, 41, 42]) (81 / 4) = 1 / 15 := by
  decide +kernel

/-- Plug-in Monte Carlo variance of an estimated tail probability,
with independent resamples. -/
def monteCarloVariance (p : ℚ) (draws : ℕ) : ℚ := p * (1 - p) / draws

/-- Exercise 16.52, variance underlying the requested standard deviation. -/
theorem exercise_16_52_variance : monteCarloVariance (4 / 100) 200 = 3 / 15625 := by
  norm_num [monteCarloVariance]

/-- Figure 16.2, exact means of the three displayed resamples, in hours. -/
theorem figure_16_2_means :
    average [157 / 100, 22 / 100, 1967 / 100, 0, 22 / 100, 312 / 100] = 62 / 15 ∧
    average [0, 220 / 100, 220 / 100, 220 / 100, 1967 / 100, 157 / 100] = 116 / 25 ∧
    average [22 / 100, 312 / 100, 157 / 100, 312 / 100, 220 / 100, 22 / 100] = 209 / 120 := by
  decide +kernel

/-- Exercise 16.1(a,b), one reproducible set of 20 six-draw resamples.
The recorded indices are zero-based. -/
def verizonDraws : List (List (Fin 6)) :=
  [[2, 3, 3, 2, 3, 1],
  [3, 0, 3, 5, 5, 2],
  [1, 5, 1, 0, 2, 2],
  [2, 5, 1, 5, 4, 2],
  [0, 1, 4, 2, 0, 1],
  [4, 5, 5, 0, 3, 3],
  [4, 5, 5, 2, 1, 2],
  [2, 2, 3, 0, 2, 3],
  [3, 4, 5, 1, 4, 2],
  [4, 0, 2, 0, 0, 4],
  [2, 1, 3, 1, 2, 2],
  [2, 3, 3, 0, 1, 5],
  [3, 5, 0, 3, 3, 0],
  [3, 5, 0, 3, 4, 0],
  [3, 5, 0, 1, 5, 1],
  [3, 2, 0, 4, 0, 5],
  [5, 3, 4, 2, 3, 4],
  [5, 5, 5, 0, 1, 2],
  [0, 5, 0, 4, 0, 1],
  [0, 3, 5, 0, 0, 5]]

def verizonSample : Fin 6 → ℚ := ![2647 / 100, 0, 532 / 100, 1730 / 100, 2978 / 100, 367 / 100]

theorem exercise_16_1_means :
    verizonDraws.length = 20 ∧ verizonDraws.all (fun row => row.length == 6) = true ∧
    (verizonDraws.map fun row => average (row.map verizonSample)) =
      [3127/300, 7373/600, 2039/300, 199/25, 2201/150, 3273/200, 199/25, 7703/600, 1717/120, 14429/600, 1663/300, 3503/300, 3617/200, 4033/200, 5111/600, 10901/600, 2063/120, 107/15, 1881/100, 2081/120] := by decide +kernel

end Moore.Statistics.Chapter16
