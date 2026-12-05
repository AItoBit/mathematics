import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Introduction to the Practice of Statistics — Chapter 15
Moore, McCabe, and Craig, sixth edition, §§15.1–15.3.

Ranks and exact finite tails for the Wilcoxon procedures, the
Kruskal–Wallis statistic, and selected exercises. The rank-sum null model
uses uniform allocations of the pooled ranks at fixed sample sizes.
The signed-rank null model uses independent fair signs conditional on
the retained magnitudes. The Kruskal–Wallis chi-square calibration is
a large-sample approximation.
-/

namespace Moore.Statistics.Chapter15

/-- Ranks start at one. Average the rank positions occupied by ties. -/
def midrank {α : Type*} [LinearOrder α] (pool : List α) (x : α) : ℚ :=
  ((pool.filter fun y => decide (y < x)).length : ℚ) +
  (((pool.filter fun y => decide (y = x)).length : ℚ) + 1) / 2

def ranks {α : Type*} [LinearOrder α] (pool sample : List α) : List ℚ :=
  sample.map (midrank pool)

def rankSum {α : Type*} [LinearOrder α] (xs ys : List α) : ℚ :=
  (ranks (xs ++ ys) xs).sum

/-- Strictly increasing transformations preserve the ranks, including ties. -/
theorem midrank_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (pool : List α) (x : α) :
    midrank (pool.map f) (f x) = midrank pool x := by
  have hlt : ((pool.map f).filter fun y => decide (y < f x)).length =
      (pool.filter fun y => decide (y < x)).length := by
    induction pool with
    | nil => rfl
    | cons a as ih =>
      by_cases h : a < x <;> simp [hf.lt_iff_lt, h, ih]
  have heq : ((pool.map f).filter fun y => decide (y = f x)).length =
      (pool.filter fun y => decide (y = x)).length := by
    clear hlt
    induction pool with
    | nil => rfl
    | cons a as ih =>
      by_cases h : a = x <;> simp [hf.injective.eq_iff, h, ih]
  simp only [midrank, hlt, heq]

/-- Enumerate sums of k distinct positions. Repeated values remain distinct
positions and therefore carry their correct multiplicities. -/
def allocationSums : ℕ → List ℚ → List ℚ
  | 0, _ => [0]
  | _ + 1, [] => []
  | k + 1, x :: xs =>
    (allocationSums k xs).map (x + ·) ++ allocationSums (k + 1) xs

theorem allocation_count (k : ℕ) (xs : List ℚ) :
    (allocationSums k xs).length = xs.length.choose k := by
  induction xs generalizing k with
  | nil => cases k <;> simp [allocationSums]
  | cons x xs ih =>
    cases k with
    | zero => simp [allocationSums]
    | succ k => simp [allocationSums, ih, Nat.choose_succ_succ]

def upperTail (distribution : List ℚ) (observed : ℚ) : ℚ :=
  ((distribution.filter fun x => decide (observed ≤ x)).length : ℚ) / distribution.length

def lowerTail (distribution : List ℚ) (observed : ℚ) : ℚ :=
  ((distribution.filter fun x => decide (x ≤ observed)).length : ℚ) / distribution.length

def wilcoxonRankSumUpper (xs ys : List ℚ) : ℚ :=
  upperTail (allocationSums xs.length (ranks (xs ++ ys) (xs ++ ys))) (rankSum xs ys)

def nonzeroDifferences (ds : List ℚ) : List ℚ := ds.filter fun d => d != 0

def signedRanks (ds : List ℚ) : List (ℚ × ℚ) :=
  let nz := nonzeroDifferences ds
  let magnitudes := nz.map abs
  nz.map fun d => (d, midrank magnitudes |d|)

def positiveRankSum (ds : List ℚ) : ℚ :=
  ((signedRanks ds).filterMap fun (d,r) => if 0 < d then some r else none).sum

/-- All possible positive rank sums under fair sign assignment. -/
def signSums : List ℚ → List ℚ
  | [] => [0]
  | r :: rs => signSums rs ++ (signSums rs).map (r + ·)

theorem sign_assignment_count (rs : List ℚ) : (signSums rs).length = 2 ^ rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [signSums, ih, pow_succ, Nat.mul_two]

def wilcoxonSignedUpper (ds : List ℚ) : ℚ :=
  upperTail (signSums ((signedRanks ds).map Prod.snd)) (positiveRankSum ds)

def groupRankSums (groups : List (List ℚ)) : List ℚ :=
  groups.map fun group => (ranks groups.flatten group).sum

/-- Uncorrected statistic for nonempty groups and a positive pooled size. -/
def kruskalWallis (groups : List (List ℚ)) : ℚ :=
  let n : ℚ := groups.flatten.length
  let terms := groups.map fun group => (ranks groups.flatten group).sum ^ 2 / group.length
  12 * terms.sum / (n * (n + 1)) - 3 * (n + 1)

def tieCorrection (pool : List ℚ) : ℚ :=
  let n : ℚ := pool.length
  1 - ((pool.eraseDups.map fun x =>
    let t : ℚ := pool.count x
    t ^ 3 - t).sum) / (n ^ 3 - n)

/-- The corrected statistic is used when the tie factor is positive. -/
def kruskalWallisCorrected (groups : List (List ℚ)) : ℚ :=
  kruskalWallis groups / tieCorrection groups.flatten

def kruskalWallisDF (groupCount : ℕ) : ℕ := groupCount - 1

section Exercises

private def spaA : List ℚ := [552, 448, 68, 243, 30]
private def spaB : List ℚ := [329, 780, 560, 540, 240]
private def spaBellagio : List ℚ := [329, 4003, 560, 540, 240]

/-- Exercise 15.1: pooled ranks in the input order of each group. -/
theorem exercise_15_1 :
    ranks (spaA ++ spaB) spaA = [8, 6, 2, 4, 1] ∧
      ranks (spaA ++ spaB) spaB = [5, 10, 9, 7, 3] := by
  decide +kernel

/-- Exercise 15.2: replacing the largest observation preserves every rank. -/
theorem exercise_15_2 :
    ranks (spaA ++ spaBellagio) spaA = ranks (spaA ++ spaB) spaA ∧
      ranks (spaA ++ spaBellagio) spaBellagio = ranks (spaA ++ spaB) spaB := by
  decide +kernel

/-- Exercises 15.3–15.4, statistic for the top-ranked group, and the exact
lower tail under the equal-distributions null with no ties. -/
theorem exercise_15_3_4 :
    rankSum spaA spaB = 21 ∧ rankSum spaA spaBellagio = 21 ∧
      lowerTail (allocationSums 5 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) 21 = 1 / 9 := by
  decide +kernel

private def story2High : List ℚ := [80, 82, 54, 79, 89]
private def story2Low : List ℚ := [77, 49, 66, 28, 38]

/-- Exercise 15.9(a)–(c), Story 2 ranks and statistic. The last conjunct
computes the exact upper tail for comparison with the requested approximation. -/
theorem exercise_15_9_story_two :
    ranks (story2High ++ story2Low) story2High = [8, 9, 4, 7, 10] ∧
      ranks (story2High ++ story2Low) story2Low = [6, 3, 5, 1, 2] ∧
      rankSum story2High story2Low = 38 ∧
      wilcoxonRankSumUpper story2High story2Low = 1 / 63 := by
  decide +kernel

/-- Exercise 15.18. Diet minus facilities scores, in tenths.
The zero is discarded before ranking absolute differences. -/
theorem exercise_15_18 :
    signedRanks [-29, 0, -28, -132, -35, 7, -8] =
      [(-29,4), (-28,3), (-132,6), (-35,5), (7,1), (-8,2)] ∧
      positiveRankSum [-29, 0, -28, -132, -35, 7, -8] = 1 := by
  decide +kernel

/-- Exercise 15.19, lower-ranked spas. The paired differences are
Diet minus facilities, in tenths. -/
theorem exercise_15_19 :
    positiveRankSum [-184, 77, -30, 0, -99, 86, -78] = 6 := by decide +kernel

/-- Exercise 15.22(c). Treatment minus control, in units of 10⁻⁵.
Under fair signs the exact upper tail is 1/8. -/
theorem exercise_15_22c :
    positiveRankSum [1622, 1102, 1607] = 6 ∧
      wilcoxonSignedUpper [1622, 1102, 1607] = 1 / 8 := by
  decide +kernel

private def trapCounts : List (List ℚ) :=
  [[45, 59, 48, 46, 38, 47], [21, 12, 14, 17, 13, 17],
   [37, 32, 15, 25, 39, 41], [16, 11, 20, 21, 14, 7]]

/-- Exercise 15.35, four trap colors and six counts per color.
The chi-square approximation uses three degrees of freedom. -/
theorem exercise_15_35 :
    trapCounts.length = 4 ∧ trapCounts.flatten.length = 24 ∧
    groupRankSums trapCounts = [127, 44, 89, 40] ∧
    kruskalWallis trapCounts = 2543 / 150 ∧
    kruskalWallisCorrected trapCounts = 116978 / 6891 ∧
    kruskalWallisDF trapCounts.length = 3 := by
  decide +kernel

/-- Examples 15.1–15.2, corn yields scaled by ten. -/
theorem weeds_rank_sum_example :
    rankSum [1667, 1722, 1650, 1769] [1586, 1764, 1531, 1560] = 23 ∧
      wilcoxonRankSumUpper [1667, 1722, 1650, 1769] [1586, 1764, 1531, 1560] = 1 / 10 := by
  decide +kernel

end Exercises
end Moore.Statistics.Chapter15
