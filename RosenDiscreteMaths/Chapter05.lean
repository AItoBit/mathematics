import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Int.DivMod
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log

/-!
# Rosen, Discrete Mathematics and Its Applications (8th edition)
## Chapter 5: Induction and Recursion

Ordinary and strong induction, structural induction, recursive algorithms,
and verification of imperative programs with Hoare rules and loop invariants.
This module formalizes core results and selected examples from Sections 5.1–5.5.
-/

section

open scoped BigOperators

namespace Rosen.DiscreteMaths.Chapter05

section MathematicalInduction

/-- The induction principle can start at any specified natural number. -/
theorem induction_from {P : ℕ → Prop} (b : ℕ) (base : P b)
    (step : ∀ k, b ≤ k → P k → P (k + 1)) :
    ∀ n, b ≤ n → P n := by
  have shifted (k : ℕ) : P (b + k) := by
    induction k with
    | zero => simpa using base
    | succ k ih => exact step (b + k) (by omega) ih
  intro n hn
  simpa [Nat.add_sub_of_le hn] using shifted (n - b)

/-- Example 1, with an extra zero summand. -/
theorem induction_sum_first_integers (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (j : ℚ)) = n * (n + 1) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

/-- Example 2, using the first n odd terms starting at index zero. -/
theorem sum_first_odds (n : ℕ) :
    (∑ j ∈ Finset.range n, (2 * j + 1)) = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Example 3. There are n + 1 summands because the first power is zero. -/
theorem sum_powers_of_two (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), 2 ^ j) = 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ (2 : ℕ) (n + 1)]
    have hp : 0 < (2 : ℕ) ^ (n + 1) := by positivity
    omega

/-- Example 4. The induction runs on the last exponent. -/
theorem induction_geometric_sum {K : Type*} [Field K] (a r : K) (hr : r ≠ 1) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), a * r ^ j) = (a * r ^ (n + 1) - a) / (r - 1) := by
  have hden : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  induction n with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one, pow_one]
    apply (eq_div_iff hden).mpr
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, eq_div_iff hden, add_mul, div_mul_cancel₀ _ hden,
      pow_succ r (n + 1)]
    ring

/-- Example 5. The inequality also holds at zero. -/
theorem index_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 0 < (2 : ℕ) ^ n := by positivity
    rw [pow_succ]
    omega

/-- Example 6. The strict inequality starts at four. -/
theorem two_pow_lt_factorial_from_four (n : ℕ) (hn : 4 ≤ n) : 2 ^ n < n.factorial := by
  apply induction_from (P := fun k => 2 ^ k < k.factorial) 4 (by decide) ?_ n hn
  intro k hk ih
  rw [pow_succ, Nat.factorial_succ]
  calc
    2 ^ k * 2 < k.factorial * 2 := Nat.mul_lt_mul_of_pos_right ih (by decide)
    _ = 2 * k.factorial := Nat.mul_comm _ _
    _ ≤ (k + 1) * k.factorial := Nat.mul_le_mul_right _ (by omega)

def harmonicSum (n : ℕ) : ℚ := ∑ j ∈ Finset.range n, 1 / ((j : ℚ) + 1)

/-- Example 7. The next block of terms contributes at least one half. -/
private theorem harmonic_block_lower (k : ℕ) :
    (1 / 2 : ℚ) ≤ ∑ j ∈ Finset.range (2 ^ k), 1 / (((2 ^ k + j : ℕ) : ℚ) + 1) := by
  let m := (2 : ℕ) ^ k
  have hm : 0 < (m : ℚ) := by dsimp [m]; positivity
  change (1 / 2 : ℚ) ≤ ∑ j ∈ Finset.range m, 1 / (((m + j : ℕ) : ℚ) + 1)
  calc
    (1 / 2 : ℚ) = ∑ _j ∈ Finset.range m, 1 / (2 * (m : ℚ)) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' : j < m := Finset.mem_range.mp hj
      have hj'' : (j : ℚ) + 1 ≤ (m : ℚ) := by exact_mod_cast hj'
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith

theorem harmonic_at_powers_of_two (n : ℕ) :
    1 + (n : ℚ) / 2 ≤ harmonicSum (2 ^ n) := by
  induction n with
  | zero => norm_num [harmonicSum]
  | succ n ih =>
    have hb := harmonic_block_lower n
    rw [pow_succ, Nat.mul_two, harmonicSum, Finset.sum_range_add]
    change 1 + ((n + 1 : ℕ) : ℚ) / 2 ≤ harmonicSum (2 ^ n) + _ 
    push_cast at hb ⊢
    linarith

/-- Example 8. Working in integers states divisibility directly. -/
theorem three_dvd_cube_sub_self (n : ℕ) : (3 : ℤ) ∣ (n : ℤ) ^ 3 - n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨q + (n : ℤ) ^ 2 + n, ?_⟩
    push_cast
    linarith only [hq, show ((n : ℤ) + 1) ^ 3 - ((n : ℤ) + 1) =
      ((n : ℤ) ^ 3 - n) + 3 * ((n : ℤ) ^ 2 + n) by ring]

/-- Example 9. The step uses `8^2 - 7 = 57`. -/
theorem fifty_seven_dvd_power_sum (n : ℕ) :
    (57 : ℤ) ∣ 7 ^ (n + 2) + 8 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨7 * q + 8 ^ (2 * n + 1), ?_⟩
    rw [show n + 1 + 2 = (n + 2) + 1 by omega,
      show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_succ, pow_add (8 : ℤ)]
    calc
      (7 : ℤ) ^ (n + 2) * 7 + 8 ^ (2 * n + 1) * 8 ^ 2 =
          7 * (7 ^ (n + 2) + 8 ^ (2 * n + 1)) + 57 * 8 ^ (2 * n + 1) := by ring
      _ = 57 * (7 * q + 8 ^ (2 * n + 1)) := by rw [hq]; ring

/-- Example 10. The family of all subsets has cardinality two to the original size. -/
theorem induction_card_subsets {α : Type*} (S : Finset α) :
    S.powerset.card = 2 ^ S.card := Finset.card_powerset _

/-- Example 11, stated for arbitrary indexed families, including finite ones. -/
theorem complement_intersection_family {α ι : Type*} (A : ι → Set α) :
    (⋂ i, A i)ᶜ = ⋃ i, (A i)ᶜ := by
  classical
  ext x
  simp

end MathematicalInduction

end Rosen.DiscreteMaths.Chapter05

end

section

namespace Rosen.DiscreteMaths.Chapter05

section StrongInduction

/-- Strong induction on a tail of the naturals, as in Section 5.2. -/
theorem strong_induction_from (P : ℕ → Prop) (b : ℕ)
    (step : ∀ n, b ≤ n → (∀ k, b ≤ k → k < n → P k) → P n) :
    ∀ n, b ≤ n → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    exact step n hn (fun k hk hkn => ih k hkn hk)

/-- Ordinary induction can prove the cumulative assertion needed in strong induction. -/
theorem strong_induction_via_ordinary (P : ℕ → Prop)
    (step : ∀ n, (∀ k < n, P k) → P n) : ∀ n, P n := by
  have cumulative : ∀ n, ∀ k < n, P k := by
    intro n
    induction n with
    | zero => intro k hk; omega
    | succ n ih =>
      intro k hk
      by_cases h : k = n
      · subst k
        exact step n ih
      · exact ih k (by omega)
  exact fun n => step n (cumulative n)

/-- The well-ordering property for nonempty sets of natural numbers. -/
theorem nat_has_least (P : ℕ → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hk => Nat.find_min' h hk⟩

/-- The least-counterexample argument reconstructs strong induction from well-ordering. -/
theorem strong_induction_of_well_ordering
    (least : ∀ P : ℕ → Prop, (∃ k, P k) → ∃ m, P m ∧ ∀ k, P k → m ≤ k)
    (P : ℕ → Prop) (step : ∀ n, (∀ k < n, P k) → P n) :
    ∀ n, P n := by
  classical
  intro n
  by_contra hn
  obtain ⟨m, hm, hleast⟩ := least (fun k => ¬ P k) ⟨n, hn⟩
  exact hm <| step m fun k hk => by
    by_contra hPk
    exact (not_le_of_gt hk) (hleast k hPk)

/-- Conversely, a failure of well-ordering would give a strong-induction proof
that no element satisfies the predicate. -/
theorem well_ordering_of_strong_induction
    (strong : ∀ Q : ℕ → Prop, (∀ n, (∀ k < n, Q k) → Q n) → ∀ n, Q n)
    (P : ℕ → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  classical
  by_contra hn
  have hnone := strong (fun n => ¬ P n) fun n ih hPn =>
    hn ⟨n, hPn, fun k hPk => le_of_not_gt fun hk => ih k hk hPk⟩
  obtain ⟨n, hPn⟩ := h
  exact hnone n hPn

/-- Example 1: from two initial rungs and a two-rung step one can reach every positive rung. -/
theorem ladder_reachable (P : ℕ → Prop) (h₁ : P 1) (h₂ : P 2)
    (step : ∀ n, 1 ≤ n → P n → P (n + 2)) :
    ∀ n, 1 ≤ n → P n := by
  apply strong_induction_from
  intro n hn ih
  by_cases h : n = 1
  · simpa [h] using h₁
  by_cases h' : n = 2
  · simpa [h'] using h₂
  have hb : 1 ≤ n - 2 := by omega
  have he : n - 2 + 2 = n := by omega
  rw [← he]
  exact step (n - 2) hb (ih (n - 2) hb (by omega))

/-- Example 2: every integer greater than one is a product of primes,
represented by a list of its natural prime factors. -/
theorem prime_product_by_strong_induction (n : ℕ) (hn : 1 < n) :
    ∃ factors : List ℕ, (∀ p ∈ factors, p.Prime) ∧ factors.prod = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : n.Prime
    · exact ⟨[n], by simpa, by simp⟩
    obtain ⟨p, hPrime, hDvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    obtain ⟨q, hq⟩ := hDvd
    have hp2 := hPrime.two_le
    have hq0 : 0 < q := by
      by_contra! h
      interval_cases q
      simp at hq
      omega
    have hq1 : 1 < q := by
      by_contra! h
      have : q = 1 := by omega
      subst q
      simp at hq
      exact hp (hq ▸ hPrime)
    have hqn : q < n := by
      rw [hq]
      nlinarith [Nat.mul_le_mul_right q hp2]
    obtain ⟨qs, hqs, hprod⟩ := ih q hqn hq1
    refine ⟨p :: qs, ?_, by simp [hprod, hq]⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hPrime
    · exact hqs r hr

/-- A legal move in Example 3 removes matches from exactly one pile. -/
def MatchMove (p q : ℕ × ℕ) : Prop :=
  (q.1 < p.1 ∧ q.2 = p.2) ∨ (q.2 < p.2 ∧ q.1 = p.1)

/-- The second player can force the terminal position within the given number
of replies. The predicate quantifies over every legal move of the first player. -/
def MatchLosingWithin : ℕ → ℕ × ℕ → Prop
  | 0, p => p = (0, 0)
  | fuel + 1, p => p = (0, 0) ∨
      ∀ q, MatchMove p q → ∃ r, MatchMove q r ∧ MatchLosingWithin fuel r

theorem match_losing_more_fuel (fuel : ℕ) (p : ℕ × ℕ)
    (h : MatchLosingWithin fuel p) : MatchLosingWithin (fuel + 1) p := by
  induction fuel generalizing p with
  | zero => exact Or.inl h
  | succ n ih =>
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr fun q hq =>
        let ⟨r, hr, hc⟩ := h q hq
        ⟨r, hr, ih r hc⟩

theorem match_losing_fuel_mono {m n : ℕ} (h : m ≤ n) (p : ℕ × ℕ)
    (hp : MatchLosingWithin m p) : MatchLosingWithin n p := by
  induction h with
  | refl => exact hp
  | step _ ih => exact match_losing_more_fuel _ _ ih

/-- Example 3: mirroring the first player's move returns to a smaller equal pair. -/
theorem equal_piles_second_player_wins (n : ℕ) : MatchLosingWithin n (n, n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      apply Or.inr
      rintro ⟨a, b⟩ (⟨ha, hb⟩ | ⟨hb, ha⟩)
      · refine ⟨(a, a), Or.inr ⟨?_, rfl⟩, match_losing_fuel_mono (by omega) _ (ih a ha)⟩
        exact hb.symm ▸ ha
      · refine ⟨(b, b), Or.inl ⟨?_, rfl⟩, match_losing_fuel_mono (by omega) _ (ih b hb)⟩
        exact ha.symm ▸ hb

/-- Example 4: all amounts at least 12 cents use 4-cent and 5-cent stamps. -/
theorem postage_four_five (n : ℕ) (hn : 12 ≤ n) :
    ∃ a b : ℕ, 4 * a + 5 * b = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 16
    · interval_cases n
      · exact ⟨3, 0, rfl⟩
      · exact ⟨2, 1, rfl⟩
      · exact ⟨1, 2, rfl⟩
      · exact ⟨0, 3, rfl⟩
    · obtain ⟨a, b, hab⟩ := ih (n - 4) (by omega) (by omega)
      exact ⟨a + 1, b, by omega⟩

/-- The strong-induction component of the polygon triangulation argument.
The diagonal-splitting and gluing hypotheses encode the geometric steps,
and the conclusion counts the resulting triangles. -/
theorem triangulation_count_of_diagonal_split
    (Polygon : ℕ → Type*) (Triangulates : ∀ {n}, Polygon n → ℕ → Prop)
    (DiagonalSplit : ∀ {n l r}, Polygon n → Polygon l → Polygon r → Prop)
    (triangle : ∀ p : Polygon 3, Triangulates p 1)
    (split : ∀ {n} (p : Polygon n), 4 ≤ n →
      ∃ (l r : ℕ) (q : Polygon l) (s : Polygon r),
        3 ≤ l ∧ 3 ≤ r ∧ l + r = n + 2 ∧ DiagonalSplit p q s)
    (glue : ∀ {n l r a b : ℕ} (p : Polygon n) (q : Polygon l) (s : Polygon r),
      DiagonalSplit p q s → Triangulates q a → Triangulates s b → Triangulates p (a + b)) :
    ∀ n, 3 ≤ n → ∀ p : Polygon n, Triangulates p (n - 2) := by
  apply strong_induction_from
  intro n hn ih p
  by_cases h : n = 3
  · subst n
    exact triangle p
  obtain ⟨l, r, q, s, hl, hr, hsum, hsplit⟩ := split p (by omega)
  have hp := glue p q s hsplit (ih l hl (by omega) q) (ih r hr (by omega) s)
  rwa [show l - 2 + (r - 2) = n - 2 by omega] at hp

/-- Example 5: choose the least nonnegative candidate remainder using well-ordering. -/
theorem integer_division_via_well_ordering (a d : ℤ) (hd : 0 < d) :
    ∃ q r : ℤ, 0 ≤ r ∧ r < d ∧ a = d * q + r := by
  let P (n : ℕ) : Prop := ∃ q : ℤ, (n : ℤ) = a - d * q
  have hP : ∃ n, P n := by
    by_cases ha : 0 ≤ a
    · exact ⟨a.toNat, 0, by simp [Int.toNat_of_nonneg ha]⟩
    · have hnonneg : 0 ≤ a - d * a := by
        nlinarith [mul_nonneg (show 0 ≤ -a by omega) (show 0 ≤ d - 1 by omega)]
      exact ⟨(a - d * a).toNat, a, Int.toNat_of_nonneg hnonneg⟩
  obtain ⟨r, ⟨q, hq⟩, hmin⟩ := nat_has_least P hP
  refine ⟨q, r, by omega, ?_, by linarith⟩
  by_contra! hr
  have hnonneg : 0 ≤ (r : ℤ) - d := by omega
  have hsmaller : ((r : ℤ) - d).toNat < r := by omega
  have hP' : P (((r : ℤ) - d).toNat) := by
    refine ⟨q + 1, ?_⟩
    rw [Int.toNat_of_nonneg hnonneg, hq]
    ring
  exact (not_le_of_gt hsmaller) (hmin _ hP')

/-- Nonempty directed paths of tournament wins. -/
inductive TournamentPath {α : Type*} (wins : α → α → Prop) : α → α → Prop
  | edge {x y} : wins x y → TournamentPath wins x y
  | extend {x y z} : TournamentPath wins x y → wins y z → TournamentPath wins x z

/-- Example 6: a directed cycle in a round-robin tournament forces a three-cycle.
In the absence of three-cycles the pairwise win relation is transitive. -/
theorem tournament_three_cycle {α : Type*} (wins : α → α → Prop)
    (asym : ∀ {x y}, wins x y → ¬ wins y x)
    (total : ∀ {x y}, x ≠ y → wins x y ∨ wins y x)
    (cycle : ∃ x, TournamentPath wins x x) :
    ∃ x y z, wins x y ∧ wins y z ∧ wins z x := by
  classical
  by_contra htriangle
  have htrans {x y z : α} (hxy : wins x y) (hyz : wins y z) : wins x z := by
    have hxz : x ≠ z := by
      rintro rfl
      exact asym hxy hyz
    rcases total hxz with h | h
    · exact h
    · exact (htriangle ⟨x, y, z, hxy, hyz, h⟩).elim
  have path_win {x y : α} (h : TournamentPath wins x y) : wins x y := by
    induction h with
    | edge h => exact h
    | extend _ hyz ih => exact htrans ih hyz
  obtain ⟨x, hx⟩ := cycle
  exact asym (path_win hx) (path_win hx)

end StrongInduction

end Rosen.DiscreteMaths.Chapter05

end

section

namespace Rosen.DiscreteMaths.Chapter05

section StructuralInduction

/-- Example 1, with the closed form used to compute all further terms. -/
def recursiveThreeSequence : ℕ → ℕ
  | 0 => 3
  | n + 1 => 2 * recursiveThreeSequence n + 3

theorem recursiveThreeSequence_closed (n : ℕ) :
    recursiveThreeSequence n + 3 = 6 * 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [recursiveThreeSequence, pow_succ]
    omega

def structuralPower {M : Type*} [Monoid M] (a : M) : ℕ → M
  | 0 => 1
  | n + 1 => a * structuralPower a n

/-- Example 2: multiplication on the left defines the usual powers. -/
theorem structuralPower_eq_pow {M : Type*} [Monoid M] (a : M) (n : ℕ) :
    structuralPower a n = a ^ n := by
  induction n with
  | zero => simp [structuralPower]
  | succ n ih => rw [structuralPower, ih, pow_succ']

def recursivePartialSum {M : Type*} [AddCommMonoid M] (a : ℕ → M) : ℕ → M
  | 0 => a 0
  | n + 1 => recursivePartialSum a n + a (n + 1)

/-- Example 3: the recursion defines summation from zero through the endpoint. -/
theorem recursivePartialSum_eq_sum {M : Type*} [AddCommMonoid M] (a : ℕ → M) (n : ℕ) :
    recursivePartialSum a n = ∑ k ∈ Finset.range (n + 1), a k := by
  induction n with
  | zero => simp [recursivePartialSum]
  | succ n ih => simp only [recursivePartialSum, ih, Finset.sum_range_succ]

/-- The additive closure generated by three, as in Examples 5 and 10. -/
inductive GeneratedByThree : ℤ → Prop
  | three : GeneratedByThree 3
  | add {x y : ℤ} : GeneratedByThree x → GeneratedByThree y → GeneratedByThree (x + y)

theorem generatedByThree_iff (x : ℤ) : GeneratedByThree x ↔ 0 < x ∧ 3 ∣ x := by
  constructor
  · intro hx
    induction hx with
    | three => exact ⟨by decide, dvd_rfl⟩
    | add _ _ h₁ h₂ => exact ⟨add_pos h₁.1 h₂.1, dvd_add h₁.2 h₂.2⟩
  · rintro ⟨hp, k, rfl⟩
    have hk : 0 < k := by omega
    have build : ∀ n : ℕ, GeneratedByThree (3 * (n + 1 : ℤ)) := by
      intro n
      induction n with
      | zero => simpa using GeneratedByThree.three
      | succ n ih =>
        have he : 3 * ((n + 1 : ℕ) + 1 : ℤ) = 3 * (n + 1 : ℤ) + 3 := by push_cast; ring
        rw [he]
        exact GeneratedByThree.add ih GeneratedByThree.three
    have hcast : k = ((k.toNat - 1 : ℕ) : ℤ) + 1 := by omega
    nth_rewrite 1 [hcast]
    exact build (k.toNat - 1)

/-- A word generated by appending a symbol at the right, matching the book's recursion. -/
inductive RecursiveWord (α : Type*) where
  | empty : RecursiveWord α
  | snoc : RecursiveWord α → α → RecursiveWord α
  deriving Repr

def RecursiveWord.concat (u : RecursiveWord α) : RecursiveWord α → RecursiveWord α
  | .empty => u
  | .snoc v a => .snoc (u.concat v) a

def RecursiveWord.length : RecursiveWord α → ℕ
  | .empty => 0
  | .snoc w _ => w.length + 1

/-- Example 12: length is additive under concatenation. -/
theorem recursiveWord_length_concat (u v : RecursiveWord α) :
    (u.concat v).length = u.length + v.length := by
  induction v with
  | empty => simp [RecursiveWord.concat, RecursiveWord.length]
  | snoc v a ih => simp [RecursiveWord.concat, RecursiveWord.length, ih, Nat.add_assoc]

/-- The four binary connectives in the formula grammar of Example 8. -/
inductive RecursiveConnective where
  | conj | disj | impl | iff

inductive RecursiveFormula (α : Type*) where
  | truth : RecursiveFormula α
  | falsity : RecursiveFormula α
  | variable : α → RecursiveFormula α
  | neg : RecursiveFormula α → RecursiveFormula α
  | binary : RecursiveConnective → RecursiveFormula α → RecursiveFormula α → RecursiveFormula α

/-- Count the opening parentheses in the fully parenthesized representation. -/
def RecursiveFormula.leftParens : RecursiveFormula α → ℕ
  | .truth | .falsity | .variable _ => 0
  | .neg p => 1 + p.leftParens
  | .binary _ p q => 1 + p.leftParens + q.leftParens

/-- Count the closing parentheses in the fully parenthesized representation. -/
def RecursiveFormula.rightParens : RecursiveFormula α → ℕ
  | .truth | .falsity | .variable _ => 0
  | .neg p => p.rightParens + 1
  | .binary _ p q => p.rightParens + q.rightParens + 1

theorem recursiveFormula_equal_parentheses (p : RecursiveFormula α) :
    p.leftParens = p.rightParens := by
  induction p <;> simp_all [RecursiveFormula.leftParens, RecursiveFormula.rightParens] <;> omega

/-- A full binary tree is a leaf or a new root with two full subtrees. -/
inductive FullBinaryTree where
  | leaf
  | branch : FullBinaryTree → FullBinaryTree → FullBinaryTree
  deriving Repr

def FullBinaryTree.height : FullBinaryTree → ℕ
  | .leaf => 0
  | .branch l r => 1 + max l.height r.height

def FullBinaryTree.vertices : FullBinaryTree → ℕ
  | .leaf => 1
  | .branch l r => 1 + l.vertices + r.vertices

def FullBinaryTree.leaves : FullBinaryTree → ℕ
  | .leaf => 1
  | .branch l r => l.leaves + r.leaves

theorem fullBinaryTree_vertex_count (t : FullBinaryTree) :
    t.vertices ≤ 2 ^ (t.height + 1) - 1 := by
  have stronger : t.vertices + 1 ≤ 2 ^ (t.height + 1) := by
    induction t with
    | leaf => decide
    | branch l r ihl ihr =>
      let h := max l.height r.height
      have hl : 2 ^ (l.height + 1) ≤ 2 ^ (h + 1) :=
        Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (le_max_left _ _) _)
      have hr : 2 ^ (r.height + 1) ≤ 2 ^ (h + 1) :=
        Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (le_max_right _ _) _)
      have h₁ := ihl.trans hl
      have h₂ := ihr.trans hr
      change 1 + l.vertices + r.vertices + 1 ≤ 2 ^ (1 + h + 1)
      rw [show 1 + h + 1 = (h + 1) + 1 by omega, pow_succ]
      omega
  omega

/-- A full binary tree has one fewer vertex than twice its number of leaves. -/
theorem fullBinaryTree_vertices_leaves (t : FullBinaryTree) :
    t.vertices + 1 = 2 * t.leaves := by
  induction t with
  | leaf => rfl
  | branch l r ihl ihr =>
    simp only [FullBinaryTree.vertices, FullBinaryTree.leaves]
    omega

/-- The recurrence of Example 13 on two nonnegative indices. -/
def twoIndexRecurrence : ℕ → ℕ → ℕ
  | 0, 0 => 0
  | m + 1, 0 => twoIndexRecurrence m 0 + 1
  | m, n + 1 => twoIndexRecurrence m n + (n + 1)

theorem twoIndexRecurrence_formula (m n : ℕ) :
    twoIndexRecurrence m n = m + n * (n + 1) / 2 := by
  have h : 2 * twoIndexRecurrence m n = 2 * m + n * (n + 1) := by
    induction n with
    | zero =>
      induction m with
      | zero => simp [twoIndexRecurrence]
      | succ m ih => rw [twoIndexRecurrence, Nat.mul_add, ih]; omega
    | succ n ih =>
      rw [twoIndexRecurrence, Nat.mul_add, ih]
      ring
  omega

/-- Count Euclidean divisions, including the final division with zero remainder. -/
def euclideanDivisionCount (a b : ℕ) : ℕ :=
  if h : b = 0 then 0 else euclideanDivisionCount b (a % b) + 1
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

private theorem euclideanDivisionCount_fib_pair (a b : ℕ) (hab : b < a) :
    Nat.fib (euclideanDivisionCount a b + 2) ≤ a ∧
      Nat.fib (euclideanDivisionCount a b + 1) ≤ b + (if b = 0 then 1 else 0) := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hb : b = 0
    · subst b
      simpa [euclideanDivisionCount] using hab
    have hrem : a % b < b := Nat.mod_lt _ (by omega)
    have hsplit := Nat.mod_add_div a b
    have hdiv : 1 ≤ a / b := Nat.div_pos (by omega) (by omega)
    have hpred := ih (a % b) hrem b hrem
    rw [euclideanDivisionCount, dif_neg hb]
    simp only [if_neg hb, add_zero]
    refine ⟨?_, hpred.1⟩
    rw [Nat.fib_add_two]
    change Nat.fib (euclideanDivisionCount b (a % b) + 1) +
      Nat.fib (euclideanDivisionCount b (a % b) + 2) ≤ a
    by_cases hz : a % b = 0
    · have hstep : euclideanDivisionCount b (a % b) = 0 := by
        rw [hz, euclideanDivisionCount]; simp
      rw [hstep]
      have htwo : 2 ≤ a / b := by
        by_contra! hh
        have hq : a / b = 1 := by omega
        rw [hz, hq] at hsplit
        omega
      have hmul : b * 2 ≤ b * (a / b) := Nat.mul_le_mul_left _ htwo
      change 1 + 1 ≤ a
      omega
    · rw [if_neg hz, add_zero] at hpred
      have hmul : b ≤ b * (a / b) := by
        simpa using Nat.mul_le_mul_left b hdiv
      omega

private theorem fib_five_steps (n : ℕ) :
    10 * Nat.fib (n + 2) ≤ Nat.fib (n + 7) := by
  have h₂ : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h₃ : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have h₄ : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
  have h₅ : Nat.fib (n + 5) = Nat.fib (n + 3) + Nat.fib (n + 4) := Nat.fib_add_two
  have h₆ : Nat.fib (n + 6) = Nat.fib (n + 4) + Nat.fib (n + 5) := Nat.fib_add_two
  have h₇ : Nat.fib (n + 7) = Nat.fib (n + 5) + Nat.fib (n + 6) := Nat.fib_add_two
  have hmono : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_le_fib_succ
  omega

private theorem fib_decimal_growth (d : ℕ) : 10 ^ d ≤ Nat.fib (5 * d + 2) := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [pow_succ, mul_comm (10 ^ d) 10]
    have h := (Nat.mul_le_mul_left 10 ih).trans (fib_five_steps (5 * d))
    rwa [show 5 * (d + 1) + 2 = 5 * d + 7 by omega]

/-- Lamé's theorem: the division count is at most five times the decimal digit count. -/
theorem lame_euclidean_divisions {a b : ℕ} (hb : 0 < b) (hab : b ≤ a) :
    euclideanDivisionCount a b ≤ 5 * (Nat.digits 10 b).length := by
  have hd : b < 10 ^ (Nat.digits 10 b).length := Nat.lt_base_pow_length_digits (by decide)
  rcases eq_or_lt_of_le hab with he | hlt
  · subst a
    have hl : 0 < (Nat.digits 10 b).length := by
      by_contra! h
      have hz : (Nat.digits 10 b).length = 0 := by omega
      simp only [hz, pow_zero] at hd
      omega
    have h₁ : euclideanDivisionCount b b = 1 := by
      rw [euclideanDivisionCount, dif_neg (by omega), Nat.mod_self, euclideanDivisionCount]
      simp
    omega
  · have hf := (euclideanDivisionCount_fib_pair a b hlt).2
    simp only [if_neg (Nat.ne_of_gt hb), add_zero] at hf
    by_contra! hn
    have hk : 5 * (Nat.digits 10 b).length + 2 ≤ euclideanDivisionCount a b + 1 := by omega
    exact (not_le_of_gt hd) ((fib_decimal_growth _).trans ((Nat.fib_mono hk).trans hf))

end StructuralInduction

end Rosen.DiscreteMaths.Chapter05

end

section

namespace Rosen.DiscreteMaths.Chapter05
section RecursiveAlgorithms

/-- Algorithm 1. -/
def recursiveFactorial : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * recursiveFactorial n

theorem recursiveFactorial_correct (n : ℕ) : recursiveFactorial n = Nat.factorial n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [recursiveFactorial, Nat.factorial_succ, ih]

/-- Algorithm 2, with base case one as in Lean's natural powers. -/
def recursivePower {R : Type*} [Monoid R] (a : R) : ℕ → R
  | 0 => 1
  | n + 1 => a * recursivePower a n

theorem recursivePower_correct {R : Type*} [Monoid R] (a : R) (n : ℕ) :
    recursivePower a n = a ^ n := by
  induction n with
  | zero => simp [recursivePower]
  | succ n ih => rw [recursivePower, ih, pow_succ']

/-- Algorithm 3, with arguments in the textbook order. -/
def recursiveGCD (a b : ℕ) : ℕ :=
  if a = 0 then b else recursiveGCD (b % a) a
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero (by assumption))

theorem recursiveGCD_correct (a b : ℕ) : recursiveGCD a b = Nat.gcd a b := by
  fun_induction recursiveGCD
  · simp_all
  · rename_i a b h ih
    exact ih.trans (Nat.gcd_rec a b).symm

/-- Algorithm 4, using a remainder in the base case as well. -/
def recursiveModPower (b e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let x := recursiveModPower b (e / 2) m
    if e % 2 = 0 then (x * x) % m else (x * x * b) % m
termination_by e
decreasing_by omega

theorem recursiveModPower_correct (b e m : ℕ) :
    recursiveModPower b e m = b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [recursiveModPower]
    split_ifs with he hpar
    · simp [he]
    · rw [ih (e / 2) (by omega), ← Nat.mul_mod, ← pow_add]
      congr 2
      omega
    · rw [ih (e / 2) (by omega)]
      dsimp only
      calc
        _ = (((b ^ (e / 2) % m) * (b ^ (e / 2) % m)) % m * b) % m :=
          (Nat.mod_mul_mod _ _ _).symm
        _ = _ := by
          rw [← Nat.mul_mod (b ^ (e / 2)) (b ^ (e / 2)) m,
            Nat.mod_mul_mod, ← pow_add, ← pow_succ]
          congr 2
          omega

/-- Algorithm 5, with positive positions and zero for failure. -/
def recursiveLinearSearch {α : Type*} [DecidableEq α] (x : α) : List α → ℕ
  | [] => 0
  | y :: ys => if y = x then 1 else
      let i := recursiveLinearSearch x ys
      if i = 0 then 0 else i + 1

theorem recursiveLinearSearch_zero_iff {α : Type*} [DecidableEq α] (x : α) (xs : List α) :
    recursiveLinearSearch x xs = 0 ↔ x ∉ xs := by
  induction xs with
  | nil => simp [recursiveLinearSearch]
  | cons y ys ih =>
    by_cases h : y = x
    · simp [recursiveLinearSearch, h]
    · simp [recursiveLinearSearch, h, ih, Ne.symm h]

/-- Successful results identify the first matching position, counted from one. -/
theorem recursiveLinearSearch_eq_findIdx {α : Type*} [DecidableEq α]
    (x : α) (xs : List α) :
    recursiveLinearSearch x xs = ((xs.findIdx? (fun y => decide (y = x))).map (· + 1)).getD 0 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y = x
    · simp [recursiveLinearSearch, List.findIdx?_cons, h]
    · rw [recursiveLinearSearch, List.findIdx?_cons, if_neg h, ih]
      cases ys.findIdx? (fun y => decide (y = x)) <;> simp [h]

/-- Algorithm 6, with inclusive endpoints. Empty intervals return zero. -/
def recursiveBinarySearch (a : ℕ → ℤ) (x : ℤ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, lo, hi =>
    if hi < lo then 0 else
      let mid := (lo + hi) / 2
      if x = a mid then mid
      else if x < a mid ∧ lo < mid then recursiveBinarySearch a x fuel lo (mid - 1)
      else if a mid < x ∧ mid < hi then recursiveBinarySearch a x fuel (mid + 1) hi
      else 0

theorem recursiveBinarySearch_sound (a : ℕ → ℤ) (x : ℤ)
    (fuel lo hi i : ℕ) (h : recursiveBinarySearch a x fuel lo hi = i) (hi₀ : i ≠ 0) :
    lo ≤ i ∧ i ≤ hi ∧ a i = x := by
  induction fuel generalizing lo hi with
  | zero => simp_all [recursiveBinarySearch]
  | succ fuel ih =>
    simp only [recursiveBinarySearch] at h
    split at h
    · exact (hi₀ h.symm).elim
    · split at h
      · subst i
        exact ⟨by omega, by omega, by symm; assumption⟩
      · split at h
        · obtain ⟨hlo, hhi, hval⟩ := ih _ _ h
          exact ⟨hlo, by omega, hval⟩
        · split at h
          · obtain ⟨hlo, hhi, hval⟩ := ih _ _ h
            exact ⟨by omega, hhi, hval⟩
          · exact (hi₀ h.symm).elim

theorem recursiveBinarySearch_complete {a : ℕ → ℤ} (ha : StrictMono a)
    {fuel lo hi i : ℕ} (hlo : lo ≤ i) (hhi : i ≤ hi) (hf : hi - lo < fuel) :
    recursiveBinarySearch a (a i) fuel lo hi = i := by
  induction fuel generalizing lo hi with
  | zero => omega
  | succ fuel ih =>
    let mid := (lo + hi) / 2
    have hmid₁ : lo ≤ mid := by dsimp [mid]; omega
    have hmid₂ : mid ≤ hi := by dsimp [mid]; omega
    change (if hi < lo then 0 else
      if a i = a mid then mid
      else if a i < a mid ∧ lo < mid then recursiveBinarySearch a (a i) fuel lo (mid - 1)
      else if a mid < a i ∧ mid < hi then recursiveBinarySearch a (a i) fuel (mid + 1) hi
      else 0) = i
    rw [if_neg (by omega)]
    rcases lt_trichotomy i mid with hl | he | hr
    · rw [if_neg (ne_of_lt (ha hl)), if_pos ⟨ha hl, by omega⟩]
      exact ih (lo := lo) (hi := mid - 1) hlo (by omega) (by omega)
    · simp [he]
    · rw [if_neg (ne_of_gt (ha hr)), if_neg (fun h => (ha hr).not_gt h.1),
        if_pos ⟨ha hr, by omega⟩]
      exact ih (lo := mid + 1) (hi := hi) (by omega) hhi (by omega)

/-- Algorithm 7. -/
def recursiveFibonacci : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => recursiveFibonacci (n + 1) + recursiveFibonacci n

theorem recursiveFibonacci_correct (n : ℕ) : recursiveFibonacci n = Nat.fib n := by
  induction n using recursiveFibonacci.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 n ih₁ ih₂ => rw [recursiveFibonacci, Nat.fib_add_two, ih₁, ih₂, Nat.add_comm]

/-- Algorithm 8's loop state contains two adjacent terms. -/
def fibonacciLoop : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, state => state
  | n + 1, (x, y) => fibonacciLoop n (y, x + y)

def iterativeFibonacci : ℕ → ℕ
  | 0 => 0
  | n + 1 => (fibonacciLoop n (0, 1)).2

theorem fibonacciLoop_invariant (n k : ℕ) :
    fibonacciLoop n (Nat.fib k, Nat.fib (k + 1)) =
      (Nat.fib (k + n), Nat.fib (k + n + 1)) := by
  induction n generalizing k with
  | zero => simp [fibonacciLoop]
  | succ n ih =>
    rw [fibonacciLoop, ← Nat.fib_add_two, ih (k + 1)]
    congr 2 <;> omega

theorem iterativeFibonacci_correct (n : ℕ) : iterativeFibonacci n = Nat.fib n := by
  cases n with
  | zero => rfl
  | succ n =>
    have h := congrArg Prod.snd (fibonacciLoop_invariant n 0)
    simpa [iterativeFibonacci, Nat.zero_add] using h

/-- Counts the actual additions in the recursion tree of Algorithm 7. -/
def recursiveFibonacciAdditions : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => recursiveFibonacciAdditions (n + 1) + recursiveFibonacciAdditions n + 1

theorem recursiveFibonacciAdditions_exact (n : ℕ) :
    recursiveFibonacciAdditions n + 1 = Nat.fib (n + 1) := by
  induction n using recursiveFibonacciAdditions.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 n ih₁ ih₂ =>
    rw [recursiveFibonacciAdditions, Nat.fib_add_two (n := n + 1)]
    omega

/-- Algorithms 9 and 10, using the library's splitting and merging implementation. -/
def recursiveMergeSort (xs : List ℤ) : List ℤ := xs.mergeSort (· ≤ ·)

theorem recursiveMergeSort_correct (xs : List ℤ) :
    (recursiveMergeSort xs).SortedLE ∧ (recursiveMergeSort xs).Perm xs :=
  ⟨List.sortedLE_mergeSort, List.mergeSort_perm _ _⟩

/-- Counts comparisons in the two-head merge loop (Algorithm 10). -/
def mergeComparisons : List ℤ → List ℤ → ℕ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys =>
    if x ≤ y then 1 + mergeComparisons xs (y :: ys)
    else 1 + mergeComparisons (x :: xs) ys
termination_by xs ys => xs.length + ys.length
decreasing_by all_goals simp_wf

/-- Lemma 1: a merge of two nonempty lists needs at most the combined length minus one. -/
theorem mergeComparisons_bound (xs ys : List ℤ) :
    mergeComparisons xs ys ≤ xs.length + ys.length - 1 := by
  fun_induction mergeComparisons
  all_goals simp_all <;> omega

/-- The worst-case budget obtained by adding the merge bounds at each level
of the perfectly balanced recursion tree on `2^k` elements. -/
def balancedMergeBudget : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * balancedMergeBudget k + (2 ^ (k + 1) - 1)

theorem balancedMergeBudget_closed_form (k : ℕ) :
    balancedMergeBudget k + (2 ^ k - 1) = k * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hpos : 0 < 2 ^ k := by positivity
    rw [balancedMergeBudget, pow_succ]
    rw [show (k + 1) * (2 ^ k * 2) = 2 * (k * 2 ^ k) + 2 * 2 ^ k by ring]
    omega

theorem balancedMergeBudget_le (k : ℕ) :
    balancedMergeBudget k ≤ k * 2 ^ k := by
  have h := balancedMergeBudget_closed_form k
  omega

end RecursiveAlgorithms
end Rosen.DiscreteMaths.Chapter05

end

section

namespace Rosen.DiscreteMaths.Chapter05

/-- The comparison budget for the balanced split in Algorithm 9.
Each internal node uses the two-head merge bound from Algorithm 10. -/
def mergeSortComparisonBudget (n : ℕ) : ℕ :=
  if n ≤ 1 then 0
  else mergeSortComparisonBudget (n / 2) +
    mergeSortComparisonBudget ((n + 1) / 2) + (n - 1)
termination_by n
decreasing_by all_goals omega

theorem mergeSortComparisonBudget_le_mul (k n : ℕ) (hn : n ≤ 2 ^ k) :
    mergeSortComparisonBudget n ≤ n * k := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    rw [mergeSortComparisonBudget, if_pos hn]
    exact Nat.zero_le _
  | succ k ih =>
    rw [mergeSortComparisonBudget]
    split
    · exact Nat.zero_le _
    · have hbound : n ≤ 2 ^ k * 2 := by simpa only [pow_succ] using hn
      have hleft := ih (n / 2) (by omega)
      have hright := ih ((n + 1) / 2) (by omega)
      have hsum : n / 2 + (n + 1) / 2 = n := by omega
      calc
        _ ≤ (n / 2) * k + ((n + 1) / 2) * k + (n - 1) :=
          Nat.add_le_add_right (Nat.add_le_add hleft hright) _
        _ ≤ n * (k + 1) := by
          rw [← Nat.add_mul, hsum, Nat.mul_succ]
          omega

/-- For arbitrary lengths, the balanced recursion has a logarithmic number
of levels in its comparison budget. -/
theorem mergeSortComparisonBudget_logarithmic (n : ℕ) :
    mergeSortComparisonBudget n ≤ n * Nat.clog 2 n :=
  mergeSortComparisonBudget_le_mul _ n (Nat.le_pow_clog (by decide) n)

end Rosen.DiscreteMaths.Chapter05

end

section

namespace Rosen.DiscreteMaths.Chapter05

section Correctness

/-- Partial correctness: every terminating execution from a pre-state
satisfying `P` has a post-state satisfying `Q`. -/
def Hoare {S : Type*} (P : S → Prop) (run : S → S → Prop) (Q : S → Prop) : Prop :=
  ∀ s t, P s → run s t → Q t

def assignment {S : Type*} (f : S → S) : S → S → Prop := fun s t => t = f s

def sequential {S : Type*} (first second : S → S → Prop) : S → S → Prop :=
  fun s t => ∃ mid, first s mid ∧ second mid t

def branch {S : Type*} (guard : S → Prop) (yes no : S → S → Prop) : S → S → Prop :=
  fun s t => (guard s ∧ yes s t) ∨ (¬ guard s ∧ no s t)

theorem hoare_sequence {S : Type*} {P Q R : S → Prop} {first second : S → S → Prop}
    (h₁ : Hoare P first Q) (h₂ : Hoare Q second R) : Hoare P (sequential first second) R := by
  rintro s t hp ⟨mid, hfirst, hsecond⟩
  exact h₂ mid t (h₁ s mid hp hfirst) hsecond

theorem hoare_consequence {S : Type*} {P P' Q Q' : S → Prop} {run : S → S → Prop}
    (hp : ∀ s, P' s → P s) (h : Hoare P run Q) (hq : ∀ s, Q s → Q' s) :
    Hoare P' run Q' :=
  fun s t hs hr => hq t (h s t (hp s hs) hr)

theorem hoare_if_else {S : Type*} {P Q guard : S → Prop} {yes no : S → S → Prop}
    (hy : Hoare (fun s => P s ∧ guard s) yes Q)
    (hn : Hoare (fun s => P s ∧ ¬ guard s) no Q) :
    Hoare P (branch guard yes no) Q := by
  rintro s t hp (⟨hg, hr⟩ | ⟨hg, hr⟩)
  · exact hy s t ⟨hp, hg⟩ hr
  · exact hn s t ⟨hp, hg⟩ hr

theorem hoare_if {S : Type*} {P Q guard : S → Prop} {yes : S → S → Prop}
    (hy : Hoare (fun s => P s ∧ guard s) yes Q)
    (hn : ∀ s, P s → ¬ guard s → Q s) :
    Hoare P (branch guard yes (assignment id)) Q := by
  apply hoare_if_else hy
  rintro s t ⟨hs, hg⟩ h
  change t = s at h
  exact h.symm ▸ hn s hs hg

/-- Big-step semantics for a terminating while loop. -/
inductive WhileExec {S : Type*} (guard : S → Prop) (body : S → S → Prop) : S → S → Prop
  | done {s} : ¬ guard s → WhileExec guard body s s
  | step {s u t} : guard s → body s u → WhileExec guard body u t → WhileExec guard body s t

theorem hoare_while {S : Type*} {I guard : S → Prop} {body : S → S → Prop}
    (h : Hoare (fun s => I s ∧ guard s) body I) :
    Hoare I (WhileExec guard body) (fun t => ¬ guard t ∧ I t) := by
  intro s t hs hr
  induction hr with
  | done hg => exact ⟨hg, hs⟩
  | step hg hb _ ih => exact ih (h _ _ ⟨hs, hg⟩ hb)

/-- A strictly decreasing natural measure supplies termination for a functional loop body. -/
theorem while_terminates {S : Type*} (guard : S → Prop) (body : S → S)
    (measure : S → ℕ) (decreases : ∀ s, guard s → measure (body s) < measure s) :
    ∀ s, ∃ t, WhileExec guard (assignment body) s t := by
  intro s
  suffices h : ∀ n (s : S), measure s = n → ∃ t, WhileExec guard (assignment body) s t by
    exact h _ s rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hs
    by_cases hg : guard s
    · obtain ⟨t, ht⟩ := ih (measure (body s)) (hs ▸ decreases s hg) (body s) rfl
      exact ⟨t, .step hg rfl ht⟩
    · exact ⟨s, .done hg⟩

/-- Example 1 assigns `y := 2` and then `z := x + y`. -/
theorem two_assignments_example :
    Hoare (fun s : ℤ × ℤ × ℤ => s.1 = 1)
      (sequential (assignment fun s => (s.1, 2, s.2.2))
        (assignment fun s => (s.1, s.2.1, s.1 + s.2.1)))
      (fun t => t.2.2 = 3) := by
  rintro s _ hx ⟨_, rfl, rfl⟩
  simp [hx]

/-- Example 2, replacing the second entry if it is smaller. -/
theorem conditional_maximum_example :
    Hoare (fun _ : ℤ × ℤ => True)
      (branch (fun s => s.2 < s.1) (assignment fun s => (s.1, s.1)) (assignment id))
      (fun t => t.1 ≤ t.2) := by
  apply hoare_if
  · rintro s t _ rfl
    exact le_rfl
  · intro s _ hs
    exact le_of_not_gt hs

/-- Example 3, computing the absolute value by branching on the sign. -/
theorem conditional_absolute_value_example :
    Hoare (fun _ : ℤ × ℤ => True)
      (branch (fun s => s.1 < 0) (assignment fun s => (s.1, -s.1))
        (assignment fun s => (s.1, s.1)))
      (fun t => t.2 = |t.1|) := by
  apply hoare_if_else
  · rintro s t ⟨_, hs⟩ rfl
    exact (abs_of_neg hs).symm
  · rintro s t ⟨_, hs⟩ rfl
    exact (abs_of_nonneg (le_of_not_gt hs)).symm

/-- One iteration increments the index before updating the factorial accumulator. -/
def factorialStep (s : ℕ × ℕ) : ℕ × ℕ := (s.1 + 1, s.2 * (s.1 + 1))

theorem factorial_loop_total (n : ℕ) (hn : 0 < n) :
    (∃ t, WhileExec (fun s : ℕ × ℕ => s.1 < n) (assignment factorialStep) (1, 1) t) ∧
    ∀ t, WhileExec (fun s : ℕ × ℕ => s.1 < n) (assignment factorialStep) (1, 1) t →
      t = (n, n.factorial) := by
  constructor
  · apply while_terminates _ factorialStep (fun s => n - s.1)
    intro s hs
    simp only [factorialStep]
    omega
  · have hi : Hoare (fun s : ℕ × ℕ => (s.2 = s.1.factorial ∧ s.1 ≤ n) ∧ s.1 < n)
        (assignment factorialStep) (fun s => s.2 = s.1.factorial ∧ s.1 ≤ n) := by
      rintro s t ⟨⟨hf, _⟩, hl⟩ rfl
      refine ⟨?_, ?_⟩
      · simp [factorialStep, hf, Nat.factorial_succ, Nat.mul_comm]
      · exact Nat.succ_le_of_lt hl
    intro t ht
    obtain ⟨hstop, hv, hle⟩ := hoare_while hi (1, 1) t ⟨by decide, hn⟩ ht
    have hi' : t.1 = n := by omega
    exact Prod.ext hi' (by simpa [hi'] using hv)

/-- The loop in Example 5 adds the multiplicand once per iteration. -/
def multiplicationStep (m : ℤ) (s : ℕ × ℤ) : ℕ × ℤ := (s.1 + 1, s.2 + m)

theorem multiplication_loop_total (m : ℤ) (a : ℕ) :
    (∃ t, WhileExec (fun s : ℕ × ℤ => s.1 < a)
      (assignment (multiplicationStep m)) (0, 0) t) ∧
    ∀ t, WhileExec (fun s : ℕ × ℤ => s.1 < a)
      (assignment (multiplicationStep m)) (0, 0) t →
      t = (a, m * (a : ℤ)) := by
  constructor
  · apply while_terminates _ (multiplicationStep m) (fun s => a - s.1)
    intro s hs
    simp only [multiplicationStep]
    omega
  · have hi : Hoare
        (fun s : ℕ × ℤ => (s.2 = m * (s.1 : ℤ) ∧ s.1 ≤ a) ∧ s.1 < a)
        (assignment (multiplicationStep m)) (fun s => s.2 = m * (s.1 : ℤ) ∧ s.1 ≤ a) := by
      rintro s t ⟨⟨he, _⟩, hl⟩ rfl
      refine ⟨?_, Nat.succ_le_of_lt hl⟩
      simp [multiplicationStep, he, mul_add]
    intro t ht
    obtain ⟨hstop, hv, hle⟩ := hoare_while hi (0, 0) t (by simp) ht
    have hi' : t.1 = a := by omega
    exact Prod.ext hi' (by simpa [hi'] using hv)

theorem signed_multiplication_correct (m n : ℤ) (t : ℕ × ℤ)
    (ht : WhileExec (fun s : ℕ × ℤ => s.1 < n.natAbs)
      (assignment (multiplicationStep m)) (0, 0) t) :
    (if n < 0 then -t.2 else t.2) = m * n := by
  rw [(multiplication_loop_total m n.natAbs).2 t ht]
  by_cases hn : n < 0
  · have h : (n.natAbs : ℤ) = -n := by omega
    simp [hn, h]
  · have h : (n.natAbs : ℤ) = n := by omega
    simp [hn, h]

/-- Exercise 12: repeated subtraction maintains `d * q + r = a`. -/
theorem quotient_remainder_loop (a d : ℕ) (hd : 0 < d) :
    let step := fun s : ℕ × ℕ => (s.1 + 1, s.2 - d)
    let guard := fun s : ℕ × ℕ => d ≤ s.2
    (∃ t, WhileExec guard (assignment step) (0, a) t) ∧
      Hoare (fun s => d * s.1 + s.2 = a) (WhileExec guard (assignment step))
        (fun t => t.2 < d ∧ d * t.1 + t.2 = a) := by
  dsimp only
  constructor
  · apply while_terminates _ _ (fun s => s.2)
    intro s hs
    exact Nat.sub_lt (hd.trans_le hs) hd
  · have hinv : Hoare (fun s : ℕ × ℕ => d * s.1 + s.2 = a ∧ d ≤ s.2)
        (assignment fun s => (s.1 + 1, s.2 - d))
        (fun s => d * s.1 + s.2 = a) := by
      rintro s _ ⟨hi, hg⟩ rfl
      change d * (s.1 + 1) + (s.2 - d) = a
      rw [Nat.mul_succ]
      omega
    intro s t hs he
    obtain ⟨hn, ht⟩ := hoare_while hinv s t hs he
    exact ⟨Nat.lt_of_not_ge hn, ht⟩

/-- Exercise 13: the loop preserves the gcd and its second component decreases. -/
theorem euclidean_loop_total (a b : ℕ) :
    let step := fun s : ℕ × ℕ => (s.2, s.1 % s.2)
    let guard := fun s : ℕ × ℕ => s.2 ≠ 0
    (∃ t, WhileExec guard (assignment step) (a, b) t) ∧
      ∀ t, WhileExec guard (assignment step) (a, b) t → t = (Nat.gcd a b, 0) := by
  dsimp only
  constructor
  · apply while_terminates _ _ (fun s => s.2)
    intro s hs
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero hs)
  · have hi : Hoare
        (fun s : ℕ × ℕ => Nat.gcd s.1 s.2 = Nat.gcd a b ∧ s.2 ≠ 0)
        (assignment fun s => (s.2, s.1 % s.2))
        (fun s => Nat.gcd s.1 s.2 = Nat.gcd a b) := by
      rintro s _ ⟨hg, _⟩ rfl
      change Nat.gcd s.2 (s.1 % s.2) = Nat.gcd a b
      rw [Nat.gcd_comm s.2, ← Nat.gcd_rec s.2 s.1, Nat.gcd_comm s.2]
      exact hg
    intro t ht
    obtain ⟨hstop, hv⟩ := hoare_while hi (a, b) t rfl ht
    have hz : t.2 = 0 := not_not.mp hstop
    exact Prod.ext (by simpa [hz] using hv) hz

end Correctness

end Rosen.DiscreteMaths.Chapter05

end
