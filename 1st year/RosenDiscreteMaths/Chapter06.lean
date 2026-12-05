import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Rosen, Discrete Mathematics and Its Applications (8th edition)
## Chapter 6: Counting

Finite counting, pigeonhole principles, permutations, combinations,
binomial identities, and combinatorial generation. This module formalizes
core results and selected examples from Sections 6.1–6.6.
-/

section

open scoped BigOperators

namespace Rosen.DiscreteMaths.Chapter06

section CountingRules

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Two successive choices multiply their cardinalities. -/
theorem counting_product_rule :
    Fintype.card (A × B) = Fintype.card A * Fintype.card B := Fintype.card_prod A B

/-- The product rule for a family of choice sets. -/
theorem counting_indexed_product_rule {I : Type*} [Fintype I] [DecidableEq I]
    (C : I → Type*) [∀ i, Fintype (C i)] :
    Fintype.card ((i : I) → C i) = ∏ i, Fintype.card (C i) := Fintype.card_pi

/-- Mutually exclusive alternatives add their cardinalities. -/
theorem counting_sum_rule :
    Fintype.card (A ⊕ B) = Fintype.card A + Fintype.card B := Fintype.card_sum

/-- The sum rule over a family of mutually exclusive alternatives. -/
theorem counting_indexed_sum_rule {I : Type*} [Fintype I]
    (C : I → Type*) [∀ i, Fintype (C i)] :
    Fintype.card ((i : I) × C i) = ∑ i, Fintype.card (C i) := Fintype.card_sigma

theorem counting_subtraction_rule {T : Type*} [DecidableEq T] (s t : Finset T) :
    (s ∪ t).card = s.card + t.card - (s ∩ t).card := by
  have h := Finset.card_union_add_card_inter s t
  omega

/-- Equal-size nonempty fibers give the division rule. -/
theorem counting_division_rule (f : A → B) [DecidableEq B] (d : ℕ) (hd : 0 < d)
    (hf : ∀ y, Fintype.card {x : A // f x = y} = d) :
    Fintype.card B = Fintype.card A / d := by
  have h : Fintype.card A = Fintype.card B * d := by
    calc
      _ = Fintype.card ((y : B) × {x : A // f x = y}) :=
        Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
      _ = _ := by simp [Fintype.card_sigma, hf]
  rw [h, Nat.mul_div_cancel _ hd]

theorem counting_functions [DecidableEq A] :
    Fintype.card (A → B) = Fintype.card B ^ Fintype.card A := Fintype.card_fun

theorem counting_subsets {T : Type*} (s : Finset T) :
    s.powerset.card = 2 ^ s.card := Finset.card_powerset s

theorem counting_seven_bit_strings : Fintype.card (Fin 7 → Bool) = 128 := by
  simp

theorem counting_license_plates :
    Fintype.card ((Fin 3 → Fin 26) × (Fin 3 → Fin 10)) = 17576000 := by
  norm_num [Fintype.card_prod, Fintype.card_fun]

end CountingRules

section Pigeonhole

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Theorem 1: two distinct inputs share a value if there are fewer possible outputs. -/
theorem basic_pigeonhole (f : A → B) (h : Fintype.card B < Fintype.card A) :
    ∃ x y, x ≠ y ∧ f x = f y := Fintype.exists_ne_map_eq_of_card_lt f h

/-- Theorem 2 in threshold form: more than `k * n` objects force a fiber of size at least `n + 1`. -/
theorem generalized_pigeonhole (f : A → B) [DecidableEq B] (n : ℕ)
    (h : Fintype.card B * n < Fintype.card A) :
    ∃ y, n + 1 ≤ Fintype.card {x : A // f x = y} := by
  classical
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f h
  exact ⟨y, by simpa [Fintype.card_subtype] using Nat.succ_le_of_lt hy⟩

/-- The same principle with the exact ceiling-of-average lower bound. -/
theorem generalized_pigeonhole_ceiling (f : A → B) [DecidableEq B] [Nonempty B] :
    ∃ y, Fintype.card A ⌈/⌉ Fintype.card B ≤ Fintype.card {x : A // f x = y} := by
  classical
  let r := Fintype.card A ⌈/⌉ Fintype.card B
  by_cases h : r = 0
  · obtain ⟨y⟩ := ‹Nonempty B›
    exact ⟨y, by change r ≤ _; omega⟩
  · have hr : ¬ r ≤ r - 1 := by omega
    have hb : 0 < Fintype.card B := Fintype.card_pos
    have hm : Fintype.card B * (r - 1) < Fintype.card A := by
      apply lt_of_not_ge
      exact fun he => hr ((ceilDiv_le_iff_le_mul hb).mpr he)
    obtain ⟨y, hy⟩ := generalized_pigeonhole f (r - 1) hm
    exact ⟨y, by change r ≤ _; omega⟩

theorem duplicate_birthday (birthday : Fin 367 → Fin 366) :
    ∃ x y, x ≠ y ∧ birthday x = birthday y := basic_pigeonhole birthday (by simp)

theorem common_birth_month (month : Fin 100 → Fin 12) :
    ∃ y, 9 ≤ Fintype.card {x : Fin 100 // month x = y} :=
  generalized_pigeonhole month 8 (by simp)

end Pigeonhole

end Rosen.DiscreteMaths.Chapter06

end

section

namespace Rosen.DiscreteMaths.Chapter06

section MonotoneSubsequences

private def StartsChain {N : ℕ} {T : Type*} (a : Fin N → T) (R : T → T → Prop)
    (i : Fin N) (k : ℕ) : Prop :=
  ∃ e : Fin (k + 1) → Fin N, e 0 = i ∧ StrictMono e ∧
    ∀ x y, x < y → R (a (e x)) (a (e y))

private theorem singletonStartsChain {N : ℕ} {T : Type*} (a : Fin N → T)
    (R : T → T → Prop) (i : Fin N) : StartsChain a R i 0 := by
  refine ⟨fun _ => i, rfl, ?_, ?_⟩
  · intro x y h; omega
  · intro x y h; omega

private theorem startsChain_prepend {N k : ℕ} {T : Type*} {a : Fin N → T} {R : T → T → Prop}
    (htrans : ∀ {x y z}, R x y → R y z → R x z) {i j : Fin N}
    (hij : i < j) (hrel : R (a i) (a j)) (h : StartsChain a R j k) :
    StartsChain a R i (k + 1) := by
  obtain ⟨e, he, hemono, hechain⟩ := h
  refine ⟨Fin.cons i e, rfl, ?_, ?_⟩
  · intro x y
    refine Fin.cases ?_ (fun u => ?_) x <;>
      refine Fin.cases (by simp) (fun v h => ?_) y
    · simp only [Fin.cons_zero, Fin.cons_succ]
      exact hij.trans_le (he ▸ hemono.monotone (Fin.zero_le v))
    · simpa using hemono (Fin.succ_lt_succ_iff.mp h)
  · intro x y
    refine Fin.cases ?_ (fun u => ?_) x <;>
      refine Fin.cases (by simp) (fun v h => ?_) y
    · simp only [Fin.cons_zero, Fin.cons_succ]
      rcases eq_or_lt_of_le (Fin.zero_le v) with hv | hv
      · rwa [← hv, he]
      · exact htrans hrel (he ▸ hechain 0 v hv)
    · simpa using hechain u v (Fin.succ_lt_succ_iff.mp h)

/-- Erdős–Szekeres, as used in §6.2: a sequence with distinct entries of
length `n^2 + 1` has a strictly monotone subsequence of length `n + 1`. -/
theorem erdosSzekeres_monotone_subsequence {T : Type*} [LinearOrder T]
    (n : ℕ) (a : Fin (n ^ 2 + 1) → T) (ha : Function.Injective a) :
    ∃ e : Fin (n + 1) → Fin (n ^ 2 + 1), StrictMono e ∧
      (StrictMono (a ∘ e) ∨ StrictAnti (a ∘ e)) := by
  classical
  by_contra hn
  have hnone (i : Fin (n ^ 2 + 1)) :
      ¬ StartsChain a (· < ·) i n ∧ ¬ StartsChain a (· > ·) i n := by
    constructor
    · rintro ⟨e, _, hi, hm⟩
      exact hn ⟨e, hi, Or.inl (fun _ _ h => hm _ _ h)⟩
    · rintro ⟨e, _, hi, hm⟩
      exact hn ⟨e, hi, Or.inr (fun _ _ h => hm _ _ h)⟩
  have hmk (R : T → T → Prop) (hR : ∀ i, ¬ StartsChain a R i n) :
      ∃ f : Fin (n ^ 2 + 1) → Fin n, (∀ i, StartsChain a R i (f i).val) ∧
        (∀ i k, k ≤ n → StartsChain a R i k → k ≤ (f i).val) := by
    have hs (i : Fin (n ^ 2 + 1)) :
        StartsChain a R i (Nat.findGreatest (StartsChain a R i) n) :=
      Nat.findGreatest_spec (Nat.zero_le n) (singletonStartsChain a R i)
    have hlt (i : Fin (n ^ 2 + 1)) :
        Nat.findGreatest (StartsChain a R i) n < n :=
      lt_of_le_of_ne (Nat.findGreatest_le n) (fun h => hR i (Eq.mp (congrArg (StartsChain a R i) h) (hs i)))
    let f (i : Fin (n ^ 2 + 1)) : Fin n :=
      ⟨Nat.findGreatest (StartsChain a R i) n, hlt i⟩
    refine ⟨f, ?_, ?_⟩
    · intro i
      exact hs i
    · intro i k hk hh
      exact Nat.le_findGreatest hk hh
  obtain ⟨up, hu, humax⟩ := hmk (· < ·) (fun i => (hnone i).1)
  obtain ⟨down, hd, hdmax⟩ := hmk (· > ·) (fun i => (hnone i).2)
  let labels := fun i => (up i, down i)
  obtain ⟨i, j, hij, hl⟩ := Fintype.exists_ne_map_eq_of_card_lt labels (by simp [pow_two])
  have hdiff (i j : Fin (n ^ 2 + 1)) (hij : i < j) (heq : labels i = labels j) : False := by
    have hne : a i ≠ a j := fun h => hij.ne (ha h)
    rcases lt_or_gt_of_ne hne with h | h
    · have hnew := startsChain_prepend (a := a) (R := (· < ·)) lt_trans hij h (hu j)
      have hm := humax i _ (Nat.succ_le_of_lt (up j).isLt) hnew
      have he := congrArg (fun p : Fin n × Fin n => p.1.val) heq
      change (up i).val = (up j).val at he
      omega
    · have hnew := startsChain_prepend (a := a) (R := (· > ·)) (fun h₁ h₂ => lt_trans h₂ h₁) hij h (hd j)
      have hm := hdmax i _ (Nat.succ_le_of_lt (down j).isLt) hnew
      have he := congrArg (fun p : Fin n × Fin n => p.2.val) heq
      change (down i).val = (down j).val at he
      omega
  rcases lt_or_gt_of_ne hij with h | h
  · exact hdiff i j h hl
  · exact hdiff j i h hl.symm

end MonotoneSubsequences

end Rosen.DiscreteMaths.Chapter06

end

section

open scoped BigOperators

namespace Rosen.DiscreteMaths.Chapter06

section PermutationsAndCombinations

/-- An ordered selection without repetition is an embedding of its positions. -/
theorem permutation_count (n r : ℕ) :
    Fintype.card (Fin r ↪ Fin n) = n.descFactorial r := by
  simpa only [Fintype.card_fin] using
    (Fintype.card_embedding_eq (α := Fin r) (β := Fin n))

theorem permutation_factorial_formula {n r : ℕ} (hr : r ≤ n) :
    Fintype.card (Fin r ↪ Fin n) = n.factorial / (n - r).factorial :=
  (permutation_count n r).trans (Nat.descFactorial_eq_div hr)

/-- The r-combinations of a finite set are its r-element subsets. -/
theorem combination_count {α : Type*} (s : Finset α) (r : ℕ) :
    (s.powersetCard r).card = s.card.choose r :=
  Finset.card_powersetCard r s

theorem combination_factorial_formula {n r : ℕ} (hr : r ≤ n) :
    n.choose r = n.factorial / (r.factorial * (n - r).factorial) := by
  rw [← Nat.choose_mul_factorial_mul_factorial hr, mul_assoc,
    Nat.mul_div_cancel _ (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))]

theorem combination_complement {n r : ℕ} (hr : r ≤ n) :
    n.choose r = n.choose (n - r) := (Nat.choose_symm hr).symm

theorem permutation_count_via_combinations (n r : ℕ) :
    Fintype.card (Fin r ↪ Fin n) = r.factorial * n.choose r :=
  (permutation_count n r).trans (Nat.descFactorial_eq_factorial_mul_choose n r)

/-- Section 6.3 examples: medal assignments and five-card hands. -/
theorem medal_assignments : Fintype.card (Fin 3 ↪ Fin 8) = 336 := by
  rw [permutation_count]
  decide

theorem five_card_hands :
    (Finset.univ.powersetCard 5 : Finset (Finset (Fin 52))).card = 2598960 := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

/-- A bit string is identified with the subset of positions bearing a one. -/
def bitStringSubsetEquiv (n r : ℕ) :
    {b : Fin n → Bool // (Finset.univ.filter (fun i => b i = true)).card = r} ≃
      {s : Finset (Fin n) // s ∈ (Finset.univ.powersetCard r)} where
  toFun b := ⟨Finset.univ.filter (fun i => b.1 i = true),
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, b.2⟩⟩
  invFun s := ⟨fun i => decide (i ∈ s.1), by
    have he : Finset.univ.filter (fun i => decide (i ∈ s.1) = true) = s.1 := by
      ext i
      simp
    rw [he]
    exact (Finset.mem_powersetCard.mp s.2).2⟩
  left_inv b := by
    apply Subtype.ext
    funext i
    cases h : b.1 i <;> simp [h]
  right_inv s := by
    apply Subtype.ext
    ext i
    simp

theorem bitStrings_with_r_ones (n r : ℕ) :
    Fintype.card {b : Fin n → Bool // (Finset.univ.filter (fun i => b i = true)).card = r}
      = n.choose r := by
  rw [Fintype.card_congr (bitStringSubsetEquiv n r), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end PermutationsAndCombinations

section BinomialIdentities

/-- The binomial theorem, with the summation indexed by the exponent of y. -/
theorem binomial_theorem {R : Type*} [CommSemiring R] (x y : R) (n : ℕ) :
    (x + y) ^ n = ∑ j ∈ Finset.range (n + 1),
      (n.choose j : R) * x ^ (n - j) * y ^ j := by
  rw [add_comm x y, add_pow]
  apply Finset.sum_congr rfl
  intro j _
  ac_rfl

theorem binomial_row_sum (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), n.choose j) = 2 ^ n :=
  Nat.sum_range_choose n

theorem binomial_alternating_row_sum {n : ℕ} (hn : n ≠ 0) :
    (∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * (n.choose j : ℤ)) = 0 := by
  have h := add_pow (-1 : ℤ) 1 n
  simpa [hn] using h.symm

theorem binomial_weighted_row_sum (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), n.choose j * 2 ^ j) = 3 ^ n := by
  simpa using (binomial_theorem (1 : ℕ) 2 n).symm

/-- Pascal's identity in successor form, including the edge case. -/
theorem pascal_identity (n k : ℕ) :
    (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
  Nat.choose_succ_succ n k

theorem vandermonde_identity (m n r : ℕ) :
    (m + n).choose r =
      ∑ j ∈ Finset.range (r + 1), m.choose (r - j) * n.choose j := by
  rw [Nat.add_comm m n, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j _
  exact Nat.mul_comm _ _

theorem sum_binomial_squares (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (n.choose j) ^ 2) = (2 * n).choose n :=
  Nat.sum_range_choose_sq n

theorem hockey_stick_identity (n r : ℕ) :
    (n + 1).choose (r + 1) = ∑ j ∈ Finset.Icc r n, j.choose r :=
  (Nat.sum_Icc_choose n r).symm

end BinomialIdentities

end Rosen.DiscreteMaths.Chapter06

end

section

open scoped BigOperators

namespace Rosen.DiscreteMaths.Chapter06

section GeneralizedCounting

/-- A word of length `r` allows independent choices at each position. -/
theorem ordered_choices_with_repetition (n r : ℕ) :
    Fintype.card (Fin r → Fin n) = n ^ r := by simp

/-- An unordered choice with repetition is a multiset of the prescribed size. -/
theorem unordered_choices_with_repetition (n r : ℕ) :
    Fintype.card (Sym (Fin n) r) = (n + r - 1).choose r := by
  simpa only [Fintype.card_fin] using (Sym.card_sym_eq_choose (α := Fin n) r)

theorem unordered_choices_with_repetition_stars_bars (n r : ℕ) (hn : 0 < n) :
    Fintype.card (Sym (Fin n) r) = (n + r - 1).choose (n - 1) := by
  rw [unordered_choices_with_repetition, ← Nat.choose_symm (n := n + r - 1) (k := r) (by omega)]
  congr 1
  omega

/-- The multiplicity of each symbol is represented as a monomial exponent. -/
noncomputable def wordMultiplicity {A : Type*} [DecidableEq A] {n : ℕ} (w : Fin n → A) :
    A →₀ ℕ :=
  ∑ i, Finsupp.single (w i) 1

theorem wordMultiplicity_eq_count {A : Type*} [DecidableEq A] {n : ℕ} (w : Fin n → A) (a : A) :
    wordMultiplicity w a = (Finset.univ.filter fun i => w i = a).card := by
  classical
  simp [wordMultiplicity, Finsupp.finset_sum_apply, Finsupp.single_apply]

private theorem coefficient_counts_words {A : Type*} [Fintype A] [DecidableEq A]
    (n : ℕ) (d : A →₀ ℕ) :
    MvPolynomial.coeff d ((∑ a : A, MvPolynomial.X a : MvPolynomial A ℕ) ^ n) =
      (Finset.univ.filter fun w : Fin n → A => wordMultiplicity w = d).card := by
  classical
  rw [Fintype.sum_pow, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.X]
  simp_rw [← MvPolynomial.monomial_sum_one,
    MvPolynomial.coeff_monomial]
  simp [wordMultiplicity, Finset.sum_boole]

private theorem count_vector_exponent {A : Type*} [Fintype A] [DecidableEq A]
    (k : A → ℕ) :
    (∑ i : A, Finsupp.single i (k i)) = Finsupp.equivFunOnFinite.symm k := by
  ext a
  simp [Finsupp.finset_sum_apply, Finsupp.single_apply, Finsupp.equivFunOnFinite_symm_apply_apply]

private theorem coefficient_is_multinomial {A : Type*} [Fintype A] [DecidableEq A]
    (n : ℕ) (k : A → ℕ) (hk : ∑ a, k a = n) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm k)
      ((∑ a : A, MvPolynomial.X a : MvPolynomial A ℕ) ^ n) =
      Nat.multinomial Finset.univ k := by
  classical
  rw [Finset.sum_pow_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
  calc
    _ = ∑ v ∈ Finset.piAntidiag (Finset.univ : Finset A) n,
        if v = k then Nat.multinomial Finset.univ v else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [show (∏ i : A, (MvPolynomial.X i : MvPolynomial A ℕ) ^ v i) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm v) 1 by
        simp_rw [MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.monomial_sum_one,
          count_vector_exponent]]
      change MvPolynomial.coeff _ (MvPolynomial.C (Nat.multinomial Finset.univ v) *
        MvPolynomial.monomial _ 1) = _
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      simp only [Equiv.apply_eq_iff_eq]
      split <;> simp_all
    _ = _ := by
      rw [Finset.sum_ite_eq']
      simp [Finset.mem_piAntidiag, hk]

/-- Theorem 3 counts different words with a prescribed multiplicity of each
indistinguishable symbol. In Theorem 4, the same word assigns each distinguishable
object (its position in the word) to a distinguishable box (the symbol). -/
theorem fixed_multiplicity_word_count {A : Type*} [Fintype A] [DecidableEq A]
    (n : ℕ) (k : A → ℕ) (hk : ∑ a, k a = n) :
    (Finset.univ.filter fun w : Fin n → A =>
      ∀ a, (Finset.univ.filter fun i => w i = a).card = k a).card =
      n.factorial / ∏ a, (k a).factorial := by
  classical
  have h := (coefficient_counts_words (A := A) n (Finsupp.equivFunOnFinite.symm k)).symm.trans
    (coefficient_is_multinomial n k hk)
  rw [Nat.multinomial, hk] at h
  convert h using 2
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hw
    ext a
    simpa [wordMultiplicity_eq_count] using hw a
  · intro hw a
    simpa [wordMultiplicity_eq_count] using congrArg (fun d : A →₀ ℕ => d a) hw

/-- Theorem 4, stated directly as the cardinality of the type of assignments
with the specified number of distinguishable objects per box. -/
theorem fixed_box_assignment_count {A : Type*} [Fintype A] [DecidableEq A]
    (n : ℕ) (k : A → ℕ) (hk : ∑ a, k a = n) :
    Fintype.card {w : Fin n → A //
      ∀ a, (Finset.univ.filter fun i => w i = a).card = k a} =
      n.factorial / ∏ a, (k a).factorial := by
  rw [Fintype.card_subtype]
  exact fixed_multiplicity_word_count n k hk

/-- The multiplicities of S, C, U, and E in Example 7 give 420 arrangements. -/
theorem success_multinomial_value :
    Nat.factorial 7 / (Nat.factorial 3 * Nat.factorial 2 * Nat.factorial 1 * Nat.factorial 1) = 420 := by
  decide

/-- Example 9: ten indistinguishable balls in eight distinguishable boxes. -/
theorem ten_balls_eight_boxes : Fintype.card (Sym (Fin 8) 10) = 19448 := by
  rw [unordered_choices_with_repetition]
  decide

end GeneralizedCounting

end Rosen.DiscreteMaths.Chapter06

end

section

namespace Rosen.DiscreteMaths.Chapter06

section Generation

/-- Replace the rightmost tail entry larger than the pivot, returning that entry
and the modified tail. -/
def bumpPermutationPivot (x : ℕ) : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | y :: ys =>
    match bumpPermutationPivot x ys with
    | some (z, zs) => some (z, y :: zs)
    | none => if x < y then some (y, x :: ys) else none

theorem bumpPermutationPivot_perm {x z : ℕ} {ys zs : List ℕ}
    (h : bumpPermutationPivot x ys = some (z, zs)) :
    (z :: zs).Perm (x :: ys) := by
  induction ys generalizing z zs with
  | nil => simp [bumpPermutationPivot] at h
  | cons y ys ih =>
    cases hc : bumpPermutationPivot x ys with
    | none =>
      simp only [bumpPermutationPivot, hc] at h
      split at h
      · obtain ⟨rfl, rfl⟩ := Option.some.inj h |> Prod.mk.inj
        exact List.Perm.swap _ _ _
      · simp at h
    | some pair =>
      obtain ⟨u, us⟩ := pair
      obtain ⟨rfl, rfl⟩ := Option.some.inj (by simpa only [bumpPermutationPivot, hc] using h) |> Prod.mk.inj
      exact (List.Perm.swap _ _ _).trans (((ih hc).cons y).trans (List.Perm.swap _ _ _))

theorem bumpPermutationPivot_lt {x z : ℕ} {ys zs : List ℕ}
    (h : bumpPermutationPivot x ys = some (z, zs)) : x < z := by
  induction ys generalizing z zs with
  | nil => simp [bumpPermutationPivot] at h
  | cons y ys ih =>
    cases hc : bumpPermutationPivot x ys with
    | none =>
      simp only [bumpPermutationPivot, hc] at h
      split at h
      · rename_i hlt
        obtain ⟨rfl, rfl⟩ := Option.some.inj h |> Prod.mk.inj
        exact hlt
      · simp at h
    | some pair =>
      obtain ⟨u, us⟩ := pair
      obtain ⟨rfl, rfl⟩ := Option.some.inj (by simpa only [bumpPermutationPivot, hc] using h) |> Prod.mk.inj
      exact ih hc

/-- Algorithm 1. First try to advance in the suffix. Otherwise interchange
the pivot with the rightmost greater entry, then reverse the modified suffix. -/
def nextPermutation : List ℕ → Option (List ℕ)
  | [] => none
  | x :: xs =>
    match nextPermutation xs with
    | some ys => some (x :: ys)
    | none => (bumpPermutationPivot x xs).map fun (y, ys) => y :: ys.reverse

theorem nextPermutation_perm {xs ys : List ℕ} (h : nextPermutation xs = some ys) :
    ys.Perm xs := by
  induction xs generalizing ys with
  | nil => simp [nextPermutation] at h
  | cons x xs ih =>
    cases hr : nextPermutation xs with
    | some zs =>
      have he : x :: zs = ys := Option.some.inj (by simpa only [nextPermutation, hr] using h)
      subst ys
      exact (ih hr).cons x
    | none =>
      cases hp : bumpPermutationPivot x xs with
      | none => simp [nextPermutation, hr, hp] at h
      | some pair =>
        obtain ⟨z, zs⟩ := pair
        have he : z :: zs.reverse = ys :=
          Option.some.inj (by simpa only [nextPermutation, hr, hp, Option.map_some] using h)
        subst ys
        exact (List.reverse_perm zs).cons z |>.trans (bumpPermutationPivot_perm hp)

theorem nextPermutation_lex_increases {xs ys : List ℕ} (h : nextPermutation xs = some ys) :
    List.Lex (· < ·) xs ys := by
  induction xs generalizing ys with
  | nil => simp [nextPermutation] at h
  | cons x xs ih =>
    cases hr : nextPermutation xs with
    | some zs =>
      have he : x :: zs = ys := Option.some.inj (by simpa only [nextPermutation, hr] using h)
      subst ys
      exact .cons (ih hr)
    | none =>
      cases hp : bumpPermutationPivot x xs with
      | none => simp [nextPermutation, hr, hp] at h
      | some pair =>
        obtain ⟨z, zs⟩ := pair
        have he : z :: zs.reverse = ys :=
          Option.some.inj (by simpa only [nextPermutation, hr, hp, Option.map_some] using h)
        subst ys
        exact .rel (bumpPermutationPivot_lt hp)

theorem nextPermutation_text_example :
    nextPermutation [3, 6, 2, 5, 4, 1] = some [3, 6, 4, 1, 2, 5] := by decide

theorem nextPermutation_three_elements :
    nextPermutation [1, 2, 3] = some [1, 3, 2] ∧
    nextPermutation [1, 3, 2] = some [2, 1, 3] ∧
    nextPermutation [2, 1, 3] = some [2, 3, 1] ∧
    nextPermutation [2, 3, 1] = some [3, 1, 2] ∧
    nextPermutation [3, 1, 2] = some [3, 2, 1] ∧
    nextPermutation [3, 2, 1] = none := by decide

/-- Algorithm 2. Bits are in increasing order of significance. A carry past
the leftmost printed bit returns `none`. -/
def nextBitString : List Bool → Option (List Bool)
  | [] => none
  | false :: bs => some (true :: bs)
  | true :: bs => (nextBitString bs).map (false :: ·)

def bitStringValue : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitStringValue bs

theorem nextBitString_spec {bs cs : List Bool} (h : nextBitString bs = some cs) :
    cs.length = bs.length ∧ bitStringValue cs = bitStringValue bs + 1 := by
  induction bs generalizing cs with
  | nil => simp [nextBitString] at h
  | cons b bs ih =>
    cases b
    · have he : true :: bs = cs := Option.some.inj (by simpa only [nextBitString] using h)
      subst cs
      simp [bitStringValue]
      omega
    · cases hr : nextBitString bs with
      | none => simp [nextBitString, hr] at h
      | some ds =>
        have he : false :: ds = cs := Option.some.inj (by simpa only [nextBitString, hr, Option.map_some] using h)
        subst cs
        obtain ⟨hl, hv⟩ := ih hr
        simp [bitStringValue, hl, hv]
        omega

theorem nextBitString_none_iff (bs : List Bool) :
    nextBitString bs = none ↔ ∀ b ∈ bs, b = true := by
  induction bs with
  | nil => simp [nextBitString]
  | cons b bs ih =>
    cases b <;> simp [nextBitString, ih]

theorem nextBitString_text_example :
    nextBitString ([true, true, true, false, false, true, false, false, false, true] : List Bool) =
      some [false, false, false, true, false, true, false, false, false, true] := by decide

/-- Algorithm 3 on a strictly increasing list of elements in `1, …, n`.
Advance the rightmost possible entry and reset its suffix to consecutive values. -/
def nextCombination (n : ℕ) : List ℕ → Option (List ℕ)
  | [] => none
  | x :: xs =>
    match nextCombination n xs with
    | some ys => some (x :: ys)
    | none =>
      if x < n - xs.length then
        some ((x + 1) :: (List.range xs.length).map fun j => x + 2 + j)
      else none

theorem nextCombination_length (n : ℕ) {xs ys : List ℕ}
    (h : nextCombination n xs = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp [nextCombination] at h
  | cons x xs ih =>
    cases hr : nextCombination n xs with
    | some zs =>
      have he : x :: zs = ys := Option.some.inj (by simpa only [nextCombination, hr] using h)
      subst ys
      simp [ih hr]
    | none =>
      simp only [nextCombination, hr] at h
      split at h
      · injection h with he
        subst ys
        simp
      · simp at h

theorem nextCombination_lex_increases (n : ℕ) {xs ys : List ℕ}
    (h : nextCombination n xs = some ys) : List.Lex (· < ·) xs ys := by
  induction xs generalizing ys with
  | nil => simp [nextCombination] at h
  | cons x xs ih =>
    cases hr : nextCombination n xs with
    | some zs =>
      have he : x :: zs = ys := Option.some.inj (by simpa only [nextCombination, hr] using h)
      subst ys
      exact .cons (ih hr)
    | none =>
      simp only [nextCombination, hr] at h
      split at h
      · injection h with he
        subst ys
        exact .rel (Nat.lt_succ_self x)
      · simp at h

/-- Advancing preserves strict increase and the bounds of the underlying set.
A parameter `lo` also records the lower bound inherited by a suffix. -/
theorem nextCombination_valid (n lo : ℕ) {xs ys : List ℕ}
    (hs : xs.Pairwise (· < ·)) (hb : ∀ x ∈ xs, lo < x ∧ x ≤ n)
    (h : nextCombination n xs = some ys) :
    ys.Pairwise (· < ·) ∧ ∀ y ∈ ys, lo < y ∧ y ≤ n := by
  induction xs generalizing ys lo with
  | nil => simp [nextCombination] at h
  | cons x xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    have hx := hb x List.mem_cons_self
    cases hr : nextCombination n xs with
    | some zs =>
      have he : x :: zs = ys := Option.some.inj (by simpa only [nextCombination, hr] using h)
      subst ys
      have hb' : ∀ y ∈ xs, x < y ∧ y ≤ n :=
        fun y hy => ⟨hhead y hy, (hb y (List.mem_cons_of_mem x hy)).2⟩
      obtain ⟨hs', hz⟩ := ih x htail hb' hr
      refine ⟨List.pairwise_cons.mpr ⟨fun y hy => (hz y hy).1, hs'⟩, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact ⟨hx.1.trans (hz y hy).1, (hz y hy).2⟩
    | none =>
      simp only [nextCombination, hr] at h
      split at h
      · rename_i hroom
        injection h with he
        subst ys
        refine ⟨List.pairwise_cons.mpr ⟨?_, ?_⟩, ?_⟩
        · intro y hy
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
          omega
        · apply List.pairwise_lt_range.map
          intro a b hab
          omega
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · omega
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
            have hj' := List.mem_range.mp hj
            omega
      · simp at h

theorem nextCombination_text_example :
    nextCombination 6 [1, 2, 5, 6] = some [1, 3, 4, 5] := by decide

end Generation

end Rosen.DiscreteMaths.Chapter06

end
