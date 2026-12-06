module
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-! # Dummit and Foote, Abstract Algebra, Chapter 8 -/

@[expose] public section

namespace DummitFoote.Chapter08

variable {R : Type*}

section Euclidean

variable [EuclideanDomain R]

/-- §8.1, Proposition 1. A minimal nonzero element generates its ideal. -/
theorem euclidean_minimal_generator (I : Ideal R) (m : R) (hm : m ∈ I) (hm0 : m ≠ 0)
    (hmin : ∀ x ∈ I, x ≠ 0 → ¬ EuclideanDomain.r x m) :
    Ideal.span {m} = I := by
  apply le_antisymm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm))
  intro x hx
  rw [Ideal.mem_span_singleton, ← EuclideanDomain.mod_eq_zero]
  by_contra hnonzero
  exact hmin _ ((mod_mem_iff hm).2 hx) hnonzero (EuclideanDomain.mod_lt x hm0)

theorem euclidean_is_principal : IsPrincipalIdealRing R :=
  inferInstance

/-- Theorem 4, the coefficients computed by the extended Euclidean algorithm. -/
theorem extended_euclidean_identity [DecidableEq R] (a b : R) :
    EuclideanDomain.gcd a b =
      a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b :=
  EuclideanDomain.gcd_eq_gcd_ab a b

theorem euclidean_gcd_divisibility [DecidableEq R] (a b : R) :
    EuclideanDomain.gcd a b ∣ a ∧ EuclideanDomain.gcd a b ∣ b ∧
      ∀ c : R, c ∣ a → c ∣ b → c ∣ EuclideanDomain.gcd a b :=
  ⟨EuclideanDomain.gcd_dvd_left a b, EuclideanDomain.gcd_dvd_right a b,
    fun _ => EuclideanDomain.dvd_gcd⟩

/-- Proposition 5. The remainder modulo a minimal nonzero nonunit is zero or a unit. -/
theorem universal_side_divisor (h : ∃ a : R, a ≠ 0 ∧ ¬ IsUnit a) :
    ∃ b : R, b ≠ 0 ∧ ¬ IsUnit b ∧ ∀ a : R, a % b = 0 ∨ IsUnit (a % b) := by
  classical
  obtain ⟨b, hb, hmin⟩ := EuclideanDomain.r_wellFounded.has_min
    {a : R | a ≠ 0 ∧ ¬ IsUnit a} h
  refine ⟨b, hb.1, hb.2, fun a => ?_⟩
  by_cases ha : a % b = 0
  · exact Or.inl ha
  · exact Or.inr (by
      by_contra hu
      exact hmin _ ⟨ha, hu⟩ (EuclideanDomain.mod_lt a hb.1))

end Euclidean

section Principal

variable [CommRing R]

/-- Proposition 2. A generator of the two-element ideal is a gcd. -/
theorem generator_of_pair_is_gcd {a b d : R}
    (h : Ideal.span {d} = Ideal.span {a, b}) :
    d ∣ a ∧ d ∣ b ∧ ∀ c : R, c ∣ a → c ∣ b → c ∣ d := by
  refine ⟨Ideal.mem_span_singleton.mp (h ▸ Ideal.subset_span (by simp)),
    Ideal.mem_span_singleton.mp (h ▸ Ideal.subset_span (by simp)), ?_⟩
  intro c ha hb
  have hs : Ideal.span {a, b} ≤ Ideal.span {c} := by
    rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Ideal.mem_span_singleton.mpr ha
    · exact Ideal.mem_span_singleton.mpr hb
  exact Ideal.mem_span_singleton.mp (hs (h ▸ Ideal.subset_span (by simp)))

/-- Proposition 3. Equal principal ideals have associated generators in a domain. -/
theorem principal_generators_associated [IsDomain R] {a b : R}
    (h : Ideal.span {a} = Ideal.span {b}) : Associated a b :=
  Ideal.span_singleton_eq_span_singleton.mp h

/-- §8.2, Proposition 6, a Bézout combination in a PID. -/
theorem pid_bezout [IsPrincipalIdealRing R] (a b : R) :
    ∃ x y : R, x * a + y * b = IsBezout.gcd a b :=
  IsBezout.gcd_eq_sum a b

theorem bezout_of_pair_generator {a b d : R}
    (h : Ideal.span {d} = Ideal.span {a, b}) :
    ∃ x y : R, x * a + y * b = d :=
  Ideal.mem_span_pair.mp (h ▸ Ideal.subset_span (by simp))

theorem pid_nonzero_prime_is_maximal [IsDomain R] [IsPrincipalIdealRing R]
    (I : Ideal R) [I.IsPrime] (h : I ≠ ⊥) : I.IsMaximal :=
  IsPrime.to_maximal_ideal h

theorem polynomial_pid_implies_field [IsDomain R]
    [IsPrincipalIdealRing (Polynomial R)] : IsField R :=
  Ideal.IsField.of_isPrincipalIdealRing_polynomial

/-- Proposition 9, a Dedekind–Hasse norm implies the principal ideal property. -/
theorem principal_of_dedekind_hasse (norm : R → ℕ)
    (h : ∀ a b : R, a ≠ 0 → b ≠ 0 → b ∣ a ∨
      ∃ c ∈ Ideal.span ({a, b} : Set R), c ≠ 0 ∧ norm c < norm b) :
    IsPrincipalIdealRing R where
  principal I := by
    classical
    by_cases he : I = ⊥
    · rw [he]
      infer_instance
    · have hn : {x : R | x ∈ I ∧ x ≠ 0}.Nonempty := by
        by_contra hempty
        apply he
        rw [Submodule.eq_bot_iff]
        exact fun x hx => not_not.mp fun h0 => hempty ⟨x, hx, h0⟩
      obtain ⟨b, hb, hbmin⟩ := (measure norm).wf.has_min _ hn
      refine ⟨b, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb.1))⟩
      intro a ha
      by_cases ha0 : a = 0
      · simp [ha0]
      · apply Ideal.mem_span_singleton.mpr
        rcases h a b ha0 hb.2 with hd | ⟨c, hc, hc0, hlt⟩
        · exact hd
        · have hs : Ideal.span ({a, b} : Set R) ≤ I := by
            rw [Ideal.span_le]
            intro x hx
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            exact hx.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb.1)
          exact False.elim (hbmin c ⟨hs hc, hc0⟩ hlt)

end Principal

section Factorization
open UniqueFactorizationMonoid

variable [CommRing R] [IsDomain R]

/-- §8.3, Proposition 10. -/
theorem prime_element_irreducible {p : R} (h : Prime p) : Irreducible p :=
  h.irreducible

/-- Theorem 14, a PID is a UFD. -/
theorem pid_is_ufd [IsPrincipalIdealRing R] : UniqueFactorizationMonoid R :=
  inferInstance

omit [IsDomain R] in
/-- Propositions 11–12, valid for a UFD and hence also for a PID. -/
theorem ufd_prime_iff_irreducible [UniqueFactorizationMonoid R] {p : R} :
    Prime p ↔ Irreducible p :=
  UniqueFactorizationMonoid.irreducible_iff_prime.symm

theorem pid_factorization_exists [IsPrincipalIdealRing R] (a : R) (ha : a ≠ 0) :
    ∃ f : Multiset R, (∀ p ∈ f, Irreducible p) ∧ Associated f.prod a :=
  WfDvdMonoid.exists_factors a ha

omit [IsDomain R] in
theorem factorization_unique [UniqueFactorizationMonoid R] {f g : Multiset R}
    (hf : ∀ p ∈ f, Irreducible p) (hg : ∀ p ∈ g, Irreducible p)
    (h : Associated f.prod g.prod) : Multiset.Rel Associated f g :=
  UniqueFactorizationMonoid.factors_unique hf hg h

/-- Proposition 13, multiset intersection takes the minimum prime exponents. -/
theorem factor_intersection_gcd [UniqueFactorizationMonoid R] [NormalizationMonoid R]
    [DecidableEq R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    let d := (normalizedFactors a ∩ normalizedFactors b).prod
    d ∣ a ∧ d ∣ b ∧ ∀ c : R, c ∣ a → c ∣ b → c ∣ d := by
  let s := normalizedFactors a ∩ normalizedFactors b
  have hmem {x : R} (hx : x ∈ s) : x ∈ normalizedFactors a := (Multiset.mem_inter.mp hx).1
  have hir (x : R) (hx : x ∈ s) : Irreducible x :=
    UniqueFactorizationMonoid.irreducible_of_normalized_factor x (hmem hx)
  have hd : s.prod ≠ 0 := Multiset.prod_ne_zero (fun hx => (hir 0 hx).ne_zero rfl)
  have hfac : normalizedFactors s.prod = s := by
    rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq s hir]
    have hm : s.map normalize = s.map id := Multiset.map_congr rfl
      (fun x hx => UniqueFactorizationMonoid.normalize_normalized_factor x (hmem hx))
    simpa using hm
  refine ⟨(UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hd ha).2 ?_,
    (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hd hb).2 ?_, ?_⟩
  · rw [hfac]
    exact inf_le_left
  · rw [hfac]
    exact inf_le_right
  · intro c hca hcb
    have hc : c ≠ 0 := fun he => ha (zero_dvd_iff.mp (he ▸ hca))
    apply (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hc hd).2
    rw [hfac]
    exact le_inf
      ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hc ha).1 hca)
      ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hc hb).1 hcb)

/-- Corollary 15. -/
theorem integers_unique_factorization : UniqueFactorizationMonoid ℤ :=
  inferInstance

/-- Corollary 16. In a PID, the factor count gives a multiplicative Dedekind–Hasse norm. -/
theorem pid_has_multiplicative_dedekind_hasse [IsPrincipalIdealRing R] :
    ∃ N : R → ℕ, N 0 = 0 ∧ (∀ x ≠ 0, 0 < N x) ∧
      (∀ x y, N (x * y) = N x * N y) ∧
      (∀ a b : R, a ≠ 0 → b ≠ 0 → b ∣ a ∨
        ∃ c ∈ Ideal.span ({a, b} : Set R), c ≠ 0 ∧ N c < N b) := by
  classical
  let N (x : R) := if x = 0 then 0 else 2 ^ (factors x).card
  refine ⟨N, by simp [N], fun x hx => by simp [N, hx], ?_, ?_⟩
  · intro x y
    by_cases hx : x = 0
    · simp [N, hx]
    by_cases hy : y = 0
    · simp [N, hy]
    have hc := Multiset.card_eq_card_of_rel (factors_mul hx hy)
    simp only [N, hx, hy, mul_ne_zero hx hy, ite_false]
    rw [hc, Multiset.card_add, pow_add]
  · intro a b ha hb
    by_cases hab : b ∣ a
    · exact Or.inl hab
    · let d := IsBezout.gcd a b
      have hda : d ∣ a := IsBezout.gcd_dvd_left a b
      have hd : d ≠ 0 := fun h0 => ha (zero_dvd_iff.mp (h0 ▸ hda))
      have hmem : d ∈ Ideal.span ({a, b} : Set R) := by
        rw [← IsBezout.span_gcd]
        exact Ideal.subset_span (Set.mem_singleton d)
      obtain ⟨c, hc⟩ := IsBezout.gcd_dvd_right a b
      have hc0 : c ≠ 0 := fun h0 => hb (hc.trans (h0 ▸ mul_zero d))
      have hcu : ¬ IsUnit c := by
        rintro ⟨u, rfl⟩
        have hassoc : Associated d b := ⟨u, hc.symm⟩
        exact hab (hassoc.dvd_iff_dvd_left.mp hda)
      have hpos : 0 < (factors c).card :=
        Multiset.card_pos.mpr (fun he => hcu ((factors_eq_zero hc0).mp he))
      have hcount : (factors b).card = (factors d).card + (factors c).card := by
        rw [hc, ← Multiset.card_add]
        exact Multiset.card_eq_card_of_rel (factors_mul hd hc0)
      refine Or.inr ⟨d, hmem, hd, ?_⟩
      simp only [N, hd, hb, ite_false]
      exact Nat.pow_lt_pow_right (by decide) (by omega)

end Factorization

section SumsOfSquares

/-- Lemma 17, the congruence criterion expressed in the prime residue field. -/
theorem neg_one_square_mod_prime (p : ℕ) [Fact p.Prime] :
    IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3 :=
  ZMod.exists_sq_eq_neg_one_iff

theorem gaussian_prime_iff (p : ℕ) [Fact p.Prime] :
    Prime (p : GaussianInt) ↔ p % 4 = 3 :=
  GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p

/-- Existence direction of Proposition 18(1). -/
theorem prime_sum_two_squares {p : ℕ} [Fact p.Prime] (h : p % 4 ≠ 3) :
    ∃ a b : ℕ, p = a ^ 2 + b ^ 2 :=
  let ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq h; ⟨a, b, hab.symm⟩

theorem prime_sum_two_squares_iff {p : ℕ} [Fact p.Prime] :
    (∃ a b : ℕ, p = a ^ 2 + b ^ 2) ↔ p % 4 ≠ 3 := by
  constructor
  · rintro ⟨a, b, hab⟩ hp
    have hp4 : (p : ZMod 4) = 3 := by rw [← ZMod.natCast_mod p 4, hp]; rfl
    have hc : (p : ZMod 4) = (a : ZMod 4) ^ 2 + (b : ZMod 4) ^ 2 := by
      simpa only [Nat.cast_add, Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod 4)) hab
    have hno : ∀ x y : ZMod 4, x ^ 2 + y ^ 2 ≠ 3 := by decide
    exact hno _ _ (hc.symm.trans hp4)
  · exact prime_sum_two_squares

/-- Corollary 19, the prime exponents at primes congruent to three are even. -/
theorem sum_two_squares_iff (n : ℕ) :
    (∃ a b : ℕ, n = a ^ 2 + b ^ 2) ↔
      ∀ p ∈ n.primeFactors, p % 4 = 3 → Even (padicValNat p n) :=
  Nat.eq_sq_add_sq_iff

end SumsOfSquares

end DummitFoote.Chapter08
