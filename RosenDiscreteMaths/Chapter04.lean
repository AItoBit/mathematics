import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic
import Mathlib.Data.Nat.Factors
import Mathlib.RingTheory.Int.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.FieldTheory.Finite.Basic

/-!
# Rosen, Discrete Mathematics and Its Applications (8th edition)
## Chapter 4: Number Theory and Cryptography

Divisibility, integer representations, primes, congruences and their
applications, and the algebra of textbook cryptographic constructions.
This module formalizes core results and selected examples from Sections
4.1–4.6. The prime number theorem is recorded as a proposition.
-/

section

namespace Rosen.DiscreteMaths.Chapter04

section Divisibility

/-- Section 4.1, Theorem 1. Lean's divisibility convention also permits a zero divisor. -/
theorem integer_divisibility_laws (a b c : ℤ) :
    ((a ∣ b) → (a ∣ c) → a ∣ b + c) ∧
    ((a ∣ b) → a ∣ b * c) ∧
    ((a ∣ b) → (b ∣ c) → a ∣ c) :=
  ⟨dvd_add, fun h => h.trans (dvd_mul_right b c), dvd_trans⟩

theorem divisor_of_linear_combination {a b c : ℤ}
    (hb : a ∣ b) (hc : a ∣ c) (s t : ℤ) : a ∣ s * b + t * c := by
  obtain ⟨x, rfl⟩ := hb
  obtain ⟨y, rfl⟩ := hc
  exact ⟨s * x + t * y, by ring⟩

/-- Section 4.1, Theorem 2, with the quotient and remainder bundled as a pair. -/
theorem integer_division_unique (a d : ℤ) (hd : 0 < d) :
    ∃! qr : ℤ × ℤ, a = d * qr.1 + qr.2 ∧ 0 ≤ qr.2 ∧ qr.2 < d := by
  refine ⟨(a / d, a % d), ?_, ?_⟩
  · obtain ⟨h, hlo, hhi⟩ := (Int.ediv_emod_unique hd).mp
      (show a / d = a / d ∧ a % d = a % d from ⟨rfl, rfl⟩)
    exact ⟨by rw [add_comm]; exact h.symm, hlo, hhi⟩
  · rintro ⟨q, r⟩ ⟨h, hlo, hhi⟩
    obtain ⟨hq, hr⟩ := (Int.ediv_emod_unique (a := a) (q := q) (r := r) hd).mpr
      ⟨by simpa only [add_comm] using h.symm, hlo, hhi⟩
    exact Prod.ext hq.symm hr.symm

/-- Section 4.1, Theorem 3. Congruence means equality of remainders. -/
theorem congruent_iff_remainders (a b m : ℤ) :
    (a ≡ b [ZMOD m]) ↔ a % m = b % m := Iff.rfl

/-- Section 4.1, Theorem 4, using the orientation of the book's difference. -/
theorem congruent_iff_integer_multiple (a b m : ℤ) :
    (a ≡ b [ZMOD m]) ↔ ∃ k : ℤ, a = b + k * m := by
  rw [Int.modEq_comm, Int.modEq_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [mul_comm k m]; omega⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

/-- Section 4.1, Theorem 5. -/
theorem congruence_add_and_mul {a b c d m : ℤ}
    (h₁ : a ≡ b [ZMOD m]) (h₂ : c ≡ d [ZMOD m]) :
    (a + c ≡ b + d [ZMOD m]) ∧ (a * c ≡ b * d [ZMOD m]) :=
  ⟨h₁.add h₂, h₁.mul h₂⟩

theorem reduce_operands_before_arithmetic (a b m : ℤ) :
    (a + b) % m = (a % m + b % m) % m ∧
    (a * b) % m = (a % m * (b % m)) % m :=
  ⟨Int.add_emod .., Int.mul_emod ..⟩

theorem congruence_and_negative_division_examples :
    (17 ≡ 5 [ZMOD 6]) ∧ ¬ (24 ≡ 14 [ZMOD 6]) ∧
    (-11 : ℤ) / 3 = -4 ∧ (-11 : ℤ) % 3 = 1 := by decide

end Divisibility

section RadixArithmetic

/-- Least significant digit first. A positive numeral has no leading zero. -/
def RadixExpansion (b n : ℕ) (ds : List ℕ) : Prop :=
  ds ≠ [] ∧ (∀ d ∈ ds, d < b) ∧ (∀ h : ds ≠ [], ds.getLast h ≠ 0) ∧
    Nat.ofDigits b ds = n

/-- Section 4.2, Theorem 1. Euclidean division constructs the unique digit list. -/
theorem radix_expansion_unique (b n : ℕ) (hb : 1 < b) (hn : 0 < n) :
    ∃! ds, RadixExpansion b n ds := by
  refine ⟨Nat.digits b n, ⟨Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne',
    fun _ hd => Nat.digits_lt_base hb hd,
    fun _ => Nat.getLast_digit_ne_zero b hn.ne', Nat.ofDigits_digits b n⟩, ?_⟩
  rintro ds ⟨_, hd, hlast, hval⟩
  rw [← hval, Nat.digits_ofDigits b hb ds hd hlast]

theorem radix_examples :
    Nat.ofDigits 2 [1, 1, 1, 1, 1, 0, 1, 0, 1] = 351 ∧
    Nat.ofDigits 8 [6, 1, 0, 7] = 3598 ∧
    Nat.ofDigits 16 [11, 0, 14, 10, 2] = 175627 ∧
    Nat.digits 2 241 = [1, 0, 0, 0, 1, 1, 1, 1] := by decide

/-- Algorithm 1 obtains the next low digit as the remainder upon division. -/
theorem radix_expansion_step {b n : ℕ} (hb : 1 < b) (hn : n ≠ 0) :
    Nat.digits b n = n % b :: Nat.digits b (n / b) :=
  Nat.digits_eq_cons_digits_div hb hn

/-- Algorithm 2: consume low digits together, using zero for a missing digit. -/
def addBinaryDigits : List ℕ → List ℕ → ℕ → List ℕ
  | [], [], c => Nat.digits 2 c
  | a :: as, [], c =>
    (a + c) % 2 :: addBinaryDigits as [] ((a + c) / 2)
  | [], b :: bs, c =>
    (b + c) % 2 :: addBinaryDigits [] bs ((b + c) / 2)
  | a :: as, b :: bs, c =>
    (a + b + c) % 2 :: addBinaryDigits as bs ((a + b + c) / 2)

theorem add_binary_digits_correct (as bs : List ℕ) (c : ℕ) :
    Nat.ofDigits 2 (addBinaryDigits as bs c) = Nat.ofDigits 2 as + Nat.ofDigits 2 bs + c := by
  fun_induction addBinaryDigits
  all_goals
    simp only [Nat.ofDigits_digits, Nat.ofDigits_nil, Nat.ofDigits_cons, zero_add, add_zero, *] <;> omega

theorem add_binary_digits_example :
    addBinaryDigits [0, 1, 1, 1] [1, 1, 0, 1] 0 = [1, 0, 0, 1, 1] := by
  simp [addBinaryDigits]

/-- Algorithm 3 iterates over multiplier digits from least significant to most
significant. In base two each digit either skips or adds one shifted copy. -/
def shiftAddProduct (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d * a + 2 * shiftAddProduct a ds

theorem shift_add_correct (a : ℕ) (ds : List ℕ) :
    shiftAddProduct a ds = a * Nat.ofDigits 2 ds := by
  induction ds with
  | nil => simp [shiftAddProduct, Nat.ofDigits]
  | cons d ds ih => rw [shiftAddProduct, Nat.ofDigits_cons, ih]; ring

theorem shift_add_binary_example : shiftAddProduct 6 [1, 0, 1] = 30 := by decide

/-- The repeated-subtraction loop in Algorithm 4 on the magnitude of the dividend.
For a positive divisor the guard guarantees progress. -/
def divisionLoop (n d : ℕ) : ℕ × ℕ :=
  if 0 < d ∧ d ≤ n then
    let qr := divisionLoop (n - d) d
    (qr.1 + 1, qr.2)
  else (0, n)
termination_by n
decreasing_by omega

theorem division_loop_invariants (n d : ℕ) (hd : 0 < d) :
    d * (divisionLoop n d).1 + (divisionLoop n d).2 = n ∧
      (divisionLoop n d).2 < d := by
  fun_induction divisionLoop
  · rename_i h ih
    obtain ⟨he, hr⟩ := ih
    dsimp only [h]
    exact ⟨by rw [Nat.mul_add, Nat.mul_one]; omega, hr⟩
  · rename_i h
    exact ⟨by simp, by omega⟩

/-- Sign correction for Algorithm 4. For negative exact multiples, the quotient
is negated and the zero remainder stays unchanged. -/
def euclideanDivision (a : ℤ) (d : ℕ) : ℤ × ℤ :=
  let qr := divisionLoop a.natAbs d
  let q : ℤ := qr.1
  let r : ℤ := qr.2
  if a < 0 then
    if r = 0 then (-q, 0) else (-q - 1, (d : ℤ) - r)
  else (q, r)

theorem euclidean_division_correct (a : ℤ) (d : ℕ) (hd : 0 < d) :
    euclideanDivision a d = (a / (d : ℤ), a % (d : ℤ)) := by
  obtain ⟨hvalue, hr⟩ := division_loop_invariants a.natAbs d hd
  have hv : (d : ℤ) * ((divisionLoop a.natAbs d).1 : ℤ) +
      ((divisionLoop a.natAbs d).2 : ℤ) = (a.natAbs : ℤ) := by exact_mod_cast hvalue
  have hrlo : (0 : ℤ) ≤ ((divisionLoop a.natAbs d).2 : ℤ) := by omega
  have hrhi : ((divisionLoop a.natAbs d).2 : ℤ) < (d : ℤ) := by exact_mod_cast hr
  have hd' : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  let b := euclideanDivision a d
  obtain ⟨hq, hr'⟩ := (Int.ediv_emod_unique (a := a) (q := b.1) (r := b.2) hd').mpr (by
    dsimp only [b, euclideanDivision]
    split
    · rename_i ha
      have hmag : (a.natAbs : ℤ) = -a := by
        simpa only [Int.natAbs_neg] using Int.natAbs_of_nonneg (a := -a) (by omega)
      rw [hmag] at hv
      split
      · rename_i hz
        refine ⟨?_, le_rfl, hd'⟩
        change 0 + (d : ℤ) * (-((divisionLoop a.natAbs d).1 : ℤ)) = a
        rw [hz, add_zero] at hv
        simpa only [zero_add, mul_neg, neg_neg] using congrArg Neg.neg hv
      · rename_i hn
        refine ⟨?_, by omega, by omega⟩
        change (d : ℤ) - ((divisionLoop a.natAbs d).2 : ℤ) +
          (d : ℤ) * (-((divisionLoop a.natAbs d).1 : ℤ) - 1) = a
        linear_combination -hv
    · rename_i ha
      rw [Int.natAbs_of_nonneg (by omega)] at hv
      exact ⟨by simpa only [add_comm] using hv, hrlo, hrhi⟩)
  exact Prod.ext hq.symm hr'.symm

/-- Algorithm 5 by repeated squaring, consuming low binary digits first.
The empty suffix represents exponent zero. The exponent contribution and each
remaining recursive result are reduced modulo the modulus. -/
def binaryModularPower (m : ℤ) (b : ℤ) : List ℕ → ℤ
  | [] => 1 % m
  | d :: ds => ((b ^ d % m) * binaryModularPower m ((b * b) % m) ds) % m

theorem binary_modular_power_digits_correct (m b : ℤ) (ds : List ℕ) :
    binaryModularPower m b ds = b ^ (Nat.ofDigits 2 ds) % m := by
  induction ds generalizing b with
  | nil => simp [binaryModularPower, Nat.ofDigits]
  | cons d ds ih =>
    rw [binaryModularPower, ih]
    simp only [Nat.ofDigits, pow_add, pow_mul, pow_two]
    have hp := (Int.mod_modEq (b * b) m).pow (Nat.ofDigits 2 ds)
    have hh := (Int.mod_modEq (b ^ d) m).mul
      ((Int.mod_modEq (((b * b) % m) ^ Nat.ofDigits 2 ds) m).trans hp)
    exact hh.eq

/-- Modular exponentiation on an ordinary natural exponent. -/
def modularPower (b : ℤ) (n : ℕ) (m : ℤ) : ℤ :=
  binaryModularPower m (b % m) (Nat.digits 2 n)

theorem modular_power_correct (b : ℤ) (n : ℕ) (m : ℤ) :
    modularPower b n m = b ^ n % m := by
  unfold modularPower
  rw [binary_modular_power_digits_correct, Nat.ofDigits_digits]
  exact ((Int.mod_modEq b m).pow n).eq

theorem modular_power_example : modularPower 3 644 645 = 36 := by decide

end RadixArithmetic

end Rosen.DiscreteMaths.Chapter04

end

section

namespace Rosen.DiscreteMaths.Chapter04

section Primes

/-- Theorem 1: the unique ordered list of prime factors, with multiplicity. -/
theorem fundamental_arithmetic (n : ℕ) (hn : 1 < n) :
    ∃! l : List ℕ,
      l.Pairwise (· ≤ ·) ∧ l.prod = n ∧ ∀ p ∈ l, Nat.Prime p := by
  have hs := (Nat.primeFactorsList_sorted n).pairwise
  refine ⟨n.primeFactorsList, ⟨hs, Nat.prod_primeFactorsList (by omega),
    fun _ hp => Nat.prime_of_mem_primeFactorsList hp⟩, ?_⟩
  intro l hl
  exact List.Perm.eq_of_pairwise' hl.1 hs (Nat.primeFactorsList_unique hl.2.1 hl.2.2)

/-- Theorem 2, expressing the square-root bound without rounding or real casts. -/
theorem composite_prime_factor_bound {n : ℕ} (hn : 1 < n) (h : ¬ Nat.Prime n) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ p ^ 2 ≤ n :=
  ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n,
    Nat.minFac_sq_le_self (by omega) h⟩

/-- Theorem 3: every natural number has a larger prime. -/
theorem primes_unbounded (n : ℕ) : ∃ p : ℕ, n < p ∧ Nat.Prime p := by
  obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨p, by omega, hp⟩

/-- Statement of Theorem 4. The prime number theorem is stated here as a
proposition, and its proof is outside this module. -/
def PrimeNumberTheoremStatement : Prop :=
  Filter.Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x))
    Filter.atTop (nhds 1)

/-- Theorem 5, valid also when either input is zero. -/
theorem product_gcd_lcm (a b : ℕ) : a * b = Nat.gcd a b * Nat.lcm a b :=
  (Nat.gcd_mul_lcm a b).symm

/-- Lemma 1: an integral division step preserves the greatest common divisor. -/
theorem gcd_of_division_step (a b q r : ℤ) (h : a = b * q + r) :
    Int.gcd a b = Int.gcd b r := by
  rw [h, Int.gcd_comm _ b]
  apply Nat.dvd_antisymm
  · apply Int.dvd_gcd (Int.gcd_dvd_left ..)
    have hd : (Int.gcd b (b * q + r) : ℤ) ∣ b * q + r := Int.gcd_dvd_right ..
    have hb : (Int.gcd b (b * q + r) : ℤ) ∣ b * q :=
      dvd_mul_of_dvd_left (Int.gcd_dvd_left ..) q
    simpa using dvd_sub hd hb
  · apply Int.dvd_gcd (Int.gcd_dvd_left ..)
    exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left ..) q) (Int.gcd_dvd_right ..)

/-- Algorithm 1. Each recursive call strictly decreases the second argument. -/
def euclideanGCD (a b : ℕ) : ℕ :=
  if _hb : b = 0 then a else euclideanGCD b (a % b)
  termination_by b
  decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _hb)

theorem euclideanGCD_eq_gcd (a b : ℕ) : euclideanGCD a b = Nat.gcd a b := by
  rw [euclideanGCD]
  split_ifs with hb
  · simp [hb]
  · rw [euclideanGCD_eq_gcd b (a % b)]
    exact (Nat.gcd_comm b (a % b)).trans ((Nat.gcd_rec b a).symm.trans (Nat.gcd_comm b a))
  termination_by b
  decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero hb)

theorem euclideanGCD_example : euclideanGCD 662 414 = 2 := by
  rw [euclideanGCD_eq_gcd]
  decide

/-- Theorem 6: Bézout coefficients arise from the extended Euclidean algorithm. -/
theorem bezout_coefficients (a b : ℤ) :
    ∃ s t : ℤ, (Int.gcd a b : ℤ) = s * a + t * b := by
  exact ⟨Int.gcdA a b, Int.gcdB a b,
    by simpa only [mul_comm] using Int.gcd_eq_gcd_ab a b⟩

/-- Lemma 2: a factor coprime to the divisor can be canceled. -/
theorem dvd_of_coprime_product {a b c : ℤ} (h : Int.gcd a b = 1) (hd : a ∣ b * c) :
    a ∣ c :=
  Int.dvd_of_dvd_mul_right_of_gcd_one hd h

/-- Lemma 3: a prime dividing a product of integers divides some factor. -/
theorem prime_dvd_list_product {p : ℤ} (hp : Prime p) {l : List ℤ}
    (h : p ∣ l.prod) : ∃ a ∈ l, p ∣ a := by
  induction l with
  | nil => exact (hp.not_dvd_one h).elim
  | cons a l ih =>
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | hl
    · exact ⟨a, by simp, ha⟩
    · obtain ⟨b, hb, hd⟩ := ih hl
      exact ⟨b, by simp [hb], hd⟩

/-- Theorem 7: a common factor coprime to the modulus can be canceled. -/
theorem modEq_cancel_coprime {m a b c : ℤ} (hm : 0 < m)
    (hc : Int.gcd c m = 1) (h : a * c ≡ b * c [ZMOD m]) : a ≡ b [ZMOD m] := by
  have hmc : Int.gcd m c = 1 := (Int.gcd_comm m c).trans hc
  simpa [hmc] using h.cancel_right_div_gcd hm

end Primes

end Rosen.DiscreteMaths.Chapter04

end

section

namespace Rosen.DiscreteMaths.Chapter04

section SolvingCongruences

/-- Multiplication by an inverse solves the original linear congruence in both directions. -/
theorem linear_congruence_with_inverse {a b m u x : ℤ} (hu : a * u ≡ 1 [ZMOD m]) :
    a * x ≡ b [ZMOD m] ↔ x ≡ u * b [ZMOD m] := by
  constructor
  · intro h
    have h₁ := hu.mul_right x
    have h₂ := h.mul_left u
    rw [one_mul] at h₁
    rw [← mul_assoc, mul_comm u a] at h₂
    exact h₁.symm.trans h₂
  · intro h
    have h₁ := h.mul_left a
    rw [← mul_assoc] at h₁
    exact h₁.trans (by simpa only [one_mul] using hu.mul_right b)

/-- Any integer coprime to the modulus has an inverse, unique as a congruence class. -/
theorem modular_inverse_exists_unique_class {a m : ℤ} (hc : Int.gcd a m = 1) :
    ∃ u : ℤ, a * u ≡ 1 [ZMOD m] ∧ ∀ v : ℤ, a * v ≡ 1 [ZMOD m] → v ≡ u [ZMOD m] := by
  have hbez := Int.gcd_eq_gcd_ab a m
  rw [hc, Int.natCast_one] at hbez
  have h0 : m * Int.gcdB a m ≡ 0 [ZMOD m] := (dvd_mul_right m _).zero_modEq_int.symm
  have hu : a * Int.gcdA a m ≡ 1 [ZMOD m] := by
    have hh := h0.add_left (a * Int.gcdA a m)
    rw [← hbez, add_zero] at hh
    exact hh.symm
  refine ⟨Int.gcdA a m, hu, fun v hv => ?_⟩
  simpa only [mul_one] using (linear_congruence_with_inverse hu).mp hv

/-- For a modulus above one, the inverse has a unique representative between one and the modulus. -/
theorem modular_inverse_exists_unique_representative {a m : ℤ}
    (hc : Int.gcd a m = 1) (hm : 1 < m) :
    ∃! u : ℤ, 0 < u ∧ u < m ∧ a * u ≡ 1 [ZMOD m] := by
  obtain ⟨u, hu, huniq⟩ := modular_inverse_exists_unique_class hc
  obtain ⟨b, hb₀, hbm, hb⟩ := Int.existsUnique_equiv u (by omega : 0 < m)
  have hab := (hb.mul_left a).trans hu
  have hbpos : 0 < b := by
    by_contra! h
    have he : b = 0 := by omega
    rw [he, mul_zero] at hab
    have hmod : (0 : ℤ) % m = 1 % m := hab
    rw [Int.zero_emod, Int.emod_eq_of_lt (by decide : (0 : ℤ) ≤ 1) hm] at hmod
    contradiction
  refine ⟨b, ⟨hbpos, hbm, hab⟩, ?_⟩
  intro v hv
  obtain ⟨hv₀, hvm, hav⟩ := hv
  have he : v % m = b % m := (huniq v hav).trans hb.symm
  rwa [Int.emod_eq_of_lt hv₀.le hvm, Int.emod_eq_of_lt hb₀ hbm] at he

private theorem int_modEq_list_product_iff {ι : Type*} (m : ι → ℕ) (l : List ι)
    (h : l.Pairwise (fun i j => (m i).Coprime (m j))) (x y : ℤ) :
    x ≡ y [ZMOD ↑((l.map m).prod)] ↔ ∀ i ∈ l, x ≡ y [ZMOD ↑(m i)] := by
  induction l with
  | nil => simp [Int.ModEq]
  | cons i l ih =>
    have hi : (m i).Coprime (l.map m).prod := by
      rw [Nat.coprime_list_prod_right_iff]
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      exact (List.pairwise_cons.mp h).1 j hj
    simp only [List.map_cons, List.prod_cons, Int.natCast_mul]
    have hi' : (↑(m i) : ℤ).natAbs.Coprime (↑((l.map m).prod) : ℤ).natAbs := by
      simpa only [Int.natAbs_natCast] using hi
    rw [← Int.modEq_and_modEq_iff_modEq_mul hi', ih h.of_cons]
    simp

/-- Finite Chinese remainder theorem with arbitrary integer residues.
The representative is nonnegative and strictly below the product of the moduli. -/
theorem chinese_remainder_integer_list {ι : Type*} (m : ι → ℕ) (a : ι → ℤ) (l : List ι)
    (h : l.Pairwise (fun i j => (m i).Coprime (m j))) (hm : ∀ i ∈ l, 1 < m i) :
    ∃ x : ℤ, 0 ≤ x ∧ x < ↑((l.map m).prod) ∧
      (∀ i ∈ l, x ≡ a i [ZMOD ↑(m i)]) ∧
      ∀ y : ℤ, (∀ i ∈ l, y ≡ a i [ZMOD ↑(m i)]) → y ≡ x [ZMOD ↑((l.map m).prod)] := by
  let r (i : ι) := (a i % (m i : ℤ)).toNat
  let x := Nat.chineseRemainderOfList r m l h
  have hmod (i : ι) (hi : i ∈ l) : (x.val : ℤ) ≡ a i [ZMOD ↑(m i)] := by
    have hn : m i ≠ 0 := by have := hm i hi; omega
    have hnonneg : 0 ≤ a i % (m i : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hn)
    have hr : (r i : ℤ) = a i % (m i : ℤ) := Int.toNat_of_nonneg hnonneg
    have hx : (x.val : ℤ) ≡ ↑(r i) [ZMOD ↑(m i)] :=
      Int.natCast_modEq_iff.mpr (x.prop i hi)
    rw [hr] at hx
    exact hx.trans (by simp [Int.ModEq])
  refine ⟨(x.val : ℤ), Int.natCast_nonneg _, ?_, hmod, ?_⟩
  · exact_mod_cast Nat.chineseRemainderOfList_lt_prod r m l h (fun i hi => by
      have := hm i hi
      omega)
  · intro y hy
    exact (int_modEq_list_product_iff m l h y x.val).mpr
      (fun i hi => (hy i hi).trans (hmod i hi).symm)

/-- Fermat's little theorem in its two integer formulations. -/
theorem fermat_little_not_dvd {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    a ^ (p - 1) ≡ 1 [ZMOD ↑p] :=
  Int.ModEq.pow_card_sub_one_eq_one hp
    (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ha).symm)

theorem fermat_little_all_integers {p : ℕ} (hp : p.Prime) (a : ℤ) :
    a ^ p ≡ a [ZMOD ↑p] :=
  Int.ModEq.pow_prime_eq_self hp a

theorem fermat_remainder_example : (7 : ℤ) ^ (222 : ℕ) % 11 = 5 := by decide

end SolvingCongruences

section CongruenceApplications

/-- Linear congruential sequence, indexed from the seed at step zero. -/
def congruentialTerm (modulus multiplier increment seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | n + 1 => (multiplier * congruentialTerm modulus multiplier increment seed n + increment) % modulus

theorem congruential_remainder_lt (m a c seed n : ℕ) (hm : 0 < m) :
    congruentialTerm m a c seed (n + 1) < m := Nat.mod_lt _ hm

theorem congruential_cycle_example :
    (List.range 10).map (congruentialTerm 9 7 4 3) = [3, 7, 8, 6, 1, 2, 0, 4, 5, 3] := by decide

theorem congruential_period_example (n : ℕ) :
    congruentialTerm 9 7 4 3 (9 + n) = congruentialTerm 9 7 4 3 n := by
  induction n with
  | zero => decide
  | succ n ih => change (7 * congruentialTerm 9 7 4 3 (9 + n) + 4) % 9 =
                        (7 * congruentialTerm 9 7 4 3 n + 4) % 9
                 rw [ih]

/-- The chapter's remainder hash, with a bound for every key. -/
def remainderHash (slots key : ℕ) := key % slots

theorem remainderHash_lt {slots : ℕ} (hs : 0 < slots) (key : ℕ) :
    remainderHash slots key < slots := Nat.mod_lt key hs

theorem remainderHash_collision {slots : ℕ} (hs : 0 < slots) (key : ℕ) :
    key ≠ key + slots ∧ remainderHash slots key = remainderHash slots (key + slots) := by
  exact ⟨by omega, by simp [remainderHash]⟩

/-- Even-total parity check bit. The sum is over input bits encoded as zero and one. -/
def parityCheckBit (bits : List Bool) : ℕ :=
    (bits.map Bool.toNat).sum % 2

theorem parityCheckBit_even_total (bits : List Bool) :
    ((bits.map Bool.toNat).sum + parityCheckBit bits) % 2 = 0 := by
  unfold parityCheckBit
  omega

theorem parityCheckBit_examples :
    parityCheckBit [false, true, true, false, false, true, false] = 1 ∧
    parityCheckBit [true, true, false, true, false, true, true] ≠ 0 := by decide

/-- UPC weighting, with the first printed digit at index zero. -/
def upcWeightedSum (digits : List ℕ) : ℕ :=
  (digits.zipIdx.map fun (digit, i) => (if i % 2 = 0 then 3 else 1) * digit).sum

def upcCheckDigit (digits : List ℕ) : ℕ := (10 - upcWeightedSum digits % 10) % 10

theorem upcCheckDigit_congr (digits : List ℕ) :
    (upcWeightedSum digits + upcCheckDigit digits) % 10 = 0 := by
  unfold upcCheckDigit
  omega

theorem upc_examples :
    upcCheckDigit [7,9,3,5,7,3,4,3,1,0,4] = 2 ∧
    upcWeightedSum [0,4,1,3,3,1,0,2,1,6,4,1] % 10 = 4 := by decide

/-- ISBN-10 weighted sum, where ten is the value of the letter X. -/
def isbnWeightedSum (digits : List ℕ) : ℕ :=
  (digits.zipIdx.map fun (digit, i) => (i + 1) * digit).sum

def isbnCheckDigit (digits : List ℕ) : ℕ := isbnWeightedSum digits % 11

theorem isbnCheckDigit_congr (digits : List ℕ) :
    (isbnWeightedSum digits + 10 * isbnCheckDigit digits) % 11 = 0 := by
  unfold isbnCheckDigit
  omega

theorem isbn_examples :
    isbnCheckDigit [0,0,7,2,8,8,0,0,8] = 2 ∧
    isbnWeightedSum [0,8,4,9,3,0,1,4,9,10] % 11 = 2 := by decide

/-- A nonzero integer strictly between minus eleven and eleven is not
divisible by eleven. -/
private theorem eleven_not_dvd_of_small {a : ℤ}
    (h₁ : -11 < a) (h₂ : a < 11) (ha : a ≠ 0) : ¬ (11 : ℤ) ∣ a := by
  rintro ⟨q, hq⟩
  omega

private theorem isbn_product_not_dvd {a b : ℤ}
    (ha : ¬ (11 : ℤ) ∣ a) (hb : ¬ (11 : ℤ) ∣ b) :
    ¬ (11 : ℤ) ∣ a * b := by
  intro h
  have hp : Prime (11 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_eleven
  rcases hp.dvd_mul.mp h with h' | h'
  · exact ha h'
  · exact hb h'

/-- Changing one ISBN digit by a nonzero amount of magnitude at most ten
changes a valid weighted checksum to a nonzero residue. -/
theorem isbn_single_digit_error {checksum place delta : ℤ}
    (h : checksum ≡ 0 [ZMOD 11]) (hp₀ : 1 ≤ place) (hp₁ : place ≤ 10)
    (hd₀ : -10 ≤ delta) (hd₁ : delta ≤ 10) (hd : delta ≠ 0) :
    ¬ (checksum + place * delta ≡ 0 [ZMOD 11]) := by
  intro he
  have hzero : place * delta ≡ 0 [ZMOD 11] :=
    h.add_left_cancel (by simpa only [add_zero] using he)
  exact isbn_product_not_dvd
    (eleven_not_dvd_of_small (by omega) (by omega) (by omega) : ¬ (11 : ℤ) ∣ place)
    (eleven_not_dvd_of_small (by omega) (by omega) hd) (Int.modEq_zero_iff_dvd.mp hzero)

/-- Swapping unequal digits at distinct positions changes a valid ISBN checksum.
The displayed increment is the sum of the two changed weighted terms. -/
theorem isbn_transposition_error {checksum j k x y : ℤ}
    (h : checksum ≡ 0 [ZMOD 11])
    (hj₀ : 1 ≤ j) (hj₁ : j ≤ 10) (hk₀ : 1 ≤ k) (hk₁ : k ≤ 10) (hjk : j ≠ k)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 10) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 10) (hxy : x ≠ y) :
    ¬ (checksum + (j * y - j * x) + (k * x - k * y) ≡ 0 [ZMOD 11]) := by
  intro he
  have hh : checksum + (j * y - j * x) + (k * x - k * y) =
      checksum + (j - k) * (y - x) := by ring
  rw [hh] at he
  have hzero : (j - k) * (y - x) ≡ 0 [ZMOD 11] :=
    h.add_left_cancel (by simpa only [add_zero] using he)
  exact isbn_product_not_dvd
    (eleven_not_dvd_of_small (by omega) (by omega) (by omega) : ¬ (11 : ℤ) ∣ j - k)
    (eleven_not_dvd_of_small (by omega) (by omega) (by omega) : ¬ (11 : ℤ) ∣ y - x)
    (Int.modEq_zero_iff_dvd.mp hzero)

end CongruenceApplications

end Rosen.DiscreteMaths.Chapter04

end

section

namespace Rosen.DiscreteMaths.Chapter04

section Cryptography

/-- A shift of the alphabet, with letters represented by residues modulo 26. -/
def shiftCipher (k : ZMod 26) : ZMod 26 ≃ ZMod 26 where
  toFun p := p + k
  invFun c := c - k
  left_inv p := add_sub_cancel_right p k
  right_inv c := sub_add_cancel c k

theorem caesar_cipher_example : shiftCipher 3 23 = 0 := by decide

/-- Multiplication by a unit followed by translation gives the affine cipher. -/
def affineCipher (a : (ZMod 26)ˣ) (b : ZMod 26) : ZMod 26 ≃ ZMod 26 where
  toFun p := (a : ZMod 26) * p + b
  invFun c := (↑a⁻¹ : ZMod 26) * (c - b)
  left_inv p := by
    dsimp only
    rw [add_sub_cancel_right, a.inv_mul_cancel_left]
  right_inv c := by
    dsimp only
    rw [a.mul_inv_cancel_left, sub_add_cancel]

/-- The affine map is bijective exactly for keys coprime to the alphabet size. -/
theorem affine_cipher_bijective_iff (a : ℕ) (b : ZMod 26) :
    Function.Bijective (fun p : ZMod 26 => (a : ZMod 26) * p + b) ↔ a.Coprime 26 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.2 (1 + b)
    have hx' : (a : ZMod 26) * x = 1 := add_right_cancel hx
    exact (ZMod.isUnit_iff_coprime a 26).mp (isUnit_iff_exists_inv.mpr ⟨x, hx'⟩)
  · intro h
    simpa [affineCipher, ZMod.coe_unitOfCoprime] using
      (affineCipher (ZMod.unitOfCoprime a h) b).bijective

theorem affine_cipher_example : (7 * 10 + 3 : ZMod 26) = 21 := by decide

/-- A block permutation rearranges the positions without altering their entries. -/
def transposeBlock {α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin n → α) ≃ (Fin n → α) where
  toFun text := text ∘ σ.symm
  invFun text := text ∘ σ
  left_inv text := by funext i; simp [Function.comp_def]
  right_inv text := by funext i; simp [Function.comp_def]

/-- A positive exponent equal to one modulo `p - 1` fixes every residue
modulo a prime, including zero. -/
private theorem prime_power_fixes_residue {p : ℕ} [Fact p.Prime] (m k : ℕ) :
    (m : ZMod p) ^ (1 + k * (p - 1)) = (m : ZMod p) := by
  by_cases h : (m : ZMod p) = 0
  · rw [h, zero_pow (by omega)]
  · rw [pow_add, pow_one, Nat.mul_comm k, pow_mul, ZMod.pow_card_sub_one_eq_one h,
      one_pow, mul_one]

/-- The RSA decryption exponent reverses encryption for all residue classes.
The hypothesis encodes the positive inverse exponent condition as an equality. -/
theorem rsa_decrypt_encrypt_modEq {p q e d k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hkey : e * d = 1 + k * ((p - 1) * (q - 1))) (m : ℕ) :
    ((m ^ e) ^ d) ≡ m [MOD p * q] := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  rw [← pow_mul, hkey]
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hp hq).mpr hpq)).mp
  constructor
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [show k * ((p - 1) * (q - 1)) = (k * (q - 1)) * (p - 1) by ring]
    exact prime_power_fixes_residue m (k * (q - 1))
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [← mul_assoc]
    exact prime_power_fixes_residue m (k * (p - 1))

/-- Taking least nonnegative representatives recovers the original message block. -/
theorem rsa_decrypt_encrypt_block {p q e d k m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hkey : e * d = 1 + k * ((p - 1) * (q - 1))) (hm : m < p * q) :
    ((m ^ e % (p * q)) ^ d) % (p * q) = m := by
  have h := rsa_decrypt_encrypt_modEq hp hq hpq hkey m
  change ((m ^ e) ^ d) % (p * q) = m % (p * q) at h
  simpa [Nat.pow_mod, Nat.mod_eq_of_lt hm] using h

/-- The published example key satisfies the exponent condition. -/
theorem rsa_example_key : 13 * 937 = 1 + 5 * ((43 - 1) * (59 - 1)) := by decide

theorem rsa_stop_example :
    (1819 : ZMod 2537) ^ (13 : ℕ) = 2081 ∧
    (1415 : ZMod 2537) ^ (13 : ℕ) = 2182 := by decide

set_option maxRecDepth 8192 in
theorem rsa_help_example :
    (981 : ZMod 2537) ^ (937 : ℕ) = 704 ∧
    (461 : ZMod 2537) ^ (937 : ℕ) = 1115 := by decide

set_option maxRecDepth 8192 in
/-- Example 10: RSA signing by the private exponent on five message blocks. -/
theorem rsa_signature_example :
    (1204 : ZMod 2537) ^ (937 : ℕ) = 817 ∧
    (419 : ZMod 2537) ^ (937 : ℕ) = 555 ∧
    (19 : ZMod 2537) ^ (937 : ℕ) = 1310 ∧
    (1314 : ZMod 2537) ^ (937 : ℕ) = 2173 ∧
    (1413 : ZMod 2537) ^ (937 : ℕ) = 1026 := by decide

/-- Diffie–Hellman agreement follows from commutativity of exponent multiplication. -/
theorem diffieHellman_agreement {n : ℕ} (a : ZMod n) (r s : ℕ) :
    (a ^ r) ^ s = (a ^ s) ^ r := by rw [← pow_mul, ← pow_mul, Nat.mul_comm r]

/-- Textbook RSA exponentiation preserves multiplication of message blocks. -/
theorem rsa_multiplicative {n : ℕ} (m₁ m₂ : ZMod n) (e : ℕ) :
    (m₁ * m₂) ^ e = m₁ ^ e * m₂ ^ e := mul_pow _ _ _

theorem rsa_not_additive_example :
    ((1 + 1 : ZMod 2537) ^ (13 : ℕ)) ≠ (1 : ZMod 2537) ^ (13 : ℕ) + 1 ^ (13 : ℕ) := by
  decide

end Cryptography

end Rosen.DiscreteMaths.Chapter04

end
