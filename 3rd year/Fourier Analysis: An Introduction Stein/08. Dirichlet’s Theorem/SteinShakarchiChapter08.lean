import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic

open scoped BigOperators Topology

namespace SteinShakarchi.Chapter08

section Theory

theorem bezout_identity (a b : ℤ) :
    ∃ x y : ℤ, (Int.gcd a b : ℤ) = a * x + b * y :=
  ⟨Int.gcdA a b, Int.gcdB a b, Int.gcd_eq_gcd_ab a b⟩

theorem prime_factorization_product {n : ℕ} (hn : n ≠ 0) :
    n.factorization.prod (· ^ ·) = n :=
  Nat.factorization_prod_pow_eq_self hn

theorem prime_reciprocals_diverge : ¬ Summable (fun p : Nat.Primes => (1 / p : ℝ)) :=
  Nat.Primes.not_summable_one_div

variable {q : ℕ} [NeZero q]

/-- Dirichlet's theorem in the chapter's natural-number congruence notation. -/
theorem dirichlet_primes (a : ℕ) (ha : a.Coprime q) :
    {p : ℕ | p.Prime ∧ p ≡ a [MOD q]}.Infinite := by
  simpa only [ZMod.natCast_eq_natCast_iff] using
    Nat.setOf_prime_and_eq_mod_infinite ((ZMod.isUnit_iff_coprime a q).2 ha)

theorem prime_above_in_progression (a : ℕ) (ha : a.Coprime q) (B : ℕ) :
    ∃ p > B, p.Prime ∧ p ≡ a [MOD q] := by
  simpa only [ZMod.natCast_eq_natCast_iff] using
    Nat.forall_exists_prime_gt_and_eq_mod ((ZMod.isUnit_iff_coprime a q).2 ha) B

/-- A weighted divergence statement underlying Mathlib's proof of Dirichlet's theorem. -/
theorem progression_weighted_divergence {a : ZMod q} (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ =>
      (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0) / n) :=
  ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div ha

theorem nontrivial_character_sum (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    (∑ a : ZMod q, χ a) = 0 :=
  MulChar.sum_eq_zero_of_ne_one hχ

theorem character_orthogonality {a : ZMod q} (ha : IsUnit a) (b : ZMod q) :
    (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ b) = if a = b then (q.totient : ℂ) else 0 :=
  DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b

theorem euler_product (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (1 - χ p * (p : ℂ) ^ (-s))⁻¹)
      (DirichletCharacter.LFunction χ s) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact χ.LSeries_eulerProduct_hasProd hs

theorem nonvanishing_at_one (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    DirichletCharacter.LFunction χ 1 ≠ 0 :=
  χ.LFunction_apply_one_ne_zero hχ

theorem log_series {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => z ^ n / n) (-Complex.log (1 - z)) :=
  Complex.hasSum_taylorSeries_neg_log hz

end Theory

section Exercises

theorem exercise1_infinitely_many_primes : {p : ℕ | p.Prime}.Infinite :=
  Nat.infinite_setOf_prime

private theorem prime_factor_two_mod_three (n : ℕ) (hn : n % 3 = 2) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    by_cases hr : p % 3 = 2
    · exact ⟨p, hp, hd, hr⟩
    obtain ⟨m, rfl⟩ := hd
    have hprod := hn
    rw [Nat.mul_mod] at hprod
    have hpmod : p % 3 = 1 := by
      have hlt := Nat.mod_lt p (by decide : 0 < 3)
      by_contra h
      have hz : p % 3 = 0 := by omega
      simp [hz] at hprod
    have hm : m % 3 = 2 := by simpa [hpmod, Nat.mod_mod] using hprod
    have hlt : m < p * m := by
      have hp2 := hp.two_le
      nlinarith [show 0 < m by omega, Nat.mul_le_mul_right m hp2]
    obtain ⟨r, hrp, hrd, hrm⟩ := ih m hlt hm
    exact ⟨r, hrp, dvd_trans hrd (dvd_mul_left m p), hrm⟩

/-- Exercise 2, by taking a prime factor of three times a factorial minus one. -/
theorem exercise2_mod_three : {p : ℕ | p.Prime ∧ p ≡ 2 [MOD 3]}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  let M := B.factorial
  have hM : 0 < M := Nat.factorial_pos B
  have hn : (3 * M - 1) % 3 = 2 := by omega
  obtain ⟨p, hp, hd, hpmod⟩ := prime_factor_two_mod_three _ hn
  refine ⟨p, ⟨hp, hpmod⟩, ?_⟩
  by_contra! h
  have hdM : p ∣ M := Nat.dvd_factorial hp.pos h
  have hd' : p ∣ 3 * M := dvd_mul_of_dvd_right hdM 3
  have hd1 : p ∣ 1 := by
    have hs := Nat.dvd_sub hd' hd
    rwa [show 3 * M - (3 * M - 1) = 1 by omega] at hs
  exact hp.ne_one (Nat.dvd_one.mp hd1)

theorem exercise2_mod_six : {p : ℕ | p.Prime ∧ p ≡ 5 [MOD 6]}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨p, hp, hB⟩ := Set.infinite_iff_exists_gt.mp exercise2_mod_three (max B 2)
  obtain ⟨hp', hpmod⟩ : p.Prime ∧ p % 3 = 2 := hp
  have hodd := hp'.eq_two_or_odd.resolve_left (by omega)
  have hmod : p % 6 = 5 := by omega
  exact ⟨p, ⟨hp', hmod⟩, by omega⟩

def exercise3_units_crt {p q : ℕ} (h : p.Coprime q) :
    (ZMod (p * q))ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

theorem exercise4_totient_mul {p q : ℕ} (h : p.Coprime q) :
    (p * q).totient = p.totient * q.totient :=
  Nat.totient_mul h

theorem exercise4_totient_prime {p : ℕ} (hp : p.Prime) :
    p.totient = p - 1 := Nat.totient_prime hp

theorem exercise4_totient_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (p ^ k).totient = p ^ (k - 1) * (p - 1) :=
  Nat.totient_prime_pow hp hk

/-- Euler's product for the totient with denominators cleared. -/
theorem exercise4_totient_product (n : ℕ) :
    n.totient * (∏ p ∈ n.primeFactors, p) =
      n * ∏ p ∈ n.primeFactors, (p - 1) :=
  Nat.totient_mul_prod_primeFactors n

theorem exercise5_totient_divisor_sum (n : ℕ) :
    (∑ d ∈ n.divisors, d.totient) = n :=
  Nat.sum_totient n

/-- Exercise 7(a). The reciprocal affine map sends the open disk onto
the indicated right half-plane. -/
theorem exercise7_disk_half_plane {z : ℂ} (hz : z ≠ 1) :
    ‖z‖ < 1 ↔ 1 / 2 < ((1 - z)⁻¹).re := by
  rw [Complex.inv_re, lt_div_iff₀ (Complex.normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm hz)))]
  have h : Complex.normSq (1 - z) = 1 - 2 * z.re + ‖z‖ ^ 2 := by
    rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_eq_norm_sq]
    ring
  rw [h, Complex.sub_re, Complex.one_re]
  constructor <;> intro hh <;> nlinarith [norm_nonneg z]

/-- Exercise 7(b) in principal-argument form. -/
theorem exercise7_log_branch {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => z ^ n / n)
      ((Real.log ‖(1 - z)⁻¹‖ : ℂ) + (Complex.arg ((1 - z)⁻¹) : ℂ) * Complex.I) := by
  have hlog : Complex.log ((1 - z)⁻¹) = -Complex.log (1 - z) :=
    Complex.log_inv _ <| Complex.slitPlane_arg_ne_pi <|
      Complex.mem_slitPlane_of_norm_lt_one <| (norm_neg z).symm ▸ hz
  rw [show ((Real.log ‖(1 - z)⁻¹‖ : ℂ) + (Complex.arg ((1 - z)⁻¹) : ℂ) * Complex.I) =
    Complex.log ((1 - z)⁻¹) from rfl, hlog]
  exact log_series hz

/-- The residue limit underlying Exercise 8(a). -/
theorem exercise8_zeta_residue :
    Filter.Tendsto (fun s : ℂ => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) :=
  riemannZeta_residue_one

theorem exercise9_trivial_LFunction_product (q : ℕ) [NeZero q] {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunctionTrivChar q s =
      (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta s :=
  DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := q) hs

/-- The residue statement underlying Exercise 9. -/
theorem exercise9_trivial_LFunction_residue (q : ℕ) [NeZero q] :
    Filter.Tendsto (fun s : ℂ => (s - 1) * DirichletCharacter.LFunctionTrivChar q s)
      (𝓝[≠] 1) (𝓝 (∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹))) :=
  DirichletCharacter.LFunctionTrivChar_residue_one (N := q)

theorem exercise9_totient_residue (q : ℕ) [NeZero q] :
    Filter.Tendsto (fun s : ℂ => (s - 1) * DirichletCharacter.LFunctionTrivChar q s)
      (𝓝[≠] 1) (𝓝 ((q.totient : ℂ) / q)) := by
  have h := ZMod.LFunction_residue_one ((1 : DirichletCharacter ℂ q) : ZMod q → ℂ)
  rw [← Finset.sum_div, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient] at h
  exact h

/-- Exercise 11's nonvanishing conclusions, via the general theorem. -/
theorem exercise11_nonvanishing {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    DirichletCharacter.LFunction χ 1 ≠ 0 :=
  nonvanishing_at_one χ hχ

end Exercises

section Problems

theorem problem2_divisor_count {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
  Nat.card_divisors hn

theorem problem2_infinitely_many_two_divisors :
    {n : ℕ | n.divisors.card = 2}.Infinite := by
  apply exercise1_infinitely_many_primes.mono
  intro n hn
  change n.Prime at hn
  simp [hn.divisors, hn.ne_one, Ne.symm hn.ne_one]

end Problems
end SteinShakarchi.Chapter08
