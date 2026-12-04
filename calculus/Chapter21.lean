import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.RingTheory.Int.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.RingTheory.Localization.Integral

/-!
# Spivak, Calculus, Chapter 21: e is Transcendental

The proof follows Hermite's argument with the integer polynomial and the
finite-interval error in the chapter. The sum of successive derivatives is
used in place of the infinite-interval integrals. In the integer sum on page
439, the preceding identity gives the contribution a₁ M₁.
-/

section

open Polynomial
open scoped BigOperators Nat

namespace Spivak.Calculus.Chapter21

/-- The integer polynomial used in the proof of the transcendence of Euler's number. -/
noncomputable def hermitePolynomial (n p : ℕ) : ℤ[X] :=
  X ^ (p - 1) * (∏ i ∈ Finset.range n, (X - C ((i : ℤ) + 1))) ^ p

/-- The sum of the successive polynomial derivatives, beginning with order zero. -/
noncomputable def jetSum (P : ℤ[X]) (d : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (d + 1), (Polynomial.derivative^[j]) P

theorem jetSum_eval (P : ℤ[X]) (d : ℕ) (a : ℤ) :
    (jetSum P d).eval a =
      ∑ j ∈ Finset.range (d + 1), (j ! : ℤ) * (Polynomial.taylor a P).coeff j := by
  rw [jetSum, Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Polynomial.factorial_smul_hasseDeriv, Polynomial.taylor_coeff]
  simp [nsmul_eq_mul]

/-- A root indexed by a positive integer has order at least `p` in the translated polynomial. -/
theorem hermite_shift_coeff_zero {n p k j : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hj : j < p) :
    (Polynomial.taylor (k : ℤ) (hermitePolynomial n p)).coeff j = 0 := by
  let B : ℤ[X] := ∏ i ∈ Finset.range n, (X - C ((i : ℤ) + 1))
  have hi : k - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hcast : (((k - 1 : ℕ) : ℤ) + 1) = (k : ℤ) := by
    omega
  obtain ⟨Q, hQ⟩ : X - C (k : ℤ) ∣ B := by
    have h := Finset.dvd_prod_of_mem (fun i : ℕ => X - C ((i : ℤ) + 1)) hi
    simpa [B, hcast] using h
  have hB : Polynomial.taylor (k : ℤ) B = X * Polynomial.taylor (k : ℤ) Q := by
    rw [hQ, Polynomial.taylor_mul]
    congr 1
    rw [map_sub, Polynomial.taylor_X, Polynomial.taylor_C, add_sub_cancel_right]
  change (Polynomial.taylor (k : ℤ) (X ^ (p - 1) * B ^ p)).coeff j = 0
  rw [Polynomial.taylor_mul, Polynomial.taylor_pow _ B, hB, mul_pow,
    mul_left_comm _ (X ^ p), Polynomial.coeff_X_pow_mul', if_neg (not_le.mpr hj)]

/-- At zero, all orders below `p - 1` vanish. -/
theorem hermite_coeff_zero {n p j : ℕ} (hj : j < p - 1) :
    (hermitePolynomial n p).coeff j = 0 := by
  rw [hermitePolynomial, Polynomial.coeff_X_pow_mul', if_neg (not_le.mpr hj)]

/-- At zero, the first surviving coefficient is the signed factorial raised to `p`. -/
theorem hermite_first_coeff (n p : ℕ) :
    (hermitePolynomial n p).coeff (p - 1) = (∏ i ∈ Finset.range n, -((i : ℤ) + 1)) ^ p := by
  rw [hermitePolynomial, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_prod]
  simp

/-- For each positive root, the derivative sum is an integer multiple of `p!`. -/
theorem jetSum_eval_pos_dvd {n p k d : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (p ! : ℤ) ∣ (jetSum (hermitePolynomial n p) d).eval (k : ℤ) := by
  rw [jetSum_eval]
  apply Finset.dvd_sum
  intro j hj
  rcases lt_or_ge j p with h | h
  · rw [hermite_shift_coeff_zero hk hkn h, mul_zero]
    exact dvd_zero _
  · apply dvd_mul_of_dvd_left
    exact_mod_cast Nat.factorial_dvd_factorial h

/-- Modulo `p!`, only the derivative of order `p - 1` contributes at zero. -/
theorem jetSum_eval_zero_mod {n p d : ℕ} (hp : 0 < p) (hd : p - 1 ≤ d) :
    (p ! : ℤ) ∣ (jetSum (hermitePolynomial n p) d).eval 0 -
      ((p - 1)! : ℤ) * (∏ i ∈ Finset.range n, -((i : ℤ) + 1)) ^ p := by
  rw [jetSum_eval, Polynomial.taylor_zero]
  let f := fun j : ℕ => (j ! : ℤ) * (hermitePolynomial n p).coeff j
  have hm : p - 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  have hsplit := Finset.sum_erase_add (Finset.range (d + 1)) f hm
  change (p ! : ℤ) ∣ (∑ j ∈ Finset.range (d + 1), f j) - _
  have hf : f (p - 1) = ((p - 1)! : ℤ) * (∏ i ∈ Finset.range n, -((i : ℤ) + 1)) ^ p := by
    dsimp [f]
    rw [hermite_first_coeff]
  rw [← hsplit, hf, add_sub_cancel_right]
  apply Finset.dvd_sum
  intro j hj
  rcases lt_or_ge j (p - 1) with h | h
  · dsimp [f]
    rw [hermite_coeff_zero h, mul_zero]
    exact dvd_zero _
  · have hne := (Finset.mem_erase.mp hj).1
    have hpj : p ≤ j := by omega
    dsimp [f]
    apply dvd_mul_of_dvd_left
    exact_mod_cast Nat.factorial_dvd_factorial hpj

/-- The first surviving coefficient is nonzero modulo any prime greater than `n`. -/
theorem hermite_first_coeff_not_dvd {n p : ℕ} (hp : p.Prime) (hn : n < p) :
    ¬ (p : ℤ) ∣ (∏ i ∈ Finset.range n, -((i : ℤ) + 1)) ^ p := by
  have hprime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  intro h
  have hprod := hprime.dvd_of_dvd_pow h
  obtain ⟨i, hi, hdiv⟩ := (hprime.dvd_finset_prod_iff _).mp hprod
  have hd : p ∣ i + 1 := by exact_mod_cast (dvd_neg.mp hdiv)
  exact (not_le_of_gt (show i + 1 < p by have := Finset.mem_range.mp hi; omega))
    (Nat.le_of_dvd (by omega) hd)

end Spivak.Calculus.Chapter21

end

section

open Polynomial Function intervalIntegral
open scoped Polynomial BigOperators

namespace Spivak.Calculus.Chapter21


/-- The sum of polynomial derivatives telescopes after differentiation. -/
theorem jetSum_derivative (P : ℤ[X]) (d : ℕ) (hd : P.natDegree ≤ d) :
    (jetSum P d).derivative = jetSum P d - P := by
  have hzero : (derivative^[d+1]) P = 0 :=
    iterate_derivative_eq_zero (Nat.lt_succ_of_le hd)
  have hd' (j : ℕ) : derivative ((derivative^[j]) P) = (derivative^[j+1]) P :=
    (Function.iterate_succ_apply' derivative j P).symm
  rw [jetSum, derivative_sum]
  simp_rw [hd']
  rw [Finset.sum_range_succ (n := d), hzero, add_zero,
    Finset.sum_range_succ' (n := d)]
  simp

/-- The finite-interval identity behind Hermite's integral argument. -/
theorem exponential_jet_identity (P : ℤ[X]) (d : ℕ) (hd : P.natDegree ≤ d) (k : ℝ) :
    Real.exp k * aeval (0 : ℝ) (jetSum P d) - aeval k (jetSum P d) =
      Real.exp k * ∫ x in (0 : ℝ)..k, Real.exp (-x) * aeval x P := by
  let Q := jetSum P d
  have hQ : Q.derivative = Q - P := jetSum_derivative P d hd
  have he (x : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hg (x : ℝ) : HasDerivAt (fun t : ℝ => -(Real.exp (-t) * aeval t Q))
      (Real.exp (-x) * aeval x P) x := by
    convert ((he x).mul (Q.hasDerivAt_aeval x)).neg using 1
    rw [hQ, map_sub]
    ring
  have hc : Continuous (fun x : ℝ => Real.exp (-x) * aeval x P) :=
    (Real.continuous_exp.comp continuous_neg).mul
      (continuous_iff_continuousAt.mpr fun x => (P.hasDerivAt_aeval x).continuousAt)
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hg x) (hc.intervalIntegrable 0 k)]
  simp only [neg_zero, Real.exp_zero, one_mul]
  have h : Real.exp k * Real.exp (-k) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  change Real.exp k * aeval (0 : ℝ) Q - aeval k Q = _
  rw [mul_sub, mul_neg, mul_neg, ← mul_assoc, h, one_mul]
  ring

end Spivak.Calculus.Chapter21

end

section

open Polynomial Filter
open scoped BigOperators Nat Topology Polynomial Interval

namespace Spivak.Calculus.Chapter21


/-- The normalized finite-interval contribution in Hermite's argument. -/
noncomputable def hermiteError (n p k : ℕ) : ℝ :=
  Real.exp (k : ℝ) *
    (∫ x in (0 : ℝ)..(k : ℝ),
      (hermitePolynomial n p).eval₂ (Int.castRingHom ℝ) x * Real.exp (-x)) / ((p - 1)! : ℝ)

private theorem hermite_eval_abs_le (n p : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 (n : ℝ)) :
    |(hermitePolynomial n p).eval₂ (Int.castRingHom ℝ) x| ≤
      (((n : ℝ) + 1) ^ (n + 1)) ^ p := by
  have hprod : |∏ i ∈ Finset.range n, (x - ((i : ℝ) + 1))| ≤ ((n : ℝ) + 1) ^ n := by
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _i ∈ Finset.range n, ((n : ℝ) + 1) := by
        apply Finset.prod_le_prod (fun i _ => abs_nonneg _)
        intro i hi
        have hi' : (i : ℝ) + 1 ≤ n := by
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
        exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2, Nat.cast_nonneg (α := ℝ) i]⟩
      _ = _ := by simp
  have hxpow : x ^ (p - 1) ≤ ((n : ℝ) + 1) ^ p :=
    (pow_le_pow_left₀ hx.1 (by linarith [hx.2]) _).trans
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (Nat.sub_le _ _))
  have hEval : (hermitePolynomial n p).eval₂ (Int.castRingHom ℝ) x =
      x ^ (p - 1) * (∏ i ∈ Finset.range n, (x - ((i : ℝ) + 1))) ^ p := by
    rw [hermitePolynomial, eval₂_mul, eval₂_pow, eval₂_X, eval₂_pow, eval₂_finset_prod]
    simp
  rw [hEval, abs_mul, abs_pow, abs_pow, abs_of_nonneg hx.1]
  rw [pow_succ', mul_pow]
  exact mul_le_mul hxpow (pow_le_pow_left₀ (abs_nonneg _) hprod p) (by positivity) (by positivity)

/-- A uniform estimate for all indices of a given Hermite construction. -/
theorem hermiteError_abs_le (n p k : ℕ) (hk : k ≤ n) :
    |hermiteError n p k| ≤
      (Real.exp (n : ℝ) * n) * (((n : ℝ) + 1) ^ (n + 1)) ^ p / ((p - 1)! : ℝ) := by
  let B : ℝ := (((n : ℝ) + 1) ^ (n + 1)) ^ p
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hInt :
      |∫ x in (0 : ℝ)..(k : ℝ),
          (hermitePolynomial n p).eval₂ (Int.castRingHom ℝ) x * Real.exp (-x)| ≤ B * k := by
    rw [← Real.norm_eq_abs]
    simpa only [sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := (k : ℝ)) (C := B)
        (f := fun x => (hermitePolynomial n p).eval₂ (Int.castRingHom ℝ) x * Real.exp (-x))
        (by
          intro x hx
          rw [Set.uIoc_of_le (Nat.cast_nonneg (α := ℝ) k)] at hx
          have hxB := hermite_eval_abs_le n p ⟨hx.1.le, hx.2.trans hk'⟩
          have he : Real.exp (-x) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1.le)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact (mul_le_mul hxB he (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)))
  rw [hermiteError, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (by positivity : 0 ≤ ((p - 1)! : ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ Real.exp (n : ℝ) * (B * n) :=
      mul_le_mul (Real.exp_le_exp.mpr hk')
        (hInt.trans (mul_le_mul_of_nonneg_left hk' (by positivity))) (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by dsimp [B]; ring

/-- The normalized finite-interval contribution vanishes as the prime parameter grows. -/
theorem tendsto_hermiteError (n k : ℕ) (hk : k ≤ n) :
    Tendsto (fun p : ℕ => hermiteError n p k) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero
    (g := fun p => (Real.exp (n : ℝ) * n) * (((n : ℝ) + 1) ^ (n + 1)) ^ p / ((p - 1)! : ℝ))
    (fun p => norm_nonneg _) (fun p => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact hermiteError_abs_le n p k hk
  · exact FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop
      (Real.exp (n : ℝ) * n) (((n : ℝ) + 1) ^ (n + 1)) 1

end Spivak.Calculus.Chapter21

end

section

open Filter Polynomial
open scoped BigOperators Nat Topology Polynomial

namespace Spivak.Calculus.Chapter21

private theorem integer_sum_obstruction (n p : ℕ) (hp : p.Prime) (hn : n < p)
    (a j : ℕ → ℤ) (ha : 0 < (a 0).natAbs) (ha' : (a 0).natAbs < p)
    (hzero : (p ! : ℤ) ∣ j 0 - ((p - 1)! : ℤ) * (∏ i ∈ Finset.range n, -((i : ℤ) + 1)) ^ p)
    (hpos : ∀ k, 0 < k → k ≤ n → (p ! : ℤ) ∣ j k) :
    ∃ z : ℤ, z ≠ 0 ∧ ∑ k ∈ Finset.range (n + 1), a k * j k = ((p - 1)! : ℤ) * z := by
  let d : ℤ := ((p - 1)! : ℤ)
  let c : ℤ := (∏ i ∈ Finset.range n, -((i : ℤ) + 1)) ^ p
  let S : ℤ := ∑ k ∈ Finset.range (n + 1), a k * j k
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have hfact : (p ! : ℤ) = d * (p : ℤ) := by
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    subst p
    simp [d, Nat.factorial_succ, mul_comm]
  have htail : (p ! : ℤ) ∣ ∑ k ∈ Finset.range n, a (k + 1) * j (k + 1) :=
    Finset.dvd_sum fun k hk => dvd_mul_of_dvd_right
      (hpos (k + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))) _
  have hcong : (p ! : ℤ) ∣ S - d * (a 0 * c) := by
    have h := dvd_add (dvd_mul_of_dvd_right hzero (a 0)) htail
    convert h using 1
    rw [show S = _ from Finset.sum_range_succ' _ _]
    dsimp [d, c]
    ring
  obtain ⟨v, hv⟩ := hcong
  let z := a 0 * c + (p : ℤ) * v
  have hS : S = d * z := by
    rw [hfact] at hv
    dsimp [z]
    linarith
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hndiv (b : ℤ) (hb : 0 < b.natAbs) (hlt : b.natAbs < p) : ¬ (p : ℤ) ∣ b := by
    intro h
    have hh := Int.natAbs_dvd_natAbs.mpr h
    rw [Int.natAbs_natCast] at hh
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hb hh)
  have hc : ¬ (p : ℤ) ∣ c := hermite_first_coeff_not_dvd hp hn
  refine ⟨z, ?_, hS⟩
  intro hz
  have hdiv : (p : ℤ) ∣ a 0 * c := ⟨-v, by dsimp [z] at hz; linarith⟩
  exact (hpZ.dvd_mul.mp hdiv).elim (hndiv (a 0) ha ha') hc

private theorem no_exponential_relation_of_estimates (n : ℕ) (a : ℕ → ℤ)
    (ha : a 0 ≠ 0) (j : ℕ → ℕ → ℤ) (err : ℕ → ℕ → ℝ)
    (hzero : ∀ p, p.Prime → n < p →
      (p ! : ℤ) ∣ j p 0 - ((p - 1)! : ℤ) * (∏ i ∈ Finset.range n, -((i : ℤ) + 1)) ^ p)
    (hpos : ∀ p, p.Prime → n < p → ∀ k, 0 < k → k ≤ n → (p ! : ℤ) ∣ j p k)
    (hid : ∀ p k, k ≤ n →
      (j p 0 : ℝ) * Real.exp k - (j p k : ℝ) = ((p - 1)! : ℝ) * err p k)
    (hlim : ∀ k, k ≤ n → Tendsto (fun p => err p k) atTop (𝓝 0)) :
    ∑ k ∈ Finset.range (n + 1), (a k : ℝ) * Real.exp k ≠ 0 := by
  intro hr
  let E : ℕ → ℝ := fun p => ∑ k ∈ Finset.range (n + 1), (a k : ℝ) * err p k
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa [E] using (tendsto_finset_sum (s := Finset.range (n + 1)) fun k hk =>
      (hlim k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).const_mul (a k : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hE.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨p, hpbound, hp⟩ := Nat.exists_infinite_primes (max N (max n (a 0).natAbs) + 1)
  have hpN : N ≤ p := (le_max_left _ _).trans (Nat.le_of_succ_le hpbound)
  have hpn : n < p := by omega
  have hpa : (a 0).natAbs < p := by omega
  have hlt := hN p hpN
  obtain ⟨z, hz, hzsum⟩ := integer_sum_obstruction n p hp hpn a (j p)
    (Int.natAbs_pos.mpr ha) hpa (hzero p hp hpn) (hpos p hp hpn)
  have heq : ((p - 1)! : ℝ) * E p = -(((p - 1)! : ℝ) * (z : ℝ)) := by
    have hcast : ∑ k ∈ Finset.range (n + 1), (a k : ℝ) * (j p k : ℝ) =
        ((p - 1)! : ℝ) * (z : ℝ) := by exact_mod_cast hzsum
    calc
      _ = ∑ k ∈ Finset.range (n + 1), (a k : ℝ) *
          ((j p 0 : ℝ) * Real.exp k - (j p k : ℝ)) := by
        change ((p - 1)! : ℝ) * (∑ k ∈ Finset.range (n + 1), (a k : ℝ) * err p k) = _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [hid p k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
        ring
      _ = _ := by
        simp_rw [mul_sub, mul_left_comm (a _ : ℝ) (j p 0 : ℝ), Finset.sum_sub_distrib,
          ← Finset.mul_sum, hr, mul_zero, zero_sub, hcast]
  have hd : (0 : ℝ) < ((p - 1)! : ℝ) := by positivity
  have hEz : E p = -(z : ℝ) := (mul_left_cancel₀ hd.ne') (by simpa using heq)
  have hz0 : ((-1 : ℤ) < z) := by
    have : (-1 : ℝ) < (z : ℝ) := by linarith [hlt.2]
    exact_mod_cast this
  have hz1 : z < (1 : ℤ) := by
    have : (z : ℝ) < 1 := by linarith [hlt.1]
    exact_mod_cast this
  omega

private theorem integral_polynomial_relation
    (h : IsAlgebraic ℤ (Real.exp 1)) :
    ∃ (n : ℕ) (a : ℕ → ℤ), a 0 ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1), (a k : ℝ) * Real.exp k = 0 := by
  obtain ⟨P, hP, hroot⟩ := h
  have hdiv : X ^ P.natTrailingDegree ∣ P :=
    X_pow_dvd_iff.mpr fun _ => coeff_eq_zero_of_lt_natTrailingDegree
  obtain ⟨Q, hQ⟩ := hdiv
  have hQ0 : Q.coeff 0 ≠ 0 := by
    have hcoeff := congrArg (fun R : ℤ[X] => R.coeff P.natTrailingDegree) hQ
    change P.coeff P.natTrailingDegree = (X ^ P.natTrailingDegree * Q).coeff
      P.natTrailingDegree at hcoeff
    have he : (X ^ P.natTrailingDegree * Q).coeff P.natTrailingDegree = Q.coeff 0 := by
      rw [mul_comm]
      simpa only [zero_add] using (coeff_mul_X_pow (p := Q) (n := P.natTrailingDegree) (d := 0))
    rw [he] at hcoeff
    rw [← hcoeff]
    exact coeff_natTrailingDegree_ne_zero.mpr hP
  rw [hQ, map_mul, map_pow, aeval_X, mul_eq_zero] at hroot
  have hqr := hroot.resolve_left (pow_ne_zero _ (Real.exp_pos 1).ne')
  refine ⟨Q.natDegree, Q.coeff, hQ0, ?_⟩
  rw [aeval_eq_sum_range] at hqr
  calc
    _ = ∑ k ∈ Finset.range (Q.natDegree + 1), (Q.coeff k : ℝ) * Real.exp 1 ^ k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← Real.exp_nat_mul, mul_one]
    _ = 0 := by simpa only [zsmul_eq_mul] using hqr

end Spivak.Calculus.Chapter21

end

section

open Polynomial
open scoped Nat Polynomial

namespace Spivak.Calculus.Chapter21

private theorem int_aeval_nat (P : ℤ[X]) (k : ℕ) :
    aeval (k : ℝ) P = ((P.eval (k : ℤ) : ℤ) : ℝ) := by
  simpa only [Int.cast_natCast] using
    (eval₂_at_apply (p := P) (Int.castRingHom ℝ) (k : ℤ))

/-- Spivak's Theorem 1 in its integer-polynomial form. -/
theorem transcendental_e_over_integers : Transcendental ℤ (Real.exp 1) := by
  intro halg
  obtain ⟨n, a, ha, hrel⟩ := integral_polynomial_relation halg
  let P := hermitePolynomial n
  let d : ℕ → ℕ := fun p => max (P p).natDegree (p - 1)
  let j : ℕ → ℕ → ℤ := fun p k => (jetSum (P p) (d p)).eval (k : ℤ)
  apply no_exponential_relation_of_estimates n a ha j (hermiteError n) ?_ ?_ ?_ ?_ hrel
  · intro p hp _
    exact jetSum_eval_zero_mod hp.pos (le_max_right _ _)
  · intro p _ _ k hk hkn
    exact jetSum_eval_pos_dvd (Nat.succ_le_of_lt hk) hkn
  · intro p k _
    have he := exponential_jet_identity (P p) (d p) (le_max_left _ _) (k : ℝ)
    have he0 := int_aeval_nat (jetSum (P p) (d p)) 0
    simp only [Nat.cast_zero] at he0
    rw [he0, int_aeval_nat] at he
    change Real.exp k * (j p 0 : ℝ) - (j p k : ℝ) = _ at he
    rw [mul_comm (j p 0 : ℝ), he, hermiteError]
    simp only [aeval_def]
    have hfact : ((p - 1)! : ℝ) ≠ 0 := by positivity
    simp_rw [mul_comm (Real.exp (-_))]
    field_simp [hfact]
    rfl
  · exact tendsto_hermiteError n

/-- Euler's number is transcendental over the rationals. -/
theorem transcendental_e : Transcendental ℚ (Real.exp 1) := by
  letI : Algebra.IsAlgebraic ℤ ℚ :=
    IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  exact (Algebra.IsAlgebraic.transcendental_iff ℤ ℚ).mp transcendental_e_over_integers

end Spivak.Calculus.Chapter21

end

section

open Polynomial
open scoped BigOperators Nat Polynomial

namespace Spivak.Calculus.Chapter21.Exercises

/-- Problem 1(a): the square root of a nonnegative algebraic number is algebraic. -/
theorem algebraic_sqrt {x : ℝ} (hx : 0 ≤ x) (ha : IsAlgebraic ℤ x) :
    IsAlgebraic ℤ (Real.sqrt x) :=
  IsAlgebraic.of_pow (n := 2) (by decide) (by rwa [Real.sq_sqrt hx])

private theorem algebraic_rational (r : ℚ) : IsAlgebraic ℤ (r : ℝ) := by
  rw [Rat.cast_def, div_eq_mul_inv]
  exact (isAlgebraic_int (R := ℤ) (A := ℝ) r.num).mul (isAlgebraic_nat (R := ℤ) (A := ℝ) r.den).inv

/-- Problem 1(b): rational translations and dilations preserve algebraicity. -/
theorem rational_add_mul_algebraic {x : ℝ} (hx : IsAlgebraic ℤ x) (r : ℚ) :
    IsAlgebraic ℤ (x + (r : ℝ)) ∧ IsAlgebraic ℤ (x * (r : ℝ)) :=
  ⟨hx.add (algebraic_rational r), hx.mul (algebraic_rational r)⟩

/-- Problem 2: explicit quartic equations for the two radicals. -/
theorem radical_quartics :
    (Real.sqrt 2 + Real.sqrt 3) ^ 4 - 10 * (Real.sqrt 2 + Real.sqrt 3) ^ 2 + 1 = 0 ∧
    (Real.sqrt 2 * (1 + Real.sqrt 3)) ^ 4 -
      16 * (Real.sqrt 2 * (1 + Real.sqrt 3)) ^ 2 + 16 = 0 := by
  have h₂ : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h₃ : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · have h : (Real.sqrt 2 + Real.sqrt 3) ^ 2 = 5 + 2 * (Real.sqrt 2 * Real.sqrt 3) := by
      nlinarith
    rw [show (Real.sqrt 2 + Real.sqrt 3) ^ 4 = ((Real.sqrt 2 + Real.sqrt 3) ^ 2) ^ 2 by ring, h]
    have hmul : (Real.sqrt 2 * Real.sqrt 3) ^ 2 = 6 := by rw [mul_pow, h₂, h₃]; norm_num
    nlinarith
  · have h : (Real.sqrt 2 * (1 + Real.sqrt 3)) ^ 2 = 8 + 4 * Real.sqrt 3 := by
      rw [mul_pow, h₂]
      nlinarith
    rw [show (Real.sqrt 2 * (1 + Real.sqrt 3)) ^ 4 =
      ((Real.sqrt 2 * (1 + Real.sqrt 3)) ^ 2) ^ 2 by ring, h]
    nlinarith

/-- The quartic witnesses in Problem 2 establish algebraicity of both radicals. -/
theorem radicals_algebraic :
    IsAlgebraic ℤ (Real.sqrt 2 + Real.sqrt 3) ∧
      IsAlgebraic ℤ (Real.sqrt 2 * (1 + Real.sqrt 3)) := by
  have hab (x : ℝ) (a b : ℤ) (h : x ^ 4 - a * x ^ 2 + b = 0) :
      IsAlgebraic ℤ x := by
    refine ⟨X ^ 4 - C a * X ^ 2 + C b, ?_, ?_⟩
    · intro hz
      have hc := congrArg (fun p : ℤ[X] => p.coeff 4) hz
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_C, coeff_zero] at hc
      norm_num at hc
    · simpa using h
  exact ⟨hab _ 10 1 (by simpa using radical_quartics.1),
    hab _ 16 16 (by simpa using radical_quartics.2)⟩

/-- The decimal in Problem 4 sums one term for each positive factorial index. -/
noncomputable def factorialDecimal : ℝ :=
  ∑' k : ℕ, 1 / (10 : ℝ) ^ (k + 1)!

/-- Problem 4: the decimal with a one at each positive factorial position is transcendental. -/
theorem factorialDecimal_transcendental : Transcendental ℤ factorialDecimal := by
  intro h
  have hsplit : (1 / 10 : ℝ) + factorialDecimal = liouvilleNumber 10 := by
    simpa [factorialDecimal, liouvilleNumber] using
      (LiouvilleNumber.summable (m := (10 : ℝ)) (by norm_num)).sum_add_tsum_nat_add 1
  have hrat : IsAlgebraic ℤ (1 / 10 : ℝ) := by
    simpa using algebraic_rational (1 / 10)
  exact (transcendental_liouvilleNumber (m := 10) (by norm_num)) (hsplit ▸ hrat.add h)

section Countability
open Set

/-- Problems 5(a,d): finite and countable unions preserve countability. -/
theorem countable_unions {α : Type*} {A B : Set α} {F : ℕ → Set α}
    (hA : A.Countable) (hB : B.Countable) (hF : ∀ n, (F n).Countable) :
    (A ∪ B).Countable ∧ (⋃ n, F n).Countable :=
  ⟨hA.union hB, countable_iUnion hF⟩

/-- Problems 5(b,c,e,f): the positive rationals and finite tuples of integers are countable. -/
theorem rationals_and_integer_tuples_countable (n : ℕ) :
    (Ioi (0 : ℚ)).Countable ∧ Countable (ℤ × ℤ) ∧
      Countable (ℤ × ℤ × ℤ) ∧ Countable (Fin n → ℤ) :=
  ⟨to_countable _, inferInstance, inferInstance, inferInstance⟩

/-- Problem 5(g): even with the degree fixed, the root set is countable. -/
theorem algebraic_roots_of_degree_countable (n : ℕ) :
    { x : ℝ | ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree = n ∧ aeval x p = 0 }.Countable :=
  (Algebraic.countable ℤ ℝ).mono (by
    intro x hx
    obtain ⟨p, hp, _, he⟩ := hx
    exact (show IsAlgebraic ℤ x from ⟨p, hp, he⟩))

/-- Problem 5(h): the algebraic real numbers form a countable set. -/
theorem algebraic_reals_countable : { x : ℝ | IsAlgebraic ℤ x }.Countable :=
  Algebraic.countable ℤ ℝ

/-- Problem 6: the open unit interval is uncountable. -/
theorem open_unit_interval_uncountable : ¬ (Ioo (0 : ℝ) 1).Countable := by
  intro h
  have hl := Cardinal.le_aleph0_iff_set_countable.mpr h
  rw [Cardinal.mk_Ioo_real zero_lt_one] at hl
  exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hl

/-- The consequence of Problems 5 and 6: the transcendental reals are uncountable. -/
theorem transcendental_reals_uncountable : ¬ { x : ℝ | Transcendental ℤ x }.Countable := by
  intro h
  have hCover : { x : ℝ | IsAlgebraic ℤ x } ∪ { x : ℝ | Transcendental ℤ x } = univ := by
    ext x
    change IsAlgebraic ℤ x ∨ ¬ IsAlgebraic ℤ x ↔ True
    exact iff_true_intro (em _)
  exact Cardinal.not_countable_real (hCover ▸ algebraic_reals_countable.union h)

end Countability

end Spivak.Calculus.Chapter21.Exercises

end

section

open Set Filter
open scoped Topology

namespace Spivak.Calculus.Chapter21.Exercises

/-- Problem 7(b). Discontinuities of a nondecreasing function on the closed unit interval
are countable. Continuity at the endpoints is relative to the interval. -/
theorem countable_discontinuities_unit_interval {f : ℝ → ℝ}
    (hf : MonotoneOn f (Icc (0 : ℝ) 1)) :
    {x ∈ Icc (0 : ℝ) 1 | ¬ ContinuousWithinAt f (Icc (0 : ℝ) 1) x}.Countable :=
  hf.countable_not_continuousWithinAt

/-- Problem 8(a). If every point is a local maximum, every value is a maximum on
some interval with rational endpoints. -/
theorem countable_range_of_everywhere_local_max {f : ℝ → ℝ}
    (hf : ∀ x, IsLocalMax f x) : (range f).Countable := by
  let intervalValue (q : ℚ × ℚ) : ℝ :=
    sSup (f '' Ioo (q.1 : ℝ) (q.2 : ℝ))
  apply (countable_range intervalValue).mono
  rintro _ ⟨x, rfl⟩
  have hx : ∀ᶠ y in 𝓝 x, f y ≤ f x := hf x
  obtain ⟨a, b, hab, hle⟩ := hx.exists_Ioo_subset
  obtain ⟨r, har, hrx⟩ := exists_rat_btwn hab.1
  obtain ⟨s, hxs, hsb⟩ := exists_rat_btwn hab.2
  have hmem : f x ∈ f '' Ioo (r : ℝ) (s : ℝ) :=
    ⟨x, ⟨hrx, hxs⟩, rfl⟩
  have hub : ∀ y ∈ f '' Ioo (r : ℝ) (s : ℝ), y ≤ f x := by
    rintro _ ⟨y, ⟨hry, hys⟩, rfl⟩
    exact hle ⟨har.trans hry, hys.trans hsb⟩
  exact ⟨⟨r, s⟩, le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)⟩

/-- Problem 8(b). A continuous real function with a local maximum everywhere is constant. -/
theorem constant_of_continuous_everywhere_local_max {f : ℝ → ℝ}
    (hc : Continuous f) (hf : ∀ x, IsLocalMax f x) (x y : ℝ) : f x = f y := by
  suffices h : ∀ a b, ¬ f a < f b from le_antisymm (le_of_not_gt (h y x)) (le_of_not_gt (h x y))
  intro a b hab
  have hsub : Icc (f a) (f b) ⊆ range f :=
    (isPreconnected_range hc).ordConnected.out ⟨a, rfl⟩ ⟨b, rfl⟩
  have h := (countable_range_of_everywhere_local_max hf).mono hsub
  exact (not_le_of_gt hab) (Cardinal.Real.Icc_countable_iff.mp h)


/-- On a bounded interval, a monotone real function has only finitely many jumps
exceeding any given positive length. The two limits are those on the real line. -/
theorem finite_large_jumps {f : ℝ → ℝ} (hf : Monotone f) (a b ε : ℝ) (hε : 0 < ε) :
    {x ∈ Icc a b | ε < Function.rightLim f x - Function.leftLim f x}.Finite := by
  let value (x : ℝ) := Function.leftLim f x / ε
  let bin (x : ℝ) := Int.floor (value x)
  have hsep {x y : ℝ} (hxy : x < y)
      (hx : ε < Function.rightLim f x - Function.leftLim f x) :
      value x + 1 < value y := by
    have h := hf.rightLim_le_leftLim hxy
    apply (lt_div_iff₀ hε).2
    dsimp [value]
    rw [add_mul, div_mul_cancel₀ _ hε.ne', one_mul]
    linarith
  have hbin {x y : ℝ} (hxy : x < y)
      (hx : ε < Function.rightLim f x - Function.leftLim f x) :
      bin x < bin y := by
    apply Int.lt_of_add_one_le
    apply Int.le_floor.mpr
    push_cast
    linarith [Int.floor_le (value x), hsep hxy hx]
  refine Set.Finite.of_injOn (t := Icc ⌊f (a - 1) / ε⌋ ⌊f b / ε⌋)
    (f := bin) ?_ ?_ (Set.finite_Icc _ _)
  · intro x hx
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right
      (hf.le_leftLim (by linarith [hx.1.1])) hε.le),
      Int.floor_mono (div_le_div_of_nonneg_right (hf.leftLim_le hx.1.2) hε.le)⟩
  · intro x hx y hy h
    rcases lt_trichotomy x y with hxy | heq | hyx
    · exact ((hbin hxy hx.2).ne h).elim
    · exact heq
    · exact ((hbin hyx hy.2).ne h.symm).elim

/-- Problem 7(a). Extend a function on the unit interval constantly beyond its endpoints
before taking its one-sided limits. -/
theorem finite_large_jumps_unit_interval {f : ℝ → ℝ}
    (hf : MonotoneOn f (Icc (0 : ℝ) 1)) {ε : ℝ} (hε : 0 < ε) :
    {x ∈ Icc (0 : ℝ) 1 |
      ε < Function.rightLim (fun y => f (max 0 (min 1 y))) x -
        Function.leftLim (fun y => f (max 0 (min 1 y))) x}.Finite := by
  have hm : Monotone (fun y => f (max 0 (min 1 y))) := by
    have hmem (y : ℝ) : max 0 (min 1 y) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    intro x y hxy
    exact hf (hmem x) (hmem y) (max_le_max_left 0 (min_le_min_left 1 hxy))
  exact finite_large_jumps hm 0 1 ε hε

end Spivak.Calculus.Chapter21.Exercises

end

section

open Polynomial
open scoped Polynomial

namespace Spivak.Calculus.Chapter21.Exercises

/-- Problem 3(a). A minimal-degree nonzero integer polynomial vanishing at an
irrational number has no rational root. Clear denominators in the quotient by
the putative rational linear factor to contradict minimality. -/
theorem minimal_integer_polynomial_has_no_rational_root {α : ℝ} {P : ℤ[X]}
    (hα : Irrational α) (hP : P ≠ 0) (hroot : aeval α P = 0)
    (hmin : ∀ Q : ℤ[X], Q ≠ 0 → aeval α Q = 0 → P.natDegree ≤ Q.natDegree)
    (r : ℚ) :
    (P.map (algebraMap ℤ ℚ)).eval r ≠ 0 := by
  intro hr
  let F := P.map (algebraMap ℤ ℚ)
  have hinj : Function.Injective (algebraMap ℤ ℚ) := (algebraMap ℤ ℚ).injective_int
  have hF : F ≠ 0 := by
    intro hz
    apply hP
    exact (Polynomial.map_injective _ hinj) (by simpa [F] using hz)
  obtain ⟨G, hG⟩ := dvd_iff_isRoot.mpr (show IsRoot F r from hr)
  have hG0 : G ≠ 0 := by
    intro hz
    apply hF
    simp [hG, hz]
  have hrootF : aeval α F = 0 := (aeval_map_algebraMap ℚ α P).trans hroot
  rw [hG, map_mul, map_sub, aeval_X, aeval_C] at hrootF
  have hne : α - algebraMap ℚ ℝ r ≠ 0 := by
    intro he
    exact hα ⟨r, (sub_eq_zero.mp he).symm⟩
  have hrootG : aeval α G = 0 := (mul_eq_zero.mp hrootF).resolve_left hne
  let Q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) G
  have hQ : Q ≠ 0 := mt IsFractionRing.integerNormalization_eq_zero_iff.mp hG0
  have hrootQ : aeval α Q = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ) G hrootG
  obtain ⟨⟨b, hb⟩, hBG⟩ :=
    IsLocalization.integerNormalization_map_to_map (nonZeroDivisors ℤ) G
  have hb0 : b ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨b, hb⟩
  have hdegQ : Q.natDegree = G.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj Q]
    change ((IsLocalization.integerNormalization (nonZeroDivisors ℤ) G).map _).natDegree = _
    rw [hBG, natDegree_smul G hb0]
  have hdegF : F.natDegree = 1 + G.natDegree := by
    rw [hG, natDegree_mul (X_sub_C_ne_zero _) hG0, natDegree_X_sub_C]
  rw [show F.natDegree = P.natDegree from natDegree_map_eq_of_injective hinj P] at hdegF
  have hle := hmin Q hQ hrootQ
  omega

/-- Problem 3(b). Clearing a positive denominator bounds any nonzero value
of an integer polynomial at a rational argument away from zero. -/
theorem rational_polynomial_value_lower_bound {P : ℤ[X]} {u v : ℤ}
    (hv : 0 < v) (hne : aeval ((u : ℝ) / v) P ≠ 0) :
    1 / (v : ℝ) ^ P.natDegree ≤ |aeval ((u : ℝ) / v) P| := by
  have hpos : 0 < (v : ℝ) ^ P.natDegree := pow_pos (Int.cast_pos.mpr hv) _
  rw [div_le_iff₀ hpos, mul_comm]
  simpa only [eval_map_algebraMap] using one_le_pow_mul_abs_eval_div hv (by simpa only [eval_map_algebraMap] using hne)

/-- Liouville's inequality, as in Problem 3(c), with a positive constant
uniform over rational numerators and positive integer denominators. -/
theorem liouville_lower_bound {α : ℝ} {P : ℤ[X]}
    (hα : Irrational α) (hP : P ≠ 0) (hroot : aeval α P = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (u : ℤ) (v : ℕ), 0 < v →
      c / (v : ℝ) ^ P.natDegree ≤ |α - (u : ℝ) / v| := by
  obtain ⟨A, hA, hbound⟩ := Liouville.exists_pos_real_of_irrational_root hα hP
    (by simpa only [eval_map_algebraMap] using hroot)
  refine ⟨1 / A, one_div_pos.mpr hA, ?_⟩
  intro u v hv
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  have hvpow : 0 < ((m : ℝ) + 1) ^ P.natDegree := by positivity
  simp only [Nat.cast_succ]
  rw [div_le_iff₀ hvpow, div_le_iff₀ hA]
  convert hbound u m using 1
  ring

end Spivak.Calculus.Chapter21.Exercises

end
