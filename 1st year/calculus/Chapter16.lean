import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.Floor

/-! # Spivak, Calculus, Chapter 16: Pi Is Irrational

Spivak’s proof using factorial-normalized polynomials, an alternating
derivative sum, and a positive integer integral smaller than one.
-/

open Set Filter MeasureTheory intervalIntegral
open scoped Topology Nat

namespace Spivak.Calculus.Chapter16

/-- Spivak's factorial-normalized auxiliary function. -/
noncomputable def auxFunction (n : ℕ) (x : ℝ) : ℝ :=
  x^n * (1-x)^n / (n.factorial : ℝ)

theorem continuous_auxFunction (n : ℕ) : Continuous (auxFunction n) := by
  unfold auxFunction
  fun_prop

theorem auxFunction_pos (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < auxFunction n x := by
  unfold auxFunction
  have h₁ : 0 < x := hx.1
  have h₂ : 0 < 1-x := sub_pos.mpr hx.2
  positivity

theorem auxFunction_le (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    auxFunction n x ≤ 1 / (n.factorial : ℝ) := by
  unfold auxFunction
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_one₀ (pow_le_one₀ hx.1 hx.2) (pow_nonneg (sub_nonneg.mpr hx.2) _)
    (pow_le_one₀ (sub_nonneg.mpr hx.2) (by linarith [hx.1]))

/-- The factorial defeats any fixed exponential. -/
theorem factorial_dominates (a : ℝ) :
    Tendsto (fun n : ℕ => Real.pi * (a^n / (n.factorial : ℝ))) atTop (𝓝 0) := by
  simpa only [mul_zero] using (FloorSemiring.tendsto_pow_div_factorial_atTop a).const_mul Real.pi

/-- The integral used in the contradiction. -/
noncomputable def contradictionIntegral (a : ℝ) (n : ℕ) : ℝ :=
  Real.pi * ∫ x in (0:ℝ)..1, a^n * auxFunction n x * Real.sin (Real.pi*x)

theorem contradictionIntegral_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < contradictionIntegral a n := by
  unfold contradictionIntegral
  refine mul_pos Real.pi_pos (integral_pos (by norm_num) ?_ ?_ ?_)
  · exact ((continuous_const.mul (continuous_auxFunction n)).mul (by fun_prop)).continuousOn
  · intro x hx
    have hh : 0 ≤ auxFunction n x := by
      unfold auxFunction
      exact div_nonneg (mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg (sub_nonneg.mpr hx.2) _))
        (by positivity)
    exact mul_nonneg (mul_nonneg (pow_nonneg ha.le _) hh)
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1.le)
        (by simpa using mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le))
  · refine ⟨1/2, ?_, ?_⟩
    · norm_num
    · rw [show Real.pi * (1/2) = Real.pi/2 by ring, Real.sin_pi_div_two]
      exact mul_pos (mul_pos (pow_pos ha _) (auxFunction_pos n (by norm_num))) zero_lt_one

theorem contradictionIntegral_le {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    contradictionIntegral a n ≤ Real.pi * (a^n / (n.factorial : ℝ)) := by
  unfold contradictionIntegral
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  have hc : Continuous (fun x => a^n * auxFunction n x * Real.sin (Real.pi*x)) :=
    (continuous_const.mul (continuous_auxFunction n)).mul (by fun_prop)
  have hi := integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1) (by norm_num)
    (hc.intervalIntegrable 0 1) (intervalIntegral.intervalIntegrable_const (c := a^n / (n.factorial : ℝ))) ?_
  · simpa [intervalIntegral.integral_const, smul_eq_mul] using hi
  · intro x hx
    have hpos : 0 ≤ auxFunction n x := by
      unfold auxFunction
      exact div_nonneg (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _))
        (by positivity)
    calc
      a^n * auxFunction n x * Real.sin (Real.pi*x) ≤ a^n * auxFunction n x * 1 :=
        mul_le_mul_of_nonneg_left (Real.sin_le_one _) (mul_nonneg (pow_nonneg ha _) hpos)
      _ ≤ a^n / (n.factorial : ℝ) := by
        simpa [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_left (auxFunction_le n hx) (pow_nonneg ha _)

/-- The endpoint identity obtained from the second fundamental theorem.
Here `g` is Spivak's alternating sum and `v` is its derivative. -/
theorem contradictionIntegral_eq_endpoints {a : ℝ} {n : ℕ} {g v : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (v x) x)
    (hv : ∀ x, HasDerivAt v (Real.pi^2 * a^n * auxFunction n x - Real.pi^2*g x) x) :
    contradictionIntegral a n = g 1 + g 0 := by
  let H : ℝ → ℝ := fun x => v x * Real.sin (Real.pi*x) -
    Real.pi*g x * Real.cos (Real.pi*x)
  have hd (x : ℝ) : HasDerivAt H
      (Real.pi^2 * (a^n * auxFunction n x * Real.sin (Real.pi*x))) x := by
    have hlin := (hasDerivAt_id x).const_mul Real.pi
    have hs := (Real.hasDerivAt_sin (Real.pi*x)).comp x hlin
    have hc := (Real.hasDerivAt_cos (Real.pi*x)).comp x hlin
    convert ((hv x).mul hs).sub (((hg x).const_mul Real.pi).mul hc) using 1
    simp only [Function.comp_apply]
    ring
  have hcont : Continuous (fun x => Real.pi^2 * (a^n * auxFunction n x * Real.sin (Real.pi*x))) :=
    continuous_const.mul ((continuous_const.mul (continuous_auxFunction n)).mul (by fun_prop))
  have hi := integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hi
  simp [H] at hi
  unfold contradictionIntegral
  apply mul_left_cancel₀ Real.pi_ne_zero
  nlinarith only [hi]

/-- Positive integrals tending to zero cannot all be integers. -/
theorem contradiction_from_integer_integrals {a : ℝ} (ha : 0 < a)
    (hint : ∀ n, ∃ z : ℤ, contradictionIntegral a n = z) : False := by
  have hsmall := (factorial_dominates a).eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨n, hn⟩ := hsmall.exists
  obtain ⟨z,hz⟩ := hint n
  have h₁ : (0 : ℝ) < z := hz ▸ contradictionIntegral_pos ha n
  have h₂ : (z : ℝ) < 1 := hz ▸ (contradictionIntegral_le ha.le n).trans_lt hn
  have h₁' : (0 : ℤ) < z := by exact_mod_cast h₁
  have h₂' : z < (1 : ℤ) := by exact_mod_cast h₂
  omega

end Spivak.Calculus.Chapter16

open Polynomial Function
open scoped Nat

namespace Spivak.Calculus.Chapter16

/-- Spivak's auxiliary polynomial, with factorial normalization. -/
noncomputable def auxPolynomial (n : ℕ) : Polynomial ℝ :=
  (X^n * (1-X)^n) * C (1/(n.factorial:ℝ))

theorem auxPolynomial_eval (n : ℕ) (x : ℝ) :
    (auxPolynomial n).eval x = x^n * (1-x)^n / (n.factorial:ℝ) := by
  simp [auxPolynomial, div_eq_mul_inv]

theorem auxPolynomial_natDegree_le (n : ℕ) :
    (auxPolynomial n).natDegree ≤ 2*n := by
  have hm : (1-(X : Polynomial ℝ)).natDegree ≤ 1 :=
    (natDegree_sub_le (1 : Polynomial ℝ) X).trans (by simp)
  have hp : ((1-(X : Polynomial ℝ))^n).natDegree ≤ n := by
    simpa using natDegree_pow_le_of_le n hm
  unfold auxPolynomial
  exact (natDegree_mul_C_le _ _).trans
    (natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega))

theorem auxPolynomial_iterate_derivative_eq_zero (n k : ℕ) (hk : 2*n < k) :
    (derivative^[k]) (auxPolynomial n) = 0 :=
  iterate_derivative_eq_zero ((auxPolynomial_natDegree_le n).trans_lt hk)

/-- Evaluation at zero extracts a factorial times a coefficient.
The factorial cancels the normalization whenever the coefficient is nonzero. -/
theorem auxPolynomial_derivative_zero_integer (n k : ℕ) :
    ∃ z : ℤ, ((derivative^[k]) (auxPolynomial n)).eval 0 = z := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self]
  unfold auxPolynomial
  rw [coeff_mul_C, coeff_X_pow_mul']
  by_cases hn : n ≤ k
  · rw [if_pos hn]
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hn
    have hcast (j : ℕ) :
        (((1-X)^n : Polynomial ℝ).coeff j) =
          (((1-X)^n : Polynomial ℤ).coeff j : ℝ) := by
      have hm : (((1-X)^n : Polynomial ℤ).map (Int.castRingHom ℝ)) =
          ((1-X)^n : Polynomial ℝ) := by
        rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X]
      have hh := Polynomial.coeff_map (p := ((1-X)^n : Polynomial ℤ))
        (Int.castRingHom ℝ) j
      rw [hm] at hh
      exact hh
    refine ⟨(q : ℤ) * (((1-X)^n : Polynomial ℤ).coeff (k-n)), ?_⟩
    rw [hcast, nsmul_eq_mul, hq]
    push_cast
    field_simp [show (n.factorial:ℝ) ≠ 0 by positivity]
  · rw [if_neg hn]
    exact ⟨0, by simp⟩

/-- Reflecting about the interval midpoint gives the same integrality at one. -/
theorem auxPolynomial_derivative_one_integer (n k : ℕ) :
    ∃ z : ℤ, ((derivative^[k]) (auxPolynomial n)).eval 1 = z := by
  have hsymm : (auxPolynomial n).comp (1-X) = auxPolynomial n := by
    simp [auxPolynomial, mul_comm]
  have heq := iterate_derivative_comp_one_sub_X (auxPolynomial n) k
  rw [hsymm] at heq
  have h := congrArg (Polynomial.eval (0:ℝ)) heq
  have h' : ((derivative^[k]) (auxPolynomial n)).eval 0 =
      (-1:ℝ)^k * ((derivative^[k]) (auxPolynomial n)).eval 1 := by
    simpa [eval_comp] using h
  obtain ⟨z, hz⟩ := auxPolynomial_derivative_zero_integer n k
  refine ⟨(-1 : ℤ)^k * z, ?_⟩
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← hz, h', ← mul_assoc, ← mul_pow]
  simp

end Spivak.Calculus.Chapter16

open Polynomial
open scoped BigOperators

namespace Spivak.Calculus.Chapter16

/-- The second derivative operator on real polynomials. -/
noncomputable def secondPolynomialDerivative (P : Polynomial ℝ) : Polynomial ℝ :=
  P.derivative.derivative

/-- The alternating derivative polynomial in Spivak's proof, expressed
recursively by removing its first term and passing to the second derivative. -/
noncomputable def oscillatorPolynomial (a b : ℤ) : ℕ → Polynomial ℝ → Polynomial ℝ
  | 0, P => P
  | n + 1, P => C ((a : ℝ) ^ (n+1)) * P -
      C (b : ℝ) * oscillatorPolynomial a b n (secondPolynomialDerivative P)

/-- The recurrence expands to the alternating sum with coefficients
`(-1)^k a^(n-k) b^k` from the chapter. -/
theorem oscillatorPolynomial_eq_sum (a b : ℤ) (n : ℕ) (P : Polynomial ℝ) :
    oscillatorPolynomial a b n P =
      ∑ k ∈ Finset.range (n+1),
        C ((-1 : ℝ)^k * (a : ℝ)^(n-k) * (b : ℝ)^k) *
          ((Polynomial.derivative^[2*k]) P) := by
  induction n generalizing P with
  | zero => simp [oscillatorPolynomial]
  | succ n ih =>
    rw [Finset.sum_range_succ', oscillatorPolynomial, ih, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    simp only [pow_zero, Nat.sub_zero, one_mul, mul_one, Nat.mul_zero,
      Function.iterate_zero_apply]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hiter : (Polynomial.derivative^[2*k]) (secondPolynomialDerivative P) =
        (Polynomial.derivative^[2*(k+1)]) P := by
      rw [Nat.mul_succ, Function.iterate_add_apply]
      rfl
    rw [hiter, Nat.succ_sub_succ_eq_sub, ← mul_assoc, ← C_mul, ← neg_mul, ← C_neg]
    congr 1
    congr 1
    rw [pow_succ (-1 : ℝ), pow_succ (b : ℝ)]
    ring

private theorem secondPolynomialDerivative_iterate (P : Polynomial ℝ) (n : ℕ) :
    (secondPolynomialDerivative^[n]) P = (Polynomial.derivative^[2*n]) P := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Nat.mul_succ,
      add_comm (2*n) 2, Function.iterate_add_apply]
    rfl

private theorem secondPolynomialDerivative_sub (p q : Polynomial ℝ) :
    secondPolynomialDerivative (p-q) =
      secondPolynomialDerivative p - secondPolynomialDerivative q := by
  simp [secondPolynomialDerivative, derivative_sub]

private theorem secondPolynomialDerivative_C_mul (c : ℝ) (p : Polynomial ℝ) :
    secondPolynomialDerivative (C c * p) = C c * secondPolynomialDerivative p := by
  simp [secondPolynomialDerivative]

/-- The cancellation of all derivative terms of positive order in the
alternating polynomial, when the relevant iterated derivative vanishes. -/
theorem oscillatorPolynomial_equation_of_iterate_zero (a b : ℤ) (n : ℕ)
    (P : Polynomial ℝ) (lam : ℝ) (hscale : lam * (b : ℝ) = a)
    (hzero : (secondPolynomialDerivative^[n+1]) P = 0) :
    secondPolynomialDerivative (oscillatorPolynomial a b n P) +
      C lam * oscillatorPolynomial a b n P = C (lam * (a : ℝ)^n) * P := by
  induction n generalizing P with
  | zero =>
    change secondPolynomialDerivative P = 0 at hzero
    simp [oscillatorPolynomial, hzero]
  | succ n ih =>
    have hzero' : (secondPolynomialDerivative^[n+1]) (secondPolynomialDerivative P) = 0 := by
      rw [← Function.iterate_succ_apply]
      exact hzero
    have h := ih (secondPolynomialDerivative P) hzero'
    have hs : C lam * C (b : ℝ) = (C (a : ℝ) : Polynomial ℝ) := by rw [← C_mul, hscale]
    rw [oscillatorPolynomial, secondPolynomialDerivative_sub,
      secondPolynomialDerivative_C_mul, secondPolynomialDerivative_C_mul]
    simp only [C_mul, map_pow, pow_succ] at ⊢ h
    linear_combination - C (b : ℝ) * h -
      C (a : ℝ)^n * secondPolynomialDerivative P * hs

/-- The oscillator equation for a polynomial of degree at most `2*n`. -/
theorem oscillatorPolynomial_equation (a b : ℤ) (n : ℕ)
    (P : Polynomial ℝ) (lam : ℝ) (hscale : lam * (b : ℝ) = a)
    (hdegree : P.natDegree ≤ 2*n) :
    secondPolynomialDerivative (oscillatorPolynomial a b n P) +
      C lam * oscillatorPolynomial a b n P = C (lam * (a : ℝ)^n) * P := by
  apply oscillatorPolynomial_equation_of_iterate_zero a b n P lam hscale
  rw [secondPolynomialDerivative_iterate]
  exact iterate_derivative_eq_zero (by omega)

/-- Pointwise form of the polynomial equation, with the derivative
of the first derivative expressed as a genuine derivative witness. -/
theorem oscillatorPolynomial_hasDerivAt_derivative (a b : ℤ) (n : ℕ)
    (P : Polynomial ℝ) (lam : ℝ) (hscale : lam * (b : ℝ) = a)
    (hdegree : P.natDegree ≤ 2*n) (x : ℝ) :
    let G := oscillatorPolynomial a b n P
    HasDerivAt (fun t => G.derivative.eval t)
      (lam * (a : ℝ)^n * P.eval x - lam * G.eval x) x := by
  dsimp only
  let G := oscillatorPolynomial a b n P
  have he := congrArg (fun Q : Polynomial ℝ => Q.eval x)
    (oscillatorPolynomial_equation a b n P lam hscale hdegree)
  change (secondPolynomialDerivative G + C lam * G).eval x =
    (C (lam * (a : ℝ)^n) * P).eval x at he
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    secondPolynomialDerivative] at he
  have hvalue : G.derivative.derivative.eval x =
      lam * (a : ℝ)^n * P.eval x - lam * G.eval x := eq_sub_of_add_eq he
  rw [← hvalue]
  exact G.derivative.hasDerivAt x

/-- If all even derivatives through order `2*n` evaluate to integers
at a point, the alternating derivative polynomial does too. -/
theorem oscillatorPolynomial_eval_integer (a b : ℤ) (n : ℕ)
    (P : Polynomial ℝ) (x : ℝ)
    (hint : ∀ k ≤ n, ∃ z : ℤ, ((Polynomial.derivative^[2*k]) P).eval x = z) :
    ∃ z : ℤ, (oscillatorPolynomial a b n P).eval x = z := by
  induction n generalizing P with
  | zero => simpa [oscillatorPolynomial] using hint 0 le_rfl
  | succ n ih =>
    obtain ⟨p,hp⟩ := hint 0 (Nat.zero_le _)
    simp only [Nat.mul_zero, Function.iterate_zero_apply] at hp
    obtain ⟨q,hq⟩ := ih (secondPolynomialDerivative P) (by
      intro k hk
      have hiter : (Polynomial.derivative^[2*k]) (secondPolynomialDerivative P) =
          (Polynomial.derivative^[2*(k+1)]) P := by
        rw [Nat.mul_succ, Function.iterate_add_apply]
        rfl
      rw [hiter]
      exact hint (k+1) (Nat.succ_le_succ hk))
    refine ⟨a^(n+1)*p-b*q, ?_⟩
    simp [oscillatorPolynomial, hp, hq]

end Spivak.Calculus.Chapter16

namespace Spivak.Calculus.Chapter16

/-- Theorem 1, proved by Spivak's integer-valued integral argument. -/
theorem irrational_pi_squared : Irrational (Real.pi ^ 2) := by
  intro h
  obtain ⟨q,hq⟩ := h
  let a : ℤ := q.num
  let b : ℤ := q.den
  have hb : (0 : ℝ) < b := by
    dsimp [b]
    exact_mod_cast q.pos
  have hq' : Real.pi ^ 2 = (a : ℝ) / b := by
    rw [← hq]
    exact_mod_cast (Rat.num_div_den q).symm
  have hscale : Real.pi ^ 2 * (b : ℝ) = a := (eq_div_iff hb.ne').mp hq'
  have ha : (0 : ℝ) < a := by rw [← hscale]; positivity
  apply contradiction_from_integer_integrals ha
  intro n
  let P := auxPolynomial n
  let G := oscillatorPolynomial a b n P
  obtain ⟨z₀,h₀⟩ := oscillatorPolynomial_eval_integer a b n P 0
    (fun k _ => auxPolynomial_derivative_zero_integer n (2*k))
  obtain ⟨z₁,h₁⟩ := oscillatorPolynomial_eval_integer a b n P 1
    (fun k _ => auxPolynomial_derivative_one_integer n (2*k))
  have hv (x : ℝ) : HasDerivAt G.derivative.eval
      (Real.pi ^ 2 * (a : ℝ)^n * auxFunction n x - Real.pi ^ 2 * G.eval x) x := by
    have hd := oscillatorPolynomial_hasDerivAt_derivative a b n P (Real.pi^2) hscale
      (auxPolynomial_natDegree_le n) x
    have hp : P.eval x = auxFunction n x := auxPolynomial_eval n x
    simpa only [hp] using hd
  refine ⟨z₁+z₀, ?_⟩
  rw [contradictionIntegral_eq_endpoints (fun x => G.hasDerivAt x) hv]
  change G.eval 1 + G.eval 0 = _
  rw [show G.eval 1 = z₁ from h₁, show G.eval 0 = z₀ from h₀, Int.cast_add]

/-- The irrationality of the square implies the irrationality of π. -/
theorem irrational_pi_spivak : Irrational Real.pi := by
  rintro ⟨q,hq⟩
  apply irrational_pi_squared
  exact ⟨q^2, by simp only [Rat.cast_pow, hq]⟩

end Spivak.Calculus.Chapter16

open Filter Real
open scoped Topology BigOperators

namespace Spivak.Calculus.Chapter16

/-- The triangle-area identity in Exercise 1(a), in coordinates on the
unit circle. The condition selects the smaller nonnegative coordinate. -/
theorem triangle_area_half_chord {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x)
    (hcircle : x^2 + y^2 = 1) :
    y/2 = (1/2) * √((1 - √(1 - 16*(x*y/2)^2))/2) := by
  have hsum : 0 ≤ x+y := by linarith
  have hs : 0 ≤ x^2-y^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hyx) hsum]
  have hrad : 1 - 16*(x*y/2)^2 = (x^2-y^2)^2 := by
    nlinarith only [congrArg (fun z : ℝ => z^2) hcircle]
  rw [hrad, Real.sqrt_sq hs]
  have h : (1-(x^2-y^2))/2 = y^2 := by linarith
  rw [h, Real.sqrt_sq hy]
  ring

/-- The area of an inscribed regular polygon, written as the sum of
the central triangles' areas. -/
noncomputable def regularPolygonArea (m : ℝ) : ℝ := m * sin (2*π/m)/2

/-- Exercise 2(a), expressed without division by the area. -/
theorem regularPolygonArea_double_mul_cos {m : ℝ} (hm : m ≠ 0) :
    regularPolygonArea (2*m) * cos (π/m) = regularPolygonArea m := by
  unfold regularPolygonArea
  have h₁ : 2*π/(2*m) = π/m := by field_simp
  have h₂ : 2*π/m = 2*(π/m) := by ring
  rw [h₁, h₂, Real.sin_two_mul]
  ring

/-- Exercise 1(b): the radical recurrence for doubling the number of sides.
At least four sides ensures the cosine of the central angle is nonnegative. -/
theorem regularPolygonArea_radical {m : ℝ} (hm : 4 ≤ m) :
    regularPolygonArea (2*m) =
      (m/2) * √(2 - 2*√(1-(2*regularPolygonArea m/m)^2)) := by
  have hm₀ : 0 < m := by linarith
  let angle := 2*π/m
  have hangle₀ : 0 ≤ angle := by dsimp [angle]; positivity
  have hangle₁ : angle ≤ π/2 := by
    dsimp [angle]
    apply (div_le_iff₀ hm₀).2
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hm)]
  have hc : 0 ≤ cos angle :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hangle₁
  have hinner : 2*regularPolygonArea m/m = sin angle := by
    unfold regularPolygonArea
    dsimp [angle]
    field_simp
  have hroot : √(1-(sin angle)^2) = cos angle := by
    rw [show 1-(sin angle)^2=(cos angle)^2 by linarith [Real.sin_sq_add_cos_sq angle], Real.sqrt_sq hc]
  have hhalf : 2*π/(2*m) = angle/2 := by dsimp [angle]; field_simp
  have hs := Real.sin_half_eq_sqrt hangle₀ (show angle ≤ 2*π by linarith [Real.pi_pos])
  rw [hinner, hroot, regularPolygonArea, hhalf, hs]
  rw [show 2-2*cos angle=4*((1-cos angle)/2) by ring, Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ))]
  norm_num
  ring

/-- Successive halvings of a right angle. -/
noncomputable def vieteAngle (n : ℕ) : ℝ := (π/2) / 2^n

theorem vieteAngle_succ (n : ℕ) : vieteAngle (n+1) = vieteAngle n / 2 := by
  simp only [vieteAngle, pow_succ, div_div, mul_assoc]

/-- The first cosine factors begin with the cosine of π/4. -/
noncomputable def vieteProduct (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, cos (vieteAngle (k+1))

/-- The finite double-angle identity underlying Exercise 2(b). -/
theorem vieteProduct_finite (n : ℕ) :
    (2:ℝ)^n * sin (vieteAngle n) * vieteProduct n = 1 := by
  induction n with
  | zero => simp [vieteAngle, vieteProduct]
  | succ n ih =>
      have hs : sin (vieteAngle n) = 2 * sin (vieteAngle (n+1)) * cos (vieteAngle (n+1)) := by
        rw [← Real.sin_two_mul]
        congr 1
        rw [vieteAngle_succ]
        ring
      rw [hs] at ih
      rw [vieteProduct, Finset.prod_range_succ, pow_succ]
      change (2:ℝ)^n * 2 * sin (vieteAngle (n+1)) *
        (vieteProduct n * cos (vieteAngle (n+1))) = 1
      linarith only [show (2:ℝ)^n * 2 * sin (vieteAngle (n+1)) *
        (vieteProduct n * cos (vieteAngle (n+1))) =
        (2:ℝ)^n * (2 * sin (vieteAngle (n+1)) * cos (vieteAngle (n+1))) * vieteProduct n by ring, ih]

/-- The finite cosine product gives the ratio of the square's area to
the area after the specified number of polygon doublings. -/
theorem vieteProduct_polygon_area (n : ℕ) :
    regularPolygonArea ((2:ℝ)^(n+2)) * vieteProduct n = 2 := by
  have ha : 2*π/(2:ℝ)^(n+2) = vieteAngle n := by
    unfold vieteAngle
    rw [pow_add]
    field_simp
  rw [regularPolygonArea,ha]
  rw [pow_add]
  calc
    (2:ℝ)^n * 2^2 * sin (vieteAngle n) / 2 * vieteProduct n =
        2 * ((2:ℝ)^n * sin (vieteAngle n) * vieteProduct n) := by ring
    _ = 2 := by rw [vieteProduct_finite, mul_one]

/-- Exercise 2(c): each new radical is obtained by the half-angle formula. -/
theorem viete_half_angle (n : ℕ) :
    cos (vieteAngle (n+1)) = √((1+cos (vieteAngle n))/2) := by
  rw [vieteAngle_succ]
  have h₀ : 0 ≤ vieteAngle n := by unfold vieteAngle; positivity
  have h₁ : vieteAngle n ≤ π := by
    unfold vieteAngle
    have hp : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    apply (div_le_iff₀ (by positivity)).2
    exact (show π/2 ≤ π by linarith [Real.pi_pos]).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hp Real.pi_pos.le)
  exact Real.cos_half (by linarith [Real.pi_pos]) h₁

theorem tendsto_vieteAngle : Tendsto vieteAngle atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))

/-- Viète's product converges to 2/π. -/
theorem tendsto_vieteProduct : Tendsto vieteProduct atTop (𝓝 (2/π)) := by
  have hs : Tendsto (fun n => sinc (vieteAngle n)) atTop (𝓝 1) := by
    simpa using Real.continuous_sinc.continuousAt.tendsto.comp tendsto_vieteAngle
  have ht : Tendsto (fun n => (2/π) / sinc (vieteAngle n)) atTop (𝓝 ((2/π)/1)) :=
    tendsto_const_nhds.div hs one_ne_zero
  rw [div_one] at ht
  apply ht.congr
  intro n
  have hp : 0 < vieteAngle n := by unfold vieteAngle; positivity
  have ha : (2:ℝ)^n * vieteAngle n = π/2 := by unfold vieteAngle; field_simp
  have he : sinc (vieteAngle n) * vieteProduct n = 2/π := by
    rw [Real.sinc_of_ne_zero hp.ne']
    apply (eq_div_iff Real.pi_ne_zero).2
    calc
      sin (vieteAngle n) / vieteAngle n * vieteProduct n * π =
        2 * ((2:ℝ)^n * sin (vieteAngle n) * vieteProduct n) := by
          rw [show π = 2*((2:ℝ)^n*vieteAngle n) by rw [ha]; ring]
          field_simp
      _ = 2 := by rw [vieteProduct_finite, mul_one]
  have hn : sinc (vieteAngle n) ≠ 0 := by
    intro h
    rw [h, zero_mul] at he
    exact (div_ne_zero two_ne_zero Real.pi_ne_zero) he.symm
  exact (div_eq_iff hn).2 (by simpa only [mul_comm] using he.symm)

/-- Direct identification of the product factors with the nested radicals. -/
theorem viete_cos_nested_radical (n : ℕ) :
    cos (vieteAngle n) = Real.sqrtTwoAddSeries 0 n / 2 := by
  unfold vieteAngle
  rw [div_div, mul_comm (2:ℝ), ← pow_succ]
  exact Real.cos_pi_over_two_pow n

/-- The areas of the regular polygons with successively doubled side counts
converge to the area of the unit disk. -/
theorem tendsto_regularPolygonArea_dyadic :
    Tendsto (fun n : ℕ => regularPolygonArea ((2:ℝ)^(n+2))) atTop (𝓝 π) := by
  have ht : Tendsto (fun n => (2:ℝ) / vieteProduct n) atTop (𝓝 (2 / (2/π))) :=
    tendsto_const_nhds.div tendsto_vieteProduct (div_ne_zero two_ne_zero Real.pi_ne_zero)
  have hq : (2:ℝ) / (2/π) = π := by field_simp
  rw [hq] at ht
  apply ht.congr
  intro n
  have h := vieteProduct_polygon_area n
  have hp : vieteProduct n ≠ 0 := by
    intro hz
    simp [hz] at h
  exact (div_eq_iff hp).2 h.symm

end Spivak.Calculus.Chapter16
