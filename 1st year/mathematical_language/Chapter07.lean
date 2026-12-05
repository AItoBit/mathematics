import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic

/-!
# Chapter 7: Complex numbers

Formalization of Chapter 7 of Delgado Pineda and Muñoz Bouzo,
*Lenguaje matemático, conjuntos y números*. Check with Mathlib v4.28.0.
The printed sextic in 6(c) is represented by its exact roots multiset.
Exercises 7(b) and 8 include counterexamples to the printed identities.
-/

namespace MathematicalLanguage.Chapter07

open Complex
open scoped ComplexConjugate BigOperators

def coordinates : ℂ ≃ ℝ × ℝ where
  toFun z := (z.re,z.im)
  invFun p := ⟨p.1,p.2⟩
  left_inv z := by cases z; rfl
  right_inv p := by cases p; rfl

theorem exercise01 (z w : ℂ) :
    coordinates (z+w) = (z.re+w.re,z.im+w.im) ∧
      coordinates (z*w) = (z.re*w.re-z.im*w.im,z.re*w.im+z.im*w.re) ∧
      coordinates (-z) = (-z.re,-z.im) ∧
      coordinates z⁻¹ = (z.re / normSq z, -z.im / normSq z) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  simp [coordinates, Complex.inv_re, Complex.inv_im, neg_div]

theorem complex_not_ordered_field [LinearOrder ℂ] [IsStrictOrderedRing ℂ] : False := by
  have h := sq_nonneg I
  rw [I_sq] at h
  exact (neg_lt_zero.mpr zero_lt_one).not_ge h

theorem polar_form (z : ℂ) : (‖z‖ : ℂ) * exp ((z.arg : ℂ)*I) = z :=
  norm_mul_exp_arg_mul_I z

theorem complex_nth_root (z : ℂ) {n : ℕ} (hn : 0 < n) : ∃ w : ℂ, w^n=z :=
  IsAlgClosed.exists_pow_nat_eq z hn

theorem nth_root_family {n : ℕ} (hn : 0 < n) {w : ℂ} (hw : w ≠ 0) (z : ℂ) :
    z^n = w^n ↔ ∃ k < n, z = w * exp (2 * Real.pi * I / (n:ℂ))^k := by
  letI : NeZero n := ⟨hn.ne'⟩
  let u : ℂ := exp (2 * Real.pi * I / (n:ℂ))
  have hu : IsPrimitiveRoot u n := Complex.isPrimitiveRoot_exp n hn.ne'
  change z^n = w^n ↔ ∃ k < n, z = w*u^k
  constructor
  · intro h
    have hd : (z/w)^n = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hw)]
    obtain ⟨k, hk, hku⟩ := hu.eq_pow_of_pow_eq_one hd
    exact ⟨k,hk,by simpa [mul_comm] using (div_eq_iff hw).mp hku.symm⟩
  · rintro ⟨k, _, rfl⟩
    rw [mul_pow, pow_right_comm u k n, hu.pow_eq_one, one_pow, mul_one]

theorem fundamental_theorem (p : Polynomial ℂ) (hp : 0 < p.natDegree) :
    ∃ z : ℂ, p.eval z = 0 :=
  IsAlgClosed.exists_root p (fun h =>
    (ne_of_gt hp) (Polynomial.natDegree_eq_of_degree_eq_some (n := 0) h))

noncomputable def quotientExercise (a : ℝ) : ℂ := ((a:ℂ)+6*I)/(2-I)

theorem exercise02_coordinates (a : ℝ) :
    (quotientExercise a).re = (2*a-6)/5 ∧ (quotientExercise a).im = (a+12)/5 := by
  constructor <;> norm_num [quotientExercise, div_re, div_im, normSq_apply, mul_re, mul_im] <;> ring

theorem exercise02 (a : ℝ) :
    ((quotientExercise a).im = 0 ↔ a = -12) ∧
    ((quotientExercise a).re = 0 ↔ a = 3) ∧
    ((quotientExercise a).re < 0 ∧ (quotientExercise a).im = -(quotientExercise a).re ↔ a = -2) := by
  obtain ⟨hr,hi⟩ := exercise02_coordinates a
  rw [hr,hi]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intro h
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith [h.2]
  · constructor <;> linarith

theorem exercise03a : 1/(1+I)+1/(1-I)=1 := by
  have h₁ : (1:ℂ)+I ≠ 0 := by intro h; have := congrArg re h; norm_num at this
  have h₂ : (1:ℂ)-I ≠ 0 := by intro h; have := congrArg re h; norm_num at this
  field_simp
  linear_combination I_sq

theorem exercise03b : ((((√(3:ℝ)):ℂ)-I)/(1+I*((√(3:ℝ)):ℂ)))^9 = -I := by
  have h : (1:ℂ)+I*((√(3:ℝ)):ℂ) ≠ 0 := by
    intro h
    have := congrArg re h
    norm_num [mul_re] at this
  have he : (((√(3:ℝ)):ℂ)-I)/(1+I*((√(3:ℝ)):ℂ)) = -I := by
    apply (div_eq_iff h).mpr
    linear_combination ((√(3:ℝ)):ℂ)*I_sq
  rw [he, show (9:ℕ) = 2*4+1 by decide, pow_succ, pow_mul, neg_pow_two, I_sq]
  norm_num

theorem exercise03c (a : ℝ) :
    (1+I*(a:ℂ))/(2*(a:ℂ)+I*((a:ℂ)^2-1)) = ((a:ℂ)+I)/((a:ℂ)^2+1) := by
  have h₁ : (1:ℂ)+I*(a:ℂ) ≠ 0 := by
    intro h
    have := congrArg re h
    norm_num [mul_re] at this
  have h₂ : (a:ℂ)-I ≠ 0 := by
    intro h
    have := congrArg im h
    norm_num at this
  have h₃ : (a:ℂ)^2+1 ≠ 0 := by exact_mod_cast (show (a^2+1:ℝ) ≠ 0 by positivity)
  rw [show 2*(a:ℂ)+I*((a:ℂ)^2-1) = (1+I*(a:ℂ))*((a:ℂ)-I) by
    linear_combination (a:ℂ)*I_sq]
  field_simp
  linear_combination I_sq

private theorem unit_conj_mul {z : ℂ} (h : ‖z‖ = 1) : conj z * z = 1 := by
  rw [← normSq_eq_conj_mul_self, ← Complex.sq_norm, h]
  norm_num

theorem exercise04 (z w : ℂ) (hz : ‖z‖=1) (hw : ‖w‖=1) (h : z*w ≠ -1) :
    ((z+w)/(1+z*w)).im=0 := by
  have hd : 1+z*w ≠ 0 := fun e => h (by linear_combination e)
  have hd' : 1+conj z*conj w ≠ 0 := by
    simpa using (map_ne_zero (starRingEnd ℂ)).mpr hd
  have hz' := unit_conj_mul hz
  have hw' := unit_conj_mul hw
  have he : conj ((z+w)/(1+z*w)) = (z+w)/(1+z*w) := by
    rw [map_div₀, map_add, map_add, map_one, map_mul]
    apply (div_eq_div_iff hd' hd).mpr
    linear_combination -conj w*hz' - conj z*hw' + w*hz' + z*hw'
  have hi := congrArg im he
  rw [conj_im] at hi
  linarith

theorem exercise05 (z : ℂ) : z^2=conj z ↔ z=0 ∨ z^3=1 := by
  constructor
  · intro h
    by_cases hz : z=0
    · exact Or.inl hz
    · right
      have hn := congrArg norm h
      rw [norm_pow, norm_conj] at hn
      have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hf : ‖z‖*(‖z‖-1)=0 := by nlinarith
      have he := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hp.ne')
      rw [pow_succ, h, unit_conj_mul he]
  · rintro (rfl | h)
    · simp
    · have hz : z ≠ 0 := by rintro rfl; norm_num at h
      have hn := congrArg norm h
      rw [norm_pow, norm_one] at hn
      have hf : (‖z‖-1)*(‖z‖^2+‖z‖+1)=0 := by nlinarith only [hn]
      have he := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (by positivity))
      apply mul_right_cancel₀ hz
      rw [unit_conj_mul he, ← pow_succ]
      exact h

theorem exercise05_explicit (z : ℂ) :
    z^2 = conj z ↔ z = 0 ∨ ∃ k < 3, z = exp (2 * Real.pi * I / 3)^k := by
  rw [exercise05]
  have h := nth_root_family (n := 3) (w := 1) (by decide) (by norm_num) z
  simpa using or_congr_right h

theorem exercise06a (z : ℂ) : z^10+2*z^5+1=0 ↔ z^5 = -1 := by
  have he : z^10+2*z^5+1 = (z^5+1)^2 := by ring
  rw [he, pow_eq_zero_iff (by decide)]
  constructor <;> intro h <;> linear_combination h

theorem exercise06a_explicit (z : ℂ) :
    z^10+2*z^5+1=0 ↔ ∃ k < 5,
      z = exp ((Real.pi:ℂ)*I/5) * exp (2*Real.pi*I/5)^k := by
  let w : ℂ := exp ((Real.pi:ℂ)*I/5)
  have hw : w^5 = -1 := by
    dsimp [w]
    rw [← exp_nat_mul, show (↑(5:ℕ):ℂ)*((Real.pi:ℂ)*I/5) = Real.pi*I by push_cast; ring,
      exp_pi_mul_I]
  rw [exercise06a, ← hw]
  exact nth_root_family (by decide) (exp_ne_zero _) z

theorem exercise06b (z : ℂ) :
    z^2+2*(1+I)*z-5*(1+2*I)=0 ↔ z=2+I ∨ z= -4-3*I := by
  have he : z^2+2*(1+I)*z-5*(1+2*I) = (z-(2+I))*(z-(-4-3*I)) := by
    linear_combination 3*I_sq
  rw [he, mul_eq_zero, sub_eq_zero, sub_eq_zero]

noncomputable def sextic : Polynomial ℂ :=
  2*Polynomial.X^6+3*Polynomial.X^5+3*Polynomial.X^4+2*Polynomial.X^3+
    3*Polynomial.X^2+3*Polynomial.X+1

noncomputable def exercise06cRoots : Multiset ℂ := sextic.roots

theorem sextic_degree : sextic.natDegree = 6 := by
  unfold sextic
  compute_degree!

theorem exercise06c_card : exercise06cRoots.card = 6 :=
  (IsAlgClosed.splits sextic).natDegree_eq_card_roots.symm.trans sextic_degree

theorem exercise06c (z : ℂ) : z^6+z^3*(z+1)^3+(z+1)^3=0 ↔ z ∈ exercise06cRoots := by
  rw [exercise06cRoots, Polynomial.mem_roots (by intro h; have hd := sextic_degree; simp [h] at hd)]
  simp only [sextic, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  constructor <;> intro h <;> linear_combination h

theorem exercise07a (a b c z₁ z₂ : ℂ) (ha : a ≠ 0)
    (hf : ∀ z : ℂ, a*z^2+b*z+c = a*(z-z₁)*(z-z₂)) :
    z₁+z₂ = -b/a ∧ z₁*z₂ = c/a := by
  have h₀ := hf 0
  have h₁ := hf 1
  constructor <;> apply (eq_div_iff ha).mpr
  · linear_combination h₁ - h₀
  · linear_combination -h₀

theorem exercise07b (z w : ℂ) (hz : ‖z‖=1) (hw : ‖w‖=1) :
    ‖z*w‖=1 ∧ ‖-(z+w)‖≤2 ∧ (-(z+w)) = z*w*conj (-(z+w)) := by
  refine ⟨by rw [norm_mul,hz,hw,mul_one], ?_, ?_⟩
  · rw [norm_neg]
    have h := norm_add_le z w
    linarith
  · rw [map_neg, map_add]
    linear_combination z*unit_conj_mul hw + w*unit_conj_mul hz

theorem exercise07b_printed_counterexample :
    ‖I‖=1 ∧ (I*I).arg ≠ (2*(-(I+I))).arg := by
  refine ⟨norm_I,?_⟩
  rw [I_mul_I, arg_neg_one]
  intro he
  have hh := Complex.sin_arg (2*(-(I+I)))
  rw [← he, Real.sin_pi] at hh
  have hn : ‖(2:ℂ)*(-(I+I))‖ ≠ 0 := norm_ne_zero_iff.mpr (by
    intro h
    have := congrArg im h
    norm_num [mul_im] at this)
  have hz := (div_eq_zero_iff.mp hh.symm).resolve_right hn
  norm_num [mul_im] at hz

theorem exercise07b_printed_converse_counterexample :
    ‖I‖=1 ∧ ‖I‖≤2 ∧ I.arg=(2*I).arg ∧
      ¬ ∃ z w : ℂ, ‖z‖=1 ∧ ‖w‖=1 ∧ -(z+w)=I ∧ z*w=I := by
  refine ⟨norm_I, by simp, ?_, ?_⟩
  · symm
    simpa using Complex.arg_real_mul I (by norm_num : (0:ℝ)<2)
  · rintro ⟨z,w,hz,hw,hb,hc⟩
    have he := (exercise07b z w hz hw).2.2
    rw [hb,hc,Complex.conj_I, mul_neg, I_mul_I, neg_neg] at he
    have := congrArg im he
    norm_num at this

theorem exercise08 (z w : ℂ) :
    normSq (z+w) = normSq z+2*(z*conj w).re+normSq w ∧
    normSq (z-w) = normSq z-2*(z*conj w).re+normSq w ∧
    normSq (z+w)+normSq (z-w)=2*(normSq z+normSq w) := by
  simp only [normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, conj_re, conj_im]
  constructor
  · ring
  constructor <;> ring

theorem exercise08_circle (z w : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    dist z w = r ↔ normSq z-2*(z*conj w).re+normSq w = r^2 := by
  rw [dist_eq_norm, ← (exercise08 z w).2.1, ← Complex.sq_norm]
  constructor
  · intro h; rw [h]
  · intro h
    have hn := norm_nonneg (z-w)
    nlinarith [sq_nonneg (‖z-w‖-r)]

theorem exercise08_printed_counterexample :
    normSq (I+I) ≠ normSq I+2*(I*I).re+normSq I := by
  norm_num [normSq_apply, add_re, add_im, I_mul_I]

/-- Exercise 9(a). The two degenerate cases are excluded so both lines exist. -/
theorem exercise09_perpendicular (z : ℂ) (hz : z ≠ 0) (hq : 1 + z^2 ≠ 0) :
    z ≠ 0 ∧ 1+z^2 ≠ 0 ∧ (z * star (1+z^2)).re = 0 ↔ z.re = 0 := by
  have he : (z * star (1+z^2)).re = z.re * (1 + z.re^2 + z.im^2) := by
    simp [pow_two, Complex.mul_re, Complex.mul_im]
    ring
  rw [he]
  simp [hz, hq, mul_eq_zero, show 1 + z.re^2 + z.im^2 ≠ 0 by positivity]

/-- Exercise 9(b). The points lie on the real axis or unit circle. -/
theorem exercise09_collinear (z : ℂ) :
    (z * star (1+z^2)).im = 0 ↔ z.im = 0 ∨ Complex.normSq z = 1 := by
  have he : (z * star (1+z^2)).im = z.im * (1 - Complex.normSq z) := by
    simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    ring
  rw [he, mul_eq_zero, sub_eq_zero,
    show (1 : ℝ) = Complex.normSq z ↔ Complex.normSq z = 1 from eq_comm]

/-- Exercise 11. De Moivre by induction. -/
theorem exercise11 (a : ℝ) (n : ℕ) :
    ((Real.cos a : ℂ) + (Real.sin a : ℂ)*I)^n =
      (Real.cos (n*a) : ℂ) + (Real.sin (n*a) : ℂ)*I := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, show ((n : ℝ) + 1) * a = n*a+a by ring, Real.cos_add, Real.sin_add]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- Exercise 10. The fifth-angle identities are the two coordinates of De Moivre. -/
theorem exercise10_fifth (a : ℝ) :
    Real.cos (5*a) = Real.cos a^5 - 10*Real.cos a^3*Real.sin a^2 + 5*Real.cos a*Real.sin a^4 ∧
    Real.sin (5*a) = 5*Real.cos a^4*Real.sin a - 10*Real.cos a^2*Real.sin a^3 + Real.sin a^5 := by
  have h := exercise11 a 5
  norm_num only [Nat.cast_ofNat] at h
  constructor
  · have h' := congrArg Complex.re h
    simp only [pow_succ, pow_zero, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, one_mul, add_zero, zero_add, sub_zero] at h'
    linear_combination -h'
  · have h' := congrArg Complex.im h
    simp only [pow_succ, pow_zero, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, one_mul, add_zero, zero_add, sub_zero] at h'
    linear_combination -h'

theorem exercise10_cos_pi_ten :
    Real.cos (Real.pi / 10) = Real.sqrt ((5 + Real.sqrt 5) / 8) := by
  rw [show Real.pi / 10 = (Real.pi / 5) / 2 by ring,
    Real.cos_half (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]), Real.cos_pi_div_five]
  congr 1
  ring

/-- Exercise 12. The exponential labels are powers of a single generator. -/
theorem exercise12_powers (n k : ℕ) :
    Complex.exp (2 * Real.pi * I * ((k : ℂ)/n)) =
      Complex.exp (2 * Real.pi * I / n)^k := by
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

noncomputable def exercise12_isom (n : ℕ) (hn : n ≠ 0) :
    ZMod n ≃+ Additive (rootsOfUnity n ℂ) := by
  letI : NeZero n := ⟨hn⟩
  let ζ := Complex.exp (2 * Real.pi * I / n)
  have hp : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn
  let u : ℂˣ := Units.mk0 ζ (Complex.exp_ne_zero _)
  have hu : IsPrimitiveRoot u n := by
    apply (IsPrimitiveRoot.coe_units_iff).mp
    exact hp
  rw [← hu.zpowers_eq]
  exact hu.zmodEquivZPowers

theorem exercise12_not_field (n : ℕ) (hn : 0 < n) :
    ¬ ∃ K : Subfield ℂ, (K : Set ℂ) = {z | z^n = 1} := by
  rintro ⟨K, hK⟩
  have h : (0 : ℂ) ∈ (K : Set ℂ) := K.zero_mem
  rw [hK] at h
  change (0 : ℂ)^n = 1 at h
  simp [hn.ne'] at h

open Polynomial in
theorem exercise13_product (n : ℕ) (hn : 0 < n) :
    (nthRoots n (1 : ℂ)).prod = (-1 : ℂ)^(n+1) := by
  let p : ℂ[X] := X^n - 1
  have hp : p.Monic := monic_X_pow_sub_C (1 : ℂ) hn.ne'
  have hs : p.Splits := IsAlgClosed.splits p
  have hc : p.natDegree = n := by simpa [p] using (natDegree_X_pow_sub_C (n := n) (r := (1:ℂ)))
  have h := hs.coeff_zero_eq_prod_roots_of_monic hp
  have h0 : p.coeff 0 = -1 := by simp [p, coeff_X_pow, show 0 ≠ n by omega]
  rw [h0, hc] at h
  change (nthRoots n (1 : ℂ)).prod = _
  change (-1 : ℂ) = (-1)^n * (nthRoots n (1 : ℂ)).prod at h
  have hu : (-1 : ℂ)^n * (-1)^n = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = ((-1 : ℂ)^n * (-1)^n) * (nthRoots n (1 : ℂ)).prod := by rw [hu, one_mul]
    _ = _ := by rw [mul_assoc, ← h, pow_succ]

open Polynomial in
theorem exercise13_sum (n : ℕ) (hn : 1 < n) :
    (nthRoots n (1 : ℂ)).sum = 0 := by
  let p : ℂ[X] := X^n - 1
  have hp : p.Monic := monic_X_pow_sub_C (1 : ℂ) (by omega)
  have hs : p.Splits := IsAlgClosed.splits p
  have hc : p.natDegree = n := by simpa [p] using (natDegree_X_pow_sub_C (n := n) (r := (1:ℂ)))
  have h := hs.nextCoeff_eq_neg_sum_roots_of_monic hp
  have h0 : p.nextCoeff = 0 := by
    rw [Polynomial.nextCoeff, hc]
    simp [p, coeff_X_pow, show n - 1 ≠ 0 by omega, show n - 1 ≠ n by omega,
      show n ≠ 0 by omega, coeff_one]
  rw [h0] at h
  change (nthRoots n (1 : ℂ)).sum = 0
  exact neg_eq_zero.mp h.symm

open Polynomial in
theorem exercise13_sum_one : (nthRoots 1 (1 : ℂ)).sum = 1 := by
  rw [nthRoots, pow_one, roots_X_sub_C]
  exact Multiset.sum_singleton _

noncomputable def hexRotation : ℂ := ⟨1/2, Real.sqrt 3 / 2⟩

/-- The label k rotates the rightmost vertex through k angles of π/3. -/
theorem exercise14_rotation :
    hexRotation = Complex.exp ((Real.pi / 3 : ℝ) * I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> simp [hexRotation, Complex.mul_re, Complex.mul_im]

noncomputable def horizontalHexagon : Fin 6 → ℂ := ![
  2, ⟨1, Real.sqrt 3⟩, ⟨-1, Real.sqrt 3⟩, -2,
  ⟨-1, -Real.sqrt 3⟩, ⟨1, -Real.sqrt 3⟩]

noncomputable def verticalHexagon : Fin 6 → ℂ := ![
  ⟨0, 2⟩, ⟨-Real.sqrt 3, 1⟩, ⟨-Real.sqrt 3, -1⟩, ⟨0, -2⟩,
  ⟨Real.sqrt 3, -1⟩, ⟨Real.sqrt 3, 1⟩]

theorem exercise14_horizontal (k : Fin 6) : 2 * hexRotation^k.val = horizontalHexagon k := by
  have h3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases k
  all_goals
    apply Complex.ext <;>
      norm_num [hexRotation, horizontalHexagon, pow_succ, Complex.mul_re, Complex.mul_im] <;>
      nlinarith [h3, congrArg (fun x : ℝ => x * Real.sqrt 3) h3,
        congrArg (fun x : ℝ => x * (Real.sqrt 3)^2) h3,
        congrArg (fun x : ℝ => x * (Real.sqrt 3)^3) h3]

theorem exercise14_vertical (k : Fin 6) : 2*I*hexRotation^k.val = verticalHexagon k := by
  rw [mul_right_comm, exercise14_horizontal]
  fin_cases k <;> apply Complex.ext <;>
    norm_num [horizontalHexagon, verticalHexagon, Complex.mul_re, Complex.mul_im]

/-- Exercise 15. Opposite vertices have the same sum. -/
theorem exercise15 :
    (Complex.exp (Real.pi * I) + 3*(Real.sqrt 2 : ℂ)*Complex.exp ((Real.pi / 4 : ℝ) * I) -
      2*Complex.exp ((Real.pi / 2 : ℝ) * I)) = ⟨2, 1⟩ ∧
    (Complex.exp (Real.pi * I) + 3*(Real.sqrt 2 : ℂ)*Complex.exp ((Real.pi / 4 : ℝ) * I))/2 =
      ⟨1, 3/2⟩ := by
  have h : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four]
  constructor <;> apply Complex.ext <;>
    norm_num [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
    nlinarith

/-- Exercise 16. The other vertices are obtained by successive quarter turns. -/
theorem exercise16 :
    let o : ℂ := ⟨1,1⟩
    let p : ℂ := ⟨2,Real.sqrt 3+1⟩
    o+I*(p-o) = ⟨1-Real.sqrt 3,2⟩ ∧
      o+I^2*(p-o) = ⟨0,1-Real.sqrt 3⟩ ∧
      o+I^3*(p-o) = ⟨1+Real.sqrt 3,0⟩ := by
  dsimp
  refine ⟨?_, ?_, ?_⟩ <;> apply Complex.ext <;>
    norm_num [pow_succ, Complex.mul_re, Complex.mul_im] <;> ring

/-- Select a square root of the real discriminant in the complex plane. -/
noncomputable def realDiscriminantRoot (d : ℝ) : ℂ :=
  if 0 ≤ d then (Real.sqrt d : ℂ) else (Real.sqrt (-d) : ℂ) * Complex.I

theorem realDiscriminantRoot_sq (d : ℝ) : realDiscriminantRoot d ^ 2 = (d : ℂ) := by
  unfold realDiscriminantRoot
  split_ifs with h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt h]
  · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    ring

/-- Exercise 17. Both roots, including multiplicity when the discriminant vanishes. -/
theorem exercise17_roots (b c : ℝ) (z : ℂ) :
    z^2 - 2*(b:ℂ)*z + (c:ℂ) = 0 ↔
      z = (b:ℂ) + realDiscriminantRoot (b^2-c) ∨
        z = (b:ℂ) - realDiscriminantRoot (b^2-c) := by
  let s := realDiscriminantRoot (b^2-c)
  have hs : s^2 = (b:ℂ)^2-(c:ℂ) := by
    change s^2 = Complex.ofReal b ^ 2 - Complex.ofReal c
    rw [← Complex.ofReal_pow, ← Complex.ofReal_sub]
    exact realDiscriminantRoot_sq (b^2-c)
  have hfac : z^2 - 2*(b:ℂ)*z+(c:ℂ) = (z-((b:ℂ)+s))*(z-((b:ℂ)-s)) := by
    linear_combination hs
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem exercise17_regions (b c ε : ℝ) (hε : 0 < ε) :
    let s := realDiscriminantRoot (b^2-c)
    let z₁ : ℂ := (b:ℂ)+s
    let z₂ : ℂ := (b:ℂ)-s
    ((z₁.im ≠ 0 ∧ z₂.im ≠ 0) ↔ b^2 < c) ∧
      ((z₁.im = 0 ∧ z₂.im = 0 ∧ z₁ ≠ z₂) ↔ c < b^2) ∧
      (z₁ = z₂ ↔ c = b^2) ∧ (‖z₁-z₂‖ < ε ↔ |b^2-c| < ε^2/4) := by
  dsimp only
  let d := b^2-c
  let s := realDiscriminantRoot d
  let z₁ : ℂ := (b:ℂ)+s
  let z₂ : ℂ := (b:ℂ)-s
  change ((z₁.im ≠ 0 ∧ z₂.im ≠ 0) ↔ _) ∧
    ((z₁.im = 0 ∧ z₂.im = 0 ∧ z₁ ≠ z₂) ↔ _) ∧
    (z₁ = z₂ ↔ _) ∧ (‖z₁-z₂‖ < ε ↔ _)
  have hdiff : z₁-z₂ = 2*s := by dsimp [z₁,z₂]; ring
  have heq : z₁=z₂ ↔ d=0 := by
    rw [← sub_eq_zero, hdiff, mul_eq_zero, or_iff_right (by norm_num : (2:ℂ) ≠ 0)]
    constructor
    · intro h
      have hsq := realDiscriminantRoot_sq d
      change s^2 = (d:ℂ) at hsq
      rw [h, zero_pow (by decide : 2 ≠ 0)] at hsq
      exact_mod_cast hsq.symm
    · intro h
      simp [s, h, realDiscriminantRoot]
  have him : s.im = 0 ↔ 0 ≤ d := by
    unfold s realDiscriminantRoot
    split_ifs with h
    · simp [h]
    · have hp : 0 < Real.sqrt (-d) := Real.sqrt_pos.2 (by linarith)
      simpa [h, Complex.mul_im] using hp.ne'
  have hi₁ : z₁.im = s.im := by simp [z₁]
  have hi₂ : z₂.im = -s.im := by simp [z₂]
  have hn : ‖s‖^2 = |d| := by
    rw [← norm_pow, realDiscriminantRoot_sq, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hi₁,hi₂,neg_ne_zero, and_self, ne_eq, him, not_le]
    dsimp [d]
    constructor <;> intro h <;> linarith
  · rw [hi₁,hi₂,neg_eq_zero,and_self_left,him,ne_eq,heq]
    dsimp [d]
    constructor <;> intro h
    · rcases h with ⟨h₀,h₁⟩
      exact sub_pos.mp (lt_of_le_of_ne h₀ (Ne.symm h₁))
    · exact ⟨sub_nonneg.mpr h.le, (sub_pos.mpr h).ne'⟩
  · rw [heq]
    dsimp [d]
    constructor <;> intro h <;> linarith
  · rw [hdiff, norm_mul, show ‖(2:ℂ)‖=2 by norm_num]
    rw [← sq_lt_sq₀ (by positivity) hε.le]
    constructor <;> intro h <;> nlinarith [hn]

/-- Exercise 18(a). The Gaussian integers embed as a subring of ℂ. -/
theorem exercise18_carrier (z : ℂ) :
    z ∈ GaussianInt.toComplex.range ↔ ∃ a b : ℤ, z = (a:ℂ)+(b:ℂ)*Complex.I := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.re,w.im,GaussianInt.toComplex_def w⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨⟨a,b⟩,GaussianInt.toComplex_def' a b⟩

/-- Exercise 18(b). The four units are exactly ±1 and ±i. -/
theorem exercise18_units (z : GaussianInt) :
    IsUnit z ↔ z = 1 ∨ z = -1 ∨ z = ⟨0,1⟩ ∨ z = ⟨0,-1⟩ := by
  rw [← Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ) ≤ 0) z]
  obtain ⟨a,b⟩ := z
  change a*a - (-1)*b*b = 1 ↔ _
  constructor
  · intro h
    have ha : -1 ≤ a ∧ a ≤ 1 := by
      constructor <;> by_contra! H <;> nlinarith [sq_nonneg (a+2), sq_nonneg b]
    have hb : -1 ≤ b ∧ b ≤ 1 := by
      constructor <;> by_contra! H <;> nlinarith [sq_nonneg (b+2), sq_nonneg a]
    have hA : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    have hB : b = -1 ∨ b = 0 ∨ b = 1 := by omega
    rcases hA with rfl|rfl|rfl <;> rcases hB with rfl|rfl|rfl <;> first | decide | exfalso; norm_num at h
  · intro h
    have h' : (⟨a,b⟩ : GaussianInt).norm = 1 := by
      rcases h with h|h|h|h <;> rw [h]
      all_goals decide
    exact h'

open Polynomial

/-- Exercise 19(a). Real coefficients commute with complex conjugation. -/
theorem exercise19_conjugate (p : ℝ[X]) (z : ℂ)
    (h : p.eval₂ Complex.ofRealHom z = 0) :
    p.eval₂ Complex.ofRealHom (conj z) = 0 := by
  have hc : p.eval₂ Complex.ofRealHom (conj z) = conj (p.eval₂ Complex.ofRealHom z) := by
    rw [Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum]
    simp [Polynomial.sum, map_sum]
  simp [hc, h]

/-- Exercise 19(b). The real irreducible factors have degree one or two. -/
theorem exercise19_factorization (p : ℝ[X]) (hp : p ≠ 0) :
    ∃ a : ℝ[X]ˣ, ∃ fs : Multiset ℝ[X], p = fs.prod * a ∧
      ∀ q ∈ fs, q.natDegree = 1 ∨ q.natDegree = 2 := by
  obtain ⟨a,ha⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hp
  refine ⟨a, UniqueFactorizationMonoid.normalizedFactors p, ha.symm, ?_⟩
  intro q hq
  have hi := (UniqueFactorizationMonoid.prime_of_normalized_factor q hq).irreducible
  have hpos := Polynomial.degree_pos_of_irreducible hi
  rw [Polynomial.degree_eq_natDegree hi.ne_zero] at hpos
  norm_cast at hpos
  have hle := hi.natDegree_le_two
  omega

end MathematicalLanguage.Chapter07
