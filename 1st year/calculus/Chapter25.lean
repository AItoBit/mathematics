import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.NumberTheory.Zsqrtd.Basic

/-!
# Spivak, Calculus, Chapter 25: Complex Numbers

Cartesian arithmetic, conjugation and modulus, polar form, and the
enumeration of complex roots. The introductory cubic argument is stated
with multiplicities, and the exercises use explicit hypotheses for
nondegenerate geometric configurations.
-/

section

open Complex
open scoped ComplexConjugate

namespace Spivak.Calculus.Chapter25

/-- The complex plane as ordered pairs of real numbers. -/
def coordinates : ℂ ≃ ℝ × ℝ where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv z := by cases z; rfl
  right_inv p := by cases p; rfl

/-- The chapter's ordered-pair formula for addition. -/
theorem coordinates_add (z w : ℂ) :
    coordinates (z + w) = (z.re + w.re, z.im + w.im) := rfl

/-- The chapter's ordered-pair formula for multiplication. -/
theorem coordinates_mul (z w : ℂ) :
    coordinates (z * w) = (z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re) := rfl

/-- An ordered pair recovers the usual real and imaginary decomposition. -/
theorem real_imaginary_decomposition (z : ℂ) : (z.re : ℂ) + z.im * I = z :=
  re_add_im z

/-- The inverse in Cartesian coordinates. The formula holds in particular at every nonzero input. -/
theorem coordinates_inv (z : ℂ) :
    coordinates z⁻¹ = (z.re / (z.re ^ 2 + z.im ^ 2), -z.im / (z.re ^ 2 + z.im ^ 2)) := by
  simp [coordinates, normSq_apply, pow_two]

/-- The modulus from the ordered-pair definition. -/
theorem modulus_cartesian (z : ℂ) : ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) :=
  norm_eq_sqrt_sq_add_sq z

/-- On the real axis the modulus is the usual absolute value. -/
theorem modulus_real (x : ℝ) : ‖(x : ℂ)‖ = |x| := Complex.norm_real x

/-- Theorem 1(1): conjugation is an involution. -/
theorem conjugate_involutive (z : ℂ) : conj (conj z) = z := by simp

/-- Theorem 1(2): the fixed points of conjugation are the real axis. -/
theorem conjugate_fixed_iff_real (z : ℂ) :
    conj z = z ↔ ∃ x : ℝ, z = (x : ℂ) :=
  conj_eq_iff_real

/-- Theorem 1(3): conjugation preserves addition. -/
theorem conjugate_add (z w : ℂ) : conj (z + w) = conj z + conj w := map_add _ _ _

/-- Theorem 1(4): conjugation preserves negation. -/
theorem conjugate_neg (z : ℂ) : conj (-z) = -conj z := map_neg _ _

/-- Theorem 1(5): conjugation preserves multiplication. -/
theorem conjugate_mul (z w : ℂ) : conj (z * w) = conj z * conj w := map_mul _ _ _

/-- Theorem 1(6): conjugation commutes with inversion. -/
theorem conjugate_inv (z : ℂ) : conj z⁻¹ = (conj z)⁻¹ := map_inv₀ _ _

/-- Theorem 1(7): the squared modulus is the product with the conjugate. -/
theorem modulus_sq_eq_mul_conjugate (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.sq_norm, mul_conj]

/-- Theorem 1(8): multiplication multiplies the moduli. -/
theorem modulus_mul (z w : ℂ) : ‖z * w‖ = ‖z‖ * ‖w‖ := Complex.norm_mul z w

/-- Theorem 1(9): the triangle inequality. -/
theorem modulus_add_le (z w : ℂ) : ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le z w

/-- There is no notion of positivity on the complex numbers that both makes
every nonzero square positive and forbids opposite numbers from both being positive. -/
theorem no_ordered_field_positive_cone (P : Set ℂ)
    (hsq : ∀ z : ℂ, z ≠ 0 → z ^ 2 ∈ P)
    (hneg : ∀ z ∈ P, -z ∉ P) : False := by
  have h₁ : (1 : ℂ) ∈ P := by simpa using hsq 1 one_ne_zero
  have hi : (-1 : ℂ) ∈ P := by simpa [I_sq] using hsq I I_ne_zero
  exact hneg 1 h₁ hi

/-- Polar form with radius `r` and argument `θ`. -/
noncomputable def polarForm (r θ : ℝ) : ℂ :=
  (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)

private theorem polarForm_eq_exp (r θ : ℝ) :
    polarForm r θ = (r : ℂ) * Complex.exp ((θ : ℂ) * I) := by
  rw [polarForm, Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Every nonzero complex number has a positive-radius polar representation. -/
theorem exists_polar_form {z : ℂ} (hz : z ≠ 0) :
    ∃ r θ : ℝ, 0 < r ∧ polarForm r θ = z :=
  ⟨‖z‖, z.arg, norm_pos_iff.mpr hz,
    (polarForm_eq_exp _ _).trans (norm_mul_exp_arg_mul_I z)⟩

/-- The radius of a polar representation with nonnegative radius is the modulus. -/
theorem modulus_polar_form {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polarForm r θ‖ = r := by
  rw [polarForm_eq_exp, Complex.norm_mul, norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

/-- All arguments of a given nonzero polar representation differ by an
integer multiple of a full turn. -/
theorem argument_iff_add_int_period {r : ℝ} (hr : r ≠ 0) (θ φ : ℝ) :
    polarForm r θ = polarForm r φ ↔ ∃ k : ℤ, θ = φ + (k : ℝ) * (2 * Real.pi) := by
  rw [polarForm_eq_exp, polarForm_eq_exp, mul_right_inj' (ofReal_ne_zero.mpr hr),
    Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hi := congrArg Complex.im hk
    simpa [Complex.add_im, Complex.mul_im, Complex.mul_re] using hi
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    push_cast
    ring

/-- Multiplication in polar coordinates multiplies radii and adds arguments. -/
theorem polar_form_mul (r s θ φ : ℝ) :
    polarForm r θ * polarForm s φ = polarForm (r * s) (θ + φ) := by
  simp only [polarForm_eq_exp, ofReal_mul, ofReal_add, add_mul, Complex.exp_add]
  ring

/-- De Moivre's formula for natural powers. -/
theorem de_moivre (r θ : ℝ) (n : ℕ) :
    polarForm r θ ^ n = polarForm (r ^ n) ((n : ℝ) * θ) := by
  simp only [polarForm_eq_exp, mul_pow, ofReal_pow, ofReal_mul, ofReal_natCast]
  rw [mul_assoc (n : ℂ), Complex.exp_nat_mul]


/-- For nonzero summands, equality in the triangle inequality means the
summands have the same argument. -/
theorem triangle_equality_iff_same_argument {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖z + w‖ = ‖z‖ + ‖w‖ ↔ z.arg = w.arg := by
  simpa [hz, hw] using (Complex.norm_add_eq_iff (x := z) (y := w))

end Spivak.Calculus.Chapter25

end

section

open Complex

namespace Spivak.Calculus.Chapter25

/-- The introductory quadratic has no real root. -/
theorem real_square_add_one_ne_zero (x : ℝ) : x ^ 2 + 1 ≠ 0 := by positivity

/-- The complex roots of the introductory quadratic are exactly the two imaginary units. -/
theorem complex_square_add_one_eq_zero (z : ℂ) :
    z ^ 2 + 1 = 0 ↔ z = I ∨ z = -I := by
  rw [show z ^ 2 + 1 = (z - I) * (z + I) by linear_combination I_sq,
    mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- The two introductory square roots of minus three minus four times the imaginary unit. -/
theorem square_roots_minus_three_minus_four_I (z : ℂ) :
    z ^ 2 = -3 - 4 * I ↔ z = 1 - 2 * I ∨ z = -(1 - 2 * I) := by
  have hs : (1 - 2 * I) ^ 2 = -3 - 4 * I := by linear_combination 4 * I_sq
  rw [← hs]
  exact sq_eq_sq_iff_eq_or_eq_neg

/-- The roots of the example with a nonreal constant coefficient. -/
theorem introductory_complex_quadratic (z : ℂ) :
    z ^ 2 + z + 1 + I = 0 ↔ z = -I ∨ z = -1 + I := by
  rw [show z ^ 2 + z + 1 + I = (z - (-I)) * (z - (-1 + I)) by linear_combination I_sq,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Substituting `x = y - b/3` removes the quadratic term from a monic cubic. -/
theorem cubic_depression (b c d y : ℂ) :
    (y - b / 3) ^ 3 + b * (y - b / 3) ^ 2 + c * (y - b / 3) + d =
      y ^ 3 + (c - b ^ 2 / 3) * y + (2 * b ^ 3 / 27 - b * c / 3 + d) := by ring

/-- The algebraic identity underlying Cardano's formula. -/
theorem cardano_substitution (p q w : ℂ) (hw : w ≠ 0) :
    (w - p / (3 * w)) ^ 3 + p * (w - p / (3 * w)) + q =
      w ^ 3 + q - p ^ 3 / (27 * w ^ 3) := by
  field_simp
  ring

/-- For a nonzero parameter `w`, Cardano's substitution reduces the depressed
cubic to a quadratic in `w³`. -/
theorem cardano_reduction (p q w : ℂ) (hw : w ≠ 0) :
    (w - p / (3 * w)) ^ 3 + p * (w - p / (3 * w)) + q = 0 ↔
      (w ^ 3) ^ 2 + q * w ^ 3 - p ^ 3 / 27 = 0 := by
  rw [cardano_substitution p q w hw, sub_eq_zero, eq_div_iff (mul_ne_zero (by norm_num : (27 : ℂ) ≠ 0) (pow_ne_zero _ hw)),
    sub_eq_zero, eq_div_iff (by norm_num : (27 : ℂ) ≠ 0)]
  constructor <;> intro h <;> linear_combination h

/-- A square root of the discriminant term followed by a cube root gives a
solution of the depressed cubic. -/
theorem cardano_radical_solution {p q r w : ℂ} (hp : p ≠ 0)
    (hr : r ^ 2 = q ^ 2 / 4 + p ^ 3 / 27) (hw : w ^ 3 = -q / 2 + r) :
    (w - p / (3 * w)) ^ 3 + p * (w - p / (3 * w)) + q = 0 := by
  have hquad : (w ^ 3) ^ 2 + q * w ^ 3 - p ^ 3 / 27 = 0 := by
    rw [hw]
    linear_combination hr
  have hne : w ≠ 0 := by
    intro h
    rw [h] at hquad
    simp only [zero_pow (by decide : (3 : ℕ) ≠ 0), zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, add_zero, zero_sub, neg_eq_zero, div_eq_zero_iff] at hquad
    exact hquad.elim (pow_ne_zero _ hp) (by norm_num)
  exact (cardano_reduction p q w hne).mpr hquad

/-- The chapter's example of a real cubic solved by complex radicals. -/
theorem cardano_example_roots (z : ℂ) :
    z ^ 3 - 15 * z - 4 = 0 ↔
      z = 4 ∨ z = -2 + (Real.sqrt 3 : ℂ) ∨ z = -2 - (Real.sqrt 3 : ℂ) := by
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [show z ^ 3 - 15 * z - 4 =
    (z - 4) * ((z - (-2 + (Real.sqrt 3 : ℂ))) * (z - (-2 - (Real.sqrt 3 : ℂ)))) by
      linear_combination (z - 4) * hsq,
    mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The radical used in the example is a cube root of two plus eleven times the imaginary unit. -/
theorem cardano_example_cube_root : (2 + I) ^ 3 = 2 + 11 * I := by
  linear_combination (6 + I) * I_sq

/-- In the chapter's example, the complex Cardano parameter produces the real root four. -/
theorem cardano_example_value : (2 + I) - (-15 : ℂ) / (3 * (2 + I)) = 4 := by
  have h : (2 + I : ℂ) ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    norm_num [Complex.add_re] at he
  field_simp
  linear_combination 3 * I_sq

/-- A depressed cubic can have a repeated root. Here the two distinct roots
are one and minus two, so the chapter's count of three requires multiplicity. -/
theorem cardano_repeated_root_example (z : ℂ) :
    z ^ 3 - 3 * z + 2 = 0 ↔ z = 1 ∨ z = -2 := by
  rw [show z ^ 3 - 3 * z + 2 = (z - 1) ^ 2 * (z - (-2)) by ring,
    mul_eq_zero, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0), sub_eq_zero, sub_eq_zero]


/-- The quadratic formula expressed without choosing a branch of the complex square root. -/
theorem complex_quadratic_formula {a b c z : ℂ} (ha : a ≠ 0) :
    a * z ^ 2 + b * z + c = 0 ↔
      ∃ r : ℂ, r ^ 2 = b ^ 2 - 4 * a * c ∧ z = (-b + r) / (2 * a) := by
  have htwo : (2 : ℂ) * a ≠ 0 := mul_ne_zero (by norm_num) ha
  constructor
  · intro h
    refine ⟨2 * a * z + b, ?_, (eq_div_iff htwo).mpr (by ring)⟩
    linear_combination 4 * a * h
  · rintro ⟨r, hr, hz⟩
    have he : r = 2 * a * z + b := by
      have hh := (eq_div_iff htwo).mp hz
      linear_combination -hh
    rw [he] at hr
    apply (mul_eq_zero.mp (show (4 * a) * (a * z ^ 2 + b * z + c) = 0 by
      linear_combination hr)).resolve_left (mul_ne_zero (by norm_num) ha)

end Spivak.Calculus.Chapter25

end

section

open Complex Polynomial
open scoped BigOperators

namespace Spivak.Calculus.Chapter25

/-- The phase of the `k`-th root in the chapter, using the principal argument. -/
noncomputable def nthRootAngle (n : ℕ) (w : ℂ) (k : ℕ) : ℝ :=
  (Complex.arg w + 2 * Real.pi * k) / n

/-- The explicit polar root, with a positive real radial factor for nonzero `w`. -/
noncomputable def polarNthRoot (n : ℕ) (w : ℂ) (k : ℕ) : ℂ :=
  ((‖w‖ ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) *
    Complex.exp ((nthRootAngle n w k : ℂ) * I)

theorem polarNthRoot_trig (n : ℕ) (w : ℂ) (k : ℕ) :
    polarNthRoot n w k =
      ((‖w‖ ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) *
        ((Real.cos (nthRootAngle n w k) : ℂ) + (Real.sin (nthRootAngle n w k) : ℂ) * I) := by
  simp only [polarNthRoot, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private theorem polarNthRoot_zero_pow {n : ℕ} (hn : 0 < n) (w : ℂ) :
    polarNthRoot n w 0 ^ n = w := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [polarNthRoot, mul_pow, ← Complex.ofReal_pow,
    Real.rpow_inv_natCast_pow (norm_nonneg _) hn.ne', ← Complex.exp_nat_mul]
  have he : (n : ℂ) * ((nthRootAngle n w 0 : ℂ) * I) = (Complex.arg w : ℂ) * I := by
    push_cast [nthRootAngle]
    field_simp
    simp
  rw [he, Complex.norm_mul_exp_arg_mul_I]

/-- Every complex number has an `n`-th root for positive `n`. -/
theorem complex_exists_nth_root {n : ℕ} (hn : 0 < n) (w : ℂ) : ∃ z : ℂ, z ^ n = w :=
  ⟨polarNthRoot n w 0, polarNthRoot_zero_pow hn w⟩

private theorem polarNthRoot_eq_generator (n : ℕ) (w : ℂ) (k : ℕ) :
    polarNthRoot n w k =
      Complex.exp (2 * (Real.pi : ℂ) * I / (n : ℂ)) ^ k * polarNthRoot n w 0 := by
  unfold polarNthRoot
  rw [← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast [nthRootAngle]
  ring

/-- Every root is one of the explicit polar roots with `0 ≤ k < n`. -/
theorem nthRootsFinset_eq_polar {n : ℕ} (hn : 0 < n) (w : ℂ) :
    nthRootsFinset n w = (Finset.range n).image (polarNthRoot n w) := by
  classical
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * I / (n : ℂ))
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  rw [nthRootsFinset_def, hζ.nthRoots_eq (polarNthRoot_zero_pow hn w), ← Finset.range_val]
  ext z
  simp only [Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_val, Finset.mem_image]
  exact exists_congr fun k => and_congr_right fun _ => by rw [polarNthRoot_eq_generator n w k]

/-- Theorem 2: the `n`-th roots of a nonzero complex number are `n` distinct values. -/
theorem complex_nth_roots_count {n : ℕ} (hn : 0 < n) {w : ℂ} (hw : w ≠ 0) :
    (nthRootsFinset n w).card = n := by
  classical
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * I / (n : ℂ))
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hα : polarNthRoot n w 0 ≠ 0 := by
    intro h
    exact hw (by simpa [h, zero_pow hn.ne'] using (polarNthRoot_zero_pow hn w).symm)
  rw [nthRootsFinset_eq_polar hn, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj he
  apply hζ.injOn_pow_mul hα hi hj
  rw [polarNthRoot_eq_generator n w i, polarNthRoot_eq_generator n w j] at he
  exact he

/-- A polar-root enumeration formulated directly in terms of the equation. -/
theorem pow_eq_iff_polarNthRoot {n : ℕ} (hn : 0 < n) (w z : ℂ) :
    z ^ n = w ↔ ∃ k < n, polarNthRoot n w k = z := by
  classical
  rw [← mem_nthRootsFinset hn, nthRootsFinset_eq_polar hn]
  simp

/-- Problem 10(a): powers of a root of unity are again roots of unity. -/
theorem pow_root_of_unity {z : ℂ} {n : ℕ} (hz : z ^ n = 1) (k : ℕ) :
    (z ^ k) ^ n = 1 := by
  rw [← pow_mul, mul_comm k n, pow_mul, hz, one_pow]

/-- Problem 10(b): the primitive root counts for orders 3, 4, 5 and 9. -/
theorem primitive_root_counts :
    (primitiveRoots 3 ℂ).card = 2 ∧ (primitiveRoots 4 ℂ).card = 2 ∧
    (primitiveRoots 5 ℂ).card = 4 ∧ (primitiveRoots 9 ℂ).card = 6 := by
  simp only [Complex.card_primitiveRoots]
  decide

/-- Problem 10(c): the sum of the powers of a nontrivial root of unity vanishes. -/
theorem sum_root_of_unity_powers {z : ℂ} {n : ℕ} (hz : z ^ n = 1) (hz₁ : z ≠ 1) :
    ∑ k ∈ Finset.range n, z ^ k = 0 := by
  rw [geom_sum_eq hz₁, hz, sub_self, zero_div]

/-- Problem 9: the four roots of `i` have these four polar angles. -/
theorem fourth_roots_of_I (z : ℂ) :
    z ^ 4 = I ↔ ∃ k : ℕ, k < 4 ∧
      z = Complex.exp (((Real.pi / 8 + k * Real.pi / 2 : ℝ) : ℂ) * I) := by
  rw [pow_eq_iff_polarNthRoot (by decide)]
  apply exists_congr
  intro k
  apply and_congr_right
  intro _
  unfold polarNthRoot
  rw [norm_I, Real.one_rpow, ofReal_one, one_mul, nthRootAngle, arg_I]
  norm_num
  rw [show ((Real.pi : ℂ) / 2 + 2 * (Real.pi : ℂ) * ↑k) / 4 =
    Real.pi / 8 + ↑k * Real.pi / 2 by ring, eq_comm]

/-- The fourth root of `i` with angle `π/8`, written without trigonometric functions. -/
theorem first_fourth_root_of_I_radical :
    polarNthRoot 4 I 0 =
      (↑(Real.sqrt (2 + Real.sqrt 2) / 2) : ℂ) +
        (↑(Real.sqrt (2 - Real.sqrt 2) / 2) : ℂ) * I := by
  rw [polarNthRoot_trig, nthRootAngle, arg_I, norm_I, Real.one_rpow, ofReal_one, one_mul]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  rw [show (Real.pi / 2) / ((4 : ℕ) : ℝ) = Real.pi / 8 by norm_num; ring,
    Real.cos_pi_div_eight, Real.sin_pi_div_eight]

/-- The smallest nonnegative angle in the fourth-root enumeration is `π/8`. -/
theorem first_fourth_root_of_I_angle_minimal {θ : ℝ} (hθ : 0 ≤ θ)
    (h : Complex.exp ((θ : ℂ) * I) ^ 4 = I) : Real.pi / 8 ≤ θ := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_pi_div_two_mul_I] at h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  have hh := congrArg Complex.im hk
  simp [Complex.mul_im, Complex.I_re, Complex.I_im] at hh
  by_contra! hlt
  have hk₀ : k ≤ -1 := by
    by_contra! hk₀
    have : (0 : ℝ) ≤ k := by exact_mod_cast (show 0 ≤ k by omega)
    nlinarith [Real.pi_pos]
  have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hk₀
  nlinarith [Real.pi_pos]

/-- The three cube roots of `i` listed in the text. -/
theorem cube_roots_of_I (z : ℂ) :
    z ^ 3 = I ↔
      z = ((Real.sqrt 3 : ℂ) + I) / 2 ∨
      z = (-(Real.sqrt 3 : ℂ) + I) / 2 ∨ z = -I := by
  have h0 : polarNthRoot 3 I 0 = ((Real.sqrt 3 : ℂ) + I) / 2 := by
    rw [polarNthRoot_trig, norm_I, Real.one_rpow, ofReal_one, one_mul]
    have h : nthRootAngle 3 I 0 = Real.pi / 6 := by
      norm_num [nthRootAngle, arg_I]
      ring
    rw [h, Real.cos_pi_div_six, Real.sin_pi_div_six]
    push_cast
    ring
  have h1 : polarNthRoot 3 I 1 = (-(Real.sqrt 3 : ℂ) + I) / 2 := by
    rw [polarNthRoot_trig, norm_I, Real.one_rpow, ofReal_one, one_mul]
    have h : nthRootAngle 3 I 1 = Real.pi - Real.pi / 6 := by
      norm_num [nthRootAngle, arg_I]
      ring
    rw [h, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
    push_cast
    ring
  have h2 : polarNthRoot 3 I 2 = -I := by
    rw [polarNthRoot_trig, norm_I, Real.one_rpow, ofReal_one, one_mul]
    have h : nthRootAngle 3 I 2 = Real.pi / 2 + Real.pi := by
      norm_num [nthRootAngle, arg_I]
      ring
    simp [h, Real.cos_add_pi, Real.sin_add_pi]
  rw [pow_eq_iff_polarNthRoot (by decide)]
  constructor
  · rintro ⟨k, hk, rfl⟩
    interval_cases k
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide, h0⟩
    · exact ⟨1, by decide, h1⟩
    · exact ⟨2, by decide, h2⟩

end Spivak.Calculus.Chapter25

end

section

open Complex

namespace Spivak.Calculus.Chapter25

/-- The quadratic formula is solvable because every complex number has a square root. -/
theorem complex_quadratic_has_root {a : ℂ} (ha : a ≠ 0) (b c : ℂ) :
    ∃ z : ℂ, a * z ^ 2 + b * z + c = 0 := by
  obtain ⟨r, hr⟩ := complex_exists_nth_root (n := 2) (by decide) (b ^ 2 - 4 * a * c)
  exact ⟨_, (complex_quadratic_formula ha).mpr ⟨r, hr, rfl⟩⟩

/-- Cardano's radical formula characterizes every root of a depressed cubic with a nonzero linear term. -/
theorem cardano_radical_iff {p q z : ℂ} (hp : p ≠ 0) :
    z ^ 3 + p * z + q = 0 ↔
      ∃ r w : ℂ, r ^ 2 = q ^ 2 / 4 + p ^ 3 / 27 ∧
        w ^ 3 = -q / 2 + r ∧ z = w - p / (3 * w) := by
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := complex_quadratic_has_root (a := (1 : ℂ)) one_ne_zero (-z) (-(p / 3))
    have hw' : w ^ 2 - z * w - p / 3 = 0 := by simpa [sub_eq_add_neg] using hw
    have hne : w ≠ 0 := by
      intro h
      apply hp
      rw [h] at hw'
      linear_combination -3 * hw'
    have hwz : z = w - p / (3 * w) := by
      have hmul : (z - w) * (3 * w) = -p := by linear_combination -3 * hw'
      have hh := (eq_div_iff (mul_ne_zero (by norm_num : (3 : ℂ) ≠ 0) hne)).mpr hmul
      rw [neg_div] at hh
      linear_combination hh
    have hquad := (cardano_reduction p q w hne).mp (hwz ▸ hz)
    refine ⟨w ^ 3 + q / 2, w, ?_, by ring, hwz⟩
    linear_combination hquad
  · rintro ⟨r, w, hr, hw, rfl⟩
    exact cardano_radical_solution hp hr hw

/-- A depressed cubic has a root, with the pure-cube case handled separately. -/
theorem depressed_cubic_has_root (p q : ℂ) : ∃ z : ℂ, z ^ 3 + p * z + q = 0 := by
  by_cases hp : p = 0
  · subst p
    obtain ⟨z, hz⟩ := complex_exists_nth_root (n := 3) (by decide) (-q)
    exact ⟨z, by simp [hz]⟩
  · obtain ⟨r, hr⟩ := complex_exists_nth_root (n := 2) (by decide) (q ^ 2 / 4 + p ^ 3 / 27)
    obtain ⟨w, hw⟩ := complex_exists_nth_root (n := 3) (by decide) (-q / 2 + r)
    exact ⟨_, cardano_radical_solution hp hr hw⟩

/-- Every monic complex cubic has a root by depression and Cardano's formula. -/
theorem monic_cubic_has_root (b c d : ℂ) :
    ∃ z : ℂ, z ^ 3 + b * z ^ 2 + c * z + d = 0 := by
  obtain ⟨y, hy⟩ := depressed_cubic_has_root (c - b ^ 2 / 3) (2 * b ^ 3 / 27 - b * c / 3 + d)
  exact ⟨y - b / 3, (cubic_depression b c d y).trans hy⟩


/-- Every monic complex cubic splits into three linear factors, counted
with multiplicity. The argument uses only square and cube roots. -/
theorem monic_cubic_splits (b c d : ℂ) :
    ∃ x y w : ℂ, ∀ z : ℂ,
      z ^ 3 + b * z ^ 2 + c * z + d = (z - x) * (z - y) * (z - w) := by
  obtain ⟨x, hx⟩ := monic_cubic_has_root b c d
  obtain ⟨y, hy⟩ := complex_quadratic_has_root (a := (1 : ℂ)) one_ne_zero (b + x) (c + b * x + x ^ 2)
  refine ⟨x, y, -b - x - y, fun z => ?_⟩
  linear_combination hx + (z - x) * hy

end Spivak.Calculus.Chapter25

end

section

open Complex
open scoped ComplexConjugate

namespace Spivak.Calculus.Chapter25.Exercises

/-- Exercise 1(i): modulus and principal argument of `3 + 4i`. -/
theorem three_add_four_I_polar :
    ‖(3 : ℂ) + 4 * I‖ = 5 ∧ arg (3 + 4 * I) = Real.arcsin (4 / 5) := by
  have h : ‖(3 : ℂ) + 4 * I‖ = 5 := by
    rw [norm_eq_sqrt_sq_add_sq]
    norm_num [mul_re, mul_im]
  exact ⟨h, by rw [arg_of_re_nonneg (by norm_num [mul_re]), h]; norm_num [mul_im]⟩

/-- Exercise 1(ii): modulus and principal argument of the reciprocal. -/
theorem inv_three_add_four_I_polar :
    ‖((3 : ℂ) + 4 * I)⁻¹‖ = 1 / 5 ∧
      arg ((3 + 4 * I)⁻¹) = -Real.arcsin (4 / 5) := by
  constructor
  · rw [norm_inv, three_add_four_I_polar.1, one_div]
  · rw [arg_inv, if_neg ?_, three_add_four_I_polar.2]
    exact (arg_lt_pi_iff.mpr (Or.inl (by norm_num [mul_re]))).ne

/-- Exercise 1(iii): modulus and principal argument of `(1+i)^5`. -/
theorem one_add_I_fifth_polar :
    ‖((1 : ℂ) + I) ^ 5‖ = 4 * Real.sqrt 2 ∧ arg ((1 + I) ^ 5) = -(3 * Real.pi / 4) := by
  have hp : ((1 : ℂ) + I) ^ 5 = -4 - 4 * I := by
    calc
      ((1 : ℂ) + I) ^ 5 = (1 + I) * ((1 + I) ^ 2) ^ 2 := by ring
      _ = -4 - 4 * I := by
        rw [show ((1 : ℂ) + I) ^ 2 = 2 * I by linear_combination I_sq,
          mul_pow, I_sq]
        ring
  rw [hp]
  constructor
  · rw [norm_eq_sqrt_sq_add_sq]
    norm_num [mul_re, mul_im]
    rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  · have hθ : -(Real.pi / 4) ∈ Set.Ioc (-Real.pi) Real.pi := by
      constructor <;> linarith [Real.pi_pos]
    have hh := arg_mul_cos_add_sin_mul_I (r := 4 * Real.sqrt 2) (by positivity) hθ
    have htrig : ((4 * Real.sqrt (2 : ℝ) : ℝ) : ℂ) *
        (Complex.cos (-(Real.pi / 4) : ℝ) + Complex.sin (-(Real.pi / 4) : ℝ) * I) =
        4 - 4 * I := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      apply Complex.ext <;> simp [mul_re, mul_im] <;>
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [htrig] at hh
    have hconj : conj (4 - 4 * I : ℂ) = 4 + 4 * I := by
      apply Complex.ext <;> norm_num [mul_re, mul_im]
    have harg : arg (4 + 4 * I : ℂ) = Real.pi / 4 := by
      rw [← hconj, arg_conj, hh, if_neg (by linarith [Real.pi_pos])]
      ring
    rw [show (-4 - 4 * I : ℂ) = -(4 + 4 * I) by ring,
      arg_neg_eq_arg_sub_pi_of_im_pos (by norm_num [mul_im]), harg]
    ring

/-- Exercise 1(iv): polar data for any choice of seventh root. The argument
equation is in the angle circle, so it encodes all branches. -/
theorem seventh_root_polar {w : ℂ} (hw : w ^ 7 = 3 + 4 * I) :
    ‖w‖ ^ 7 = 5 ∧ (7 : ℕ) • (arg w : Real.Angle) = (Real.arcsin (4 / 5) : Real.Angle) := by
  constructor
  · rw [← Complex.norm_pow, hw, three_add_four_I_polar.1]
  · rw [← arg_pow_coe_angle, hw, three_add_four_I_polar.2]

/-- Exercise 1(v): the positive real modulus has argument zero. -/
theorem modulus_three_add_four_I_polar :
    ‖(↑‖(3 : ℂ) + 4 * I‖ : ℂ)‖ = 5 ∧ arg (↑‖(3 : ℂ) + 4 * I‖ : ℂ) = 0 := by
  rw [three_add_four_I_polar.1]
  exact ⟨Complex.norm_of_nonneg (by norm_num), arg_ofReal_of_nonneg (by norm_num)⟩

private theorem quadratic_factored_roots (x a b : ℂ) :
    (x - a) * (x - b) = 0 ↔ x = a ∨ x = b := by
  simp only [mul_eq_zero, sub_eq_zero]

/-- Exercise 2(i): the two roots of the first quadratic. -/
theorem solve_quadratic_with_I (x : ℂ) :
    x ^ 2 + I * x + 1 = 0 ↔
      x = ((-1 + (Real.sqrt 5 : ℂ)) / 2) * I ∨
      x = ((-1 - (Real.sqrt 5 : ℂ)) / 2) * I := by
  have hs : (↑(Real.sqrt 5) : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  rw [← quadratic_factored_roots]
  have h : x ^ 2 + I * x + 1 =
      (x - (-1 + (Real.sqrt 5 : ℂ)) / 2 * I) *
        (x - (-1 - (Real.sqrt 5 : ℂ)) / 2 * I) := by
    calc
      x ^ 2 + I * x + 1 = x ^ 2 + I * x +
          (I ^ 2 - (↑(Real.sqrt 5) : ℂ) ^ 2 * I ^ 2) / 4 := by rw [I_sq, hs]; ring
      _ = _ := by ring
  rw [h]

/-- Exercise 2(ii): the four roots of the quartic. -/
theorem solve_reciprocal_quartic (x : ℂ) :
    x ^ 4 + x ^ 2 + 1 = 0 ↔
      x = (1 + (Real.sqrt 3 : ℂ) * I) / 2 ∨
      x = (1 - (Real.sqrt 3 : ℂ) * I) / 2 ∨
      x = (-1 + (Real.sqrt 3 : ℂ) * I) / 2 ∨
      x = (-1 - (Real.sqrt 3 : ℂ) * I) / 2 := by
  let t : ℂ := (Real.sqrt 3 : ℂ) * I
  have hs : (↑(Real.sqrt 3) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have ht : t ^ 2 = -3 := by dsimp [t]; rw [mul_pow, hs, I_sq]; ring
  have h₁ : x ^ 2 - x + 1 = (x - (1 + t) / 2) * (x - (1 - t) / 2) := by
    linear_combination (1 / 4 : ℂ) * ht
  have h₂ : x ^ 2 + x + 1 = (x - (-1 + t) / 2) * (x - (-1 - t) / 2) := by
    linear_combination (1 / 4 : ℂ) * ht
  rw [show x ^ 4 + x ^ 2 + 1 = (x ^ 2 - x + 1) * (x ^ 2 + x + 1) by ring,
    h₁, h₂, mul_eq_zero, quadratic_factored_roots, quadratic_factored_roots]
  exact or_assoc

/-- Exercise 2(iii): the quadratic has the double root `-i`. -/
theorem solve_double_root_quadratic (x : ℂ) : x ^ 2 + 2 * I * x - 1 = 0 ↔ x = -I := by
  rw [show x ^ 2 + 2 * I * x - 1 = (x + I) ^ 2 by linear_combination -I_sq,
    pow_eq_zero_iff (by decide : 2 ≠ 0), add_eq_zero_iff_eq_neg]

/-- Exercise 2(iv): the unique solution of the two-by-two complex system. -/
theorem solve_linear_system (x y : ℂ) :
    (I * x - (1 + I) * y = 3 ∧ (2 + I) * x + I * y = 4) ↔
      x = (7 - 4 * I) / 3 ∧ y = (1 + 6 * I) / 3 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · apply (eq_div_iff (by norm_num : (3 : ℂ) ≠ 0)).2
      linear_combination h₁ + (1 - I) * h₂ + (x + y) * I_sq
    · apply (eq_div_iff (by norm_num : (3 : ℂ) ≠ 0)).2
      linear_combination (-1 + 2 * I) * h₁ + h₂ + (-2 * x + 2 * y) * I_sq
  · rintro ⟨rfl, rfl⟩
    constructor <;> apply Complex.ext <;> norm_num [mul_re, mul_im, div_re, div_im, normSq_apply]

/-- Exercise 2(v): the cubic factors into one real and two complex roots. -/
theorem solve_cubic (x : ℂ) :
    x ^ 3 - x ^ 2 - x - 2 = 0 ↔
      x = 2 ∨ x = (-1 + (Real.sqrt 3 : ℂ) * I) / 2 ∨
      x = (-1 - (Real.sqrt 3 : ℂ) * I) / 2 := by
  let t : ℂ := (Real.sqrt 3 : ℂ) * I
  have hs : (↑(Real.sqrt 3) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have ht : t ^ 2 = -3 := by dsimp [t]; rw [mul_pow, hs, I_sq]; ring
  have h : x ^ 2 + x + 1 = (x - (-1 + t) / 2) * (x - (-1 - t) / 2) := by
    linear_combination (1 / 4 : ℂ) * ht
  rw [show x ^ 3 - x ^ 2 - x - 2 = (x - 2) * (x ^ 2 + x + 1) by ring, h, mul_eq_zero,
    sub_eq_zero, quadratic_factored_roots]

/-- Exercise 3(i): the imaginary axis. -/
theorem conjugate_eq_neg_iff (z : ℂ) : conj z = -z ↔ z.re = 0 := by
  constructor
  · intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith
  · intro h
    apply Complex.ext <;> simp [h]

/-- Exercise 3(ii): for nonzero inputs the locus is the unit circle.
Lean defines the inverse of zero to be zero, so that point also satisfies
the literal equality. -/
theorem conjugate_eq_inv_iff (z : ℂ) : conj z = z⁻¹ ↔ z = 0 ∨ ‖z‖ = 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [or_iff_right hz, ← mul_right_inj' hz, mul_inv_cancel₀ hz, mul_conj]
    constructor
    · intro h
      have hr : normSq z = 1 := by exact_mod_cast h
      rw [← Complex.sq_norm] at hr
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 2 ≠ 0)).mp (by simpa using hr)
    · intro h
      simp [← Complex.sq_norm, h]

/-- Exercise 3(iii): an affine equation for the perpendicular bisector,
including the case of coincident foci. -/
theorem equidistant_iff_bisector (z a b : ℂ) :
    ‖z - a‖ = ‖z - b‖ ↔
      2 * (z.re * (b.re - a.re) + z.im * (b.im - a.im)) = normSq b - normSq a := by
  have h₁ := Complex.sq_norm (z - a)
  have h₂ := Complex.sq_norm (z - b)
  simp only [normSq_apply, sub_re, sub_im] at h₁ h₂
  rw [normSq_apply, normSq_apply]
  constructor
  · intro h
    rw [h] at h₁
    linarith only [h₁, h₂, show 2 * (z.re * (b.re - a.re) + z.im * (b.im - a.im)) -
      (b.re * b.re + b.im * b.im - (a.re * a.re + a.im * a.im)) =
      (z.re - a.re) * (z.re - a.re) + (z.im - a.im) * (z.im - a.im) -
      ((z.re - b.re) * (z.re - b.re) + (z.im - b.im) * (z.im - b.im)) by ring]
  · intro h
    have he : ‖z - a‖ ^ 2 = ‖z - b‖ ^ 2 := by linear_combination h₁ - h₂ + h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp he

/-- Exercise 3(iv): the focal definition of an ellipse, expressed without
radicals and with both inequalities necessary for equivalence. -/
theorem focal_sum_iff (z a b : ℂ) (c : ℝ) :
    ‖z - a‖ + ‖z - b‖ = c ↔
      0 ≤ c ∧ normSq (z - a) + normSq (z - b) ≤ c ^ 2 ∧
      (c ^ 2 - normSq (z - a) - normSq (z - b)) ^ 2 = 4 * normSq (z - a) * normSq (z - b) := by
  simp only [← Complex.sq_norm]
  have hp := norm_nonneg (z - a)
  have hq := norm_nonneg (z - b)
  generalize ‖z - a‖ = p at *
  generalize ‖z - b‖ = q at *
  constructor
  · rintro rfl
    refine ⟨by positivity, by nlinarith [mul_nonneg hp hq], ?_⟩
    ring
  · rintro ⟨hc, hc₁, hc₂⟩
    have hD : 0 ≤ c ^ 2 - p ^ 2 - q ^ 2 := by linarith
    have hP : 0 ≤ 2 * p * q := by positivity
    have he : c ^ 2 - p ^ 2 - q ^ 2 = 2 * p * q := by
      apply (pow_left_inj₀ hD hP (by decide : 2 ≠ 0)).mp
      rw [hc₂]
      ring
    apply (pow_left_inj₀ (by positivity : 0 ≤ p + q) hc (by decide : 2 ≠ 0)).mp
    nlinarith

/-- Exercise 3(v): the interior side of the parabola opening to the left. -/
theorem norm_lt_one_sub_real_iff (z : ℂ) :
    ‖z‖ < 1 - z.re ↔ z.re < (1 - z.im ^ 2) / 2 := by
  have hs := Complex.sq_norm z
  rw [normSq_apply] at hs
  constructor
  · intro h
    have hpos : 0 < 1 - z.re := (norm_nonneg z).trans_lt h
    have hh := pow_lt_pow_left₀ h (norm_nonneg z) (by decide : 2 ≠ 0)
    nlinarith
  · intro h
    have hpos : 0 ≤ 1 - z.re := by nlinarith [sq_nonneg z.im]
    apply (pow_lt_pow_iff_left₀ (norm_nonneg z) hpos (by decide : 2 ≠ 0)).mp
    nlinarith

/-- Exercise 4: conjugation preserves modulus and recovers coordinates. -/
theorem conjugate_coordinate_identities (z : ℂ) :
    ‖conj z‖ = ‖z‖ ∧ (↑z.re : ℂ) = (z + conj z) / 2 ∧
      (↑z.im : ℂ) = (z - conj z) / (2 * I) := by
  refine ⟨norm_conj z, ?_, ?_⟩
  · apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).2
    apply Complex.ext
    · simp [mul_two]
    · simp [mul_im]
  · apply (eq_div_iff (by simp : (2 : ℂ) * I ≠ 0)).2
    apply Complex.ext
    · simp [mul_re, mul_im, mul_two]
    · simp [mul_re, mul_im, mul_two]

/-- Exercise 5: in the parallelogram generated by the two vectors, the sum
of squared diagonal lengths equals the sum of squared side lengths. -/
theorem complex_parallelogram_law (z w : ℂ) :
    ‖z + w‖ ^ 2 + ‖z - w‖ ^ 2 = 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im]
  ring

end Spivak.Calculus.Chapter25.Exercises

end

section

open Complex Polynomial
open scoped ComplexConjugate BigOperators Nat

namespace Spivak.Calculus.Chapter25.Exercises

/-- Exercise 6: the reflection in the line with direction `1 + I`
sends `x + Iy` to `y + Ix`. -/
theorem diagonal_reflection_coordinates (z : ℂ) :
    (I * conj z).re = z.im ∧ (I * conj z).im = z.re := by
  simp [Complex.mul_re, Complex.mul_im]

/-- Rotating into the real axis, conjugating, and rotating back effects this reflection. -/
theorem diagonal_reflection_rotation {v : ℂ} (hv : v ^ 2 = -I) (z : ℂ) :
    conj v * conj (z * v) = I * conj z := by
  have h : conj v ^ 2 = I := by
    rw [← map_pow, hv, map_neg, Complex.conj_I, neg_neg]
  rw [map_mul, show conj v * (conj z * conj v) = conj v ^ 2 * conj z by ring, h]

/-- Multiplication by any square root of `-I) sends the reflecting line to the real axis. -/
theorem rotate_reflecting_line {v : ℂ} (hv : v ^ 2 = -I) (z : ℂ) :
    (v * z).im = 0 ↔ z.im = z.re := by
  have hvre : v.re ^ 2 = v.im ^ 2 := by
    have h := congrArg Complex.re hv
    simp [pow_two, Complex.mul_re] at h
    linarith
  have hvim : v.re * v.im + v.im * v.re = -1 := by
    have h := congrArg Complex.im hv
    simpa [pow_two, Complex.mul_im] using h
  have he : v.re = -v.im := by
    have h : (v.re - v.im) * (v.re + v.im) = 0 := by nlinarith
    rcases mul_eq_zero.mp h with h₁ | h₂
    · have hh : v.re = v.im := sub_eq_zero.mp h₁
      rw [hh] at hvim
      nlinarith [sq_nonneg v.im]
    · linarith
  have hne : v.re ≠ 0 := by
    intro h
    simp [h] at hvim
  rw [Complex.mul_im, show v.im = -v.re by linarith]
  constructor
  · intro h
    have hh : v.re * (z.im - z.re) = 0 := by linarith [h]
    linarith [(mul_eq_zero.mp hh).resolve_left hne]
  · intro h
    rw [h]
    ring

/-- Exercise 7(a): nonreal roots of real polynomials occur with their conjugates. -/
theorem conjugate_real_polynomial_root (p : ℝ[X]) {z : ℂ} (hz : aeval z p = 0) :
    aeval (conj z) p = 0 := by
  rw [Polynomial.aeval_conj, hz, map_zero]

/-- Exercise 7(b): a nonreal root supplies a real quadratic factor.
The nonreal hypothesis ensures the two roots are distinct. -/
theorem real_quadratic_factor_of_nonreal_root (p : ℝ[X]) {z : ℂ} (hz : aeval z p = 0)
    (hi : z.im ≠ 0) :
    X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) ∣ p := by
  apply (Polynomial.map_dvd_map' Complex.ofRealHom).mp
  have h₁ : X - C z ∣ p.map Complex.ofRealHom :=
    dvd_iff_isRoot.mpr (by
      change (p.map Complex.ofRealHom).eval z = 0
      rw [← eval₂_eq_eval_map]
      exact hz)
  have h₂ : X - C (conj z) ∣ p.map Complex.ofRealHom :=
    dvd_iff_isRoot.mpr (by
      change (p.map Complex.ofRealHom).eval (conj z) = 0
      rw [← eval₂_eq_eval_map]
      exact conjugate_real_polynomial_root p hz)
  have hne : z ≠ conj z := by
    intro he
    have h := congrArg Complex.im he
    simp at h
    exact hi (by linarith)
  have hcp := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit
  convert hcp.mul_dvd h₁ h₂ using 1
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe]
  rw [← Complex.add_conj z, show z.re ^ 2 + z.im ^ 2 = Complex.normSq z by simp [Complex.normSq_apply, pow_two], ← Complex.mul_conj]
  rw [map_add, map_mul]
  ring

/-- Exercise 8(a): the representation by integer coefficients in a nonsquare
quadratic extension is unique. -/
theorem quadratic_representation_unique {d : ℤ} (s : ℂ) (hs : s * s = (d : ℂ))
    (hd : ∀ t : ℤ, d ≠ t * t) {a b c e : ℤ}
    (he : (a : ℂ) + b * s = c + e * s) : a = c ∧ b = e := by
  have hi : Function.Injective (Zsqrtd.lift ⟨s, hs⟩) := Zsqrtd.lift_injective _ hd
  have hk : (⟨a, b⟩ : Zsqrtd d) = ⟨c, e⟩ := hi he
  exact ⟨congrArg Zsqrtd.re hk, congrArg Zsqrtd.im hk⟩

/-- Exercise 8(b): precisely the integers are fixed by quadratic conjugation. -/
theorem quadratic_conjugation_fixed_iff_integer {d : ℤ} (z : Zsqrtd d) :
    star z = z ↔ ∃ a : ℤ, z = (a : Zsqrtd d) := by
  constructor
  · intro h
    have hi := congrArg Zsqrtd.im h
    simp at hi
    refine ⟨z.re, ?_⟩
    ext
    · simp
    · simpa using (show z.im = 0 by omega)
  · rintro ⟨a, rfl⟩
    simp

/-- Exercise 8(b): quadratic conjugation is an involutive ring operation. -/
theorem quadratic_conjugation_operations {d : ℤ} (x y : Zsqrtd d) :
    star (star x) = x ∧ star (x + y) = star x + star y ∧
    star (-x) = -star x ∧ star (x * y) = star x * star y := by
  simp

/-- Exercise 8(c): a polynomial with integer coefficients commutes with
quadratic conjugation. -/
theorem quadratic_conjugate_polynomial_root {d : ℤ} (p : ℤ[X]) {z : Zsqrtd d}
    (hz : eval₂ (Int.castRingHom (Zsqrtd d)) z p = 0) :
    eval₂ (Int.castRingHom (Zsqrtd d)) (star z) p = 0 := by
  have h := congrArg (starRingEnd (Zsqrtd d)) hz
  rw [Polynomial.hom_eval₂] at h
  have he : (starRingEnd (Zsqrtd d)).comp (Int.castRingHom (Zsqrtd d)) =
      Int.castRingHom (Zsqrtd d) := Subsingleton.elim _ _
  simpa [he] using h

/-- Exercise 11(a): an open half-plane through zero is preserved by nonempty finite sums. -/
theorem half_plane_sum_ne_zero {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (w : ℂ) (z : ι → ℂ)
    (h : ∀ i ∈ s, 0 < (w * z i).im) : (∑ i ∈ s, z i) ≠ 0 := by
  intro hzero
  have hpos : 0 < ∑ i ∈ s, (w * z i).im := Finset.sum_pos h hs
  have hsum := congrArg (fun v : ℂ => v.im) (show ∑ i ∈ s, w * z i = 0 by
    rw [← Finset.mul_sum, hzero, mul_zero])
  have he (u : ι → ℂ) : (∑ i ∈ s, u i).im = ∑ i ∈ s, (u i).im :=
    map_sum Complex.imAddGroupHom u s
  change (∑ i ∈ s, w * z i).im = (0 : ℂ).im at hsum
  rw [he, Complex.zero_im] at hsum
  linarith

/-- Exercise 11(b): inversion carries an open half-plane to an open half-plane,
so the sum of the inverses also cannot vanish. -/
theorem half_plane_inverse_sum_ne_zero {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (w : ℂ) (z : ι → ℂ) (h : ∀ i ∈ s, 0 < (w * z i).im) :
    (∑ i ∈ s, (z i)⁻¹) ≠ 0 := by
  apply half_plane_sum_ne_zero s hs (-conj w)
  intro i hi
  have hn : w * z i ≠ 0 := by
    intro he
    simpa [he] using h i hi
  have hz : z i ≠ 0 := (mul_ne_zero_iff.mp hn).2
  have hp : 0 < Complex.normSq (z i) := Complex.normSq_pos.mpr hz
  have he : ((-conj w) * (z i)⁻¹).im = (w * z i).im / Complex.normSq (z i) := by
    simp [Complex.mul_im, Complex.inv_im, Complex.inv_re]
    ring
  rw [he]
  exact div_pos (h i hi) hp

/-- Exercise 12: equal moduli and zero sum force all three side lengths to agree.
This equality also includes the coincident triple at the origin. -/
theorem equal_norm_zero_sum_equal_sides {z w v : ℂ}
    (hz : ‖z‖ = ‖w‖) (hv : ‖z‖ = ‖v‖) (hs : z + w + v = 0) :
    ‖z - w‖ = ‖w - v‖ ∧ ‖w - v‖ = ‖v - z‖ := by
  have hzw : z + w = -v := eq_neg_of_add_eq_zero_left hs
  have hwv : w + v = -z := eq_neg_of_add_eq_zero_left (by linear_combination hs)
  have hvz : v + z = -w := eq_neg_of_add_eq_zero_left (by linear_combination hs)
  have hpar (a b : ℂ) : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have h₁ := hpar z w
  have h₂ := hpar w v
  have h₃ := hpar v z
  rw [hzw, norm_neg, ← hz, ← hv] at h₁
  rw [hwv, norm_neg, ← hz, ← hv] at h₂
  rw [hvz, norm_neg, ← hz, ← hv] at h₃
  constructor <;> nlinarith [norm_nonneg (z - w), norm_nonneg (w - v), norm_nonneg (v - z)]


/-- The inverse of an embedded nonzero quadratic integer is the embedded
conjugate divided by the integer norm. -/
theorem quadratic_inverse_formula {d : ℤ} (s : ℂ) (hs : s * s = (d : ℂ))
    (hd : ∀ n : ℤ, d ≠ n * n) {z : Zsqrtd d} (hz : z ≠ 0) :
    (Zsqrtd.lift ⟨s, hs⟩ z)⁻¹ = Zsqrtd.lift ⟨s, hs⟩ (star z) / (z.norm : ℂ) := by
  let L : Zsqrtd d →+* ℂ := Zsqrtd.lift ⟨s, hs⟩
  have hL : Function.Injective L := Zsqrtd.lift_injective _ hd
  have hn : (z.norm : ℂ) = L z * L (star z) := by
    rw [← map_intCast L, Zsqrtd.norm_eq_mul_conj, map_mul]
  have he : L z ≠ 0 := fun h => hz (hL (h.trans L.map_zero.symm))
  have hc : L (star z) ≠ 0 := by
    intro h
    have hh := congrArg star (hL (h.trans L.map_zero.symm))
    exact hz (by simpa using hh)
  change (L z)⁻¹ = L (star z) / (z.norm : ℂ)
  rw [hn]
  field_simp

/-- With positive modulus the side lengths in Exercise 12 are positive. -/
theorem equal_norm_zero_sum_nondegenerate {z w v : ℂ}
    (hz : ‖z‖ = ‖w‖) (hv : ‖z‖ = ‖v‖) (hs : z + w + v = 0) (hne : z ≠ 0) :
    0 < ‖z - w‖ ∧ ‖z - w‖ = ‖w - v‖ ∧ ‖w - v‖ = ‖v - z‖ := by
  obtain ⟨h₁, h₂⟩ := equal_norm_zero_sum_equal_sides hz hv hs
  refine ⟨norm_pos_iff.mpr ?_, h₁, h₂⟩
  intro he
  have hzw := sub_eq_zero.mp he
  have hwv : w = v := sub_eq_zero.mp (norm_eq_zero.mp (h₁.symm.trans (by rw [he, norm_zero])))
  have hzv : z = v := hzw.trans hwv
  rw [← hzw, ← hzv] at hs
  exact hne (by linear_combination hs / 3)

end Spivak.Calculus.Chapter25.Exercises

end
