import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Strang, Chapter 1 — Matrices and Gaussian Elimination

Based on Gilbert Strang, *Linear Algebra and Its Applications*, fourth edition.
Topics follow §§1.2–1.7. Concrete calculations use exact rationals.
The row-operation and matrix identities are stated over general scalar types.
The final section contains selected solved review exercises.
-/

namespace Strang.Chapter01
open Matrix
open scoped Matrix

section Geometry
variable {K : Type*} [Field K] [CharZero K]

/-- The intersection in §1.2, expressed both as a system and as a column combination. -/
theorem two_lines (x y : K) :
    (!![2, -1; 1, 1] : Matrix (Fin 2) (Fin 2) K) *ᵥ ![x, y] = ![1, 5] ↔
      x = 2 ∧ y = 3 := by
  constructor
  · intro h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h₀ h₁
    have hx : (3 : K) * x = 6 := by
      linear_combination h₀ + h₁
    have hthree : (3 : K) ≠ 0 := by norm_num
    have hx' : x = 2 := by
      apply mul_left_cancel₀ hthree
      calc
        3 * x = 6 := hx
        _ = 3 * 2 := by norm_num
    refine ⟨hx', ?_⟩
    rw [hx'] at h₁
    linear_combination h₁
  · rintro ⟨rfl, rfl⟩
    funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Geometry

section MatrixMultiplication
variable {R n m p : Type*} [CommRing R] [Fintype n] [Fintype m]

omit [Fintype m] in
/-- Matrix-vector multiplication is the sum of scaled columns, coordinatewise. -/
theorem mulVec_as_column_sum (A : Matrix m n R) (x : n → R) (i : m) :
    (A *ᵥ x) i = ∑ j, x j * A i j := by
  simp only [Matrix.mulVec, dotProduct, mul_comm]

/-- Matrix multiplication composes the associated transformations. -/
theorem apply_product (A : Matrix p m R) (B : Matrix m n R) (x : n → R) :
    (A * B) *ᵥ x = A *ᵥ (B *ᵥ x) :=
  (Matrix.mulVec_mulVec x A B).symm

/-- A row addition, applied to both sides, preserves the solution set. -/
theorem row_addition_iff [DecidableEq m] (i j : m) (hne : i ≠ j) (c : R)
    (A : Matrix m n R) (b : m → R) (x : n → R) :
    (transvection i j c * A) *ᵥ x = transvection i j c *ᵥ b ↔ A *ᵥ x = b := by
  rw [← Matrix.mulVec_mulVec]
  constructor
  · intro h
    have h' := congrArg (fun v => transvection i j (-c) *ᵥ v) h
    simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, transvection_mul_transvection_same i j hne,
      neg_add_cancel, transvection_zero, Matrix.one_mul, Matrix.one_mulVec] using h'
  · intro h
    rw [h]

omit [Fintype n] in
/-- Transposing a product reverses its factors. -/
theorem transpose_product (A : Matrix p m R) (B : Matrix m n R) :
    (A * B)ᵀ = Bᵀ * Aᵀ :=
  Matrix.transpose_mul A B

end MatrixMultiplication

section Elimination
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Subtract the pivot row times the ratio of the target entry to the pivot. -/
def eliminateEntry (A : Matrix n n K) (target pivot column : n) : Matrix n n K :=
  transvection target pivot (-(A target column / A pivot column)) * A

theorem eliminateEntry_zero (A : Matrix n n K) (target pivot column : n)
    (hp : A pivot column ≠ 0) : eliminateEntry A target pivot column target column = 0 := by
  rw [eliminateEntry, transvection_mul_apply_same]
  rw [neg_mul, div_mul_cancel₀ _ hp]
  exact add_neg_cancel _

theorem eliminateEntry_preserves (A : Matrix n n K) (b x : n → K)
    (target pivot column : n) (hne : target ≠ pivot) :
    eliminateEntry A target pivot column *ᵥ x =
      transvection target pivot (-(A target column / A pivot column)) *ᵥ b ↔
        A *ᵥ x = b :=
  row_addition_iff target pivot hne _ A b x

end Elimination

section WorkedExample

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℚ
abbrev Vec3 := Fin 3 → ℚ

/-- The system and the three successive multipliers from §1.3. -/
def original : Mat3 := !![2, 1, 1; 4, -6, 0; -2, 7, 2]
def rhs : Vec3 := ![5, -2, 9]

def upper : Mat3 := !![2, 1, 1; 0, -8, -2; 0, 0, 1]
def lower : Mat3 := !![1, 0, 0; 2, 1, 0; -1, -1, 1]
def reducedRhs : Vec3 := ![5, -12, 2]

/-- The three row operations composed into one left multiplier. -/
def eliminationMatrix : Mat3 :=
  transvection 2 1 1 * transvection 2 0 1 * transvection 1 0 (-2)

theorem forward_elimination : eliminationMatrix * original = upper := by decide +kernel

theorem forward_elimination_rhs : eliminationMatrix *ᵥ rhs = reducedRhs := by decide +kernel

/-- The LU factorization from the pivots and row multipliers. -/
theorem example_lu : lower * upper = original := by decide +kernel

theorem lower_rhs : lower *ᵥ reducedRhs = rhs := by decide +kernel

theorem example_upper_triangular (i j : Fin 3) :
    j < i → upper i j = 0 := by decide +kernel +revert

theorem example_lower_triangular (i j : Fin 3) :
    i < j → lower i j = 0 := by decide +kernel +revert

/-- Back substitution gives the unique solution of the triangular system. -/
theorem back_substitution (x : Vec3) :
    upper *ᵥ x = reducedRhs ↔ x = ![1, 1, 2] := by
  constructor
  · intro h
    have h₂ := congrFun h 2
    have h₁ := congrFun h 1
    have h₀ := congrFun h 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h₂ h₁ h₀
    change 0 * x 0 + 0 * x 1 + 1 * x 2 = 2 at h₂
    change 0 * x 0 + -8 * x 1 + -2 * x 2 = -12 at h₁
    change 2 * x 0 + 1 * x 1 + 1 * x 2 = 5 at h₀
    have hx₂ : x 2 = 2 := by linarith
    have hx₁ : x 1 = 1 := by linarith
    have hx₀ : x 0 = 1 := by linarith
    funext i
    fin_cases i
    · exact hx₀
    · exact hx₁
    · exact hx₂
  · rintro rfl
    decide +kernel

theorem original_system (x : Vec3) : original *ᵥ x = rhs ↔ x = ![1, 1, 2] := by
  constructor
  · intro h
    apply (back_substitution x).mp
    rw [← forward_elimination, ← forward_elimination_rhs, ← Matrix.mulVec_mulVec, h]
  · rintro rfl
    decide +kernel

/-- A row exchange can supply a nonzero first pivot, as in §1.5. -/
theorem exchange_supplies_pivot :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) * !![0, 2; 1, 3] = !![1, 3; 0, 2] := by
  decide +kernel

end WorkedExample

section Inverses
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The inverse of a product has the two inverse factors in reverse order. -/
theorem inverse_product_certificate (A B Ai Bi : Matrix n n R)
    (hA : A * Ai = 1) (hA' : Ai * A = 1) (hB : B * Bi = 1) (hB' : Bi * B = 1) :
    (A * B) * (Bi * Ai) = 1 ∧ (Bi * Ai) * (A * B) = 1 := by
  constructor
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc A B Bi, hB, Matrix.mul_one, hA]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc Bi Ai A, hA', Matrix.mul_one, hB']

end Inverses

/-- The tridiagonal second-difference matrix in §1.7 in dimension three. -/
def secondDifference : Mat3 := !![2, -1, 0; -1, 2, -1; 0, -1, 2]

theorem secondDifference_transpose : secondDifferenceᵀ = secondDifference := by decide +kernel

/-- Discrete Dirichlet problem with constant unit forcing and zero boundary values. -/
theorem secondDifference_unit_forcing :
    secondDifference *ᵥ ![3 / 2, 2, 3 / 2] = ![1, 1, 1] := by decide +kernel

/-- Problem Set 1.7, exercise 7 (exact part). A two-sided inverse of the
three-by-three Hilbert matrix, with fractions evaluated over the rationals. -/
theorem hilbert_inverse :
    let H : Mat3 := !![1, 1 / 2, 1 / 3; 1 / 2, 1 / 3, 1 / 4; 1 / 3, 1 / 4, 1 / 5]
    let Hinv : Mat3 := !![9, -36, 30; -36, 192, -180; 30, -180, 180]
    H * Hinv = 1 ∧ Hinv * H = 1 := by
  decide +kernel

section ReviewExercises

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℚ

def reviewA : Mat2 := !![1, 0; 2, 1]
def reviewB : Mat2 := !![1, 2; 0, 1]
def reviewAInv : Mat2 := !![1, 0; -2, 1]
def reviewBInv : Mat2 := !![1, -2; 0, 1]

/-- Review 1.2. Compute the two products and certify the three inverses. -/
theorem review_1_2 :
    reviewA * reviewB = !![1, 2; 2, 5] ∧
    reviewB * reviewA = !![5, 2; 2, 1] ∧
    reviewA * reviewAInv = 1 ∧ reviewAInv * reviewA = 1 ∧
    reviewB * reviewBInv = 1 ∧ reviewBInv * reviewB = 1 ∧
    (reviewA * reviewB) * !![5, -2; -2, 1] = 1 ∧
    !![5, -2; -2, 1] * (reviewA * reviewB) = 1 := by decide +kernel

/-- Review 1.4. Verify the two solutions by substitution. -/
theorem review_1_4 :
    (!![1, 0, 1; 1, 1, 0; 1, 1, 1] : Mat3) *ᵥ ![1, 2, 3] = ![4, 3, 6] ∧
    (!![0, 1, 1; 1, 0, 1; 1, 1, 0] : Mat3) *ᵥ ![3, 3, -3] = ![0, 0, 6] := by decide +kernel

/-- Review 1.5. LU factorization for the first system in Review 1.4. -/
theorem review_1_5_first :
    (!![1, 0, 0; 1, 1, 0; 1, 1, 1] : Mat3) * !![1, 0, 1; 0, 1, -1; 0, 0, 1] =
      !![1, 0, 1; 1, 1, 0; 1, 1, 1] := by decide +kernel

/-- Review 1.5. Swapping the first two rows of the second system yields PA = LU. -/
theorem review_1_5_second :
    (!![0, 1, 0; 1, 0, 0; 0, 0, 1] : Mat3) * !![0, 1, 1; 1, 0, 1; 1, 1, 0] =
      !![1, 0, 0; 0, 1, 0; 1, 1, 1] * !![1, 0, 1; 0, 1, 1; 0, 0, -2] := by
  decide +kernel

/-- Review 1.9. The parameter runs freely through the rationals. -/
theorem review_1_9 (t : ℚ) :
    (!![1, 1; 2, 2] : Mat2) *ᵥ ![t, 1 - t] = ![1, 2] := by
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linarith

/-- Distinct choices of parameter give distinct solutions in Review 1.9. -/
theorem review_1_9_injective : Function.Injective (fun t : ℚ => ![t, 1 - t]) := by
  intro t u h
  exact congrFun h 0

/-- Review 1.12(2). A product of symmetric matrices need not be symmetric. -/
theorem review_1_12_symmetric_counterexample :
    ∃ A B : Mat2, Aᵀ = A ∧ Bᵀ = B ∧ (A * B)ᵀ ≠ A * B := by
  refine ⟨!![1, 0; 0, 0], !![0, 1; 1, 0], ?_⟩
  decide +kernel

end ReviewExercises
end Strang.Chapter01
