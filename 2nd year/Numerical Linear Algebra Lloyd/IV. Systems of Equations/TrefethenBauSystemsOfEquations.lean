import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.Basis

/-! # Trefethen and Bau, Part IV: Systems of Equations -/

open Matrix Finset
open scoped BigOperators Matrix

namespace TrefethenBau.SystemsOfEquations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lecture 20. Subtract a multiple of the pivot row from a different row. -/
def eliminationMatrix (i k : ι) (c : ℝ) : Matrix ι ι ℝ :=
  1 - Matrix.single i k c

theorem eliminationMatrix_row (A : Matrix ι ι ℝ) (i k : ι) (c : ℝ) (j : ι) :
    (eliminationMatrix i k c * A) i j = A i j - c * A k j := by
  simp [eliminationMatrix, sub_mul]

theorem eliminationMatrix_otherRow (A : Matrix ι ι ℝ) {i r : ι} (h : r ≠ i)
    (k : ι) (c : ℝ) (j : ι) :
    (eliminationMatrix i k c * A) r j = A r j := by
  simp [eliminationMatrix, sub_mul, Matrix.single_mul_apply_of_ne _ _ _ _ _ h]

theorem eliminationMatrix_clears (A : Matrix ι ι ℝ) (i k : ι) (hp : A k k ≠ 0) :
    (eliminationMatrix i k (A i k / A k k) * A) i k = 0 := by
  rw [eliminationMatrix_row, div_mul_cancel₀ _ hp, sub_self]

theorem eliminationMatrix_inverse {i k : ι} (hik : i ≠ k) (c : ℝ) :
    (1 + Matrix.single i k c) * eliminationMatrix i k c = 1 := by
  have hzero : Matrix.single i k c * Matrix.single i k c = 0 := by
    ext r j
    rw [mul_apply]
    apply sum_eq_zero
    intro l _
    by_cases h : k = l
    · subst l
      simp [Matrix.single, hik]
    · simp [Matrix.single, h]
  simp [eliminationMatrix, mul_sub, add_mul, hzero]

/-- A single exact left-looking update in Gaussian elimination. -/
theorem elimination_trailing_entry (A : Matrix ι ι ℝ) (i k j : ι) :
    (eliminationMatrix i k (A i k / A k k) * A) i j =
      A i j - A i k * A k j / A k k := by
  rw [eliminationMatrix_row, div_mul_eq_mul_div]

omit [DecidableEq ι] in
/-- A certified LU factorization reduces the solve to the two triangular equations. -/
theorem lu_solve {A L U : Matrix ι ι ℝ} {x y b : ι → ℝ}
    (hA : A = L * U) (hy : L *ᵥ y = b) (hx : U *ᵥ x = y) :
    A *ᵥ x = b := by
  rw [hA, ← mulVec_mulVec, hx, hy]

omit [Fintype ι] [DecidableEq ι] in
/-- Lecture 21. Partial pivoting can select a maximal-magnitude entry in any
nonempty set of eligible rows. -/
theorem partialPivot_exists (A : Matrix ι ι ℝ) (k : ι) (rows : Finset ι)
    (hrows : rows.Nonempty) :
    ∃ p ∈ rows, ∀ i ∈ rows, |A i k| ≤ |A p k| :=
  exists_max_image rows (fun i => |A i k|) hrows

omit [Fintype ι] [DecidableEq ι] in
theorem partialPivot_multiplier_bound {A : Matrix ι ι ℝ} {i p k : ι}
    (hp : A p k ≠ 0) (hmax : |A i k| ≤ |A p k|) :
    |A i k / A p k| ≤ 1 := by
  rw [abs_div, div_le_iff₀ (abs_pos.mpr hp), one_mul]
  exact hmax

omit [DecidableEq ι] in
/-- Undo a pivot permutation after solving the permuted system. -/
theorem permuted_solve_iff (e : Equiv.Perm ι) (A : Matrix ι ι ℝ) (x b : ι → ℝ) :
    (A.submatrix e id) *ᵥ x = b ∘ e ↔ A *ᵥ x = b := by
  have hrow (i : ι) : ((A.submatrix e id) *ᵥ x) i = (A *ᵥ x) (e i) := rfl
  constructor
  · intro h
    funext i
    have hi := congrFun h (e.symm i)
    simpa [hrow, Function.comp_def] using hi
  · intro h
    funext i
    rw [hrow, h]
    rfl

/-- A single elimination update increases a maximum-entry bound by at most
a factor of two when the multiplier has magnitude at most one. -/
theorem elimination_step_growth {a pivot l M : ℝ}
    (ha : |a| ≤ M) (hp : |pivot| ≤ M) (hl : |l| ≤ 1) :
    |a - l * pivot| ≤ 2 * M := by
  have h : |l * pivot| ≤ M := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans (by simpa using hp)
  linarith [abs_sub a (l * pivot)]

/-- Iterating the one-step growth bound. The hypothesis is a bound for
each consecutive pair of stage maxima. -/
theorem growth_of_doubling_bound (M : ℕ → ℝ) (h : ∀ k, M (k + 1) ≤ 2 * M k) (k : ℕ) :
    M k ≤ 2 ^ k * M 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      M (k + 1) ≤ 2 * M k := h k
      _ ≤ 2 * (2 ^ k * M 0) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

open scoped Matrix.Norms.L2Operator

/-- Lecture 22. The computed factors certify the indicated backward perturbation
once their factorization residual has been bounded. -/
theorem pivotedLU_backward_certificate (P A L U : Matrix ι ι ℝ) (ε : ℝ) :
    (∃ dA, ‖dA‖ ≤ ε * ‖P * A‖ ∧ P * A + dA = L * U) ↔
      ‖L * U - P * A‖ ≤ ε * ‖P * A‖ := by
  constructor
  · rintro ⟨dA, hd, he⟩
    simpa [← he] using hd
  · intro h
    exact ⟨L * U - P * A, h, by abel⟩

/-- A nonsingular Cholesky factor gives a positive-definite Gram matrix. -/
theorem posDef_of_cholesky (R : Matrix ι ι ℝ) (hR : IsUnit R) :
    (Rᴴ * R).PosDef := by
  simpa [star_eq_conjTranspose] using
    (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := (1 : Matrix ι ι ℝ)) hR).2
      Matrix.PosDef.one

/-- The Schur complement of a positive-definite block matrix remains positive
definite. This is the positivity invariant for a Cholesky step. -/
theorem schurComplement_posDef {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix m m ℝ} (B : Matrix m n ℝ) (D : Matrix n n ℝ)
    (hA : A.IsHermitian) [Invertible A] (h : (fromBlocks A B Bᴴ D).PosDef) :
    (D - Bᴴ * A⁻¹ * B).PosDef := by
  have hh := (posDef_iff_dotProduct_mulVec.mp h)
  rw [IsHermitian.fromBlocks₁₁ B D hA] at hh
  refine PosDef.of_dotProduct_mulVec_pos hh.1 fun x hx => ?_
  have hz : (-((A⁻¹ * B) *ᵥ x) ⊕ᵥ x) ≠ 0 := by
    intro hzero
    exact hx (funext fun i => congrFun hzero (Sum.inr i))
  have hquad := (posDef_iff_dotProduct_mulVec.mp h).2 hz
  rwa [dotProduct_mulVec, schur_complement_eq₁₁ B D _ _ hA, neg_add_cancel, dotProduct_zero,
    zero_add, ← dotProduct_mulVec] at hquad

section TwoByTwo

/-- Exact two-by-two LU when the leading pivot is nonzero. -/
theorem luTwo_factorization (a b c d : ℝ) (ha : a ≠ 0) :
    (!![1, 0; c / a, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![a, b; 0, d - c / a * b] = !![a, b; c, d] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, Fin.sum_univ_two, div_mul_cancel₀ _ ha]

/-- A two-by-two Cholesky factor, with the second pivot given by the Schur complement. -/
noncomputable def choleskyTwo (a b d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt a, b / Real.sqrt a; 0, Real.sqrt (d - b ^ 2 / a)]

theorem choleskyTwo_upper (a b d : ℝ) : (choleskyTwo a b d).IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [choleskyTwo] at *

theorem choleskyTwo_factorization (a b d : ℝ) (ha : 0 < a) (hs : 0 ≤ d - b ^ 2 / a) :
    (choleskyTwo a b d)ᵀ * choleskyTwo a b d = !![a, b; b, d] := by
  have hn := (Real.sqrt_pos.2 ha).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, choleskyTwo, ← pow_two,
      Real.sq_sqrt ha.le, Real.sq_sqrt hs, div_pow, mul_comm, ← mul_div_assoc,
      mul_div_cancel_right₀ _ hn]

/-- The leading entry and Schur complement of a real SPD two-by-two matrix
are strictly positive. -/
theorem choleskyTwo_pivots (a b d : ℝ) (h : ( !![a,b;b,d] : Matrix (Fin 2) (Fin 2) ℝ).PosDef) :
    0 < a ∧ 0 < d - b ^ 2 / a := by
  have hq := (posDef_iff_dotProduct_mulVec.mp h).2
  have hne (t : ℝ) : (![t, 1] : Fin 2 → ℝ) ≠ 0 := by
    intro hz
    have hh := congrFun hz 1
    norm_num at hh
  have ha : 0 < a := by
    have hz : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
      intro hz
      have hh := congrFun hz 0
      norm_num at hh
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hq hz
  refine ⟨ha, ?_⟩
  have hh := hq (hne (-b / a))
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hh
  calc
    0 < (-b / a) * (a * (-b / a) + b) + (b * (-b / a) + d) := hh
    _ = d - b ^ 2 / a := by field_simp; ring

theorem choleskyTwo_of_posDef (a b d : ℝ)
    (h : ( !![a,b;b,d] : Matrix (Fin 2) (Fin 2) ℝ).PosDef) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℝ,
      R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧ Rᵀ * R = !![a,b;b,d] := by
  obtain ⟨ha, hs⟩ := choleskyTwo_pivots a b d h
  refine ⟨choleskyTwo a b d, choleskyTwo_upper a b d, ?_,
    choleskyTwo_factorization a b d ha hs.le⟩
  intro i
  fin_cases i <;> simp [choleskyTwo, ha, hs]

end TwoByTwo
end TrefethenBau.SystemsOfEquations
