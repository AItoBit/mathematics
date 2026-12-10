import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators Matrix

namespace BurdenFaires.Chapter09

/-- Gershgorin's coordinate estimate at a nonzero maximal coordinate of a real eigenvector. -/
theorem gershgorin_at_max {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : I → ℝ) (e : ℝ) (i : I)
    (hi : v i ≠ 0) (hmax : ∀ j, |v j| ≤ |v i|) (hv : A *ᵥ v = e • v) :
    |e - A i i| ≤ ∑ j ∈ Finset.univ.erase i, |A i j| := by
  have hrow := congrFun hv i
  change (∑ j, A i j * v j) = e * v i at hrow
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hrow
  have hsplit : (e - A i i) * v i = ∑ j ∈ Finset.univ.erase i, A i j * v j := by
    linarith
  have hbound : |(e - A i i) * v i| ≤ (∑ j ∈ Finset.univ.erase i, |A i j|) * |v i| := by
    rw [hsplit, Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hmax j) (abs_nonneg _)
  rw [abs_mul] at hbound
  exact le_of_mul_le_mul_right hbound (abs_pos.mpr hi)

/-- Similarity transports eigenvector equations in the specified direction. -/
theorem intertwining_eigenvector {I K : Type*} [Fintype I] [CommSemiring K]
    (A B S : Matrix I I K) (v : I → K) (e : K)
    (h : A * S = S * B) (hv : B *ᵥ v = e • v) :
    A *ᵥ (S *ᵥ v) = e • (S *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]

/-- The power recurrence on an exact eigenvector. -/
theorem power_on_eigenvector {I K : Type*} [Fintype I] [DecidableEq I] [CommSemiring K]
    (A : Matrix I I K) (v : I → K) (e : K) (h : A *ᵥ v = e • v) (n : ℕ) :
    (A ^ n) *ᵥ v = e ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul,
      pow_succ, mul_comm e]

/-- The inverse-power eigenvalue relation for a shifted operator with a left inverse. -/
theorem shifted_inverse_eigenvector {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (A B : Matrix I I K) (v : I → K) (e shift : K)
    (hinv : B * (A - shift • 1) = 1) (hv : A *ᵥ v = e • v) (he : e - shift ≠ 0) :
    B *ᵥ v = (e - shift)⁻¹ • v := by
  have hs : (A - shift • 1) *ᵥ v = (e - shift) • v := by
    rw [Matrix.sub_mulVec, hv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
  have h := congrArg (fun M : Matrix I I K => M *ᵥ v) hinv
  rw [← Matrix.mulVec_mulVec, hs, Matrix.mulVec_smul, Matrix.one_mulVec] at h
  calc
    B *ᵥ v = (e - shift)⁻¹ • ((e - shift) • (B *ᵥ v)) := by
      rw [smul_smul, inv_mul_cancel₀ he, one_smul]
    _ = _ := by rw [h]

/-- Householder reflection in a unit direction. -/
def reflect {I : Type*} [Fintype I] (u x : I → ℝ) : I → ℝ :=
  x - (2 * dotProduct u x) • u

theorem householder_involution {I : Type*} [Fintype I] (u x : I → ℝ)
    (hu : dotProduct u u = 1) : reflect u (reflect u x) = x := by
  have h : dotProduct u (reflect u x) = -dotProduct u x := by
    rw [reflect, dotProduct_sub, dotProduct_smul, hu]
    ring
  unfold reflect at ⊢
  change reflect u x - (2 * dotProduct u (reflect u x)) • u = x
  rw [h]
  funext i
  simp [reflect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- Interchanging the two factors in a QR step preserves the characteristic polynomial. -/
theorem qr_step_charpoly {I K : Type*} [Fintype I] [DecidableEq I] [CommRing K]
    (Q R : Matrix I I K) : (R * Q).charpoly = (Q * R).charpoly :=
  Matrix.charpoly_mul_comm R Q

theorem qr_step_similarity {I K : Type*} [Fintype I] [DecidableEq I] [CommRing K]
    (Q R : Matrix I I K) (hQ : Q.transpose * Q = 1) :
    Q.transpose * (Q * R) * Q = R * Q := by
  rw [← Matrix.mul_assoc, hQ, one_mul]

/-- Exercise 9.6.8, transposing the factors of an SVD. -/
theorem svd_transpose_factors {M N K : Type*} [Fintype M] [Fintype N] [CommSemiring K]
    (U : Matrix M M K) (S : Matrix M N K) (V : Matrix N N K) :
    (U * S * V.transpose).transpose = V * S.transpose * U.transpose := by
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Exercise 9.6.14, orthogonal left multiplication preserves the Gram matrix. -/
theorem orthogonal_left_gram {M N K : Type*} [Fintype M] [DecidableEq M]
    [CommSemiring K] (P : Matrix M M K) (A : Matrix M N K)
    (hP : P.transpose * P = 1) :
    (P * A).transpose * (P * A) = A.transpose * A := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P.transpose, hP, Matrix.one_mul]

def gramExample : Matrix (Fin 3) (Fin 3) ℚ := !![2, 1, 1; 1, 4, 1; 1, 1, 2]

/-- The three exact Gram eigenpairs printed in Exercise 9.6.5. -/
theorem gram_example_eigenpairs :
    gramExample *ᵥ ![1, 2, 1] = ![5, 10, 5] ∧
    gramExample *ᵥ ![1, -1, 1] = ![2, -2, 2] ∧
    gramExample *ᵥ ![-1, 0, 1] = ![-1, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    norm_num [gramExample, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem gershgorin_real {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : I → ℝ) (lam : ℝ) (hn : v ≠ 0)
    (hv : A *ᵥ v = fun j => lam * v j) :
    ∃ i, |lam - A i i| ≤ ∑ j ∈ Finset.univ.erase i, |A i j| := by
  classical
  have hex : ∃ i, v i ≠ 0 := by
    by_contra! he
    exact hn (funext he)
  obtain ⟨k, hk⟩ := hex
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|)
    ⟨k, Finset.mem_univ k⟩
  have hmax j := hi j (Finset.mem_univ j)
  have hvi : v i ≠ 0 := by
    intro h
    have hk' := (abs_pos.mpr hk).trans_le (hmax k)
    simp [h] at hk'
  exact ⟨i, gershgorin_at_max A v lam i hvi hmax hv⟩

/-- The rectangular matrix printed in Exercise 9.6.5. -/
def gramSource : Matrix (Fin 5) (Fin 3) ℚ :=
  !![1, 0, 1; 0, 1, 0; 0, 1, 1; 0, 1, 0; 1, 1, 0]

theorem gram_example_product : gramSource.transpose * gramSource = gramExample := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gramSource, gramExample, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]

/-- Matrix reconstructed from the printed eigenpairs in Exercise 9.1.1(a). -/
def eigenExample : Matrix (Fin 3) (Fin 3) ℚ := !![2, -3, 6; 0, 3, -4; 0, 2, -3]

theorem exercise_eigenpairs :
    eigenExample *ᵥ ![1, 0, 0] = ![2, 0, 0] ∧
    eigenExample *ᵥ ![0, 2, 1] = ![0, 2, 1] ∧
    eigenExample *ᵥ ![-1, 1, 1] = ![1, -1, -1] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    norm_num [eigenExample, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

end BurdenFaires.Chapter09
