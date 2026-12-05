import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Strang §5.6 — Similarity Transformations
Fourth edition. Similarity invariants, change of basis, and selected exercises.
-/
namespace Strang.Section05_06
open Matrix
open scoped Matrix

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Similarity preserves every shifted determinant, hence the characteristic equation. -/
theorem shifted_determinant (A S T : Matrix n n K) (h : T*S = 1) (l : K) :
    (S*A*T - l • (1 : Matrix n n K)).det = (A - l • (1 : Matrix n n K)).det := by
  have hd : T.det*S.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  have hst : S*T = 1 := mul_eq_one_comm.mp h
  have hm : S*(A - l • (1 : Matrix n n K))*T = S*A*T - l • (1 : Matrix n n K) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hst]
  rw [← hm, Matrix.det_mul, Matrix.det_mul, mul_comm S.det, mul_assoc, mul_comm S.det T.det, hd, mul_one]

/-- Under similarity, the transformed eigenvector remains nonzero and
has the same eigenvalue. -/
theorem eigenvector_transport (A S T : Matrix n n K) (h : T*S = 1)
    (x : n → K) (l : K) (hx : A *ᵥ x = l • x) (hn : x ≠ 0) :
    (S*A*T) *ᵥ (S *ᵥ x) = l • (S *ᵥ x) ∧ S *ᵥ x ≠ 0 := by
  have hTS : T *ᵥ (S *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  constructor
  · rw [← Matrix.mulVec_mulVec, hTS, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_smul]
  · intro hz
    apply hn
    rw [← hTS, hz, Matrix.mulVec_zero]

omit [DecidableEq n] in
/-- Exercise 1. Composing the two changes of basis composes the similarities. -/
theorem exercise01_transitive (A S T P Q : Matrix n n K) :
    Q*(T*A*S)*P = (Q*T)*A*(S*P) := by
  simp only [Matrix.mul_assoc]

/-- Exercise 3 over a characteristic-zero field in positive dimension. -/
theorem exercise03 [CharZero K] [Nonempty n] (A S T : Matrix n n K)
    (h : T*S = 1) : S*A*T ≠ A+1 := by
  intro he
  have ht := congrArg Matrix.trace he
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul,
    Matrix.trace_add, Matrix.trace_one] at ht
  have hz : (Fintype.card n : K) = 0 := by
    have hc : A.trace + (Fintype.card n : K) = A.trace + 0 := by simpa using ht.symm
    exact add_left_cancel hc
  exact (Nat.ne_of_gt Fintype.card_pos) (Nat.cast_eq_zero.mp hz)

/-- Exercise 4. Alternating diagonal signs flip the off-diagonal signs. -/
theorem exercise04 :
    let M : Matrix (Fin 4) (Fin 4) ℚ := diagonal ![1, -1, 1, -1]
    let A : Matrix (Fin 4) (Fin 4) ℚ := !![2, 1, 0, 0; 1, 2, 1, 0; 0, 1, 2, 1; 0, 0, 1, 2]
    M*M = 1 ∧ M*A*M = !![2, -1, 0, 0; -1, 2, -1, 0; 0, -1, 2, -1; 0, 0, -1, 2] := by
  decide +kernel

omit [DecidableEq n] in
/-- Exercise 6(c). An anticommuting operator sends a mode to the opposite eigenvalue. -/
theorem exercise06 (C D : Matrix n n K) (x : n → K) (l : K)
    (h : C*D = -(D*C)) (hx : C *ᵥ x = l • x) :
    C *ᵥ (D *ᵥ x) = (-l) • (D *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, h, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hx,
    Matrix.mulVec_smul, neg_smul]

end Strang.Section05_06
