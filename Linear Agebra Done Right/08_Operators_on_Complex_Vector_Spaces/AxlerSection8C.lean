import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! # Axler §8C — Consequences of generalized eigenspace decomposition

Selected results from Sheldon Axler's *Linear Algebra Done Right*, fourth edition.
-/

namespace Axler.Section8C

open Module Module.End Polynomial
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The first nontrivial case of Axler's nilpotent square-root construction. -/
theorem square_root_of_one_add_square_zero [CharZero F] (N : End F V)
    (h : N * N = 0) : (1 + (1 / 2 : F) • N) ^ 2 = 1 + N := by
  rw [pow_two, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, h, smul_zero, smul_zero, add_zero, add_assoc,
    ← add_smul]
  have hs : (1 / 2 : F) + 1 / 2 = 1 := by
    rw [← add_div, one_add_one_eq_two, div_self (by exact_mod_cast (show (2 : ℕ) ≠ 0 by decide))]
  rw [hs, one_smul]

/-- A nonzero vector in the image of a square-zero operator starts a
length-two Jordan chain with any preimage. -/
theorem square_zero_jordan_chain (N : End F V) (h : N * N = 0)
    (v : V) (hv : N v ≠ 0) :
    N (N v) = 0 ∧ ¬ ∃ a : F, N v = a • v := by
  have hz : N (N v) = 0 := LinearMap.congr_fun h v
  refine ⟨hz, ?_⟩
  rintro ⟨a, ha⟩
  have hm : a • N v = 0 := by
    calc
      a • N v = N (a • v) := (N.map_smul a v).symm
      _ = N (N v) := congrArg N ha.symm
      _ = 0 := hz
  rcases smul_eq_zero.mp hm with h₀ | h₀
  · exact hv (by simpa [h₀] using ha)
  · exact hv h₀

end Axler.Section8C
