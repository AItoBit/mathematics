import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Apostol, Calculus II, Chapter 4 — Eigenvalues and eigenvectors
Selected results from §§4.1–4.5 and §4.9 of the second edition.
-/

namespace Apostol.Chapter04

open Module Module.End Matrix
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem eigenvector_equation (T : End F V) (a : F) (x : V) :
    T.HasEigenvector a x ↔ T x = a • x ∧ x ≠ 0 := by
  rw [hasEigenvector_iff, mem_eigenspace_iff]

theorem distinct_eigenvectors_independent {ι : Type*} (T : End F V)
    (a : ι → F) (ha : Function.Injective a) (v : ι → V)
    (hv : ∀ i, T.HasEigenvector (a i) (v i)) : LinearIndependent F v :=
  T.eigenvectors_linearIndependent' a ha v hv

theorem number_of_distinct_eigenvalues_le_dimension [FiniteDimensional F V]
    {ι : Type*} [Fintype ι] (T : End F V)
    (a : ι → F) (ha : Function.Injective a) (hv : ∀ i, T.HasEigenvalue (a i)) :
    Fintype.card ι ≤ finrank F V := by
  classical
  choose v hmem hne using fun i => (hv i).exists_hasEigenvector
  exact (distinct_eigenvectors_independent T a ha v fun i => ⟨hmem i, hne i⟩).fintype_card_le_finrank

theorem diagonal_matrix_iff_eigenbasis_equations {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : End F V) (b : Basis ι F V) (a : ι → F) :
    LinearMap.toMatrix b b T = Matrix.diagonal a ↔ ∀ i, T (b i) = a i • b i := by
  constructor
  · intro h j
    apply b.repr.injective
    ext i
    have he := congrFun (congrFun h i) j
    change LinearMap.toMatrix b b T i j = Matrix.diagonal a i j at he
    rw [LinearMap.toMatrix_apply] at he
    by_cases hij : i = j
    · subst i
      simpa [Basis.repr_self] using he
    · simpa [Matrix.diagonal_apply, Basis.repr_self, Finsupp.single_apply, hij, Ne.symm hij] using he
  · intro h
    ext i j
    rw [LinearMap.toMatrix_apply, h]
    by_cases hij : i = j
    · subst i
      simp [Basis.repr_self]
    · simp [Basis.repr_self, hij]

theorem eigenvalue_iff_characteristic_root [FiniteDimensional F V] (T : End F V) (a : F) :
    T.HasEigenvalue a ↔ T.charpoly.IsRoot a := T.hasEigenvalue_iff_isRoot_charpoly a

theorem diagonalization_from_distinct_roots [FiniteDimensional F V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (T : End F V)
    (a : ι → F) (ha : Function.Injective a) (hroot : ∀ i, T.charpoly.IsRoot (a i))
    (hd : Fintype.card ι = finrank F V) :
    ∃ b : Basis ι F V, LinearMap.toMatrix b b T = Matrix.diagonal a := by
  have he (i : ι) : T.HasEigenvalue (a i) := (eigenvalue_iff_characteristic_root T _).2 (hroot i)
  choose v hmem hne using fun i => (he i).exists_hasEigenvector
  have hi := distinct_eigenvectors_independent T a ha v fun i => ⟨hmem i, hne i⟩
  let b := Basis.mk hi (hi.span_eq_top_of_card_eq_finrank' hd).ge
  refine ⟨b, (diagonal_matrix_iff_eigenbasis_equations T b a).2 fun i => ?_⟩
  simpa only [b, Basis.coe_mk] using mem_eigenspace_iff.mp (hmem i)

end Apostol.Chapter04
