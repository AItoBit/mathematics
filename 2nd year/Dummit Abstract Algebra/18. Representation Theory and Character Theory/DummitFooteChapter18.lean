module
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.FinGroupCharZero
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-! # Dummit and Foote, Abstract Algebra, Chapter 18 -/

@[expose] public section

namespace DummitFoote.Chapter18

open CategoryTheory
open scoped MonoidAlgebra

universe u v

section Maschke

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  [NeZero (Nat.card G : k)]

/-- §18.1, Maschke's theorem in the group-algebra module formulation. -/
theorem invariant_complement {V : Type v} [AddCommGroup V] [Module k[G] V]
    (U : Submodule k[G] V) : ∃ W : Submodule k[G] V, IsCompl U W :=
  MonoidAlgebra.Submodule.exists_isCompl U

theorem complete_reducibility (V : Type v) [AddCommGroup V] [Module k[G] V] :
    IsSemisimpleModule k[G] V :=
  inferInstance

theorem group_algebra_semisimple : IsSemisimpleRing k[G] :=
  inferInstance

theorem equivariant_injection_splits {V W : Type v} [AddCommGroup V] [Module k[G] V]
    [AddCommGroup W] [Module k[G] W] (f : V →ₗ[k[G]] W) (h : Function.Injective f) :
    ∃ g : W →ₗ[k[G]] V, g.comp f = LinearMap.id :=
  MonoidAlgebra.exists_leftInverse_of_injective f ((LinearMap.ker_eq_bot).mpr h)

theorem representation_injective (V : Rep k G) : Injective V :=
  inferInstance

end Maschke

section Wedderburn

/-- §18.2, existence of the Artin–Wedderburn decomposition. -/
theorem wedderburn_decomposition (R : Type u) [Ring R] [IsSemisimpleRing R] :
    ∃ (n : ℕ) (D : Fin n → Type u) (d : Fin n → ℕ) (_ : ∀ i, DivisionRing (D i)),
      (∀ i, NeZero (d i)) ∧ Nonempty (R ≃+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i)) :=
  IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing R

theorem semisimple_iff_matrix_product (R : Type u) [Ring R] :
    IsSemisimpleRing R ↔
      ∃ (n : ℕ) (D : Fin n → Type u) (d : Fin n → ℕ) (_ : ∀ i, DivisionRing (D i)),
        Nonempty (R ≃+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i)) :=
  isSemisimpleRing_iff_pi_matrix_divisionRing

variable (k : Type u) [Field k] [IsAlgClosed k]

theorem simple_alg_matrix (R : Type v) [Ring R] [Algebra k R] [IsSimpleRing R]
    [FiniteDimensional k R] :
    ∃ (n : ℕ) (_ : NeZero n), Nonempty (R ≃ₐ[k] Matrix (Fin n) (Fin n) k) :=
  IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed k R

theorem group_algebra_matrix_blocks (G : Type u) [Group G] [Fintype G]
    [NeZero (Nat.card G : k)] :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (k[G] ≃ₐ[k] ∀ i, Matrix (Fin (d i)) (Fin (d i)) k) :=
  IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k k[G]

omit [IsAlgClosed k] in
theorem matrix_block_sizes_square_sum (G : Type u) [Group G] [Fintype G]
    {n : ℕ} {d : Fin n → ℕ}
    (e : k[G] ≃ₐ[k] ∀ i, Matrix (Fin (d i)) (Fin (d i)) k) :
    (∑ i, d i ^ 2) = Fintype.card G := by
  have h := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_pi_fintype] at h
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G k)] at h
  simpa [Module.finrank_matrix, pow_two] using h.symm

end Wedderburn

section Characters

open scoped Classical

variable {k : Type u} [Field k] {G : Type u} [Group G]

theorem character_at_identity (V : FDRep k G) :
    V.character 1 = Module.finrank k V :=
  FDRep.char_one V

theorem character_conjugation (V : FDRep k G) (g h : G) :
    V.character (h * g * h⁻¹) = V.character g :=
  FDRep.char_conj V g h

theorem character_iso_invariant {V W : FDRep k G} (e : V ≅ W) :
    V.character = W.character :=
  FDRep.char_iso e

open MonoidalCategory in
theorem character_tensor (V W : FDRep k G) :
    (V ⊗ W).character = V.character * W.character :=
  FDRep.char_tensor V W

theorem character_integral [Finite G] (V : FDRep k G) (g : G) :
    IsIntegral ℤ (V.character g) :=
  FDRep.isIntegral_character V g

open Representation in
theorem character_dual (V : FDRep k G) (g : G) :
    (FDRep.of (dual V.ρ)).character g = V.character g⁻¹ :=
  FDRep.char_dual V g

theorem schur_dimension [IsAlgClosed k] (V W : FDRep k G) [Simple V] [Simple W] :
    Module.finrank k (V ⟶ W) = if Nonempty (V ≅ W) then 1 else 0 :=
  FDRep.finrank_hom_simple_simple V W

theorem scalar_product_character [Fintype G] [Invertible (Nat.card G : k)] (V W : FDRep k G) :
    (Nat.card G : k)⁻¹ * ∑ g : G, W.character g * V.character g⁻¹ =
      Module.finrank k (V ⟶ W) :=
  FDRep.scalar_product_char_eq_finrank_equivariant V W

theorem average_character [Fintype G] [Invertible (Nat.card G : k)] (V : FDRep k G) :
    (Nat.card G : k)⁻¹ * ∑ g : G, V.character g =
      Module.finrank k (Representation.invariants V.ρ) :=
  FDRep.average_char_eq_finrank_invariants V

/-- §18.3, the first orthogonality relation. -/
theorem character_row_orthogonality [IsAlgClosed k] [Fintype G] [Invertible (Nat.card G : k)]
    (V W : FDRep k G) [Simple V] [Simple W] :
    (Nat.card G : k)⁻¹ * ∑ g : G, V.character g * W.character g⁻¹ =
      if Nonempty (V ≅ W) then (1 : k) else 0 :=
  FDRep.char_orthonormal V W

theorem irreducible_character_determines_iso [IsAlgClosed k] [Fintype G]
    [Invertible (Nat.card G : k)] (V W : FDRep k G) [Simple V] [Simple W] :
    V.character = W.character ↔ Nonempty (V ≅ W) := by
  constructor
  · intro h
    by_contra hn
    have hVW := character_row_orthogonality V W
    rw [ite_eq_right hn, ← h] at hVW
    have hVV := character_row_orthogonality V V
    rw [ite_eq_left ⟨Iso.refl V⟩, hVW] at hVV
    exact zero_ne_one hVV
  · rintro ⟨e⟩
    exact character_iso_invariant e

theorem irreducible_iff_character_norm_one [IsAlgClosed k] [CharZero k] [Fintype G]
    (V : FDRep k G) :
    Simple V ↔ ∑ g : G, V.character g * V.character g⁻¹ = Nat.card G :=
  FDRep.simple_iff_char_is_norm_one V

open Representation in
theorem abelian_irreducible_degree_one {A : Type u} [CommGroup A] [IsAlgClosed k]
    {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k A V) [IsIrreducible ρ] : Module.finrank k V = 1 :=
  Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ

end Characters

end DummitFoote.Chapter18
