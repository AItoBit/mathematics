module
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.FiniteIndex
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SchurZassenhaus

/-! # Dummit and Foote, Abstract Algebra, Chapter 19 -/

@[expose] public section

namespace DummitFoote.Chapter19

open CategoryTheory

universe u

section Examples

theorem dihedral_order_eight : Nat.card (DihedralGroup 4) = 8 := by
  rw [DihedralGroup.nat_card]

theorem quaternion_order_eight : Nat.card (QuaternionGroup 2) = 8 := by
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]

theorem dihedral_eight_noncommutative : ¬ IsMulCommutative (DihedralGroup 4) :=
  DihedralGroup.not_commutative (by decide) (by decide)

theorem odd_dihedral_class_count (n : ℕ) (h : Odd n) :
    Nat.card (ConjClasses (DihedralGroup n)) = (n + 3) / 2 := by
  exact DihedralGroup.card_conjClasses_odd h

variable (k : Type u) [Field k] (G : Type u) [Group G]

/-- A degree-one character from a scalar homomorphism. -/
noncomputable def scalarRepresentation (χ : G →* kˣ) : Representation k G k where
  toFun g := (χ g : k) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_comm]

theorem scalar_representation_character (χ : G →* kˣ) (g : G) :
    (scalarRepresentation k G χ).character g = (χ g : k) := by
  simp [Representation.character, scalarRepresentation, LinearMap.trace_id]

end Examples

section Solvability

variable {G : Type u} [Group G] [Finite G]

/-- The prime-power case of the order criterion in §19.2. -/
theorem prime_power_order_solvable {p a : ℕ} (hp : p.Prime)
    (h : Nat.card G = p ^ a) : Group.IsSolvable G := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let : Group.IsNilpotent G := (IsPGroup.of_card h).isNilpotent
  infer_instance

omit [Finite G] in
theorem solvable_of_normal_subgroup_and_quotient (N : Subgroup G) [N.Normal]
    [Group.IsSolvable N] [Group.IsSolvable (G ⧸ N)] : Group.IsSolvable G :=
  Group.isSolvable_of_subgroup_quotient N

theorem solvable_of_prime_power_factors (N : Subgroup G) [N.Normal]
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hN : Nat.card N = p ^ a) (hQ : Nat.card (G ⧸ N) = q ^ b) :
    Group.IsSolvable G := by
  let : Group.IsSolvable N := prime_power_order_solvable hp hN
  let : Group.IsSolvable (G ⧸ N) := prime_power_order_solvable hq hQ
  exact solvable_of_normal_subgroup_and_quotient N

theorem normal_sylow_has_complement {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    [(P : Subgroup G).Normal] : ∃ K : Subgroup G, (P : Subgroup G).IsComplement' K :=
  Subgroup.exists_right_complement'_of_coprime P.card_coprime_index

theorem character_value_integral {k : Type u} [Field k] (V : FDRep k G) (g : G) :
    IsIntegral ℤ (V.character g) :=
  FDRep.isIntegral_character V g

end Solvability

theorem algebraic_integer_add_mul {k : Type u} [Field k] {x y : k}
    (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) :
    IsIntegral ℤ (x + y) ∧ IsIntegral ℤ (x * y) :=
  ⟨hx.add hy, hx.mul hy⟩

section Induction

variable {k G H J : Type u} [Field k] [Group G] [Group H] [Group J]

/-- Frobenius reciprocity in its equivariant Hom-space formulation. -/
noncomputable def frobeniusReciprocity (f : H →* G) (A : Rep k H) (B : Rep k G) :
    (Rep.ind f A ⟶ B) ≃ₗ[k] (A ⟶ Rep.res f B) :=
  Rep.indResHomEquiv f A B

theorem frobenius_reciprocity_dimension (f : H →* G) (A : Rep k H) (B : Rep k G) :
    Module.finrank k (Rep.ind f A ⟶ B) = Module.finrank k (A ⟶ Rep.res f B) :=
  (frobeniusReciprocity f A B).finrank_eq

noncomputable def inductionRestrictionAdjunction (f : H →* G) :
    Rep.indFunctor k f ⊣ Rep.resFunctor f :=
  Rep.indResAdjunction k f

noncomputable def inductionTransitivity (f : J →* H) (g : H →* G) :
    Rep.indFunctor k f ⋙ Rep.indFunctor k g ≅ Rep.indFunctor k (g.comp f) :=
  ((Rep.indResAdjunction k f).comp (Rep.indResAdjunction k g)).leftAdjointUniq
    (Rep.indResAdjunction k (g.comp f))

noncomputable def inductionCoinduction (S : Subgroup G) [S.FiniteIndex] (A : Rep k S) :
    Rep.ind S.subtype A ≅ Rep.coind S.subtype A := by
  classical
  exact Rep.indCoindIso A

noncomputable def restrictionInductionAdjunction (S : Subgroup G) [S.FiniteIndex] :
    Rep.resFunctor S.subtype ⊣ Rep.indFunctor k S.subtype := by
  classical
  exact Rep.resIndAdjunction k S

end Induction

section CharacterFormula

open scoped Classical

variable {k G : Type u} [Field k] [Group G] [Fintype G] (S : Subgroup G)

/-- The full-group averaging expression for induction of a class function.
The summand is the extension by zero evaluated at a conjugate. -/
noncomputable def inductionAverage (χ : S → k) (g : G) : k :=
  (Nat.card S : k)⁻¹ * ∑ x : G,
    if h : x⁻¹ * g * x ∈ S then χ ⟨x⁻¹ * g * x, h⟩ else 0

theorem induction_average_additive (χ ψ : S → k) (g : G) :
    inductionAverage S (χ + ψ) g = inductionAverage S χ g + inductionAverage S ψ g := by
  classical
  unfold inductionAverage
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp_all

theorem induction_average_vanishes_off_conjugates (χ : S → k) (g : G)
    (h : ∀ x : G, x⁻¹ * g * x ∉ S) : inductionAverage S χ g = 0 := by
  classical
  simp [inductionAverage, h]

theorem induction_average_at_identity (χ : S → k) :
    inductionAverage S χ 1 = (Nat.card S : k)⁻¹ * (Fintype.card G : k) * χ 1 := by
  classical
  have h (x : G) :
      (if hx : x⁻¹ * (1 : G) * x ∈ S then χ ⟨x⁻¹ * 1 * x, hx⟩ else 0) = χ 1 := by
    have hx : x⁻¹ * (1 : G) * x ∈ S := by simp
    rw [dite_eq_left hx]
    congr 1
    apply Subtype.ext
    simp
  simp_rw [inductionAverage, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end CharacterFormula

end DummitFoote.Chapter19
