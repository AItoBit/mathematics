module
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.AbelRuffini
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Dummit and Foote, Abstract Algebra, Chapter 14 -/

@[expose] public section

namespace DummitFoote.Chapter14

open Polynomial Module
open scoped IntermediateField

section FixedFields

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- §14.1, automorphisms send an algebraic element to a root of its minimal polynomial. -/
theorem automorphism_minpoly_root (σ : E ≃ₐ[F] E) (x : E) :
    aeval (σ x) (minpoly F x) = 0 := by
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]

theorem fixed_field_membership (H : Subgroup (E ≃ₐ[F] E)) (x : E) :
    x ∈ IntermediateField.fixedField H ↔ ∀ σ : H, σ.val x = x :=
  Iff.rfl

theorem fixed_field_and_fixing_subgroup (K : IntermediateField F E)
    (H : Subgroup (E ≃ₐ[F] E)) :
    K ≤ IntermediateField.fixedField H ↔ H ≤ IntermediateField.fixingSubgroup K := by
  constructor
  · intro h g hg x
    exact h x.property ⟨g, hg⟩
  · intro h x hx g
    exact h g.property ⟨x, hx⟩

/-- Theorem 7, independence of distinct multiplicative characters. -/
theorem multiplicative_characters_independent (G L : Type*) [MulOneClass G] [Field L] :
    LinearIndependent L (fun χ : G →* L => (χ : G → L)) :=
  linearIndependent_monoidHom G L

theorem field_embeddings_independent (L : Type*) [Field L] [Algebra F L] :
    LinearIndependent L (fun σ : E →ₐ[F] L => (σ : E → L)) := by
  apply (linearIndependent_monoidHom E L).comp
  intro σ τ h
  exact AlgHom.ext (fun x => DFunLike.congr_fun h x)

/-- Theorem 9, the degree over the fixed field of a finite automorphism group. -/
theorem artin_fixed_field_degree (H : Subgroup (E ≃ₐ[F] E)) [Fintype H] :
    finrank (FixedPoints.subfield H E) E = Fintype.card H :=
  FixedPoints.finrank_eq_card H E

variable [FiniteDimensional F E]

theorem automorphism_card_le_degree : Nat.card (E ≃ₐ[F] E) ≤ finrank F E := by
  rw [Nat.card_eq_fintype_card]
  exact AlgEquiv.card_le

theorem finite_galois_characterizations :
    List.TFAE [IsGalois F E,
      IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[F] E)) = ⊥,
      Nat.card (E ≃ₐ[F] E) = finrank F E,
      ∃ p : F[X], p.Separable ∧ p.IsSplittingField F E] :=
  IsGalois.tfae

theorem galois_iff_separable_splitting_field :
    IsGalois F E ↔ ∃ p : F[X], p.Separable ∧ p.IsSplittingField F E :=
  (finite_galois_characterizations (F := F) (E := E)).out 1 4 rfl rfl

theorem galois_group_order [IsGalois F E] : Nat.card (E ≃ₐ[F] E) = finrank F E :=
  IsGalois.card_aut_eq_finrank F E

/-- §14.2, Theorem 14, the fundamental Galois correspondence. -/
noncomputable def galoisCorrespondence [IsGalois F E] :
    IntermediateField F E ≃o (Subgroup (E ≃ₐ[F] E))ᵒᵈ :=
  IsGalois.intermediateFieldEquivSubgroup

theorem fixing_subgroup_fixed_field (H : Subgroup (E ≃ₐ[F] E)) :
    (IntermediateField.fixedField H).fixingSubgroup = H :=
  IntermediateField.fixingSubgroup_fixedField H

theorem fixed_field_fixing_subgroup [IsGalois F E] (K : IntermediateField F E) :
    IntermediateField.fixedField K.fixingSubgroup = K :=
  IsGalois.fixedField_fixingSubgroup K

theorem base_field_is_fixed [IsGalois F E] (x : E) :
    x ∈ Set.range (algebraMap F E) ↔ ∀ σ : E ≃ₐ[F] E, σ x = x :=
  IsGalois.mem_range_algebraMap_iff_fixed x

theorem fixed_field_degree (H : Subgroup (E ≃ₐ[F] E)) :
    finrank (IntermediateField.fixedField H) E = Nat.card H :=
  IntermediateField.finrank_fixedField_eq_card H

omit [FiniteDimensional F E] in
theorem degree_index_fixing_subgroup [IsGalois F E] (K : IntermediateField F E) :
    finrank F K = K.fixingSubgroup.index :=
  IntermediateField.finrank_eq_fixingSubgroup_index E K

theorem fixing_subgroup_order [IsGalois F E] (K : IntermediateField F E) :
    Nat.card K.fixingSubgroup = finrank K E :=
  IsGalois.card_fixingSubgroup_eq_finrank K

noncomputable def normalSubgroupQuotient [IsGalois F E]
    (H : Subgroup (E ≃ₐ[F] E)) [H.Normal] :
    (E ≃ₐ[F] E) ⧸ H ≃* (IntermediateField.fixedField H ≃ₐ[F] IntermediateField.fixedField H) :=
  IsGalois.normalAutEquivQuotient H

def fixingSubgroupAsAutomorphisms (K : IntermediateField F E) :
    K.fixingSubgroup ≃* (E ≃ₐ[K] E) :=
  IntermediateField.fixingSubgroupEquiv K

theorem intermediate_galois_iff_normal [IsGalois F E] (K : IntermediateField F E) :
    IsGalois F K ↔ K.fixingSubgroup.Normal := by
  constructor
  · intro h
    let := h
    infer_instance
  · intro h
    let := h
    have hi : IsGalois F (IntermediateField.fixedField K.fixingSubgroup) := inferInstance
    rwa [fixed_field_fixing_subgroup] at hi

end FixedFields

section FiniteFields

/-- §14.3, the cardinality of the field of order p^n. -/
theorem galois_field_cardinality (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0) :
    Nat.card (GaloisField p n) = p ^ n :=
  GaloisField.card p n hn

theorem galois_field_degree (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0) :
    finrank (ZMod p) (GaloisField p n) = n :=
  GaloisField.finrank p hn

noncomputable def finiteFieldClassification {K : Type*} [Field K] [Finite K]
    (p n : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (h : Nat.card K = p ^ n) :
    K ≃ₐ[ZMod p] GaloisField p n :=
  GaloisField.algEquivGaloisField p n h

theorem finite_field_roots (K : Type*) [Field K] [Fintype K] :
    (X ^ Fintype.card K - X : K[X]).roots = Finset.univ.val :=
  FiniteField.roots_X_pow_card_sub_X K

noncomputable def finiteFrobenius (K L : Type*) [Field K] [Fintype K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Finite L] : L ≃ₐ[K] L :=
  FiniteField.frobeniusAlgEquivOfAlgebraic K L

theorem finite_frobenius_order (K L : Type*) [Field K] [Fintype K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Finite L] :
    orderOf (finiteFrobenius K L) = finrank K L :=
  FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L

theorem finite_extension_is_galois (F E : Type*) [Field F] [Field E] [Finite E]
    [Algebra F E] : IsGalois F E :=
  inferInstance

end FiniteFields

section Extensions

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Theorem 25, primitive elements in finite separable extensions. -/
theorem primitive_element [FiniteDimensional F E] [Algebra.IsSeparable F E] :
    ∃ x : E, F⟮x⟯ = ⊤ :=
  Field.exists_primitive_element F E

theorem primitive_element_iff_finite_intermediates [FiniteDimensional F E] :
    (∃ x : E, F⟮x⟯ = ⊤) ↔ Finite (IntermediateField F E) :=
  by
    rw [← Field.exists_primitive_element_iff_finite_intermediateField F E]
    exact ⟨fun h => ⟨inferInstance, h⟩, And.right⟩

/-- Proposition 21, restriction embeds the compositum group in the product. -/
theorem compositum_galois_group_injective (K L : IntermediateField F E)
    [Normal F K] [Normal F L] :
    Function.Injective (IntermediateField.restrictNormalHomSupProd K L) :=
  IntermediateField.restrictNormalHomSupProd_injective K L

theorem cyclotomic_group (n : ℕ) [NeZero n] (K : Type*) [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {n} ℚ K] :
    Nonempty ((K ≃ₐ[ℚ] K) ≃* (ZMod n)ˣ) :=
  ⟨IsCyclotomicExtension.autEquivPow K (cyclotomic.irreducible_rat (NeZero.pos n))⟩

/-- The faithful permutation representation on the roots gives a concrete Galois group action. -/
theorem galois_action_on_roots_faithful (p : F[X]) :
    let : Fact ((p.map (algebraMap F p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩
    Function.Injective (Polynomial.Gal.galActionHom p p.SplittingField) :=
  by
    let : Fact ((p.map (algebraMap F p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩
    exact Polynomial.Gal.galActionHom_injective p p.SplittingField

/-- The factorial bound on the splitting-field degree of a separable polynomial. -/
theorem separable_splitting_degree_bound (p : F[X]) (h : p.Separable) :
    finrank F p.SplittingField ≤ p.natDegree.factorial := by
  classical
  let : Fact ((p.map (algebraMap F p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩
  let := Fintype.ofFinite p.Gal
  let := (p.rootSet_finite p.SplittingField).fintype
  rw [← Polynomial.Gal.card_of_separable h, Nat.card_eq_fintype_card]
  calc
    Fintype.card p.Gal ≤ Fintype.card (Equiv.Perm (p.rootSet p.SplittingField)) :=
      Fintype.card_le_of_injective _ (galois_action_on_roots_faithful p)
    _ = (Fintype.card (p.rootSet p.SplittingField)).factorial := Fintype.card_perm
    _ ≤ p.natDegree.factorial :=
      Nat.factorial_le (by rw [← Nat.card_eq_fintype_card]; exact p.ncard_rootSet_le _)

theorem irreducible_roots_transitive (p : F[X]) (h : Irreducible p) :
    let : Fact ((p.map (algebraMap F p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩
    @MulAction.IsPretransitive p.Gal (p.rootSet p.SplittingField)
      (Polynomial.Gal.smul p p.SplittingField) := by
  let : Fact ((p.map (algebraMap F p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩
  exact Polynomial.Gal.galAction_isPretransitive p p.SplittingField h

theorem complex_polynomial_splits (p : ℂ[X]) : p.Splits :=
  IsAlgClosed.splits p

/-- Propositions 36–37, cyclic extensions with the necessary roots of unity. -/
theorem cyclic_extension_iff_radical_generator [FiniteDimensional F E]
    (h : (primitiveRoots (finrank F E) F).Nonempty) :
    (IsGalois F E ∧ IsCyclic (E ≃ₐ[F] E)) ↔
      ∃ x : E, x ^ finrank F E ∈ Set.range (algebraMap F E) ∧ F⟮x⟯ = ⊤ :=
  (isCyclic_tfae F E h).out 1 3 rfl rfl

/-- §14.7, the Galois groups of binomials are solvable. -/
theorem binomial_galois_group_solvable (n : ℕ) (a : F) :
    Group.IsSolvable (X ^ n - C a : F[X]).Gal :=
  gal_X_pow_sub_C_isSolvable n a

theorem radical_element_has_solvable_galois_group (x : E) (h : x ∈ solvableByRad F E) :
    Group.IsSolvable (minpoly F x).Gal :=
  isSolvable_gal_minpoly h

/-- The degree factorization through the maximal separable subextension. -/
theorem separable_inseparable_degree_product [FiniteDimensional F E] :
    Field.finSepDegree F E * Field.finInsepDegree F E = finrank F E :=
  Field.finSepDegree_mul_finInsepDegree F E

theorem transcendence_basis_exists :
    ∃ S : Set E, IsTranscendenceBasis F ((↑) : S → E) :=
  exists_isTranscendenceBasis F E

end Extensions

end DummitFoote.Chapter14
