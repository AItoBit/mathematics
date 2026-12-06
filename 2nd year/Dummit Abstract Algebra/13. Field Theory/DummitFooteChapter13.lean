module
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Dummit and Foote, Abstract Algebra, Chapter 13 -/

@[expose] public section

namespace DummitFoote.Chapter13

open Polynomial Module
open scoped IntermediateField

section Simple

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- §13.1, Proposition 1. -/
theorem characteristic_zero_or_prime : ringChar F = 0 ∨ (ringChar F).Prime :=
  (CharP.char_is_prime_or_zero F (ringChar F)).symm

omit [Algebra F E] in
theorem field_hom_injective (f : F →+* E) : Function.Injective f :=
  f.injective

/-- Theorem 3, the distinguished root in the quotient by an irreducible polynomial. -/
theorem adjoined_root (p : F[X]) [Fact (Irreducible p)] :
    aeval (AdjoinRoot.root p) p = 0 :=
  by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]

/-- Theorem 6, a root determines an embedding of the simple extension. -/
noncomputable def rootEmbedding (p : F[X]) [Fact (Irreducible p)] (x : E) (hx : aeval x p = 0) :
    AdjoinRoot p →ₐ[F] E :=
  AdjoinRoot.liftAlgHom p (Algebra.ofId F E) x hx

theorem root_embedding_apply (p : F[X]) [Fact (Irreducible p)] (x : E)
    (hx : aeval x p = 0) : rootEmbedding p x hx (AdjoinRoot.root p) = x :=
  AdjoinRoot.liftAlgHom_root p (Algebra.ofId F E) x hx

theorem root_embedding_unique (p : F[X]) [Fact (Irreducible p)] (x : E)
    (hx : aeval x p = 0) (g : AdjoinRoot p →ₐ[F] E) (hg : g (AdjoinRoot.root p) = x) :
    g = rootEmbedding p x hx := by
  ext
  exact hg.trans (root_embedding_apply p x hx).symm

noncomputable def adjoinedRootPowerBasis (p : F[X]) (hp : p ≠ 0) :
    PowerBasis F (AdjoinRoot p) :=
  AdjoinRoot.powerBasis hp

theorem adjoined_root_degree (p : F[X]) (hp : p ≠ 0) :
    finrank F (AdjoinRoot p) = p.natDegree :=
  (adjoinedRootPowerBasis p hp).finrank

/-- §13.2, Proposition 9. -/
theorem minimal_polynomial_characterization (x : E) {p : F[X]} (hm : p.Monic)
    (hr : aeval x p = 0) (hi : Irreducible p) :
    p = minpoly F x :=
  minpoly.eq_of_irreducible_of_monic hi hr hm

theorem minimal_polynomial_dvd (x : E) {p : F[X]} (h : aeval x p = 0) :
    minpoly F x ∣ p :=
  minpoly.dvd F x h

theorem minimal_polynomial_tower {L : Type*} [Field L] [Algebra F L]
    [Algebra E L] [IsScalarTower F E L] (x : L) :
    minpoly E x ∣ (minpoly F x).map (algebraMap F E) :=
  minpoly.dvd_map_of_isScalarTower F E x

noncomputable def quotientEquivSimpleExtension (x : E) (hx : IsIntegral F x) :
    AdjoinRoot (minpoly F x) ≃ₐ[F] F⟮x⟯ :=
  IntermediateField.adjoinRootEquivAdjoin F hx

theorem simple_degree (x : E) (hx : IsIntegral F x) :
    finrank F F⟮x⟯ = (minpoly F x).natDegree :=
  IntermediateField.adjoin.finrank hx

theorem simple_finite_iff_integral (x : E) : FiniteDimensional F F⟮x⟯ ↔ IsIntegral F x := by
  constructor
  · intro h
    let := h
    have hx : IsIntegral F (⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ : F⟮x⟯) :=
      Algebra.IsIntegral.isIntegral _
    exact hx.map (F⟮x⟯).val
  · exact IntermediateField.adjoin.finiteDimensional

theorem finite_extension_algebraic [FiniteDimensional F E] : Algebra.IsAlgebraic F E :=
  inferInstance

/-- Theorem 17, finite algebraic generating sets produce finite extensions. -/
theorem finite_adjoin_of_integral (S : Set E) [Finite S] (h : ∀ x ∈ S, IsIntegral F x) :
    FiniteDimensional F (IntermediateField.adjoin F S) :=
  IntermediateField.finiteDimensional_adjoin h

theorem adjoin_union (S T : Set E) :
    IntermediateField.adjoin F (S ∪ T) = IntermediateField.adjoin F S ⊔ IntermediateField.adjoin F T :=
  IntermediateField.adjoin_union F

theorem compositum_degree_bound (K L : IntermediateField F E)
    [FiniteDimensional F K] [FiniteDimensional F L] :
    finrank F (K ⊔ L : IntermediateField F E) ≤ finrank F K * finrank F L :=
  IntermediateField.finrank_sup_le K L

/-- Corollary 22, coprime finite extension degrees multiply in the compositum. -/
theorem compositum_degree_of_coprime (K L : IntermediateField F E)
    [FiniteDimensional F K] [FiniteDimensional F L]
    (h : (finrank F K).Coprime (finrank F L)) :
    finrank F (K ⊔ L : IntermediateField F E) = finrank F K * finrank F L := by
  apply le_antisymm (compositum_degree_bound K L)
  exact Nat.le_of_dvd Module.finrank_pos (h.mul_dvd_of_dvd_of_dvd
    (IntermediateField.finrank_dvd_of_le_right le_sup_left)
    (IntermediateField.finrank_dvd_of_le_right le_sup_right))

/-- Corollary 19, elements algebraic over the base form an intermediate field. -/
theorem algebraic_elements_membership (x : E) :
    x ∈ algebraicClosure F E ↔ IsAlgebraic F x :=
  mem_algebraicClosure_iff

end Simple

section Towers

variable (F K L : Type*) [Field F] [Field K] [Field L]
variable [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]

theorem tower_degree : finrank F K * finrank K L = finrank F L :=
  Module.finrank_mul_finrank F K L

theorem algebraic_tower [Algebra.IsAlgebraic F K] [Algebra.IsAlgebraic K L] :
    Algebra.IsAlgebraic F L :=
  Algebra.IsAlgebraic.trans F K L

end Towers

section Splitting

variable {F E L : Type*} [Field F] [Field E] [Field L] [Algebra F E] [Algebra F L]

/-- §13.4, Theorem 25, existence of a splitting field. -/
theorem splitting_field_splits (p : F[X]) :
    (p.map (algebraMap F p.SplittingField)).Splits :=
  Polynomial.SplittingField.splits p

theorem splitting_field_finite (p : F[X]) : FiniteDimensional F p.SplittingField :=
  inferInstance

/-- Corollary 28, the isomorphism fixes the base field. -/
noncomputable def splittingFieldUniqueness (p : F[X])
    [IsSplittingField F E p] [IsSplittingField F L p] : E ≃ₐ[F] L :=
  (IsSplittingField.algEquiv E p).trans (IsSplittingField.algEquiv L p).symm

universe u in
theorem algebraic_closure_exists (F : Type u) [Field F] :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra F E), IsAlgClosure F E :=
  ⟨AlgebraicClosure F, inferInstance, inferInstance, inferInstance⟩

theorem algebraic_closure_is_closed [IsAlgClosure F E] : IsAlgClosed E :=
  IsAlgClosure.isAlgClosed F

theorem complex_is_algebraically_closed : IsAlgClosed ℂ :=
  inferInstance

end Splitting

section Separability

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem multiple_root_iff_derivative {p : F[X]} (hp : p ≠ 0) (x : F) :
    1 < p.rootMultiplicity x ↔ p.IsRoot x ∧ p.derivative.IsRoot x :=
  one_lt_rootMultiplicity_iff_isRoot hp

/-- §13.5, the derivative criterion for an irreducible polynomial. -/
theorem irreducible_separable_iff_derivative {p : F[X]} (hp : Irreducible p) :
    p.Separable ↔ p.derivative ≠ 0 :=
  separable_iff_derivative_ne_zero hp

theorem irreducible_separable_char_zero [CharZero F] {p : F[X]} (hp : Irreducible p) :
    p.Separable :=
  hp.separable

theorem frobenius_add (p : ℕ) [Fact p.Prime] [CharP F p] (a b : F) :
    (a + b) ^ p = a ^ p + b ^ p :=
  add_pow_char a b p

theorem frobenius_mul (p : ℕ) (a b : F) : (a * b) ^ p = a ^ p * b ^ p :=
  mul_pow a b p

theorem finite_frobenius_surjective [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    Function.Surjective fun x : F => x ^ p :=
  Finite.surjective_of_injective (frobenius F p).injective

theorem irreducible_separable_perfect [PerfectField F] {p : F[X]} (hp : Irreducible p) :
    p.Separable :=
  PerfectField.separable_of_irreducible hp

theorem irreducible_separable_finite [Finite F] {p : F[X]} (hp : Irreducible p) :
    p.Separable :=
  irreducible_separable_perfect hp

theorem irreducible_inseparable_decomposition (p : ℕ) [Fact p.Prime] [CharP F p]
    {f : F[X]} (hf : Irreducible f) :
    ∃ k : ℕ, ∃ g : F[X], g.Separable ∧ expand F (p ^ k) g = f :=
  exists_separable_of_irreducible p hf (Fact.out : p.Prime).ne_zero

theorem inseparable_decomposition_irreducible_factor (p : ℕ) [Fact p.Prime] [CharP F p]
    {f : F[X]} (hf : Irreducible f) :
    ∃ k : ℕ, ∃ g : F[X], Irreducible g ∧ g.Separable ∧ expand F (p ^ k) g = f := by
  obtain ⟨k, g, hsep, heq⟩ := irreducible_inseparable_decomposition p hf
  exact ⟨k, g, of_irreducible_expand_pow (Fact.out : p.Prime).ne_zero (heq.symm ▸ hf),
    hsep, heq⟩

theorem finite_extension_perfect_separable [PerfectField F] [FiniteDimensional F E] :
    Algebra.IsSeparable F E :=
  inferInstance

end Separability

section Cyclotomic

theorem cyclotomic_monic_natDegree (n : ℕ) :
    (cyclotomic n ℤ).Monic ∧ (cyclotomic n ℤ).natDegree = n.totient :=
  ⟨cyclotomic.monic n ℤ, natDegree_cyclotomic n ℤ⟩

theorem cyclotomic_irreducible_rat (n : ℕ) (hn : 0 < n) :
    Irreducible (cyclotomic n ℚ) :=
  cyclotomic.irreducible_rat hn

theorem cyclotomic_degree (n : ℕ) [NeZero n] (E : Type*) [Field E] [Algebra ℚ E]
    [IsCyclotomicExtension {n} ℚ E] : finrank ℚ E = n.totient :=
  by
    exact IsCyclotomicExtension.finrank E (cyclotomic.irreducible_rat (NeZero.pos n))

end Cyclotomic

end DummitFoote.Chapter13
