module
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

/-! # Dummit and Foote, Abstract Algebra, Chapter 17 -/

@[expose] public section

namespace DummitFoote.Chapter17

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe u

section DerivedFunctors

variable {R : Type u} [Ring R]

noncomputable def cohomologyMap {A B : CochainComplex (ModuleCat R) ℕ} (f : A ⟶ B)
    (n : ℕ) : A.homology n ⟶ B.homology n :=
  (HomologicalComplex.homologyFunctor _ _ n).map f

theorem cohomology_exact {S : ShortComplex (CochainComplex (ModuleCat R) ℕ)}
    (hS : S.ShortExact) (n : ℕ) :
    (S.map (HomologicalComplex.homologyFunctor _ _ n)).Exact :=
  hS.homology_exact₂ n

theorem cohomology_exact_after_connecting
    {S : ShortComplex (CochainComplex (ModuleCat R) ℕ)} (hS : S.ShortExact) (n : ℕ) :
    (ShortComplex.mk _ _ (hS.δ_comp n (n + 1) rfl)).Exact :=
  hS.homology_exact₁ n (n + 1) rfl

theorem cohomology_exact_before_connecting
    {S : ShortComplex (CochainComplex (ModuleCat R) ℕ)} (hS : S.ShortExact) (n : ℕ) :
    (ShortComplex.mk _ _ (hS.comp_δ n (n + 1) rfl)).Exact :=
  hS.homology_exact₃ n (n + 1) rfl

noncomputable def cohomologyConnecting
    {S : ShortComplex (CochainComplex (ModuleCat R) ℕ)} (hS : S.ShortExact) (n : ℕ) :
    S.X₃.homology n ⟶ S.X₁.homology (n + 1) :=
  hS.δ n (n + 1) rfl

/-- §17.1, Proposition 3. -/
noncomputable def extZeroEquivHom (A B : ModuleCat.{u} R) :
    Ext A B 0 ≃+ (A ⟶ B) :=
  Ext.addEquiv₀

theorem higher_ext_projective (A B : ModuleCat.{u} R) [Projective A] (n : ℕ) :
    Subsingleton (Ext A B (n + 1)) :=
  Ext.subsingleton_of_projective A B n

noncomputable def extensionClass (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact) :
    Ext S.X₃ S.X₁ 1 :=
  hS.extClass

theorem ext_covariant_exact (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    (A : ModuleCat.{u} R) (n : ℕ) : (Ext.covariantSequence A hS n (n + 1) rfl).Exact :=
  Ext.covariantSequence_exact A hS n (n + 1) rfl

theorem ext_contravariant_exact (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    (A : ModuleCat.{u} R) (n : ℕ) : (Ext.contravariantSequence hS A n (1 + n) rfl).Exact :=
  Ext.contravariantSequence_exact hS A n (1 + n) rfl

theorem projective_resolution_lift {A B : ModuleCat.{u} R} (f : A ⟶ B)
    (P : ProjectiveResolution A) (Q : ProjectiveResolution B) :
    ∃ g : P.complex ⟶ Q.complex, g ≫ Q.π = P.π ≫ (ChainComplex.single₀ _).map f :=
  ⟨ProjectiveResolution.lift f P Q, ProjectiveResolution.lift_commutes f P Q⟩

end DerivedFunctors

section Tor

variable {R : Type u} [CommRing R]

open MonoidalCategory in
noncomputable def torZeroTensor (A B : ModuleCat.{u} R) :
    (((Tor (ModuleCat.{u} R) 0).obj A).obj B) ≅ A ⊗ B :=
  (Functor.leftDerivedZeroIsoSelf ((tensoringLeft (ModuleCat.{u} R)).obj A)).app B

theorem higher_tor_projective (A B : ModuleCat.{u} R) [Projective B] (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj A).obj B) :=
  isZero_Tor_succ_of_projective _ A B n

theorem higher_tor_projective_first (A B : ModuleCat.{u} R) [Projective A] (n : ℕ) :
    IsZero (((Tor' (ModuleCat.{u} R) (n + 1)).obj A).obj B) :=
  isZero_Tor'_succ_of_projective _ A B n

end Tor

section GroupCohomology

open groupCohomology

variable {k G : Type u} [CommRing k] [Group G]

noncomputable def cohomologyOfGroupAsExt (A : Rep k G) (n : ℕ) :
    groupCohomology A n ≅
      ((_root_.Ext k (Rep k G) n).obj (Opposite.op (Rep.trivial k G k))).obj A :=
  groupCohomologyIsoExt A n

noncomputable def cohomologyOfGroupFromResolution (A : Rep k G) (n : ℕ)
    (P : ProjectiveResolution (Rep.trivial k G k)) :
    groupCohomology A n ≅ (P.complex.linearYonedaObj k A).homology n :=
  groupCohomologyIso A n P

noncomputable def groupCohomologyZero (A : Rep k G) :
    H0 A ≅ ModuleCat.of k A.ρ.invariants :=
  H0Iso A

theorem group_cohomology_long_exact {X : ShortComplex (Rep k G)} (hX : X.ShortExact)
    (n : ℕ) :
    (mapShortComplex₁ hX (rfl : n + 1 = n + 1)).Exact ∧
      (mapShortComplex₂ X n).Exact ∧
      (mapShortComplex₃ hX (rfl : n + 1 = n + 1)).Exact :=
  ⟨mapShortComplex₁_exact hX rfl, mapShortComplex₂_exact hX n, mapShortComplex₃_exact hX rfl⟩

theorem group_dimension_shifting {X : ShortComplex (Rep k G)} (hX : X.ShortExact)
    (n : ℕ) (h : IsZero (groupCohomology X.X₂ n))
    (hs : IsZero (groupCohomology X.X₂ (n + 1))) :
    IsIso (δ hX n (n + 1) rfl) :=
  isIso_δ_of_isZero hX n h hs

/-- §17.2, Proposition 23. -/
noncomputable def shapiro (S : Subgroup G) (A : Rep k S) (n : ℕ) :
    groupCohomology (Rep.coind S.subtype A) n ≅ groupCohomology A n :=
  coindIso A n

theorem first_cohomology_class_zero_iff (A : Rep k G) (x : cocycles₁ A) :
    H1π A x = 0 ↔ ⇑x ∈ coboundaries₁ A :=
  H1π_eq_zero_iff x

/-- §17.3, Proposition 30. -/
noncomputable def firstCohomologyTrivialAction (A : Rep k G) [A.IsTrivial] :
    H1 A ≅ ModuleCat.of k (Additive G →+ A) :=
  H1IsoOfIsTrivial A

theorem second_cohomology_class_zero_iff (A : Rep k G) (x : cocycles₂ A) :
    H2π A x = 0 ↔ ⇑x ∈ coboundaries₂ A :=
  H2π_eq_zero_iff x

end GroupCohomology

section Hilbert90

open groupCohomology

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

theorem hilbert90_first_cohomology :
    Subsingleton (H1 (Rep.ofAlgebraAutOnUnits K L)) := by
  let := groupCohomology.H1ofAutOnUnitsUnique (K := K) (L := L)
  infer_instance

theorem cyclic_hilbert90 [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] {g : L ≃ₐ[K] L}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) {x : L} (hx : Algebra.norm K x = 1) :
    ∃ y : Lˣ, (y : L) / g y = x :=
  groupCohomology.exists_div_of_norm_eq_one hg hx

end Hilbert90

section FiniteCyclic

open Rep Rep.FiniteCyclicGroup

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
variable (A : Rep k G) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)

noncomputable def finiteCyclicCohomologyEven (n : ℕ) [NeZero n] (hn : Even n) :
    groupCohomology A n ≅ (normHomCompSub A g).homology :=
  groupCohomologyIsoEven A g hg n hn

noncomputable def finiteCyclicCohomologyOdd (n : ℕ) (hn : Odd n) :
    groupCohomology A n ≅ (subCompNormHom A g).homology :=
  groupCohomologyIsoOdd A g hg n hn

end FiniteCyclic

section GroupExtensions

variable {N E G : Type*} [Group N] [Group E] [Group G]

theorem section_multiplication_defect {S : GroupExtension N E G} (s : S.Section) (x y : G) :
    ∃ a : N, s (x * y) = S.inl a * s x * s y :=
  s.exists_mul_eq_inl_mul_mul x y

noncomputable def splitExtensionSemidirect {S : GroupExtension N E G} (s : S.Splitting) :
    SemidirectProduct N G s.conjAct ≃* E :=
  s.semidirectProductMulEquiv

/-- §17.4, existence of a complement to a normal Hall subgroup. -/
theorem schur_zassenhaus [Finite G] (N : Subgroup G) [N.Normal]
    (h : Nat.Coprime (Nat.card N) N.index) : ∃ H : Subgroup G, N.IsComplement' H :=
  Subgroup.exists_right_complement'_of_coprime h

end GroupExtensions

end DummitFoote.Chapter17
