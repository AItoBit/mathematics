module
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.Lasker
public import Mathlib.AlgebraicGeometry.AffineScheme

/-! # Dummit and Foote, Abstract Algebra, Chapter 15 -/

@[expose] public section

namespace DummitFoote.Chapter15

open CategoryTheory AlgebraicGeometry

section Noetherian

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

theorem quotient_noetherian (I : Ideal R) : IsNoetherianRing (R ⧸ I) :=
  inferInstance

/-- §15.1, Theorem 3. -/
theorem hilbert_basis : IsNoetherianRing (Polynomial R) :=
  inferInstance

theorem finite_variable_basis (σ : Type*) [Finite σ] :
    IsNoetherianRing (MvPolynomial σ R) :=
  inferInstance

/-- §15.2, Proposition 14. -/
theorem radical_power_le (I : Ideal R) : ∃ n : ℕ, 0 < n ∧ I.radical ^ n ≤ I := by
  obtain ⟨n, hn⟩ := I.exists_radical_pow_le_of_fg I.radical.fg_of_isNoetherianRing
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  rw [pow_succ]
  exact (Ideal.mul_le_left).trans hn

theorem noetherian_iff_stabilizes (A : Type*) [CommRing A] :
    IsNoetherianRing A ↔
      ∀ f : ℕ →o Ideal A, ∃ n, ∀ m, n ≤ m → f n = f m :=
  isNoetherianRing_iff.trans monotone_stabilizes_iff_noetherian.symm

theorem noetherian_iff_finitely_generated_ideals (A : Type*) [CommRing A] :
    IsNoetherianRing A ↔ ∀ I : Ideal A, I.FG :=
  isNoetherianRing_iff_ideal_fg A

/-- §15.2, Theorem 21, primary decomposition specialized to ideals. -/
theorem minimal_primary_decomposition (I : Ideal R) :
    ∃ t : Finset (Ideal R), I.IsMinimalPrimaryDecomposition t :=
  Submodule.IsLasker.exists_isMinimalPrimaryDecomposition (Submodule.isLasker R R) I

omit [IsNoetherianRing R] in
theorem primary_radicals_eq_associated_primes (I : Ideal R) (t : Finset (Ideal R))
    (ht : I.IsMinimalPrimaryDecomposition t) :
    (fun J : Ideal R => J.radical) '' (t : Set (Ideal R)) = I.associatedPrimes := by
  simpa only [Submodule.colon_univ] using ht.image_radical_eq_associated_primes

end Noetherian

section Ideals

variable {R : Type*} [CommRing R]

theorem radical_membership (I : Ideal R) (x : R) :
    x ∈ I.radical ↔ ∃ n : ℕ, x ^ n ∈ I :=
  Ideal.mem_radical_iff

theorem prime_is_radical (P : Ideal R) (h : P.IsPrime) : P.radical = P :=
  h.radical

theorem primary_has_prime_radical (Q : Ideal R) (h : Q.IsPrimary) : Q.radical.IsPrime :=
  Ideal.isPrime_radical h

theorem maximal_radical_implies_primary (Q : Ideal R) (h : Q.radical.IsMaximal) :
    Q.IsPrimary :=
  Ideal.isPrimary_of_isMaximal_radical h

end Ideals

section AffineSets

open MvPolynomial

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]

/-- The coordinate ring of a set of rational points over its base field. -/
def coordinateRing (V : Set (σ → k)) := MvPolynomial σ k ⧸ vanishingIdeal k V

theorem zero_locus_of_equations (S : Set (MvPolynomial σ k)) (x : σ → K) :
    x ∈ zeroLocus K (Ideal.span S) ↔ ∀ p ∈ S, aeval x p = 0 := by
  rw [zeroLocus_span]
  rfl

theorem vanishing_ideal_antitone (V W : Set (σ → K)) (h : V ⊆ W) :
    vanishingIdeal k W ≤ vanishingIdeal k V :=
  vanishingIdeal_anti_mono h

/-- §15.3, Theorem 31, the maximal-ideal formulation over an algebraically closed field. -/
theorem weak_nullstellensatz [IsAlgClosed k] [Finite σ] (I : Ideal (MvPolynomial σ k)) :
    I.IsMaximal ↔ ∃ x : σ → k, I = vanishingIdeal k {x} :=
  isMaximal_iff_eq_vanishingIdeal_singleton

/-- §15.3, Theorem 32, also valid with points in an algebraically closed extension. -/
theorem strong_nullstellensatz [IsAlgClosed K] [Finite σ] (I : Ideal (MvPolynomial σ k)) :
    vanishingIdeal k (zeroLocus K I) = I.radical :=
  vanishingIdeal_zeroLocus_eq_radical I

theorem proper_ideal_has_common_zero [IsAlgClosed K] [Finite σ]
    (I : Ideal (MvPolynomial σ k)) (h : I ≠ ⊤) :
    (zeroLocus K I).Nonempty := by
  obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I h
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hJ
  refine ⟨x, mem_zeroLocus_iff.mpr fun p hp => ?_⟩
  exact (mem_vanishingIdeal_singleton_iff x p).mp (hx ▸ hIJ hp)

theorem radical_membership_iff_vanishes [IsAlgClosed K] [Finite σ]
    (I : Ideal (MvPolynomial σ k)) (p : MvPolynomial σ k) :
    p ∈ I.radical ↔ ∀ x ∈ zeroLocus K I, aeval x p = 0 := by
  rw [← strong_nullstellensatz (K := K) I]
  rfl

theorem equal_zero_loci_iff_equal_radicals [IsAlgClosed K] [Finite σ]
    (I J : Ideal (MvPolynomial σ k)) :
    zeroLocus K I = zeroLocus K J ↔ I.radical = J.radical := by
  constructor
  · intro h
    simpa only [strong_nullstellensatz] using congrArg (vanishingIdeal k) h
  · intro h
    have closure_eq (L : Ideal (MvPolynomial σ k)) :
        zeroLocus K L.radical = zeroLocus K L := by
      apply le_antisymm (zeroLocus_anti_mono Ideal.le_radical)
      rw [← strong_nullstellensatz (K := K) L]
      exact zeroLocus_vanishingIdeal_le _
    rw [← closure_eq I, ← closure_eq J, h]

/-- Radical ideals correspond contravariantly to affine algebraic sets. -/
noncomputable def radicalIdealAlgebraicSetCorrespondence [IsAlgClosed K] [Finite σ] :
    {I : Ideal (MvPolynomial σ k) // I.IsRadical} ≃o
      {V : Set (σ → K) // ∃ I : Ideal (MvPolynomial σ k), V = zeroLocus K I}ᵒᵈ where
  toFun I := ⟨zeroLocus K I.val, ⟨I.val, rfl⟩⟩
  invFun V := ⟨vanishingIdeal k V.val, by
    obtain ⟨I, hI⟩ := V.prop
    rw [hI, strong_nullstellensatz]
    exact I.radical_isRadical⟩
  left_inv I := Subtype.ext
    ((strong_nullstellensatz (K := K) I.val).trans I.prop.radical)
  right_inv V := by
    obtain ⟨I, hI⟩ := V.prop
    apply Subtype.ext
    change zeroLocus K (vanishingIdeal k V.val) = V.val
    rw [hI, strong_nullstellensatz]
    exact (equal_zero_loci_iff_equal_radicals I.radical I).mpr (Ideal.radical_idem I)
  map_rel_iff' {I J} := by
    change zeroLocus K J.val ⊆ zeroLocus K I.val ↔ I.val ≤ J.val
    constructor
    · intro h
      simpa only [strong_nullstellensatz, I.prop.radical, J.prop.radical] using
        vanishingIdeal_anti_mono (k := k) h
    · exact zeroLocus_anti_mono

end AffineSets

section IntegralExtensions

variable (k A : Type*) [Field k] [CommRing A] [Nontrivial A] [Algebra k A]
  [Algebra.FiniteType k A]

/-- §15.3, Theorem 30. -/
theorem noether_normalization :
    ∃ n, ∃ f : MvPolynomial (Fin n) k →ₐ[k] A, Function.Injective f ∧ f.IsIntegral :=
  exists_integral_inj_algHom_of_fg k A

theorem bounded_noether_normalization (n : ℕ) (I : Ideal (MvPolynomial (Fin n) k))
    (h : I ≠ ⊤) :
    ∃ s ≤ n, ∃ f : MvPolynomial (Fin s) k →ₐ[k] (MvPolynomial (Fin n) k ⧸ I),
      Function.Injective f ∧ f.IsIntegral :=
  exists_integral_inj_algHom_of_quotient I h

theorem finite_noether_normalization :
    ∃ n, ∃ f : MvPolynomial (Fin n) k →ₐ[k] A, Function.Injective f ∧ f.Finite :=
  exists_finite_inj_algHom_of_fg k A

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem integral_add_mul {x y : S} (hx : IsIntegral R x) (hy : IsIntegral R y) :
    IsIntegral R (x + y) ∧ IsIntegral R (x * y) :=
  ⟨hx.add hy, hx.mul hy⟩

theorem integral_tower (T : Type*) [CommRing T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] [Algebra.IsIntegral R S] [Algebra.IsIntegral S T] :
    Algebra.IsIntegral R T :=
  Algebra.IsIntegral.trans S

theorem integral_domain_is_field_iff [IsDomain S] [Algebra.IsIntegral R S]
    (h : Function.Injective (algebraMap R S)) : IsField R ↔ IsField S :=
  Algebra.IsIntegral.isField_iff_isField h

theorem integral_going_up [Algebra.IsIntegral R S] (P : Ideal R) [P.IsPrime]
    (I : Ideal S) (h : I.under R ≤ P) : ∃ Q ≥ I, Q.IsPrime ∧ Q.under R = P :=
  Ideal.exists_ideal_over_prime_of_isIntegral P I h

theorem integral_maximal_contraction [Algebra.IsIntegral R S] (Q : Ideal S) [Q.IsMaximal] :
    (Q.under R).IsMaximal :=
  inferInstance

end IntegralExtensions

section Localization

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- §15.4, the universal property of localization. -/
theorem localization_universal (M : Submonoid R) [Algebra R S] [IsLocalization M S]
    (f : R →+* T) (h : ∀ m : M, IsUnit (f m)) :
    ∃! g : S →+* T, g.comp (algebraMap R S) = f := by
  refine ⟨IsLocalization.lift h, IsLocalization.lift_comp h, ?_⟩
  intro g hg
  exact (IsLocalization.lift_unique (S := S) h fun r => DFunLike.congr_fun hg r).symm

noncomputable def localizationPrimeCorrespondence (M : Submonoid R)
    [Algebra R S] [IsLocalization M S] :
    {P : Ideal S // P.IsPrime} ≃o {P : Ideal R // P.IsPrime ∧ Disjoint (M : Set R) ↑P} :=
  IsLocalization.orderIsoOfPrime M S

theorem prime_localization_is_local (P : Ideal R) [P.IsPrime] :
    IsLocalRing (Localization.AtPrime P) :=
  inferInstance

theorem prime_localization_maximal_ideal (P : Ideal R) [P.IsPrime] :
    P.map (algebraMap R (Localization.AtPrime P)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime P) :=
  IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)

end Localization

section Spectrum

variable {R S : Type*} [CommRing R] [CommRing S]

theorem spectrum_vanishing_ideal (I : Ideal R) :
    PrimeSpectrum.vanishingIdeal (PrimeSpectrum.zeroLocus (I : Set R)) = I.radical :=
  PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical I

theorem spectrum_closed_point (x : PrimeSpectrum R) :
    IsClosed ({x} : Set (PrimeSpectrum R)) ↔ x.asIdeal.IsMaximal :=
  PrimeSpectrum.isClosed_singleton_iff_isMaximal x

theorem spectrum_comap_continuous (f : R →+* S) :
    Continuous (PrimeSpectrum.comap f) :=
  PrimeSpectrum.continuous_comap f

theorem spectrum_basic_open_mul (f g : R) :
    PrimeSpectrum.basicOpen (f * g) = PrimeSpectrum.basicOpen f ⊓ PrimeSpectrum.basicOpen g :=
  PrimeSpectrum.basicOpen_mul f g

theorem spectrum_basic_open_empty_iff (f : R) :
    PrimeSpectrum.basicOpen f = ⊥ ↔ IsNilpotent f :=
  PrimeSpectrum.basicOpen_eq_bot_iff f

theorem spectrum_basic_open_compact (f : R) :
    IsCompact (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) :=
  PrimeSpectrum.isCompact_basicOpen f

theorem spectrum_basic_open_cover (ι : Type*) (f : ι → R) :
    (⨆ i, PrimeSpectrum.basicOpen (f i)) = ⊤ ↔ Ideal.span (Set.range f) = ⊤ :=
  PrimeSpectrum.iSup_basicOpen_eq_top_iff

/-- §15.5, Proposition 57. -/
noncomputable def spectrumGlobalSections (A : CommRingCat) :
    Scheme.Γ.obj (Opposite.op (Spec A)) ≅ A :=
  Scheme.ΓSpecIso A

/-- §15.5, Proposition 58. -/
noncomputable def spectrumStalk (A : CommRingCat) (x : PrimeSpectrum A) :
    (Spec A).presheaf.stalk x ≅ CommRingCat.of (Localization.AtPrime x.asIdeal) :=
  Spec.stalkIso A x

theorem spectrum_principal_open_sections (A : CommRingCat) (f : A) :
    IsLocalization.Away f ((Spec.structureSheaf A).obj.obj
      (Opposite.op (PrimeSpectrum.basicOpen f))) :=
  inferInstance

/-- §15.5, Theorem 59, morphisms between affine spectra come from unique ring homomorphisms. -/
theorem spectrum_morphism_unique (A B : CommRingCat) (f : Spec B ⟶ Spec A) :
    ∃! g : A ⟶ B, Spec.map g = f := by
  refine ⟨Spec.preimage f, Spec.map_preimage f, ?_⟩
  intro g hg
  exact Spec.map_injective (hg.trans (Spec.map_preimage f).symm)

end Spectrum

end DummitFoote.Chapter15
