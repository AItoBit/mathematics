module
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.Algebra.Module.DedekindDomain
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Flat.EquationalCriterion

/-! # Dummit and Foote, Abstract Algebra, Chapter 16 -/

@[expose] public section

namespace DummitFoote.Chapter16

open IsLocalRing
open scoped nonZeroDivisors

section Artinian

variable (R : Type*) [CommRing R]

theorem jacobson_unit_criterion (x : R) :
    x ∈ Ideal.jacobson (⊥ : Ideal R) ↔ ∀ r : R, IsUnit (1 - r * x) := by
  rw [Ideal.mem_jacobson_bot]
  constructor
  · intro h r
    simpa [sub_eq_add_neg, mul_comm, add_comm] using h (-r)
  · intro h r
    simpa [mul_comm, add_comm] using h (-r)

theorem nilradical_le_jacobson :
    nilradical R ≤ Ideal.jacobson (⊥ : Ideal R) :=
  Ideal.radical_le_jacobson

theorem nakayama {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : Ring.jacobson R • (⊤ : Submodule R M) = ⊤) : (⊤ : Submodule R M) = ⊥ :=
  Submodule.FG.eq_bot_of_le_jacobson_smul Module.Finite.fg_top h.ge

theorem artinian_iff_wellFounded_ideals :
    IsArtinianRing R ↔ WellFounded ((· < ·) : Ideal R → Ideal R → Prop) :=
  Iff.rfl

theorem artinian_characterization :
    IsArtinianRing R ↔ IsNoetherianRing R ∧ Ring.KrullDimLE 0 R :=
  isArtinianRing_iff_isNoetherianRing_krullDimLE_zero

variable [IsArtinianRing R]

theorem artinian_is_noetherian : IsNoetherianRing R :=
  inferInstance

theorem artinian_maximal_ideals_finite : {I : Ideal R | I.IsMaximal}.Finite :=
  IsArtinianRing.setOfPred_isMaximal_finite R

theorem artinian_prime_is_maximal (P : Ideal R) (h : P.IsPrime) : P.IsMaximal :=
  (IsArtinianRing.isPrime_iff_isMaximal P).mp h

theorem artinian_jacobson_eq_radical :
    Ideal.jacobson (⊥ : Ideal R) = nilradical R :=
  IsArtinianRing.jacobson_eq_radical _

theorem artinian_jacobson_nilpotent : IsNilpotent (Ideal.jacobson (⊥ : Ideal R)) :=
  IsArtinianRing.isNilpotent_jacobson_bot

/-- The reduced quotient is the product of the residue fields at the maximal ideals. -/
noncomputable def artinianReducedQuotient :
    (R ⧸ nilradical R) ≃ₐ[R] ∀ m : MaximalSpectrum R, R ⧸ m.asIdeal :=
  IsArtinianRing.quotNilradicalEquivPi R

noncomputable def artinianPowerQuotient (n : ℕ) :
    (R ⧸ nilradical R ^ n) ≃ₐ[R] ∀ m : MaximalSpectrum R, R ⧸ m.asIdeal ^ n :=
  IsArtinianRing.quotNilradicalPowEquivPi R n

/-- The ring decomposes as a product of quotients by powers of its maximal ideals. -/
theorem artinian_product_decomposition :
    ∃ n : ℕ, 0 < n ∧ Nonempty (R ≃ₐ[R] ∀ m : MaximalSpectrum R, R ⧸ m.asIdeal ^ n) := by
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical (R := R)
  have he : nilradical R ^ (n + 1) = ⊥ := by rw [pow_succ, hn, Ideal.zero_eq_bot, Ideal.bot_mul]
  exact ⟨n + 1, Nat.succ_pos n, ⟨(AlgEquiv.quotientBot R R).symm.trans
    ((Ideal.quotientEquivAlgOfEq R he.symm).trans (artinianPowerQuotient R (n + 1)))⟩⟩

end Artinian

section DiscreteValuation

variable {R : Type*} [CommRing R] [IsDomain R]

theorem dvr_characterizations [IsNoetherianRing R] [IsLocalRing R] (h : ¬ IsField R) :
    List.TFAE [IsDiscreteValuationRing R, ValuationRing R, IsDedekindDomain R,
      IsIntegrallyClosed R ∧ ∃! P : Ideal R, P ≠ ⊥ ∧ P.IsPrime,
      (maximalIdeal R).IsPrincipal,
      Module.finrank (ResidueField R) (CotangentSpace R) = 1,
      ∀ (I : Ideal R) (_ : I ≠ ⊥), ∃ n : ℕ, I = maximalIdeal R ^ n] :=
  IsDiscreteValuationRing.TFAE R h

variable [IsDiscreteValuationRing R]

theorem uniformizer_iff_irreducible (p : R) :
    Irreducible p ↔ maximalIdeal R = Ideal.span {p} :=
  IsDiscreteValuationRing.irreducible_iff_uniformizer p

theorem dvr_element_normal_form {x p : R} (hx : x ≠ 0) (hp : Irreducible p) :
    ∃ (n : ℕ) (u : Rˣ), x = (u : R) * p ^ n :=
  IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hp

theorem dvr_fraction_normal_form {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {x : K} {p : R} (hx : x ≠ 0) (hp : Irreducible p) :
    ∃ (n : ℤ) (u : Rˣ), x = u • algebraMap R K p ^ n :=
  IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hp hx

theorem dvr_ideal_power {I : Ideal R} (hI : I ≠ ⊥) :
    ∃ n : ℕ, I = maximalIdeal R ^ n := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hp
  exact ⟨n, by rw [hp.maximalIdeal_eq, Ideal.span_singleton_pow, hn]⟩

noncomputable def dvrIdealOrder (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] : Ideal R ≃o ENatᵒᵈ :=
  IsDiscreteValuationRing.idealOrderIsoENat R

open IsDiscreteValuationRing in
theorem dvr_valuation_rules (a b : R) :
    addVal R (a * b) = addVal R a + addVal R b ∧
      min (addVal R a) (addVal R b) ≤ addVal R (a + b) :=
  ⟨addVal_mul, addVal_add⟩

theorem dvr_valuation_zero_iff_unit (a : R) :
    IsDiscreteValuationRing.addVal R a = 0 ↔ IsUnit a :=
  IsDiscreteValuationRing.addVal_eq_zero_iff

theorem dvr_valuation_divisibility (a b : R) :
    IsDiscreteValuationRing.addVal R a ≤ IsDiscreteValuationRing.addVal R b ↔ a ∣ b :=
  IsDiscreteValuationRing.addVal_le_iff_dvd

theorem dvr_cotangent_dimension :
    Module.finrank (ResidueField R) (CotangentSpace R) = 1 :=
  IsLocalRing.finrank_CotangentSpace_eq_one R

end DiscreteValuation

open NumberField in
theorem number_field_integers_are_dedekind (K : Type*) [Field K] [NumberField K] :
    IsDedekindDomain (RingOfIntegers K) :=
  inferInstance

section Dedekind

variable {R : Type*} [CommRing R] [IsDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

theorem dedekind_iff_fractional_invertibility :
    IsDedekindDomain R ↔ ∀ I ≠ (⊥ : FractionalIdeal R⁰ K), I * I⁻¹ = 1 :=
  isDedekindDomain_iff_mul_inv_cancel

theorem dedekind_iff_local_dvr :
    IsDedekindDomain R ↔ IsNoetherianRing R ∧
      ∀ (P : Ideal R), P ≠ ⊥ → ∀ _ : P.IsPrime, IsDiscreteValuationRing (Localization.AtPrime P) :=
  isDedekindDomain_iff_isDiscreteValuationRing_atPrime

theorem pid_is_dedekind [IsPrincipalIdealRing R] : IsDedekindDomain R :=
  inferInstance

theorem pid_class_group_order_one [IsPrincipalIdealRing R] :
    Fintype.card (ClassGroup R) = 1 :=
  card_classGroup_eq_one

end Dedekind

section DedekindIdeals

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

theorem dedekind_nonzero_prime_is_maximal (P : Ideal R) (h : P.IsPrime) (hne : P ≠ ⊥) :
    P.IsMaximal :=
  h.isMaximal hne

theorem dedekind_divisibility_iff (I J : Ideal R) : I ∣ J ↔ J ≤ I :=
  Ideal.dvd_iff_le

theorem dedekind_normalized_factorization (I : Ideal R) (hI : I ≠ ⊥) :
    (UniqueFactorizationMonoid.normalizedFactors I).prod = I :=
  Ideal.prod_normalizedFactors_eq_self hI

theorem dedekind_prime_power_factorization (I : Ideal R) (hI : I ≠ ⊥) :
    (∏ᶠ v : IsDedekindDomain.HeightOneSpectrum R, v.maxPowDividing I) = I :=
  Ideal.finprod_heightOneSpectrum_factorization (by simpa using hI)

theorem class_group_order_one_iff_pid [Fintype (ClassGroup R)] :
    Fintype.card (ClassGroup R) = 1 ↔ IsPrincipalIdealRing R :=
  card_classGroup_eq_one_iff

/-- §16.3, Proposition 18. -/
noncomputable def dedekindChineseRemainder (ι : Type*) [Fintype ι] (I : Ideal R)
    (P : ι → IsDedekindDomain.HeightOneSpectrum R) (e : ι → ℕ)
    (hP : Function.Injective P) (hI : (∏ i, (P i).asIdeal ^ e i) = I) :
    (R ⧸ I) ≃+* ∀ i, R ⧸ (P i).asIdeal ^ e i :=
  IsDedekindDomain.HeightOneSpectrum.quotientEquivPiOfProdEq I P e
    (fun _ _ hij => hP.ne hij) hI

theorem dedekind_two_generators (I : Ideal R) {x : R} (hx : x ∈ I) (hne : x ≠ 0) :
    ∃ y, I = Ideal.span {x, y} :=
  IsDedekindDomain.exists_eq_span_pair hx hne

end DedekindIdeals

section ChineseRemainder

variable {R : Type*} [CommRing R]

noncomputable def chineseRemainder (ι : Type*) [Finite ι] (I : ι → Ideal R)
    (h : Pairwise fun i j => IsCoprime (I i) (I j)) :
    (R ⧸ ⨅ i, I i) ≃+* ∀ i, R ⧸ I i :=
  Ideal.quotientInfRingEquivPiQuotient I h

end ChineseRemainder

section Modules

variable (R M : Type*) [CommRing R] [IsDedekindDomain R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]

theorem dedekind_torsion_primary_decomposition (hM : Module.IsTorsion R M) :
    ∃ (P : Finset (Ideal R)) (_ : DecidableEq P) (_ : ∀ p ∈ P, Prime p) (e : P → ℕ),
      DirectSum.IsInternal fun p : P => Submodule.torsionBySet R M (p ^ e p : Ideal R) :=
  Submodule.exists_isInternal_prime_power_torsion hM

theorem dedekind_projective_iff_torsion_free :
    Module.Projective R M ↔ Module.IsTorsionFree R M :=
  ⟨fun _ => inferInstance, fun _ => by
    let : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
    exact Module.Flat.projective_of_finitePresentation⟩

end Modules

end DummitFoote.Chapter16
