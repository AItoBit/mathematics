module
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Algebra.Polynomial.Degree.Units
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Data.ZMod.QuotientRing

/-! # Dummit and Foote, Abstract Algebra, Chapter 7 -/

@[expose] public section

namespace DummitFoote.Chapter07

variable {R S : Type*}

section Basic

variable [NonUnitalRing R]

/-- §7.1, Proposition 1, in a ring that need not have an identity. -/
theorem zero_multiplication (a : R) : 0 * a = 0 ∧ a * 0 = 0 :=
  ⟨zero_mul a, mul_zero a⟩

theorem negative_multiplication (a b : R) :
    (-a) * b = -(a * b) ∧ a * (-b) = -(a * b) ∧ (-a) * (-b) = a * b :=
  ⟨neg_mul a b, mul_neg a b, neg_mul_neg a b⟩

/-- Proposition 2, cancellation on the side on which multiplication is injective. -/
theorem left_cancel_of_regular {a b c : R} (ha : IsLeftRegular a)
    (h : a * b = a * c) : b = c :=
  ha h

/-- The textbook permits zero in the cancellation statement. -/
theorem cancel_or_zero {a b c : R}
    (ha : ∀ x : R, a * x = 0 → a = 0 ∨ x = 0)
    (h : a * b = a * c) : a = 0 ∨ b = c := by
  have hh : a * (b - c) = 0 := by rw [mul_sub, h, sub_self]
  exact (ha _ hh).imp_right sub_eq_zero.mp

/-- The converse in Proposition 6, phrased using differences of representatives. -/
theorem quotient_descends_iff_absorbs (I : AddSubgroup R) :
    (∀ a b c d : R, a - b ∈ I → c - d ∈ I → a * c - b * d ∈ I) ↔
    (∀ r a : R, a ∈ I → r * a ∈ I ∧ a * r ∈ I) := by
  constructor
  · intro h r a ha
    constructor
    · simpa using h r r a 0 (by simp) (by simpa using ha)
    · simpa using h a 0 r r (by simpa using ha) (by simp)
  · intro h a b c d hab hcd
    have he : a * c - b * d = a * (c - d) + (a - b) * d := by
      rw [mul_sub, sub_mul]
      abel
    rw [he]
    exact I.add_mem (h a _ hcd).1 (h d _ hab).2

end Basic

theorem multiplicative_identity_unique [Ring R] (e : R) (h : ∀ a : R, e * a = a) :
    e = 1 := by simpa using h 1

theorem neg_one_mul_eq_neg [Ring R] (a : R) : (-1 : R) * a = -a :=
  neg_one_mul a

/-- Corollary 3. -/
theorem finite_domain_is_field [CommRing R] [IsDomain R] [Finite R] : IsField R :=
  Finite.isField_of_domain R

section Polynomial

variable [CommRing R] [IsDomain R]

/-- §7.2, Proposition 4. The degree of zero is represented by bottom. -/
theorem polynomial_degree_product (p q : Polynomial R) :
    (p * q).degree = p.degree + q.degree :=
  Polynomial.degree_mul

theorem polynomial_unit_iff (p : Polynomial R) :
    IsUnit p ↔ ∃ a : R, IsUnit a ∧ Polynomial.C a = p :=
  Polynomial.isUnit_iff

theorem polynomial_is_domain : IsDomain (Polynomial R) :=
  inferInstance

end Polynomial

section Quotients

variable [Ring R] [Ring S]

/-- §7.3, Proposition 5, two-sided closure of a kernel. -/
theorem kernel_absorbs (f : R →+* S) {a : R} (ha : a ∈ RingHom.ker f) (r : R) :
    r * a ∈ RingHom.ker f ∧ a * r ∈ RingHom.ker f := by
  simp only [RingHom.mem_ker, map_mul] at *
  simp [ha]

theorem range_membership (f : R →+* S) (s : S) :
    s ∈ f.range ↔ ∃ r, f r = s :=
  Iff.rfl

/-- Proposition 6, operations on representatives. -/
theorem quotient_operations (I : Ideal R) [I.IsTwoSided] (a b : R) :
    Ideal.Quotient.mk I (a + b) = Ideal.Quotient.mk I a + Ideal.Quotient.mk I b ∧
    Ideal.Quotient.mk I (a * b) = Ideal.Quotient.mk I a * Ideal.Quotient.mk I b :=
  ⟨map_add _ _ _, map_mul _ _ _⟩

/-- Theorem 7, first isomorphism theorem for unital ring homomorphisms. -/
noncomputable def firstRingIso (f : R →+* S) : R ⧸ RingHom.ker f ≃+* f.range :=
  f.quotientKerEquivRange

theorem quotient_kernel (I : Ideal R) [I.IsTwoSided] :
    RingHom.ker (Ideal.Quotient.mk I) = I :=
  Ideal.mk_ker

theorem quotient_surjective (I : Ideal R) [I.IsTwoSided] :
    Function.Surjective (Ideal.Quotient.mk I) :=
  Ideal.Quotient.mk_surjective

end Quotients

section Ideals

variable [CommRing R]

/-- Theorem 8(1), the quotient of a subring by the restricted ideal is its image. -/
noncomputable def secondRingIso (A : Subring R) (I : Ideal R) :
    A ⧸ I.comap A.subtype ≃+* (A.map (Ideal.Quotient.mk I)) := by
  let f := (Ideal.Quotient.mk I).comp A.subtype
  have hker : I.comap A.subtype = RingHom.ker f := by
    rw [RingHom.ker, ← Ideal.comap_comap, ← RingHom.ker, quotient_kernel]
  have hrange : f.range = A.map (Ideal.Quotient.mk I) := by
    ext x
    exact ⟨fun ⟨a, ha⟩ => ⟨a, a.property, ha⟩, fun ⟨a, ha, hx⟩ => ⟨⟨a, ha⟩, hx⟩⟩
  exact (Ideal.quotEquivOfEq hker).trans ((firstRingIso f).trans (RingEquiv.subringCongr hrange))

def thirdRingIso (I J : Ideal R) (h : I ≤ J) :
    (R ⧸ I) ⧸ J.map (Ideal.Quotient.mk I) ≃+* R ⧸ J :=
  DoubleQuot.quotQuotEquivQuotOfLE h

/-- Theorem 8(3), the ideal correspondence. -/
def quotientIdealCorrespondence (I : Ideal R) : Ideal (R ⧸ I) ≃o Set.Ici I where
  toFun J := ⟨J.comap (Ideal.Quotient.mk I), show I ≤ _ from by
    exact (quotient_kernel I).ge.trans (Ideal.comap_mono bot_le)⟩
  invFun J := J.val.map (Ideal.Quotient.mk I)
  left_inv J := Ideal.map_comap_of_surjective _ (quotient_surjective I) J
  right_inv J := Subtype.ext (show Ideal.comap (Ideal.Quotient.mk I)
      (Ideal.map (Ideal.Quotient.mk I) J.val) = J.val from by
    rw [Ideal.comap_map_of_surjective _ (quotient_surjective I), ← RingHom.ker_eq_comap_bot,
      quotient_kernel, sup_eq_left.mpr J.property])
  map_rel_iff' {J K} := Ideal.comap_le_comap_iff_of_surjective _ (quotient_surjective I) J K

/-- The full subring correspondence, including subrings that are not ideals. -/
def quotientSubringCorrespondence (I : Ideal R) :
    Subring (R ⧸ I) ≃o {A : Subring R // (I : Set R) ⊆ A} where
  toFun A := ⟨A.comap (Ideal.Quotient.mk I), fun x hx => by
    change Ideal.Quotient.mk I x ∈ A
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact A.zero_mem⟩
  invFun A := A.val.map (Ideal.Quotient.mk I)
  left_inv A := Subring.map_comap_eq_self_of_surjective (quotient_surjective I) A
  right_inv A := Subtype.ext (Subring.comap_map_eq_self fun x hx =>
    A.property (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  map_rel_iff' {A B} := by
    change A.comap (Ideal.Quotient.mk I) ≤ B.comap (Ideal.Quotient.mk I) ↔ A ≤ B
    constructor
    · intro h x hx
      obtain ⟨r, rfl⟩ := quotient_surjective I x
      exact h hx
    · exact fun h _ hx => h hx

theorem ideal_unit_iff_top (I : Ideal R) : (∃ x ∈ I, IsUnit x) ↔ I = ⊤ := by
  constructor
  · rintro ⟨x, hx, hu⟩
    exact I.eq_top_of_isUnit_mem hx hu
  · rintro rfl
    exact ⟨1, by simp, isUnit_one⟩

theorem field_iff_only_trivial_ideals [Nontrivial R] :
    IsField R ↔ ∀ I : Ideal R, I = ⊥ ∨ I = ⊤ := by
  rw [Ring.isField_iff_isSimpleOrder_ideal]
  exact ⟨fun h => h.eq_bot_or_eq_top, fun h => ⟨h⟩⟩

theorem field_hom_injective {F T : Type*} [Field F] [Ring T] [Nontrivial T]
    (f : F →+* T) : Function.Injective f :=
  f.injective

/-- Corollary 10 in the textbook's nonunital homomorphism convention. -/
theorem nonzero_field_hom_injective {F T : Type*} [Field F] [NonUnitalRing T]
    (f : F →ₙ+* T) (hf : f ≠ 0) : Function.Injective f := by
  intro x y h
  by_contra hne
  have hz : f (x - y) = 0 := by rw [map_sub, h, sub_self]
  apply hf
  ext a
  have he : a * (x - y)⁻¹ * (x - y) = a := by
    rw [mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne), mul_one]
  rw [← he, map_mul, hz, mul_zero]
  rfl

theorem proper_ideal_le_maximal (I : Ideal R) (h : I ≠ ⊤) :
    ∃ M : Ideal R, M.IsMaximal ∧ I ≤ M :=
  I.exists_le_maximal h

theorem maximal_iff_field (I : Ideal R) : I.IsMaximal ↔ IsField (R ⧸ I) :=
  Ideal.Quotient.maximal_ideal_iff_isField_quotient I

theorem prime_iff_domain (I : Ideal R) : I.IsPrime ↔ IsDomain (R ⧸ I) :=
  (Ideal.Quotient.isDomain_iff_prime I).symm

theorem maximal_is_prime (I : Ideal R) [I.IsMaximal] : I.IsPrime :=
  inferInstance

end Ideals

section Fractions

variable [CommRing R] {A T : Type*} [CommRing A] [CommRing T]
variable (M : Submonoid R) [Algebra R A] [IsLocalization M A]

/-- §7.5, Theorem 15, regular denominators preserve injectivity. -/
theorem localization_inclusion_injective (h : M ≤ nonZeroDivisors R) :
    Function.Injective (algebraMap R A) :=
  IsLocalization.injective A h

theorem localization_denominator_unit (d : M) : IsUnit (algebraMap R A d) :=
  IsLocalization.map_units A d

theorem localization_representation (z : A) :
    ∃ r : R, ∃ d : M, z * algebraMap R A d = algebraMap R A r := by
  obtain ⟨⟨r, d⟩, h⟩ := IsLocalization.surj M z
  exact ⟨r, d, h⟩

noncomputable def localizationExtension (f : R →+* T) (hf : ∀ d : M, IsUnit (f d)) :
    A →+* T :=
  IsLocalization.lift hf

theorem localization_extension_unique (f : R →+* T) (hf : ∀ d : M, IsUnit (f d))
    (g : A →+* T) (hg : ∀ x : R, g (algebraMap R A x) = f x) :
    localizationExtension M f hf = g :=
  IsLocalization.lift_unique hf hg

theorem localization_extension_injective (f : R →+* T) (hf : ∀ d : M, IsUnit (f d))
    (hi : Function.Injective f) : Function.Injective (localizationExtension M f hf : A →+* T) :=
  (IsLocalization.lift_injective_iff hf).2 fun x y =>
    ⟨fun h => by
        have he := congrArg (IsLocalization.lift hf : A →+* T) h
        simpa only [IsLocalization.lift_eq hf] using he,
      fun h => congrArg (algebraMap R A) (hi h)⟩

end Fractions

/-- Corollary 16, the image of a fraction field is the subfield generated by the base image. -/
theorem fraction_field_range [CommRing R] {K L : Type*} [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] (f : R →+* L) (hf : Function.Injective f) :
    (IsFractionRing.lift hf : K →+* L).fieldRange = Subfield.closure f.range :=
  IsFractionRing.lift_fieldRange hf

section ChineseRemainder

variable [CommRing R] {ι : Type*}

/-- §7.6, Theorem 17, the kernel before any comaximality assumption. -/
theorem chinese_remainder_kernel (I : ι → Ideal R) :
    RingHom.ker (RingHom.pi fun i => Ideal.Quotient.mk (I i)) = ⨅ i, I i :=
  Ideal.ker_Pi_Quotient_mk I

noncomputable def chineseRemainder [Finite ι] (I : ι → Ideal R)
    (h : Pairwise fun i j => IsCoprime (I i) (I j)) :
    (R ⧸ ⨅ i, I i) ≃+* ∀ i, R ⧸ I i :=
  Ideal.quotientInfRingEquivPiQuotient I h

theorem chinese_remainder_surjective [Finite ι] (I : ι → Ideal R)
    (h : Pairwise fun i j => IsCoprime (I i) (I j)) :
    Function.Surjective (RingHom.pi fun i => Ideal.Quotient.mk (I i)) :=
  fun x => let ⟨r, hr⟩ := Ideal.pi_quotient_surjective h x; ⟨r, funext hr⟩

theorem chinese_remainder_product [Fintype ι] (I : ι → Ideal R)
    (h : Pairwise fun i j => IsCoprime (I i) (I j)) :
    (∏ i, I i) = ⨅ i, I i := by
  simpa using (Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ)
    (J := I) (fun i _ j _ hij => h hij))

/-- The two-coprime-factor case of the integer CRT. -/
def zmodChineseRemainder {m n : ℕ} (h : Nat.Coprime m n) :
    ZMod (m * n) ≃+* ZMod m × ZMod n :=
  ZMod.chineseRemainder h

/-- Corollary 18, the decomposition into prime-power residue rings. -/
noncomputable def zmodPrimePowerDecomposition (n : ℕ) (hn : n ≠ 0) :
    ZMod n ≃+* ∀ p : n.primeFactors, ZMod (p ^ n.factorization p) :=
  ZMod.equivPi n hn

noncomputable def zmodPrimePowerUnits (n : ℕ) (hn : n ≠ 0) :
    (ZMod n)ˣ ≃* ∀ p : n.primeFactors, (ZMod (p ^ n.factorization p))ˣ :=
  (Units.mapEquiv (zmodPrimePowerDecomposition n hn).toMulEquiv).trans MulEquiv.piUnits

end ChineseRemainder

end DummitFoote.Chapter07
