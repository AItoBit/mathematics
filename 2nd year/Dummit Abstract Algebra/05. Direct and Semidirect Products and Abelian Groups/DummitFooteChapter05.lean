module
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Dummit and Foote, Abstract Algebra, Chapter 5 -/

@[expose] public section

namespace DummitFoote.Chapter05

open Subgroup
open scoped commutatorElement Pointwise

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- §5.1, Proposition 1, for a finite family of finite groups. -/
theorem direct_product_card {ι : Type*} [Fintype ι] (A : ι → Type*)
    [∀ i, Group (A i)] [∀ i, Finite (A i)] :
    Nat.card ((i : ι) → A i) = ∏ i, Nat.card (A i) :=
  Nat.card_pi

/-- Proposition 2, the binary case of the inclusion, projection and quotient. -/
theorem first_projection_surjective : Function.Surjective (MonoidHom.fst G H) :=
  fun g => ⟨(g, 1), rfl⟩

theorem first_projection_kernel :
    (MonoidHom.fst G H).ker = (MonoidHom.inr G H).range := by
  ext x
  constructor
  · intro hx
    exact ⟨x.2, Prod.ext (MonoidHom.mem_ker.mp hx).symm rfl⟩
  · rintro ⟨y, rfl⟩
    rfl

noncomputable def quotientBySecondFactor :
    (G × H) ⧸ (MonoidHom.fst G H).ker ≃* G :=
  QuotientGroup.quotientKerEquivOfSurjective _ first_projection_surjective

/-- §5.2, existence of an elementary-divisor decomposition with a free part. -/
theorem fg_abelian_elementary_divisors (A : Type*) [CommGroup A] [Group.FG A] :
    ∃ (ι j : Type) (_ : Fintype ι) (_ : Fintype j) (p : ι → ℕ)
      (_ : ∀ i, (p i).Prime) (e : ι → ℕ),
      Nonempty (A ≃* (j → Multiplicative ℤ) ×
        ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) :=
  CommGroup.equiv_free_prod_prod_multiplicative_zmod A

theorem finite_abelian_cyclic_factors (A : Type*) [CommGroup A] [Finite A] :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ),
      (∀ i, 1 < n i) ∧ Nonempty (A ≃* ((i : ι) → Multiplicative (ZMod (n i)))) :=
  CommGroup.equiv_prod_multiplicative_zmod_of_finite A

/-- The primary decomposition of a finite abelian group, indexed by primes dividing its order. -/
noncomputable def abelianPrimaryDecomposition (A : Type*) [CommGroup A] [Finite A] :
    (∀ p : (Nat.card A).primeFactors, ∀ P : Sylow p A, P) ≃* A :=
  Sylow.directProductOfNormal fun {_} _ _ => inferInstance

/-- Proposition 6, the coprime cyclic product. -/
def cyclicChineseRemainder {m n : ℕ} (h : m.Coprime n) :
    ZMod (m * n) ≃+ ZMod m × ZMod n :=
  (ZMod.chineseRemainder h).toAddEquiv

theorem cyclic_product_iff_coprime {m n : ℕ} [NeZero m] [NeZero n] :
    IsAddCyclic (ZMod m × ZMod n) ↔ m.Coprime n := by
  rw [AddGroup.isAddCyclic_prod_iff]
  simp [Nat.card_eq_fintype_card, ZMod.card, show IsAddCyclic (ZMod m) from inferInstance,
    show IsAddCyclic (ZMod n) from inferInstance]

/-- §5.4, Dummit–Foote use the inverse-first convention for element commutators. -/
def bookCommutator (x y : G) : G := x⁻¹ * y⁻¹ * x * y

theorem book_commutator_bridge (x y : G) :
    bookCommutator x y = ⁅x⁻¹, y⁻¹⁆ := by
  simp [bookCommutator, commutatorElement_def]

theorem mul_eq_reverse_mul_commutator (x y : G) :
    x * y = y * x * bookCommutator x y := by
  unfold bookCommutator
  group

theorem commute_iff_book_commutator_one (x y : G) :
    Commute x y ↔ bookCommutator x y = 1 := by
  change x * y = y * x ↔ _
  have h := mul_eq_reverse_mul_commutator x y
  exact ⟨fun he => mul_left_cancel (h.symm.trans (he.trans (mul_one _).symm)),
    fun he => by simpa only [he, mul_one] using h⟩

theorem map_book_commutator (e : G ≃* H) (x y : G) :
    e (bookCommutator x y) = bookCommutator (e x) (e y) := by
  simp only [bookCommutator, map_mul, map_inv]

theorem normal_iff_commutator_le (N : Subgroup G) :
    N.Normal ↔ ⁅N, (⊤ : Subgroup G)⁆ ≤ N :=
  commutator_top_right_le_iff.symm

theorem commutator_characteristic : (commutator G).Characteristic :=
  inferInstance

theorem quotient_commutative_iff (N : Subgroup G) [N.Normal] :
    IsMulCommutative (G ⧸ N) ↔ commutator G ≤ N :=
  Subgroup.Normal.quotient_commutative_iff_commutator_le

theorem normal_of_commutator_le (N : Subgroup G) (h : commutator G ≤ N) : N.Normal :=
  Subgroup.Normal.of_commutator_le G h

theorem commutator_le_kernel {A : Type*} [CommGroup A] (f : G →* A) :
    commutator G ≤ f.ker :=
  Abelianization.commutator_subset_ker f

def abelianizationFactorization {A : Type*} [CommGroup A] :
    (G →* A) ≃ (Abelianization G →* A) :=
  Abelianization.lift

theorem abelianization_factorization_apply {A : Type*} [CommGroup A] (f : G →* A) (g : G) :
    abelianizationFactorization f (Abelianization.of g) = f g :=
  Abelianization.lift_apply_of f g

/-- Proposition 8, the factorizations of a given product are parametrized by the intersection. -/
def productFactorizations (A B : Subgroup G) (a : A) (b : B) :
    (A ⊓ B : Subgroup G) ≃ {z : A × B // (z.1 : G) * z.2 = (a : G) * b} where
  toFun t :=
    ⟨(⟨(a : G) * t, A.mul_mem a.property t.property.1⟩,
      ⟨(t : G)⁻¹ * b, B.mul_mem (B.inv_mem t.property.2) b.property⟩),
      by simp [mul_assoc]⟩
  invFun z := by
    have hz : (a : G)⁻¹ * z.val.1 = (b : G) * (z.val.2 : G)⁻¹ := by
      have he := congrArg (fun w : G => (a : G)⁻¹ * w * (z.val.2 : G)⁻¹) z.property
      simpa only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left] using he
    exact ⟨(a : G)⁻¹ * z.val.1, A.mul_mem (A.inv_mem a.property) z.val.1.property,
      hz.symm ▸ B.mul_mem b.property (B.inv_mem z.val.2.property)⟩
  left_inv t := Subtype.ext (by change (a : G)⁻¹ * (a * t) = t; simp)
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · change (a : G) * (a⁻¹ * z.val.1) = z.val.1
      simp
    · change ((a : G)⁻¹ * z.val.1)⁻¹ * b = z.val.2
      have he := congrArg (fun w : G => (z.val.1 : G)⁻¹ * w) z.property
      simpa [mul_inv_rev, mul_assoc] using he.symm

theorem product_factorization_count (A B : Subgroup G) (a : A) (b : B) :
    Nat.card {z : A × B // (z.1 : G) * z.2 = (a : G) * b} =
      Nat.card (A ⊓ B : Subgroup G) :=
  Nat.card_congr (productFactorizations A B a b).symm

/-- Proposition 8, uniqueness when the factors intersect trivially. -/
theorem product_representation_unique (A B : Subgroup G) (h : Disjoint A B)
    {a a' : A} {b b' : B} (he : (a : G) * b = (a' : G) * b') :
    a = a' ∧ b = b' := by
  have hab : (a' : G)⁻¹ * a = (b' : G) * (b : G)⁻¹ := by
    have hh := congrArg (fun z : G => (a' : G)⁻¹ * z * (b : G)⁻¹) he
    simpa only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left] using hh
  have hmem : (a' : G)⁻¹ * a ∈ A ⊓ B :=
    ⟨A.mul_mem (A.inv_mem a'.property) a.property,
      hab.symm ▸ B.mul_mem b'.property (B.inv_mem b.property)⟩
  have ha : a = a' := (Subtype.ext (inv_mul_eq_one.mp (by simpa [h.eq_bot] using hmem))).symm
  subst a'
  exact ⟨rfl, Subtype.ext (mul_left_cancel he)⟩

/-- Theorem 9, multiplication identifies the external product with the subgroup product. -/
noncomputable def internalDirectProduct (A B : Subgroup G) [A.Normal] [B.Normal]
    (h : Disjoint A B) : A × B ≃* (A ⊔ B : Subgroup G) := by
  let f : A × B →* (A ⊔ B : Subgroup G) :=
    { toFun := fun x => ⟨(x.1 : G) * x.2, (A ⊔ B).mul_mem ((le_sup_left : A ≤ A ⊔ B) x.1.property)
        ((le_sup_right : B ≤ A ⊔ B) x.2.property)⟩
      map_one' := Subtype.ext (one_mul 1)
      map_mul' := fun x y => Subtype.ext (by
        change (x.1 : G) * y.1 * ((x.2 : G) * y.2) =
          ((x.1 : G) * x.2) * ((y.1 : G) * y.2)
        have hc := commute_of_normal_of_disjoint A B inferInstance inferInstance h
          _ _ y.1.property x.2.property
        calc
          _ = (x.1 : G) * ((y.1 : G) * x.2) * y.2 := by simp only [mul_assoc]
          _ = _ := by rw [hc.eq]; simp only [mul_assoc]) }
  apply MulEquiv.ofBijective f
  constructor
  · intro x y he
    exact Prod.ext (product_representation_unique A B h (congrArg Subtype.val he)).1
      (product_representation_unique A B h (congrArg Subtype.val he)).2
  · intro x
    have hx : (x : G) ∈ (A : Set G) * (B : Set G) := by
      rw [← mul_normal A B]
      exact x.property
    obtain ⟨a, ha, b, hb, hab⟩ := hx
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩

section Semidirect

variable (φ : K →* MulAut H)

/-- §5.5, Theorem 10, the twisted multiplication. -/
theorem semidirect_mul (a b : H ⋊[φ] K) :
    a * b = ⟨a.left * φ a.right b.left, a.right * b.right⟩ :=
  SemidirectProduct.mul_def a b

theorem semidirect_card : Nat.card (H ⋊[φ] K) = Nat.card H * Nat.card K :=
  SemidirectProduct.card

theorem semidirect_left_injective :
    Function.Injective (SemidirectProduct.inl : H → H ⋊[φ] K) :=
  SemidirectProduct.inl_injective

theorem semidirect_right_injective :
    Function.Injective (SemidirectProduct.inr : K → H ⋊[φ] K) :=
  SemidirectProduct.inr_injective

theorem semidirect_left_normal : (SemidirectProduct.inl : H →* H ⋊[φ] K).range.Normal := by
  rw [SemidirectProduct.range_inl_eq_ker_rightHom]
  infer_instance

theorem semidirect_factors_disjoint :
    Disjoint (SemidirectProduct.inl : H →* H ⋊[φ] K).range
      (SemidirectProduct.inr : K →* H ⋊[φ] K).range := by
  rw [disjoint_iff_inf_le]
  rintro _ ⟨⟨h, rfl⟩, ⟨k, he⟩⟩
  have hh := congrArg SemidirectProduct.left he
  have h1 : h = 1 := by simpa using hh.symm
  simp [h1]

theorem semidirect_conjugation (k : K) (h : H) :
    (SemidirectProduct.inr k : H ⋊[φ] K) * SemidirectProduct.inl h *
      SemidirectProduct.inr k⁻¹ = SemidirectProduct.inl (φ k h) :=
  (SemidirectProduct.inl_aut k h).symm

/-- Proposition 11, the coordinate map is multiplicative exactly for the trivial action. -/
theorem semidirect_coordinate_mul_iff :
    (∀ a b : H ⋊[φ] K, SemidirectProduct.equivProd (a * b) =
      SemidirectProduct.equivProd a * SemidirectProduct.equivProd b) ↔ φ = 1 := by
  constructor
  · intro h
    ext k x
    have hx := congrArg Prod.fst (h (SemidirectProduct.inr k) (SemidirectProduct.inl x))
    change (1 : H) * φ k x = 1 * x at hx
    change φ k x = x
    simpa only [one_mul] using hx
  · rintro rfl a b
    exact map_mul SemidirectProduct.mulEquivProd a b

theorem semidirect_right_normal_iff :
    (SemidirectProduct.inr : K →* H ⋊[φ] K).range.Normal ↔ φ = 1 := by
  constructor
  · intro hn
    ext k x
    have hc := hn.conj_mem (SemidirectProduct.inr k) ⟨k, rfl⟩
      (SemidirectProduct.inl x⁻¹)
    obtain ⟨j, hj⟩ := hc
    have hl := congrArg SemidirectProduct.left hj
    change 1 = (x⁻¹ * φ 1 1) * φ (1 * k) (φ 1⁻¹ x⁻¹⁻¹) at hl
    have he : (1 : H) = x⁻¹ * φ k x := by simpa using hl
    change φ k x = x
    exact mul_left_cancel (he.symm.trans (inv_mul_cancel x).symm)
  · rintro rfl
    let f : H ⋊[(1 : K →* MulAut H)] K →* H :=
      (MonoidHom.fst H K).comp SemidirectProduct.mulEquivProd.toMonoidHom
    have he : (SemidirectProduct.inr : K →* H ⋊[(1 : K →* MulAut H)] K).range =
        f.ker := by
      ext a
      change (∃ k, SemidirectProduct.inr k = a) ↔ a.left = 1
      constructor
      · rintro ⟨k, rfl⟩
        rfl
      · intro h
        exact ⟨a.right, SemidirectProduct.ext h.symm rfl⟩
    rw [he]
    infer_instance

end Semidirect

/-- Theorem 12, reconstruction from a normal subgroup and an internal complement. -/
noncomputable def internalSemidirectProduct (A B : Subgroup G) [A.Normal]
    (h : A.IsComplement' B) :
    A ⋊[A.normalizerMonoidHom.comp (Subgroup.inclusion
      (show B ≤ normalizer (A : Set G) from le_normalizer_of_normal))] B ≃* G :=
  SemidirectProduct.mulEquivSubgroup h

/-- The join version of Theorem 12 requires no hypothesis that the factors generate G. -/
noncomputable def internalSemidirectProductJoin (A B : Subgroup G) [A.Normal]
    (h : Disjoint A B) :
    A ⋊[A.normalizerMonoidHom.comp (Subgroup.inclusion
      (show B ≤ normalizer (A : Set G) from le_normalizer_of_normal))] B ≃*
      (A ⊔ B : Subgroup G) := by
  let f := SemidirectProduct.monoidHomSubgroup
    (show B ≤ normalizer (A : Set G) from le_normalizer_of_normal)
  let F := f.codRestrict (A ⊔ B) fun x =>
    (A ⊔ B).mul_mem ((le_sup_left : A ≤ A ⊔ B) x.left.property)
      ((le_sup_right : B ≤ A ⊔ B) x.right.property)
  apply MulEquiv.ofBijective F
  constructor
  · intro x y he
    have hh : (x.left : G) * x.right = (y.left : G) * y.right :=
      congrArg Subtype.val he
    obtain ⟨hl, hr⟩ := product_representation_unique A B h hh
    exact SemidirectProduct.ext hl hr
  · intro x
    have hx : (x : G) ∈ (A : Set G) * (B : Set G) := by
      rw [← normal_mul A B]
      exact x.property
    obtain ⟨a, ha, b, hb, hab⟩ := hx
    exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, Subtype.ext hab⟩

end DummitFoote.Chapter05
