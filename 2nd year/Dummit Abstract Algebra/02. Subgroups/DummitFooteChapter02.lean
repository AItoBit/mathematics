module
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.GroupAction.Basic

/-! # Dummit and Foote, Abstract Algebra, Chapter 2
Subgroups, cyclic groups, generated subgroups, and the subgroup lattice.
-/

@[expose] public section

namespace DummitFoote.Chapter02

open Subgroup

variable {G H : Type*} [Group G] [Group H]

/-- §2.1, Proposition 1. -/
theorem subgroup_criterion (S : Set G) :
    (∃ K : Subgroup G, (K : Set G) = S) ↔
      S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, x * y⁻¹ ∈ S := by
  constructor
  · rintro ⟨K, rfl⟩
    exact ⟨⟨1, K.one_mem⟩, fun _ hx _ hy => K.mul_mem hx (K.inv_mem hy)⟩
  · rintro ⟨hne, hdiv⟩
    exact ⟨Subgroup.ofDiv S hne hdiv, rfl⟩

/-- The finite-set form of the subgroup criterion, in an arbitrary ambient group. -/
theorem finite_subgroup_criterion {S : Set G} (hf : S.Finite) (hne : S.Nonempty)
    (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) :
    ∃ K : Subgroup G, (K : Set G) = S := by
  let : Finite S := hf.to_subtype
  have preimage (a : G) (ha : a ∈ S) (b : G) (hb : b ∈ S) :
      ∃ c ∈ S, a * c = b := by
    let f : S → S := fun x => ⟨a * x, hmul a ha x x.property⟩
    have hinj : Function.Injective f := fun x y h =>
      Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
    obtain ⟨c, hc⟩ := Finite.surjective_of_injective hinj ⟨b, hb⟩
    exact ⟨c, c.property, congrArg Subtype.val hc⟩
  obtain ⟨a, ha⟩ := hne
  obtain ⟨e, he, heq⟩ := preimage a ha a ha
  have he1 : e = 1 := mul_left_cancel (heq.trans (mul_one a).symm)
  have h1 : (1 : G) ∈ S := he1 ▸ he
  apply (subgroup_criterion S).2
  refine ⟨⟨a, ha⟩, fun x hx y hy => ?_⟩
  obtain ⟨z, hz, hzy⟩ := preimage y hy 1 h1
  have hz' : z = y⁻¹ := mul_left_cancel (hzy.trans (mul_inv_cancel y).symm)
  exact hz' ▸ hmul x hx z hz

/-- §2.2, the pointwise commutation condition for the centralizer. -/
theorem centralizer_iff (S : Set G) (g : G) :
    g ∈ centralizer S ↔ ∀ s ∈ S, s * g = g * s :=
  mem_centralizer_iff

theorem normalizer_iff (S : Set G) (g : G) :
    g ∈ normalizer S ↔ (fun s => g * s * g⁻¹) '' S = S :=
  mem_normalizer_iff_conj_image_eq

theorem stabilizer_iff {X : Type*} [MulAction G X] (x : X) (g : G) :
    g ∈ MulAction.stabilizer G x ↔ g • x = x :=
  MulAction.mem_stabilizer_iff

theorem action_kernel_iff {X : Type*} [MulAction G X] (g : G) :
    g ∈ (MulAction.toPermHom G X).ker ↔ ∀ x : X, g • x = x := by
  rw [MonoidHom.mem_ker]
  exact ⟨fun h x => DFunLike.congr_fun h x, fun h => Equiv.ext h⟩

/-- §2.3, Proposition 2. Zero represents infinite order on both sides. -/
theorem cyclic_card (x : G) : Nat.card (zpowers x) = orderOf x :=
  Nat.card_zpowers x

noncomputable def finiteCyclicEnumeration {x : G} (hx : IsOfFinOrder x) :
    Fin (orderOf x) ≃ zpowers x :=
  finEquivZPowers hx

theorem finiteCyclicEnumeration_apply {x : G} (hx : IsOfFinOrder x)
    (k : Fin (orderOf x)) :
    ((finiteCyclicEnumeration hx k : zpowers x) : G) = x ^ (k : ℕ) :=
  rfl

theorem power_at_order (x : G) : x ^ orderOf x = 1 :=
  pow_orderOf_eq_one x

theorem infinite_cyclic_distinct_powers {x : G} (hx : ¬ IsOfFinOrder x) :
    Function.Injective fun k : ℤ => x ^ k :=
  injective_zpow_iff_not_isOfFinOrder.mpr hx

/-- Proposition 3, the divisibility criterion and its gcd consequence. -/
theorem order_dvd_exponent_iff (x : G) (k : ℤ) :
    (orderOf x : ℤ) ∣ k ↔ x ^ k = 1 :=
  orderOf_dvd_iff_zpow_eq_one

theorem gcd_power_eq_one {x : G} {m n : ℤ} (hm : x ^ m = 1) (hn : x ^ n = 1) :
    x ^ (Int.gcd m n : ℤ) = 1 := by
  exact orderOf_dvd_iff_zpow_eq_one.mp
    (Int.natCast_dvd_natCast.mpr (Int.dvd_gcd (orderOf_dvd_iff_zpow_eq_one.mpr hm) (orderOf_dvd_iff_zpow_eq_one.mpr hn)))

/-- Theorem 4, the isomorphism between cyclic groups of the same order. -/
noncomputable def cyclicIso [IsCyclic G] [IsCyclic H] (h : Nat.card G = Nat.card H) :
    G ≃* H :=
  mulEquivOfCyclicCardEq h

noncomputable def cyclicIsoFromResidues (n : ℕ) {x : G}
    (hx : ∀ g : G, g ∈ zpowers x) (hn : Nat.card G = n) :
    Multiplicative (ZMod n) ≃* G :=
  zmodMulEquivOfGenerator hx hn

theorem cyclicIsoFromResidues_apply (n : ℕ) {x : G}
    (hx : ∀ g : G, g ∈ zpowers x) (hn : Nat.card G = n) (k : ℤ) :
    cyclicIsoFromResidues n hx hn (Multiplicative.ofAdd (k : ZMod n)) = x ^ k :=
  zmodMulEquivOfGenerator_apply_ofAdd_intCast hx hn k

/-- The generator-preserving isomorphism sends each integer power to the same power. -/
theorem exists_cyclicIso_power {x : G} {y : H}
    (hx : ∀ g : G, g ∈ zpowers x) (hy : ∀ h : H, h ∈ zpowers y)
    (hn : Nat.card G = Nat.card H) :
    ∃ e : G ≃* H, ∀ k : ℤ, e (x ^ k) = y ^ k := by
  let eG := cyclicIsoFromResidues (Nat.card H) hx hn
  let eH := cyclicIsoFromResidues (Nat.card H) hy rfl
  refine ⟨eG.symm.trans eH, fun k => ?_⟩
  change eH (eG.symm (x ^ k)) = y ^ k
  rw [← cyclicIsoFromResidues_apply (Nat.card H) hx hn k]
  exact (congrArg eH (eG.symm_apply_apply _)).trans
    (cyclicIsoFromResidues_apply (Nat.card H) hy rfl k)

/-- Proposition 5. The formula covers finite and infinite order for nonzero exponents. -/
theorem order_of_integer_power (x : G) {a : ℤ} (ha : a ≠ 0) :
    orderOf (x ^ a) = orderOf x / (orderOf x).gcd a.natAbs :=
  orderOf_zpow' x ha

theorem order_of_power_of_dvd (x : G) {a : ℕ} (ha : a ≠ 0) (hd : a ∣ orderOf x) :
    orderOf (x ^ a) = orderOf x / a := by
  rw [orderOf_pow' x ha, Nat.gcd_eq_right hd]

/-- Proposition 6. A cyclic generator is an element of maximal possible order. -/
theorem cyclic_generators_count [IsCyclic G] [Fintype G] :
    Nat.card {x : G // zpowers x = ⊤} = (Fintype.card G).totient := by
  classical
  have h (x : G) : (zpowers x = ⊤) ↔ orderOf x = Fintype.card G := by
    rw [← Nat.card_zpowers, ← Nat.card_eq_fintype_card]
    exact (Subgroup.card_eq_iff_eq_top (zpowers x)).symm
  simp_rw [h]
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype]
  exact IsCyclic.card_orderOf_eq_totient (α := G) dvd_rfl

theorem cyclic_power_generator_iff (x : G) (a : ℤ) :
    zpowers (x ^ a) = zpowers x ↔ a.gcd (orderOf x) = 1 := by
  simpa using Subgroup.zpowers_eq_zpowers_iff' x a 1

theorem infinite_cyclic_power_generator_iff {x : G} (hx : orderOf x = 0) (a : ℤ) :
    zpowers (x ^ a) = zpowers x ↔ a = 1 ∨ a = -1 := by
  rw [cyclic_power_generator_iff, hx]
  cases a
  · simp
  · simp
    omega

theorem infinite_cyclic_power_subgroup_injective {x : G} (hx : orderOf x = 0) :
    Function.Injective fun a : ℕ => zpowers (x ^ a) := by
  intro a b h
  change zpowers (x ^ a) = zpowers (x ^ b) at h
  rw [← zpow_natCast, ← zpow_natCast, Subgroup.zpowers_eq_zpowers_iff' x, hx] at h
  simpa using h

theorem cyclic_power_subgroup_abs (x : G) (a : ℤ) :
    zpowers (x ^ a) = zpowers (x ^ a.natAbs) := by
  rw [← zpow_natCast, Subgroup.zpowers_eq_zpowers_iff' x]
  simp [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_abs]

/-- Theorem 7, cyclicity and the power description of subgroups of a cyclic group. -/
theorem subgroup_of_cyclic_is_cyclic [IsCyclic G] (K : Subgroup G) :
    IsCyclic K :=
  inferInstance

theorem cyclic_subgroup_as_power {x : G} (hx : zpowers x = ⊤) (K : Subgroup G) :
    ∃ a : ℤ, zpowers (x ^ a) = K :=
  K.exists_zpowers_eq_of_zpowers_eq_top hx

theorem cyclic_subgroup_inclusion [IsCyclic G] (K L : Subgroup G) [Finite K] :
    K ≤ L ↔ Nat.card K ∣ Nat.card L :=
  IsCyclic.subgroup_le_iff_card_dvd

theorem cyclic_subgroup_unique_order [IsCyclic G] (K L : Subgroup G)
    [Finite K] [Finite L] : K = L ↔ Nat.card K = Nat.card L :=
  IsCyclic.subgroup_eq_iff_card_eq

/-- Theorem 7(3), the subgroup of each divisor order and its explicit generator. -/
theorem cyclic_subgroup_order_divisor [Finite G] {x : G} (hx : zpowers x = ⊤)
    {a : ℕ} (ha : a ∣ Nat.card G) :
    Nat.card (zpowers (x ^ (Nat.card G / a))) = a ∧
      ∀ K : Subgroup G, Nat.card K = a → K = zpowers (x ^ (Nat.card G / a)) := by
  have : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, hx⟩
  have hd : Nat.card G / a ∣ Nat.card G := Nat.div_dvd_of_dvd ha
  have hc : Nat.card (zpowers (x ^ (Nat.card G / a))) = a := by
    rw [Nat.card_zpowers, orderOf_pow, orderOf_eq_card_of_zpowers_eq_top hx,
      Nat.gcd_eq_right hd, Nat.div_div_self ha (Nat.card_pos (α := G)).ne']
  exact ⟨hc, fun K hK => (cyclic_subgroup_unique_order K _).mpr (hK.trans hc.symm)⟩

/-- §2.4, Proposition 8, including the empty intersection. -/
theorem intersection_membership {ι : Type*} (K : ι → Subgroup G) (g : G) :
    g ∈ (⨅ i, K i) ↔ ∀ i, g ∈ K i :=
  mem_iInf

theorem generated_le_iff (S : Set G) (K : Subgroup G) :
    closure S ≤ K ↔ S ⊆ K :=
  closure_le K

/-- Proposition 9, viewed as the monoid generated by the letters and their inverses. -/
theorem generated_as_monoid (S : Set G) :
    (closure S).toSubmonoid = Submonoid.closure (S ∪ S⁻¹) :=
  closure_toSubmonoid S

/-- A word may be empty, in which case its product is the identity. -/
theorem generated_iff_word (S : Set G) (g : G) :
    g ∈ closure S ↔ ∃ w : List G, (∀ a ∈ w, a ∈ S ∪ S⁻¹) ∧ w.prod = g := by
  change g ∈ (closure S).toSubmonoid ↔ _
  rw [generated_as_monoid]
  constructor
  · intro hg
    induction hg using Submonoid.closure_induction with
    | mem x hx => exact ⟨[x], by simpa, by simp⟩
    | one => exact ⟨[], by simp, rfl⟩
    | mul x y hx hy ihx ihy =>
      obtain ⟨u, hu, rfl⟩ := ihx
      obtain ⟨v, hv, rfl⟩ := ihy
      exact ⟨u ++ v, fun a ha => (List.mem_append.mp ha).elim (hu a) (hv a),
        List.prod_append⟩
  · rintro ⟨w, hw, rfl⟩
    exact Submonoid.list_prod_mem _ fun a ha => Submonoid.subset_closure (hw a ha)

/-- §2.5, the join is generated by the two subgroups. -/
theorem join_eq_generated_union (K L : Subgroup G) :
    K ⊔ L = closure ((K : Set G) ∪ (L : Set G)) := by
  rw [closure_union, closure_eq, closure_eq]

theorem meet_membership (K L : Subgroup G) (g : G) :
    g ∈ K ⊓ L ↔ g ∈ K ∧ g ∈ L :=
  Iff.rfl

end DummitFoote.Chapter02
