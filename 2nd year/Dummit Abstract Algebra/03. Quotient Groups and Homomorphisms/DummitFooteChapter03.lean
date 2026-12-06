module
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Dummit and Foote, Abstract Algebra, Chapter 3
Selected results on quotient groups, cosets, homomorphisms, and permutation parity.
-/

@[expose] public section

namespace DummitFoote.Chapter03

open Function
open scoped Pointwise

variable {G H : Type*} [Group G] [Group H]

/-- §3.1, Proposition 1: homomorphisms respect integer powers. -/
theorem hom_zpow (f : G →* H) (x : G) (n : ℤ) : f (x ^ n) = f x ^ n :=
  map_zpow f x n

theorem kernel_normal (f : G →* H) : f.ker.Normal := inferInstance

/-- Proposition 2: a fiber through `x` is the left coset of the kernel. -/
theorem fiber_eq_left_coset (f : G →* H) (x : G) :
    {y : G | f y = f x} = (fun k => x * k) '' (f.ker : Set G) := by
  ext y
  constructor
  · intro hy
    refine ⟨x⁻¹ * y, ?_, by simp⟩
    change f y = f x at hy
    change x⁻¹ * y ∈ f.ker
    rw [MonoidHom.mem_ker, map_mul, map_inv, hy, inv_mul_cancel]
  · rintro ⟨k, hk, rfl⟩
    change f (x * k) = f x
    rw [map_mul, MonoidHom.mem_ker.mp hk, mul_one]

/-- Theorem 3 and Proposition 5: multiplication on representatives descends. -/
theorem quotient_mk_mul (N : Subgroup G) [N.Normal] (x y : G) :
    QuotientGroup.mk' N (x * y) = QuotientGroup.mk' N x * QuotientGroup.mk' N y :=
  map_mul _ _ _

theorem quotient_mk_inv (N : Subgroup G) [N.Normal] (x : G) :
    QuotientGroup.mk' N x⁻¹ = (QuotientGroup.mk' N x)⁻¹ :=
  map_inv _ _

/-- Proposition 4: equality of representatives is the left-coset relation. -/
theorem coset_eq_iff (N : Subgroup G) (x y : G) :
    (x : G ⧸ N) = (y : G ⧸ N) ↔ x⁻¹ * y ∈ N :=
  QuotientGroup.eq

/-- Theorem 6: normality is exactly the condition for representative-independent multiplication. -/
theorem normal_iff_mul_descends (N : Subgroup G) :
    N.Normal ↔ ∀ a b c d : G, (a : G ⧸ N) = b → (c : G ⧸ N) = d →
      ((a * c : G) : G ⧸ N) = (b * d : G) := by
  constructor
  · intro h a b c d hab hcd
    let := h
    exact (map_mul (QuotientGroup.mk' N) a c).trans
      ((congrArg₂ (· * ·) hab hcd).trans (map_mul (QuotientGroup.mk' N) b d).symm)
  · intro h
    refine ⟨fun n hn g => ?_⟩
    have h₁ : ((1 : G) : G ⧸ N) = n := (coset_eq_iff N 1 n).2 (by simpa)
    have h₂ := h g g 1 n rfl h₁
    have h₃ := h (g * 1) (g * n) g⁻¹ g⁻¹ h₂ rfl
    have hh := (coset_eq_iff N 1 (g * n * g⁻¹)).1 (by simpa using h₃)
    simpa using hh

theorem normal_iff_normalizer (N : Subgroup G) :
    N.Normal ↔ Subgroup.normalizer (N : Set G) = ⊤ :=
  Subgroup.normalizer_eq_top_iff.symm

theorem normal_iff_cosets (N : Subgroup G) :
    N.Normal ↔ ∀ g : G, g • (N : Set G) = MulOpposite.op g • (N : Set G) :=
  normal_iff_eq_cosets N

/-- Proposition 7, the converse to normality of kernels. -/
theorem quotient_kernel (N : Subgroup G) [N.Normal] :
    (QuotientGroup.mk' N).ker = N :=
  QuotientGroup.ker_mk' N

/-- §3.2, Theorem 8 (Lagrange). -/
theorem lagrange [Finite G] (K : Subgroup G) :
    Nat.card K * K.index = Nat.card G :=
  K.card_mul_index

theorem subgroup_order_dvd [Finite G] (K : Subgroup G) :
    Nat.card K ∣ Nat.card G :=
  K.card_subgroup_dvd_card

/-- Corollary 9. -/
theorem element_order_dvd [Finite G] (x : G) : orderOf x ∣ Nat.card G :=
  orderOf_dvd_natCard x

/-- Corollary 10. -/
theorem cyclic_of_prime_order (h : (Nat.card G).Prime) : IsCyclic G := by
  let : Fact (Nat.card G).Prime := ⟨h⟩
  exact isCyclic_of_prime_card rfl

theorem normal_of_index_two (K : Subgroup G) (h : K.index = 2) : K.Normal :=
  Subgroup.normal_of_index_eq_two h

/-- Theorem 11 (Cauchy). -/
theorem cauchy [Finite G] (p : ℕ) [Fact p.Prime] (h : p ∣ Nat.card G) :
    ∃ x : G, orderOf x = p :=
  exists_prime_orderOf_dvd_card' p h

/-- Theorem 12, in the stronger form for any prime power dividing the group order. -/
theorem sylow_existence [Finite G] (p : ℕ) [Fact p.Prime] (a : ℕ)
    (h : p ^ a ∣ Nat.card G) : ∃ K : Subgroup G, Nat.card K = p ^ a :=
  Sylow.exists_subgroup_card_pow_prime p h

/-- Proposition 13: counting the product set does not require it to be a subgroup. -/
theorem product_card (K L : Subgroup G) [Finite K] [Finite L] :
    Nat.card ((K : Set G) * (L : Set G) : Set G) =
      Nat.card K * Nat.card L / Nat.card (K ⊓ L : Subgroup G) := by
  classical
  let I := (fun x : G => (x : G ⧸ L)) '' (K : Set G)
  let q : K ⧸ L.subgroupOf K → I := Quotient.lift
    (fun x : K => ⟨((x : G) : G ⧸ L), x, x.property, rfl⟩)
    (fun a b hab => Subtype.ext (QuotientGroup.eq.mpr
      (show (a : G)⁻¹ * (b : G) ∈ L from (QuotientGroup.leftRel_apply (s := L.subgroupOf K)).mp hab)))
  have hq : Bijective q := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with
      | h a =>
        induction b using Quotient.inductionOn with
        | h b =>
          intro h
          have hab : ((a : G) : G ⧸ L) = (b : G) := congrArg Subtype.val h
          have hm : (a : G)⁻¹ * (b : G) ∈ L := QuotientGroup.eq.mp hab
          exact QuotientGroup.eq.mpr (show a⁻¹ * b ∈ L.subgroupOf K from hm)
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨((⟨x, hx⟩ : K) : K ⧸ L.subgroupOf K), rfl⟩
  have hi : Nat.card I = (L.subgroupOf K).index :=
    (Nat.card_congr (Equiv.ofBijective q hq).symm).trans rfl
  have hs : Nat.card (L.subgroupOf K) = Nat.card (K ⊓ L : Subgroup G) :=
    Nat.card_congr {
      toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Subgroup.card_mul_eq_card_subgroup_mul_card_quotient, hi,
    ← (L.subgroupOf K).card_mul_index, ← hs]
  rw [mul_assoc, Nat.mul_div_cancel_left _ Nat.card_pos, mul_comm]

/-- Proposition 14: the set product is a subgroup exactly when the factors commute as sets. -/
theorem product_subgroup_iff (K L : Subgroup G) :
    (∃ P : Subgroup G, (P : Set G) = (K : Set G) * (L : Set G)) ↔
      (K : Set G) * (L : Set G) = (L : Set G) * (K : Set G) := by
  have reverse_mem (A B : Subgroup G) {g : G} :
      g ∈ (A : Set G) * (B : Set G) → g⁻¹ ∈ (B : Set G) * (A : Set G) := by
    rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨b⁻¹, B.inv_mem hb, a⁻¹, A.inv_mem ha, (mul_inv_rev a b).symm⟩
  constructor
  · rintro ⟨P, hP⟩
    apply Set.Subset.antisymm
    · intro g hg
      have hg' : g⁻¹ ∈ (K : Set G) * (L : Set G) := hP ▸ show g⁻¹ ∈ (P : Set G) from P.inv_mem (show g ∈ (P : Set G) from hP.symm ▸ hg)
      simpa using reverse_mem K L hg'
    · intro g hg
      have hg' := reverse_mem L K hg
      have : g⁻¹ ∈ (P : Set G) := hP.symm ▸ hg'
      exact hP ▸ (show g ∈ (P : Set G) from by simpa using P.inv_mem this)
  · intro h
    refine ⟨{
      carrier := (K : Set G) * (L : Set G)
      one_mem' := ⟨1, K.one_mem, 1, L.one_mem, one_mul 1⟩
      inv_mem' := fun hg => h.symm ▸ reverse_mem K L hg
      mul_mem' := ?_ }, rfl⟩
    rintro x y ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    have hbc : b * c ∈ (L : Set G) * (K : Set G) := ⟨b, hb, c, hc, rfl⟩
    obtain ⟨u, hu, v, hv, huv⟩ := h.symm ▸ hbc
    change u * v = b * c at huv
    exact ⟨a * u, K.mul_mem ha hu, v * d, L.mul_mem hv hd, by
      simpa only [mul_assoc] using congrArg (fun z => a * z * d) huv⟩

/-- Corollary 15: a normalizing subgroup gives a subgroup product. -/
theorem product_of_normalizing_subgroups (K N : Subgroup G)
    (h : K ≤ Subgroup.normalizer (N : Set G)) :
    (↑(K ⊔ N) : Set G) = (K : Set G) * (N : Set G) :=
  Subgroup.coe_mul_of_left_le_normalizer_right K N h

/-- §3.3, Theorem 16 (first isomorphism theorem). -/
noncomputable def firstIso (f : G →* H) : G ⧸ f.ker ≃* f.range :=
  QuotientGroup.quotientKerEquivRange f

theorem firstIso_apply (f : G →* H) (x : G) :
    (firstIso f (QuotientGroup.mk' f.ker x) : H) = f x :=
  rfl

/-- The first isomorphism theorem for surjective maps. -/
noncomputable def firstIsoSurjective (f : G →* H) (hf : Surjective f) : G ⧸ f.ker ≃* H :=
  QuotientGroup.quotientKerEquivOfSurjective f hf

/-- Corollary 17, injectivity and index of the kernel. -/
theorem injective_iff_kernel_trivial (f : G →* H) :
    Injective f ↔ f.ker = ⊥ :=
  (MonoidHom.ker_eq_bot_iff f).symm

theorem kernel_index (f : G →* H) : f.ker.index = Nat.card f.range :=
  Subgroup.index_ker f

/-- Theorem 18 (diamond isomorphism theorem). -/
noncomputable def secondIso (K N : Subgroup G) (h : K ≤ Subgroup.normalizer (N : Set G)) :
    letI := Subgroup.normal_subgroupOf_of_le_normalizer h
    letI := Subgroup.normal_subgroupOf_sup_of_le_normalizer h
    K ⧸ N.subgroupOf K ≃* (K ⊔ N : Subgroup G) ⧸ N.subgroupOf (K ⊔ N) :=
  QuotientGroup.quotientInfEquivProdNormalizerQuotient K N h

/-- Theorem 19 (third isomorphism theorem). -/
def thirdIso (N K : Subgroup G) [N.Normal] [K.Normal] (h : N ≤ K) :
    (G ⧸ N) ⧸ K.map (QuotientGroup.mk' N) ≃* G ⧸ K :=
  QuotientGroup.quotientQuotientEquivQuotient N K h

/-- Theorem 20 (subgroup correspondence), in the direction from ambient to quotient. -/
def fourthIso (N : Subgroup G) [N.Normal] : Set.Ici N ≃o Subgroup (G ⧸ N) :=
  (QuotientGroup.comapMk'OrderIso N).symm

theorem fourthIso_apply (N : Subgroup G) [N.Normal] (K : Set.Ici N) :
    fourthIso N K = (K : Subgroup G).map (QuotientGroup.mk' N) :=
  rfl

theorem fourthIso_preserves_index (N : Subgroup G) [N.Normal] (K L : Set.Ici N) :
    (fourthIso N K).relIndex (fourthIso N L) =
      (K : Subgroup G).relIndex (L : Subgroup G) := by
  rw [fourthIso_apply, fourthIso_apply, Subgroup.relIndex_map_map,
    QuotientGroup.ker_mk', sup_eq_left.mpr K.property, sup_eq_left.mpr L.property]

theorem fourthIso_preserves_normality (N : Subgroup G) [N.Normal] (K : Set.Ici N) :
    (fourthIso N K).Normal ↔ (K : Subgroup G).Normal := by
  rw [fourthIso_apply, ← Subgroup.normal_comap_iff_of_surjective (QuotientGroup.mk'_surjective N),
    QuotientGroup.comap_map_mk', sup_eq_right.mpr K.property]

/-- §3.4, a consequence of the element-order statement in Proposition 21. -/
theorem subgroup_of_prime_order [Finite G] (p : ℕ) [Fact p.Prime] (h : p ∣ Nat.card G) :
    ∃ K : Subgroup G, Nat.card K = p := by
  obtain ⟨x, hx⟩ := cauchy p h
  exact ⟨Subgroup.zpowers x, (Nat.card_zpowers x).trans hx⟩

section Parity

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- §3.5, Proposition 23. -/
theorem sign_mul (σ τ : Equiv.Perm α) :
    Equiv.Perm.sign (σ * τ) = Equiv.Perm.sign σ * Equiv.Perm.sign τ :=
  Equiv.Perm.sign_mul σ τ

/-- Proposition 24. -/
theorem sign_transposition {x y : α} (h : x ≠ y) :
    Equiv.Perm.sign (Equiv.swap x y) = -1 :=
  Equiv.Perm.sign_swap h

theorem sign_onto [Nontrivial α] : Surjective (Equiv.Perm.sign : Equiv.Perm α → ℤˣ) :=
  Equiv.Perm.sign_surjective α

/-- Proposition 25, sign expressed directly in terms of cycle lengths. -/
theorem sign_cycle_lengths (σ : Equiv.Perm α) :
    Equiv.Perm.sign σ = (σ.cycleType.map fun n => -(-1 : ℤˣ) ^ n).prod :=
  Equiv.Perm.sign_of_cycleType' σ

/-- A cycle contributes a minus sign precisely when its length is even. -/
theorem sign_even_cycle_count (σ : Equiv.Perm α) :
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (σ.cycleType.filter Even).card := by
  rw [sign_cycle_lengths]
  induction σ.cycleType using Multiset.induction_on with
  | empty => simp
  | cons n s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih]
    rcases Nat.even_or_odd n with hn | hn
    · simp [hn, hn.neg_one_pow, pow_succ']
    · have hne : ¬ Even n := by
        rcases hn with ⟨k, hk⟩
        rintro ⟨j, hj⟩
        omega
      simp [hne, hn.neg_one_pow]

theorem odd_iff_odd_even_cycle_count (σ : Equiv.Perm α) :
    Equiv.Perm.sign σ = -1 ↔ Odd (σ.cycleType.filter Even).card := by
  rw [sign_even_cycle_count, neg_one_pow_eq_neg_one_iff_odd]
  decide

theorem alternating_order [Nontrivial α] :
    Nat.card (alternatingGroup α) = (Nat.card α).factorial / 2 :=
  nat_card_alternatingGroup

end Parity

end DummitFoote.Chapter03
