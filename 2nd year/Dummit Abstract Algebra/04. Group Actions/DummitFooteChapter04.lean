module
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.ClassEquation
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! # Dummit and Foote, Abstract Algebra, Chapter 4
Group actions, conjugacy, automorphisms, Sylow theory, and alternating groups.
-/

@[expose] public section

namespace DummitFoote.Chapter04

open MulAction Subgroup

variable {G X : Type*} [Group G]

/-- §4.1, Proposition 1, from a permutation representation to a left action. -/
abbrev actionOfRepresentation (f : G →* Equiv.Perm X) : MulAction G X where
  smul g x := f g x
  one_smul x := congrArg (fun p : Equiv.Perm X => p x) f.map_one
  mul_smul g h x := congrArg (fun p : Equiv.Perm X => p x) (f.map_mul g h)

def actionRepresentation : MulAction G X ≃ (G →* Equiv.Perm X) where
  toFun a := @MulAction.toPermHom G X _ a
  invFun := actionOfRepresentation
  left_inv a := by cases a; rfl
  right_inv f := by ext g x; rfl

/-- Proposition 2, the orbit relation as a setoid. -/
theorem orbit_relation (G X : Type*) [Group G] [MulAction G X] (a b : X) :
    (MulAction.orbitRel G X).r a b ↔ ∃ g : G, g • b = a :=
  MulAction.mem_orbit_iff

noncomputable def orbitStabilizer [MulAction G X] (x : X) :
    orbit G x ≃ G ⧸ stabilizer G x :=
  orbitEquivQuotientStabilizer G x

theorem orbit_card [MulAction G X] (x : X) :
    Nat.card (orbit G x) = (stabilizer G x).index :=
  Nat.card_congr (orbitStabilizer x)

/-- §4.2, Theorem 3, transitivity of the left-coset action. -/
theorem coset_transitive (K : Subgroup G) (a b : G ⧸ K) :
    ∃ g : G, g • a = b :=
  exists_smul_eq G a b

theorem coset_stabilizer (K : Subgroup G) :
    stabilizer G ((1 : G) : G ⧸ K) = K := by
  ext g
  rw [mem_stabilizer_iff, MulAction.Quotient.smul_mk, QuotientGroup.eq]
  simp [inv_mem_iff]

theorem coset_kernel (K : Subgroup G) :
    (MulAction.toPermHom G (G ⧸ K)).ker = K.normalCore :=
  K.normalCore_eq_ker.symm

theorem coset_kernel_intersection (K : Subgroup G) :
    (MulAction.toPermHom G (G ⧸ K)).ker = ⨅ g : G, K.map (MulAut.conj g) := by
  rw [coset_kernel, normalCore_eq_iInf_map_conj]

theorem coset_kernel_greatest_normal (K N : Subgroup G) [N.Normal] :
    N ≤ (MulAction.toPermHom G (G ⧸ K)).ker ↔ N ≤ K := by
  rw [coset_kernel, normal_le_normalCore]

/-- Corollary 4, Cayley's theorem via left multiplication on the group itself. -/
noncomputable def cayley : G ≃* (MulAction.toPermHom G G).range :=
  MonoidHom.ofInjective (f := MulAction.toPermHom G G) (by
    intro a b h
    simpa using congrArg (fun p : Equiv.Perm G => p 1) h)

theorem subgroup_of_smallest_prime_index_normal (K : Subgroup G)
    (h : K.index = (Nat.card G).minFac) : K.Normal :=
  K.normal_of_index_eq_minFac_card h

/-- Proposition 6 for the conjugacy class of an element. -/
theorem conjugacy_class_card [Finite G] (g : G) :
    Nat.card (ConjClasses.mk g).carrier = (centralizer ({g} : Set G)).index := by
  rw [← ConjAct.orbit_eq_carrier_conjClasses, orbit_card]
  have hc := (MulAction.stabilizer (ConjAct G) g).index_comap_of_surjective
    (f := ConjAct.toConjAct.toMonoidHom) ConjAct.toConjAct.surjective
  exact hc.symm.trans (congrArg Subgroup.index (centralizer_eq_comap_stabilizer g).symm)

/-- §4.3, Theorem 7, the class equation with noncentral conjugacy classes. -/
theorem class_equation [Finite G] :
    Nat.card (Subgroup.center G) +
      ∑ᶠ c ∈ ConjClasses.noncenter G, Nat.card c.carrier = Nat.card G :=
  Group.nat_card_center_add_sum_card_noncenter_eq_card G

/-- Theorem 8, a nontrivial finite p-group has nontrivial center. -/
theorem pgroup_center_nontrivial {p : ℕ} [Fact p.Prime] [Finite G] [Nontrivial G]
    (h : IsPGroup p G) : Nontrivial (Subgroup.center G) :=
  h.center_nontrivial

theorem prime_order_group_cyclic {p : ℕ} [Fact p.Prime] (h : Nat.card G = p) :
    IsCyclic G :=
  isCyclic_of_prime_card h

/-- Corollary 9, the commutativity of groups of order p squared. -/
theorem prime_square_order_commutative {p : ℕ} [Fact p.Prime] (h : Nat.card G = p ^ 2) :
    IsMulCommutative G :=
  IsPGroup.isMulCommutative_of_card_eq_prime_sq h

/-- Propositions 10–11, conjugation preserves cycle type and cycle type determines conjugacy. -/
theorem symmetric_conjugacy_iff {α : Type*} [Fintype α] [DecidableEq α]
    (σ τ : Equiv.Perm α) : IsConj σ τ ↔ σ.cycleType = τ.cycleType :=
  Equiv.Perm.isConj_iff_cycleType_eq

theorem conjugate_cycle_factor {α : Type*} [Fintype α] [DecidableEq α]
    (σ τ c : Equiv.Perm α) :
    τ * c * τ⁻¹ ∈ (τ * σ * τ⁻¹).cycleFactorsFinset ↔ c ∈ σ.cycleFactorsFinset :=
  Equiv.Perm.mem_cycleFactorsFinset_conj σ τ c

/-- §4.4, Proposition 13, conjugation on a normal subgroup. -/
def normalConjugation (K : Subgroup G) [K.Normal] : G →* MulAut K :=
  MulAut.conjNormal

theorem normalConjugation_apply (K : Subgroup G) [K.Normal] (g : G) (k : K) :
    (normalConjugation K g k : G) = g * (k : G) * g⁻¹ :=
  rfl

noncomputable def conjugateSubgroup (K : Subgroup G) (g : G) :
    K ≃* K.map (MulAut.conj g).toMonoidHom :=
  MulEquiv.subgroupMap (MulAut.conj g) K

/-- Corollary 15, the normalizer modulo the centralizer embeds in the automorphism group. -/
noncomputable def normalizerQuotientEmbedding (K : Subgroup G) :
    let C := (centralizer (K : Set G)).subgroupOf (normalizer (K : Set G))
    letI : C.Normal := by
      change ((centralizer (K : Set G)).subgroupOf (normalizer (K : Set G))).Normal
      rw [← K.normalizerMonoidHom_ker]
      infer_instance
    normalizer (K : Set G) ⧸ C →* MulAut K := by
  dsimp only
  exact QuotientGroup.lift _ K.normalizerMonoidHom (le_of_eq K.normalizerMonoidHom_ker.symm)

theorem normalizerQuotientEmbedding_injective (K : Subgroup G) :
    Function.Injective (normalizerQuotientEmbedding K) :=
  (QuotientGroup.injective_lift_iff _ _ (le_of_eq K.normalizerMonoidHom_ker.symm)).mpr K.normalizerMonoidHom_ker.symm

/-- Proposition 16. -/
noncomputable def cyclicAutomorphisms [IsCyclic G] :
    MulAut G ≃* (ZMod (Nat.card G))ˣ :=
  IsCyclic.mulAutMulEquiv G

theorem cyclic_automorphism_count [Finite G] [IsCyclic G] :
    Nat.card (MulAut G) = Nat.totient (Nat.card G) :=
  IsCyclic.card_mulAut G

section Sylow

variable {p : ℕ} [Fact p.Prime] [Finite G]

omit [Fact p.Prime] [Finite G] in
/-- §4.5, Theorem 18(1). -/
theorem sylow_exists : Nonempty (Sylow p G) :=
  Sylow.nonempty

theorem sylow_conjugate (P Q : Sylow p G) : ∃ g : G, g • P = Q :=
  exists_smul_eq G P Q

theorem psubgroup_le_conjugate (P : Sylow p G) (Q : Subgroup G)
    (hQ : IsPGroup p Q) : ∃ g : G, Q ≤ (g • P : Sylow p G).toSubgroup := by
  obtain ⟨R, hR⟩ := hQ.exists_le_sylow
  obtain ⟨g, rfl⟩ := sylow_conjugate P R
  exact ⟨g, hR⟩

theorem sylow_count_mod : Nat.card (Sylow p G) ≡ 1 [MOD p] :=
  card_sylow_modEq_one p G

theorem sylow_count_index (P : Sylow p G) :
    Nat.card (Sylow p G) = (normalizer (P : Set G)).index :=
  P.card_eq_index_normalizer

theorem sylow_card_and_index (P : Sylow p G) {a m : ℕ}
    (h : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m) :
    Nat.card P = p ^ a ∧ P.toSubgroup.index = m := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < p ^ a := pow_pos hp.pos _
  have hm0 : m ≠ 0 := fun he => hm (he.symm ▸ dvd_zero p)
  have hcard : Nat.card P = p ^ a := by
    rw [P.card_eq_multiplicity, h, Nat.factorization_mul hpos.ne' hm0,
      Finsupp.add_apply, Nat.factorization_pow_self hp,
      Nat.factorization_eq_zero_of_not_dvd hm, add_zero]
  refine ⟨hcard, Nat.eq_of_mul_eq_mul_left hpos ?_⟩
  have hi := P.toSubgroup.card_mul_index
  rw [show Nat.card P.toSubgroup = p ^ a from hcard, h] at hi
  exact hi

theorem sylow_count_dvd (P : Sylow p G) :
    Nat.card (Sylow p G) ∣ P.toSubgroup.index :=
  P.card_dvd_index

theorem sylow_count_dvd_cofactor (P : Sylow p G) {a m : ℕ}
    (h : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m) :
    Nat.card (Sylow p G) ∣ m :=
  (sylow_card_and_index P h hm).2 ▸ sylow_count_dvd P

omit [Fact p.Prime] [Finite G] in
/-- Lemma 19. -/
theorem psubgroup_inf_normalizer (P : Sylow p G) (Q : Subgroup G) (hQ : IsPGroup p Q) :
    Q ⊓ normalizer (P : Set G) = Q ⊓ P.toSubgroup :=
  hQ.inf_normalizer_sylow P

/-- Corollary 20, normality is equivalent to uniqueness. -/
theorem sylow_normal_iff_unique (P : Sylow p G) :
    P.toSubgroup.Normal ↔ Subsingleton (Sylow p G) := by
  constructor
  · intro h
    let := Sylow.unique_of_normal P h
    infer_instance
  · intro h
    let := h
    exact Sylow.normal_of_subsingleton P

theorem sylow_normal_iff_characteristic (P : Sylow p G) :
    P.toSubgroup.Normal ↔ P.toSubgroup.Characteristic :=
  ⟨fun h => P.characteristic_of_normal h, fun h => by let := h; infer_instance⟩

end Sylow

/-- §4.6, Theorem 24. -/
theorem alternating_simple (n : ℕ) (hn : 5 ≤ n) :
    IsSimpleGroup (alternatingGroup (Fin n)) :=
  alternatingGroup.isSimpleGroup (by simpa)

theorem alternating_five_simple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
  alternating_simple 5 le_rfl

end DummitFoote.Chapter04
