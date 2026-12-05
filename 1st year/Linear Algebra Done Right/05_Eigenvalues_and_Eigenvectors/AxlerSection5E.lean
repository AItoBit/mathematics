import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Axler §5E — Commuting operators -/

namespace Axler.Section5E

open Module Module.End
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem commuting_map_preserves_eigenspace (S T : End F V) (h : Commute S T) (a : F) :
    Set.MapsTo S (T.eigenspace a : Set V) (T.eigenspace a : Set V) := by
  intro v hv
  rw [SetLike.mem_coe, mem_eigenspace_iff] at hv ⊢
  have he : S (T v) = T (S v) := LinearMap.congr_fun h.eq v
  rw [← he, hv, map_smul]

theorem common_eigenbasis_implies_commute {ι : Type*} (b : Basis ι F V)
    (S T : End F V) (a c : ι → F)
    (hS : ∀ i, S (b i) = a i • b i) (hT : ∀ i, T (b i) = c i • b i) :
    Commute S T := by
  apply b.ext
  intro i
  change S (T (b i)) = T (S (b i))
  rw [hT, hS, map_smul, map_smul, hS, hT, smul_smul, smul_smul, mul_comm]

theorem shared_eigenvector_sum_product (S T : End F V) (a b : F) (v : V)
    (hs : S.HasEigenvector a v) (ht : T.HasEigenvector b v) :
    (S + T).HasEigenvector (a + b) v ∧ (S * T).HasEigenvector (a * b) v := by
  obtain ⟨hs, hv⟩ := hasEigenvector_iff.mp hs
  have ht := (hasEigenvector_iff.mp ht).1
  rw [mem_eigenspace_iff] at hs ht
  constructor
  · refine ⟨mem_eigenspace_iff.mpr ?_, hv⟩
    change S v + T v = (a + b) • v
    rw [hs, ht, add_smul]
  · refine ⟨mem_eigenspace_iff.mpr ?_, hv⟩
    change S (T v) = (a * b) • v
    rw [ht, map_smul, hs, smul_smul, mul_comm]

theorem commuting_operators_have_common_eigenvector [IsAlgClosed F]
    [FiniteDimensional F V] [Nontrivial V] (S T : End F V) (h : Commute S T) :
    ∃ a b : F, ∃ v : V, S.HasEigenvector a v ∧ T.HasEigenvector b v := by
  obtain ⟨b, hb⟩ := exists_eigenvalue T
  let U := T.eigenspace b
  haveI : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hb
  let R : End F U := S.restrict (commuting_map_preserves_eigenspace S T h b)
  obtain ⟨a, ha⟩ := exists_eigenvalue R
  obtain ⟨v, hv, hn⟩ := ha.exists_hasEigenvector
  have hn' : (v : V) ≠ 0 := fun hz => hn (Subtype.ext hz)
  refine ⟨a, b, v, ⟨mem_eigenspace_iff.mpr ?_, hn'⟩, ⟨v.property, hn'⟩⟩
  exact congrArg Subtype.val (mem_eigenspace_iff.mp hv)

end Axler.Section5E
