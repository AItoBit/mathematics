module
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.AnnihilatingPolynomial
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.PID
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.Algebra.Polynomial.Module.FiniteDimensional

/-! # Dummit and Foote, Abstract Algebra, Chapter 12 -/

@[expose] public section

namespace DummitFoote.Chapter12

open Module Polynomial
open scoped DirectSum

section Noetherian

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- §12.1, Theorem 1, expressed as stabilization of increasing chains. -/
theorem noetherian_iff_chain_stabilizes :
    IsNoetherian R M ↔ ∀ f : ℕ →o Submodule R M, ∃ n, ∀ m, n ≤ m → f n = f m :=
  monotone_stabilizes_iff_noetherian.symm

theorem noetherian_iff_maximal_submodule :
    IsNoetherian R M ↔
      ∀ S : Set (Submodule R M), S.Nonempty → ∃ A ∈ S, ∀ B ∈ S, ¬ A < B :=
  set_has_maximal_iff_noetherian.symm

theorem noetherian_iff_finitely_generated_submodules :
    IsNoetherian R M ↔ ∀ N : Submodule R M, N.FG :=
  ⟨fun h => h.noetherian, fun h => ⟨h⟩⟩

end Noetherian

section PID

variable {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable [AddCommGroup M] [Module R M]

theorem pid_ideals_have_maximal (S : Set (Ideal R)) (h : S.Nonempty) :
    ∃ I ∈ S, ∀ J ∈ S, ¬ I < J :=
  set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R) S h

/-- Theorem 4, simultaneous bases making the submodule inclusion diagonal. -/
noncomputable def diagonalSubmoduleInclusion {ι : Type*} [Finite ι]
    (b : Basis ι R M) (N : Submodule R M) :
    Σ k : ℕ, Basis.SmithNormalForm N ι k :=
  N.smithNormalForm b

omit [IsPrincipalIdealRing R] in
/-- Proposition 3, an independent family cannot exceed the rank of a finite free module. -/
theorem independent_card_le_rank {ι : Type*} [Fintype ι] [Module.Finite R M]
    {v : ι → M} (h : LinearIndependent R v) : Fintype.card ι ≤ finrank R M :=
  h.fintype_card_le_finrank

theorem submodule_free [Module.Free R M] [Module.Finite R M] (N : Submodule R M) :
    Module.Free R N :=
  inferInstance

theorem finite_torsion_free_iff_free [Module.Finite R M] :
    Module.IsTorsionFree R M ↔ Module.Free R M := by
  constructor <;> intro h <;> let := h <;> infer_instance

theorem torsion_free_quotient_is_free [Module.Finite R M] :
    Module.Free R (M ⧸ Submodule.torsion R M) :=
  inferInstance

/-- The equal-rank quotient case of the cyclic decomposition of Theorem 5. -/
noncomputable def equalRankCyclicQuotient {ι : Type*} [Finite ι]
    (N : Submodule R M) (b : Basis ι R M) (h : finrank R N = finrank R M) :
    (M ⧸ N) ≃ₗ[R] ∀ i, R ⧸ Ideal.span ({Submodule.smithNormalFormCoeffs b h i} : Set R) :=
  N.quotientEquivPiSpan b h

theorem smith_quotient_coefficients_nonzero {ι : Type*} [Finite ι]
    (N : Submodule R M) (b : Basis ι R M) (h : finrank R N = finrank R M) (i : ι) :
    Submodule.smithNormalFormCoeffs b h i ≠ 0 :=
  Submodule.smithNormalFormCoeffs_ne_zero b h i

/-- The free quotient splits off from a finitely generated PID module. -/
noncomputable def torsionFreeSplit [Module.Finite R M] :
    (Submodule.torsion R M × (M ⧸ Submodule.torsion R M)) ≃ₗ[R] M := by
  let N := Submodule.torsion R M
  let q := N.mkQ
  let s := Classical.choose (LinearMap.exists_rightInverse_of_surjective q (LinearMap.range_eq_top.mpr N.mkQ_surjective))
  have hs := Classical.choose_spec (LinearMap.exists_rightInverse_of_surjective q (LinearMap.range_eq_top.mpr N.mkQ_surjective))
  have hqs (x : M ⧸ N) : q (s x) = x := DFunLike.congr_fun hs x
  let f : (N × (M ⧸ N)) →ₗ[R] M := N.subtype.coprod s
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y hxy
    change (x.1 : M) + s x.2 = (y.1 : M) + s y.2 at hxy
    have hz (z : N) : q z = 0 := (Submodule.Quotient.mk_eq_zero N).mpr z.property
    have hp : x.2 = y.2 := by
      simpa only [map_add, hz, hqs, zero_add] using congrArg q hxy
    exact Prod.ext (Subtype.ext (add_right_cancel (hp ▸ hxy))) hp
  · intro m
    have hzero : q (m - s (q m)) = 0 := by rw [map_sub, hqs, sub_self]
    have hm : m - s (q m) ∈ N := (Submodule.Quotient.mk_eq_zero N).mp hzero
    exact ⟨(⟨_, hm⟩, q m), sub_add_cancel _ _⟩

/-- Theorem 7, the primary components of a torsion module span it and are independent. -/
theorem torsion_primary_components (h : Module.IsTorsion R M) :
    iSupIndep (fun P : IsDedekindDomain.HeightOneSpectrum R =>
      Ideal.primaryComponent M (P : Ideal R)) ∧
    (⨆ P : IsDedekindDomain.HeightOneSpectrum R,
      Ideal.primaryComponent M (P : Ideal R)) = ⊤ :=
  ⟨Ideal.iSupIndep_primaryComponent R M, Ideal.iSup_primaryComponent_eq_top h⟩

noncomputable def primaryDirectSum (h : Module.IsTorsion R M) :
    (⨁ P : IsDedekindDomain.HeightOneSpectrum R, Ideal.primaryComponent M (P : Ideal R)) ≃ₗ[R] M := by
  classical
  let A (P : IsDedekindDomain.HeightOneSpectrum R) := Ideal.primaryComponent M (P : Ideal R)
  exact LinearEquiv.ofBijective (DirectSum.coeLinearMap A)
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top A).mpr
      (torsion_primary_components h))

end PID

universe u in
/-- Theorem 6, elementary-divisor existence over an arbitrary PID. -/
theorem pid_elementary_divisor_decomposition (R : Type u) (M : Type*)
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    ∃ (n : ℕ) (ι : Type u) (_ : Fintype ι) (p : ι → R)
      (_ : ∀ i, Irreducible (p i)) (e : ι → ℕ),
      Nonempty (M ≃ₗ[R] (Fin n →₀ R) × (⨁ i : ι, R ⧸ Submodule.span R {p i ^ e i})) :=
  Module.equiv_free_prod_directSum R M

/-- Corollary 11, the free part and prime-power cyclic parts of a finitely generated abelian group. -/
theorem finitely_generated_abelian_decomposition (G : Type*) [CommGroup G] [Group.FG G] :
    ∃ (ι j : Type) (_ : Fintype ι) (_ : Fintype j) (p : ι → ℕ)
      (_ : ∀ i, (p i).Prime) (e : ι → ℕ),
      Nonempty (G ≃* (j → Multiplicative ℤ) ×
        ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) :=
  CommGroup.equiv_free_prod_prod_multiplicative_zmod G

section Endomorphisms

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable (T : Module.End F V)

lemma polynomial_action_X (v : V) :
    (X : F[X]) • Module.AEval'.of T v = Module.AEval'.of T (T v) :=
  Module.AEval'.X_smul_of T v

theorem minimal_polynomial_generates_annihilator :
    Ideal.span {minpoly F T} = Module.annihilator F[X] (Module.AEval' T) :=
  Polynomial.span_minpoly_eq_annihilator F T

/-- Intertwining linear equivalences induce equivalences of the associated polynomial modules. -/
noncomputable def intertwinerToPolynomialEquiv (S : Module.End F V) (e : V ≃ₗ[F] V)
    (h : ∀ v : V, e (T v) = S (e v)) :
    Module.AEval' T ≃ₗ[F[X]] Module.AEval' S :=
  LinearEquiv.ofAEval T (e.trans (Module.AEval'.of S)) (fun v => by
    change Module.AEval'.of S (e (T v)) = (X : F[X]) • Module.AEval'.of S (e v)
    rw [Module.AEval'.X_smul_of, h])

theorem polynomial_module_is_torsion [FiniteDimensional F V] :
    Module.IsTorsion F[X] (Module.AEval' T) :=
  Module.AEval.isTorsion_of_finiteDimensional F V T

variable [FiniteDimensional F V]

/-- §12.2, Proposition 12. -/
theorem eigenvalue_iff_charpoly_root (a : F) :
    T.HasEigenvalue a ↔ T.charpoly.IsRoot a :=
  T.hasEigenvalue_iff_isRoot_charpoly a

theorem charpoly_root_iff_minpoly_root (a : F) :
    T.charpoly.IsRoot a ↔ (minpoly F T).IsRoot a :=
  (eigenvalue_iff_charpoly_root T a).symm.trans Module.End.hasEigenvalue_iff_isRoot

theorem charpoly_monic : T.charpoly.Monic :=
  LinearMap.charpoly_monic T

theorem charpoly_degree : T.charpoly.natDegree = finrank F V :=
  LinearMap.charpoly_natDegree T

theorem cayley_hamilton : aeval T T.charpoly = 0 :=
  LinearMap.aeval_self_charpoly T

theorem minpoly_divides_charpoly : minpoly F T ∣ T.charpoly :=
  LinearMap.minpoly_dvd_charpoly T

theorem charpoly_conjugacy (e : V ≃ₗ[F] V) : (e.conj T).charpoly = T.charpoly :=
  e.charpoly_conj T

theorem charpoly_product_endomorphism {W : Type*} [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (S : Module.End F W) :
    (T.prodMap S).charpoly = T.charpoly * S.charpoly :=
  LinearMap.charpoly_prodMap T S

/-- The squarefree minimal polynomial criterion at the level of semisimplicity. -/
theorem semisimple_iff_squarefree_minpoly :
    T.IsSemisimple ↔ Squarefree (minpoly F T) :=
  ⟨Module.End.IsSemisimple.minpoly_squarefree,
    fun h => Module.End.isSemisimple_of_squarefree_aeval_eq_zero h (minpoly.aeval F T)⟩

/-- Over an algebraically closed field, a squarefree minimal polynomial gives an eigenbasis. -/
theorem eigenspaces_span_of_squarefree [IsAlgClosed F]
    (h : Squarefree (minpoly F T)) : (⨆ a : F, T.eigenspace a) = ⊤ :=
  ((semisimple_iff_squarefree_minpoly T).2 h).iSup_eigenspace_eq_top

/-- An eigenbasis under the squarefree criterion over an algebraically closed field. -/
theorem exists_eigenbasis_of_squarefree [IsAlgClosed F]
    (h : Squarefree (minpoly F T)) :
    ∃ b : Basis (Σ a : F, Module.Free.ChooseBasisIndex F (T.eigenspace a)) F V,
      ∀ i, T (b i) = i.1 • b i := by
  classical
  have hi : DirectSum.IsInternal T.eigenspace :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨T.eigenspaces_iSupIndep, eigenspaces_span_of_squarefree T h⟩
  let b (a : F) := Module.Free.chooseBasis F (T.eigenspace a)
  exact ⟨hi.collectedBasis b, fun i =>
    Module.End.mem_eigenspace_iff.mp (hi.collectedBasis_mem b i)⟩

end Endomorphisms

section Matrices

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n]

theorem matrix_minpoly_dvd_charpoly (A : Matrix n n F) : minpoly F A ∣ A.charpoly :=
  Matrix.minpoly_dvd_charpoly A

theorem matrix_charpoly_conjugacy (U : (Matrix n n F)ˣ) (A : Matrix n n F) :
    ((U : Matrix n n F) * A * (↑U⁻¹ : Matrix n n F)).charpoly = A.charpoly :=
  by simp

end Matrices

end DummitFoote.Chapter12
