module
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Basic

/-! # Dummit and Foote, Abstract Algebra, Chapter 10 -/

@[expose] public section

namespace DummitFoote.Chapter10

open scoped TensorProduct DirectSum

section Modules

variable {R M N P : Type*} [Ring R]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup P] [Module R P]

/-- §10.1, the submodule criterion. -/
theorem submodule_criterion (S : Set M) :
    (∃ A : Submodule R M, (A : Set M) = S) ↔
      S.Nonempty ∧ ∀ (r : R) (x y : M), x ∈ S → y ∈ S → x + r • y ∈ S := by
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨⟨0, A.zero_mem⟩, fun r x y hx hy => A.add_mem hx (A.smul_mem r hy)⟩
  · rintro ⟨⟨a, ha⟩, h⟩
    have h0 : (0 : M) ∈ S := by simpa using h (-1) a a ha ha
    exact ⟨{
      carrier := S
      zero_mem' := h0
      add_mem' := fun {x y} hx hy => by simpa using h 1 x y hx hy
      smul_mem' := fun r x hx => by simpa using h r 0 x h0 hx }, rfl⟩

/-- §10.2, the quotient operations on representatives. -/
theorem quotient_add_smul (A : Submodule R M) (r : R) (x y : M) :
    A.mkQ (x + y) = A.mkQ x + A.mkQ y ∧ A.mkQ (r • x) = r • A.mkQ x :=
  ⟨map_add _ _ _, map_smul _ _ _⟩

theorem quotient_kernel (A : Submodule R M) : LinearMap.ker A.mkQ = A :=
  Submodule.ker_mkQ A

noncomputable def firstIso (f : M →ₗ[R] N) : (M ⧸ LinearMap.ker f) ≃ₗ[R] LinearMap.range f :=
  f.quotKerEquivRange

noncomputable def secondIso (A B : Submodule R M) :
    (A ⧸ A.comap A.subtype ⊓ B.comap A.subtype) ≃ₗ[R]
      ((A ⊔ B : Submodule R M) ⧸ B.comap (A ⊔ B).subtype) :=
  LinearMap.quotientInfEquivSupQuotient A B

def thirdIso (A B : Submodule R M) (h : A ≤ B) :
    ((M ⧸ A) ⧸ B.map A.mkQ) ≃ₗ[R] (M ⧸ B) :=
  Submodule.quotientQuotientEquivQuotient A B h

def fourthIso (A : Submodule R M) : Submodule R (M ⧸ A) ≃o Set.Ici A :=
  Submodule.comapMkQRelIso A

/-- Proposition 5, the sum of independent submodules has unique coordinates. -/
theorem internal_direct_sum_iff {ι : Type*} [DecidableEq ι] (A : ι → Submodule R M) :
    DirectSum.IsInternal A ↔ iSupIndep A ∧ iSup A = ⊤ :=
  DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top A

/-- §10.3, free modules on arbitrary sets. -/
noncomputable def freeModuleExtension (S : Type*) : (S → M) ≃+ ((S →₀ R) →ₗ[R] M) :=
  Finsupp.lift M R S

theorem free_extension_on_basis {S : Type*} (f : S → M) (s : S) :
    freeModuleExtension (R := R) S f (Finsupp.single s 1) = f s := by
  classical
  simp [freeModuleExtension]

theorem free_extension_unique {S : Type*} (f : S → M) :
    ∃! g : (S →₀ R) →ₗ[R] M, ∀ s, g (Finsupp.single s 1) = f s := by
  refine ⟨freeModuleExtension S f, free_extension_on_basis f, fun g hg => ?_⟩
  apply (freeModuleExtension (R := R) (M := M) S).symm.injective
  funext s
  simpa [freeModuleExtension] using hg s

/-- Theorem 28, covariant Hom preserves exactness when the second map has the expected kernel. -/
theorem hom_into_exact_left {D : Type*} [AddCommGroup D] [Module R D]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (hf : Function.Injective f)
    (hex : Function.Exact f g) :
    Function.Exact (fun h : D →ₗ[R] M => f.comp h)
      (fun h : D →ₗ[R] N => g.comp h) := by
  intro h
  constructor
  · intro hz
    let h' : D →ₗ[R] LinearMap.range f := h.codRestrict _ fun x =>
      (hex (h x)).1 (DFunLike.congr_fun hz x)
    let e := LinearEquiv.ofInjective f hf
    refine ⟨e.symm.toLinearMap.comp h', ?_⟩
    ext x
    exact congrArg Subtype.val (e.apply_symm_apply (h' x))
  · rintro ⟨k, rfl⟩
    ext x
    exact (hex (f (k x))).2 ⟨k x, rfl⟩

/-- Theorem 33, contravariant Hom is left exact. -/
theorem hom_out_exact_left {D : Type*} [AddCommGroup D] [Module R D]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (hg : Function.Surjective g)
    (hex : Function.Exact f g) :
    Function.Exact (fun h : P →ₗ[R] D => h.comp g)
      (fun h : N →ₗ[R] D => h.comp f) := by
  intro h
  constructor
  · intro hz
    have hk : LinearMap.ker g ≤ LinearMap.ker h := by
      intro x hx
      obtain ⟨y, rfl⟩ := (hex x).1 hx
      exact DFunLike.congr_fun hz y
    let e := g.quotKerEquivOfSurjective hg
    refine ⟨((LinearMap.ker g).liftQ h hk).comp e.symm.toLinearMap, ?_⟩
    ext x
    have he : e ((LinearMap.ker g).mkQ x) = g x := rfl
    change (LinearMap.ker g).liftQ h hk (e.symm (g x)) = h x
    rw [← he, e.symm_apply_apply]
    rfl
  · rintro ⟨k, rfl⟩
    ext x
    change k (g (f x)) = 0
    rw [(hex (f x)).2 ⟨x, rfl⟩, map_zero]

theorem exact_iff_range_eq_kernel (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    Function.Exact f g ↔ LinearMap.range f = LinearMap.ker g :=
  LinearMap.exact_iff.trans eq_comm

/-- A section gives the direct-product model of a split short exact sequence. -/
noncomputable def splitExactEquiv (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hf : Function.Injective f) (hex : Function.Exact f g)
    (s : P →ₗ[R] N) (hs : g.comp s = LinearMap.id) :
    (M × P) ≃ₗ[R] N := by
  let F : (M × P) →ₗ[R] N := f.coprod s
  have hgf (m : M) : g (f m) = 0 := (hex (f m)).2 ⟨m, rfl⟩
  have hgs (p : P) : g (s p) = p := DFunLike.congr_fun hs p
  apply LinearEquiv.ofBijective F
  constructor
  · intro a b h
    change f a.1 + s a.2 = f b.1 + s b.2 at h
    have hp : a.2 = b.2 := by
      simpa only [map_add, hgf, hgs, zero_add] using congrArg g h
    exact Prod.ext (hf (add_right_cancel (hp ▸ h))) hp
  · intro n
    have hz : g (n - s (g n)) = 0 := by rw [map_sub, hgs, sub_self]
    obtain ⟨m, hm⟩ := (hex (n - s (g n))).1 hz
    exact ⟨(m, g n), by change f m + s (g n) = n; rw [hm, sub_add_cancel]⟩

theorem projective_lift [Module.Projective R M] (f : N →ₗ[R] P) (g : M →ₗ[R] P)
    (hf : Function.Surjective f) : ∃ h : M →ₗ[R] N, f.comp h = g :=
  Module.projective_lifting_property f g hf

theorem free_is_projective [Module.Free R M] : Module.Projective R M :=
  inferInstance

theorem projective_surjection_splits [Module.Projective R N] (f : M →ₗ[R] N)
    (hf : Function.Surjective f) : ∃ s : N →ₗ[R] M, f.comp s = LinearMap.id :=
  projective_lift f LinearMap.id hf

end Modules

section Tensor

variable {R M N P : Type*} [CommRing R]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup P] [Module R P]

/-- §10.4, the tensor universal property in the commutative-base setting. -/
def tensorUniversal :
    (M →ₗ[R] N →ₗ[R] P) ≃ₗ[R] ((M ⊗[R] N) →ₗ[R] P) :=
  TensorProduct.lift.equiv (RingHom.id R) M N P

theorem tensor_lift_on_pure (f : M →ₗ[R] N →ₗ[R] P) (x : M) (y : N) :
    tensorUniversal f (x ⊗ₜ[R] y) = f x y :=
  rfl

theorem tensor_balanced (r : R) (x : M) (y : N) :
    (r • x) ⊗ₜ[R] y = x ⊗ₜ[R] (r • y) := by
  rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul]

theorem tensor_map_on_pure {M' N' : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] (f : M →ₗ[R] M') (g : N →ₗ[R] N')
    (x : M) (y : N) :
    TensorProduct.map f g (x ⊗ₜ[R] y) = f x ⊗ₜ[R] g y :=
  TensorProduct.map_tmul f g x y

def tensorAssociativity : (M ⊗[R] N) ⊗[R] P ≃ₗ[R] M ⊗[R] (N ⊗[R] P) :=
  TensorProduct.assoc R M N P

def tensorSymmetry : M ⊗[R] N ≃ₗ[R] N ⊗[R] M :=
  TensorProduct.comm R M N

def tensorBinarySum : M ⊗[R] (N × P) ≃ₗ[R] (M ⊗[R] N) × (M ⊗[R] P) :=
  TensorProduct.prodRight R R M N P

/-- Corollary 18, extension of scalars preserves a specified free basis. -/
noncomputable def scalarExtensionBasis {ι A : Type*} [CommRing A] [Algebra R A]
    (b : Module.Basis ι R M) : Module.Basis ι A (A ⊗[R] M) :=
  b.baseChange A

/-- Corollary 19, the product indexing of the tensor basis. -/
noncomputable def tensorBasis {ι κ : Type*} (b : Module.Basis ι R M)
    (c : Module.Basis κ R N) : Module.Basis (ι × κ) R (M ⊗[R] N) :=
  b.tensorProduct c

theorem tensor_projective_is_flat [Module.Projective R M] : Module.Flat R M :=
  inferInstance

theorem tensor_exact_of_flat {Q : Type*} [AddCommGroup Q] [Module R Q] [Module.Flat R Q]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (h : Function.Exact f g) :
    Function.Exact (f.lTensor Q) (g.lTensor Q) :=
  Module.Flat.lTensor_exact Q h

theorem tensor_right_exact {Q : Type*} [AddCommGroup Q] [Module R Q]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (h : Function.Exact f g)
    (hg : Function.Surjective g) : Function.Exact (f.lTensor Q) (g.lTensor Q) :=
  lTensor_exact Q h hg

theorem tensor_preserves_surjectivity {Q : Type*} [AddCommGroup Q] [Module R Q]
    (g : N →ₗ[R] P) (hg : Function.Surjective g) : Function.Surjective (g.lTensor Q) :=
  LinearMap.lTensor_surjective Q hg

theorem tensor_product_projective [Module.Projective R M] [Module.Projective R N] :
    Module.Projective R (M ⊗[R] N) :=
  inferInstance

universe u v in
/-- Proposition 40, the exactness criterion for a flat module over a commutative ring. -/
theorem flat_iff_tensor_exact {R : Type u} {Q : Type v} [CommRing R]
    [AddCommGroup Q] [Module R Q] :
    Module.Flat R Q ↔
      ∀ ⦃A B C : Type (max u v)⦄ [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      [Module R A] [Module R B] [Module R C] ⦃f : A →ₗ[R] B⦄ ⦃g : B →ₗ[R] C⦄,
        Function.Exact f g → Function.Exact (f.lTensor Q) (g.lTensor Q) :=
  Module.Flat.iff_lTensor_exact

theorem tensor_algebra_multiplication {A B : Type*} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (a a' : A) (b b' : B) :
    (a ⊗ₜ[R] b) * (a' ⊗ₜ[R] b') = (a * a') ⊗ₜ[R] (b * b') :=
  Algebra.TensorProduct.tmul_mul_tmul a a' b b'

end Tensor

section Injective

universe u v
variable {R : Type u} {M N Q : Type v} [Ring R] [Small.{v} R]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup Q] [Module R Q]

theorem injective_extend [Module.Injective R Q] (f : M →ₗ[R] N)
    (hf : Function.Injective f) (g : M →ₗ[R] Q) :
    ∃ h : N →ₗ[R] Q, h.comp f = g :=
  Module.Injective.extension_property R Q M N f hf g

theorem baer_criterion : Module.Baer R Q ↔ Module.Injective R Q :=
  Module.Baer.iff_injective

/-- Theorem 38, an embedding into an injective module. -/
theorem exists_injective_embedding :
    ∃ (J : ModuleCat.{v} R) (f : M →ₗ[R] J), Module.Injective R J ∧ Function.Injective f := by
  obtain ⟨p⟩ := CategoryTheory.EnoughInjectives.presentation (ModuleCat.of R M)
  have hj : CategoryTheory.Injective (ModuleCat.of R p.J) := p.injective
  exact ⟨p.J, p.f.hom, Module.injective_module_of_injective_object R p.J,
    (ModuleCat.mono_iff_injective p.f).mp p.mono⟩

end Injective

end DummitFoote.Chapter10
