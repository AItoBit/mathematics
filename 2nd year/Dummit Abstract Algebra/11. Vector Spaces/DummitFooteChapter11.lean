module
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.TensorAlgebra.Basis
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Dummit and Foote, Abstract Algebra, Chapter 11 -/

@[expose] public section

namespace DummitFoote.Chapter11

open Module
open scoped TensorProduct

section Dimension

variable {F V W U : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
variable [AddCommGroup U] [Module F U]

/-- §11.1, building up an independent set to a basis. -/
noncomputable def extendIndependent (S : Set V) (h : LinearIndepOn F id S) : Basis (h.extend (Set.subset_univ S)) F V :=
  Basis.extend h

theorem basis_exists : ∃ S : Set V, Nonempty (Basis S F V) :=
  Basis.exists_basis F V

/-- A spanning family contains a basis extending any independent subset. -/
noncomputable def basisInsideSpanningSet (S T : Set V)
    (hi : LinearIndepOn F id S) (hST : S ⊆ T) (hT : Submodule.span F T = ⊤) :
    Basis (hi.extend hST) F V :=
  Basis.extendLe hi hST hT.ge

theorem basisInsideSpanningSet_bounds (S T : Set V)
    (hi : LinearIndepOn F id S) (hST : S ⊆ T) (hT : Submodule.span F T = ⊤) :
    S ⊆ Set.range (basisInsideSpanningSet S T hi hST hT) ∧
      Set.range (basisInsideSpanningSet S T hi hST hT) ⊆ T := by
  rw [basisInsideSpanningSet, Basis.range_extendLe]
  exact ⟨hi.subset_extend hST, hi.extend_subset hST⟩

theorem independent_card_le_dimension {ι : Type*} [Fintype ι] [FiniteDimensional F V]
    {v : ι → V} (h : LinearIndependent F v) : Fintype.card ι ≤ finrank F V :=
  h.fintype_card_le_finrank

theorem dimension_le_spanning_card {ι : Type*} [Fintype ι] {v : ι → V}
    (h : Submodule.span F (Set.range v) = ⊤) : finrank F V ≤ Fintype.card ι :=
  finrank_le_of_span_eq_top h

/-- Theorem 6, coordinates on a finite-dimensional vector space. -/
noncomputable def finiteCoordinates [FiniteDimensional F V] :
    V ≃ₗ[F] (Fin (finrank F V) → F) :=
  (Module.finBasis F V).equivFun

theorem quotient_cardinal_dimension (S : Submodule F V) :
    Module.rank F (V ⧸ S) + Module.rank F S = Module.rank F V :=
  S.rank_quotient_add_rank

theorem quotient_dimension [FiniteDimensional F V] (S : Submodule F V) :
    finrank F S + finrank F (V ⧸ S) = finrank F V :=
  (Nat.add_comm _ _).trans S.finrank_quotient_add_finrank

theorem rank_nullity [FiniteDimensional F V] (f : V →ₗ[F] W) :
    finrank F f.range + finrank F f.ker = finrank F V :=
  f.finrank_range_add_finrank_ker

theorem injective_iff_surjective [FiniteDimensional F V] [FiniteDimensional F W]
    (h : finrank F V = finrank F W) (f : V →ₗ[F] W) :
    Function.Injective f ↔ Function.Surjective f :=
  LinearMap.injective_iff_surjective_of_finrank_eq_finrank h

/-- §11.2, matrices of linear maps in chosen bases. -/
noncomputable def matrixCoordinates {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (b : Basis ι F V) (c : Basis κ F W) :
    (V →ₗ[F] W) ≃ₗ[F] Matrix κ ι F :=
  LinearMap.toMatrix b c

theorem matrix_composition {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    [DecidableEq ι] [DecidableEq κ] (b : Basis ι F V) (c : Basis κ F W) (d : Basis τ F U)
    (f : W →ₗ[F] U) (g : V →ₗ[F] W) :
    LinearMap.toMatrix b d (f.comp g) =
      LinearMap.toMatrix c d f * LinearMap.toMatrix b c g :=
  LinearMap.toMatrix_comp b c d f g

theorem hom_dimension [FiniteDimensional F V] [FiniteDimensional F W] :
    finrank F (V →ₗ[F] W) = finrank F V * finrank F W :=
  Module.finrank_linearMap F F V W

theorem tensor_dimension [FiniteDimensional F V] [FiniteDimensional F W] :
    finrank F (V ⊗[F] W) = finrank F V * finrank F W :=
  Module.finrank_tensorProduct

noncomputable def vectorTensorBasis {ι κ : Type*} (b : Basis ι F V) (c : Basis κ F W) :
    Basis (ι × κ) F (V ⊗[F] W) :=
  b.tensorProduct c

noncomputable def scalarExtensionBasis {ι K : Type*} [Field K] [Algebra F K]
    (b : Basis ι F V) : Basis ι K (K ⊗[F] V) :=
  b.baseChange K

theorem scalar_extension_dimension {K : Type*} [Field K] [Algebra F K]
    [FiniteDimensional F V] : finrank K (K ⊗[F] V) = finrank F V :=
  Module.finrank_baseChange

theorem tensor_map_on_vectors {V' W' : Type*} [AddCommGroup V'] [Module F V']
    [AddCommGroup W'] [Module F W'] (f : V →ₗ[F] V') (g : W →ₗ[F] W') (x : V) (y : W) :
    TensorProduct.map f g (x ⊗ₜ[F] y) = f x ⊗ₜ[F] g y :=
  TensorProduct.map_tmul f g x y

open scoped Kronecker in
theorem tensor_matrix_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (b : Basis ι F V) (c : Basis κ F W)
    (f : V →ₗ[F] V) (g : W →ₗ[F] W) :
    LinearMap.toMatrix (b.tensorProduct c) (b.tensorProduct c) (TensorProduct.map f g) =
      LinearMap.toMatrix b b f ⊗ₖ LinearMap.toMatrix c c g :=
  TensorProduct.toMatrix_map b c b c f g

/-- The coordinate functionals form the dual basis. -/
noncomputable def coordinateDualBasis {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι F V) :
    Basis ι F (Module.Dual F V) :=
  b.dualBasis

theorem dual_basis_evaluation {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : Basis ι F V) (i j : ι) :
    coordinateDualBasis b i (b j) = if j = i then 1 else 0 :=
  b.dualBasis_apply_self i j

theorem natural_bidual_injective : Function.Injective (Module.Dual.eval F V) :=
  (Module.Free.chooseBasis F V).eval_injective

noncomputable def naturalBidual [FiniteDimensional F V] :
    V ≃ₗ[F] Module.Dual F (Module.Dual F V) :=
  Module.evalEquiv F V

theorem natural_bidual_apply [FiniteDimensional F V] (v : V) (f : Module.Dual F V) :
    naturalBidual v f = f v :=
  rfl

theorem dual_map_evaluation (f : V →ₗ[F] W) (g : Module.Dual F W) (v : V) :
    f.dualMap g v = g (f v) :=
  rfl

theorem dual_matrix_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (b : Basis ι F V) (c : Basis κ F W) (f : V →ₗ[F] W) :
    LinearMap.toMatrix c.dualBasis b.dualBasis f.dualMap =
      (LinearMap.toMatrix b c f).transpose :=
  LinearMap.toMatrix_transpose (B₁ := b) (B₂ := c) f

theorem dual_map_rank [FiniteDimensional F V] [FiniteDimensional F W] (f : V →ₗ[F] W) :
    finrank F f.dualMap.range = finrank F f.range :=
  LinearMap.finrank_range_dualMap_eq_finrank_range f

theorem row_rank_eq_column_rank {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n F) :
    finrank F (Submodule.span F (Set.range A.row)) =
      finrank F (Submodule.span F (Set.range A.col)) :=
  (Matrix.rank_eq_finrank_span_row A).symm.trans (Matrix.rank_eq_finrank_span_cols A)

end Dimension

section Determinants

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The determinant is alternating and multilinear in the rows. -/
def determinantAlternating : (n → R) [⋀^n]→ₗ[R] R :=
  Matrix.detRowAlternating

theorem determinant_permutation_formula (A : Matrix n n R) :
    A.det = ∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, A (σ i) i :=
  Matrix.det_apply A

theorem determinant_transpose (A : Matrix n n R) : A.transpose.det = A.det :=
  Matrix.det_transpose A

open scoped Matrix in
theorem determinant_zero_iff_nonzero_kernel [IsDomain R] (A : Matrix n n R) :
    A.det = 0 ↔ ∃ x ≠ 0, A *ᵥ x = 0 :=
  (Matrix.exists_mulVec_eq_zero_iff (M := A)).symm

theorem normalized_determinant_unique (f : (n → R) [⋀^n]→ₗ[R] R)
    (hf : f (Pi.basisFun R n) = 1) : f = determinantAlternating := by
  rw [f.eq_smul_basis_det (Pi.basisFun R n), hf, one_smul]
  ext A
  exact Pi.basisFun_det_apply A

theorem determinant_product (A B : Matrix n n R) : (A * B).det = A.det * B.det :=
  Matrix.det_mul A B

open scoped Matrix in
theorem cramer_adjugate (A : Matrix n n R) (b : n → R) :
    Matrix.cramer A b = A.adjugate *ᵥ b :=
  Matrix.cramer_eq_adjugate_mulVec A b

open scoped Matrix in
theorem cramer_scaled_solution (A : Matrix n n R) (b : n → R) :
    A *ᵥ Matrix.cramer A b = A.det • b :=
  Matrix.mulVec_cramer A b

open scoped Matrix in
theorem cramer_of_solution (A : Matrix n n R) (x : n → R) :
    Matrix.cramer A (A *ᵥ x) = A.det • x := by
  rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec]

theorem cofactor_expansion (A : Matrix n n R) (i : n) :
    A.det = ∑ j, A i j * A.adjugate j i :=
  Matrix.det_eq_sum_mul_adjugate_row A i

theorem adjugate_identity (A : Matrix n n R) : A * A.adjugate = A.det • 1 :=
  Matrix.mul_adjugate A

theorem inverse_via_adjugate (A : Matrix n n R) :
    A⁻¹ = Ring.inverse A.det • A.adjugate :=
  Matrix.inv_def A

end Determinants

section Algebras

variable {R M A C : Type*} [CommRing R]
variable [AddCommGroup M] [Module R M] [Ring A] [Algebra R A]
variable [CommRing C] [Algebra R C]

/-- Tensor algebra universal property. -/
def tensorAlgebraExtension : (M →ₗ[R] A) ≃ (TensorAlgebra R M →ₐ[R] A) :=
  TensorAlgebra.lift R

theorem tensor_algebra_extension_apply (f : M →ₗ[R] A) (m : M) :
    tensorAlgebraExtension f (TensorAlgebra.ι R m) = f m :=
  TensorAlgebra.lift_ι_apply f m

noncomputable def tensorAlgebraWords {ι : Type*} (b : Basis ι R M) :
    Basis (List ι) R (TensorAlgebra R M) :=
  b.tensorAlgebra

def symmetricAlgebraExtension : (M →ₗ[R] C) ≃ (SymmetricAlgebra R M →ₐ[R] C) :=
  SymmetricAlgebra.lift

theorem symmetric_algebra_extension_apply (f : M →ₗ[R] C) (m : M) :
    symmetricAlgebraExtension f (SymmetricAlgebra.ι R M m) = f m :=
  SymmetricAlgebra.lift_ι_apply f m

noncomputable def symmetricAlgebraPolynomials {ι : Type*} (b : Basis ι R M) :
    SymmetricAlgebra R M ≃ₐ[R] MvPolynomial ι R :=
  SymmetricAlgebra.equivMvPolynomial b

def exteriorAlgebraExtension :
    {f : M →ₗ[R] A // ∀ m, f m * f m = 0} ≃ (ExteriorAlgebra R M →ₐ[R] A) :=
  ExteriorAlgebra.lift R

theorem exterior_algebra_extension_apply (f : M →ₗ[R] A) (h : ∀ m, f m * f m = 0)
    (m : M) : exteriorAlgebraExtension ⟨f, h⟩ (ExteriorAlgebra.ι R m) = f m :=
  ExteriorAlgebra.lift_ι_apply R f h m

noncomputable def exteriorAlgebraBasis {ι : Type*} [DecidableEq ι] [LinearOrder ι]
    (b : Basis ι R M) : Basis (Finset ι) R (ExteriorAlgebra R M) :=
  b.ExteriorAlgebra

/-- Theorem 36, alternating maps factor through the degree-k exterior power. -/
noncomputable def exteriorPowerExtension {N : Type*} [AddCommGroup N] [Module R N] (k : ℕ) :
    (M [⋀^Fin k]→ₗ[R] N) ≃ₗ[R] ((⋀[R]^k M) →ₗ[R] N) :=
  exteriorPower.alternatingMapLinearEquiv

theorem exterior_power_extension_apply {N : Type*} [AddCommGroup N] [Module R N]
    (k : ℕ) (f : M [⋀^Fin k]→ₗ[R] N) (x : Fin k → M) :
    exteriorPowerExtension k f (exteriorPower.ιMulti R k x) = f x :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti f x

theorem exterior_power_dimension [Nontrivial R] [Module.Free R M] [Module.Finite R M] (k : ℕ) :
    finrank R (⋀[R]^k M) = (finrank R M).choose k :=
  exteriorPower.finrank_eq R M k

end Algebras

end DummitFoote.Chapter11
