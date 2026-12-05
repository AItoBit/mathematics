import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Axler §3F — Duality -/

namespace Axler.Section3F

open Module Matrix
variable {F V W : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

theorem dimension_of_dual [FiniteDimensional F V] :
    finrank F (Dual F V) = finrank F V := Module.finrank_linearMap_self F F V

theorem annihilator_dimension [FiniteDimensional F V] (U : Submodule F V) :
    finrank F U + finrank F U.dualAnnihilator = finrank F V :=
  Subspace.finrank_add_finrank_dualAnnihilator_eq U

theorem kernel_of_dual_map (T : V →ₗ[F] W) :
    LinearMap.ker T.dualMap = (LinearMap.range T).dualAnnihilator :=
  T.ker_dualMap_eq_dualAnnihilator_range

theorem range_of_dual_map (T : V →ₗ[F] W) :
    LinearMap.range T.dualMap = (LinearMap.ker T).dualAnnihilator :=
  T.range_dualMap_eq_dualAnnihilator_ker

theorem dual_injective_iff_surjective (T : V →ₗ[F] W) :
    Function.Injective T.dualMap ↔ Function.Surjective T := LinearMap.dualMap_injective_iff

theorem dual_surjective_iff_injective (T : V →ₗ[F] W) :
    Function.Surjective T.dualMap ↔ Function.Injective T := LinearMap.dualMap_surjective_iff

theorem matrix_of_dual_map {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : Basis ι F V) (c : Basis κ F W) (T : V →ₗ[F] W) :
    LinearMap.toMatrix c.dualBasis b.dualBasis T.dualMap = (LinearMap.toMatrix b c T)ᵀ :=
  LinearMap.toMatrix_transpose T

theorem column_rank_equals_row_rank {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ F) :
    finrank F (Submodule.span F (Set.range A.col)) =
      finrank F (Submodule.span F (Set.range A.row)) :=
  (A.rank_eq_finrank_span_cols).symm.trans A.rank_eq_finrank_span_row

end Axler.Section3F
