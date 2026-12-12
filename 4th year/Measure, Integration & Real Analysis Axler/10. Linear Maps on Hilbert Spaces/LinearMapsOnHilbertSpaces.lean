import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Axler, Measure, Integration & Real Analysis, Chapter 10 -/

open Filter
open scoped Topology

namespace Axler.Chapter10

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

theorem adjoint_involution (T : E →L[𝕜] F) : T.adjoint.adjoint = T :=
  ContinuousLinearMap.adjoint_adjoint T

theorem adjoint_composition (S : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (S ∘L T).adjoint = T.adjoint ∘L S.adjoint :=
  ContinuousLinearMap.adjoint_comp S T

/-- Exercise 10A.2. -/
theorem inclusion_adjoint (U : Submodule 𝕜 E) [CompleteSpace U] :
    U.subtypeL.adjoint = U.orthogonalProjection :=
  U.adjoint_subtypeL

/-- Exercise 10A.6. -/
theorem adjoint_norm_squared (T : E →L[𝕜] F) : ‖T.adjoint ∘L T‖ = ‖T‖ ^ 2 := by
  simpa only [pow_two] using T.norm_adjoint_comp_self

/-- Exercise 10A.8(a). -/
theorem left_inverse_iff_adjoint_right_inverse (T : E →L[𝕜] E) :
    (∃ S : E →L[𝕜] E, S ∘L T = ContinuousLinearMap.id 𝕜 E) ↔
    (∃ S : E →L[𝕜] E, T.adjoint ∘L S = ContinuousLinearMap.id 𝕜 E) := by
  constructor
  · rintro ⟨S, h⟩
    exact ⟨S.adjoint, by simpa only [ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_id] using congrArg ContinuousLinearMap.adjoint h⟩
  · rintro ⟨S, h⟩
    exact ⟨S.adjoint, by simpa only [ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_id] using (congrArg ContinuousLinearMap.adjoint h)⟩

/-- Exercise 10B.7. An everywhere-defined symmetric linear map is continuous. -/
theorem symmetric_continuous (T : E →ₗ[𝕜] E)
    (h : ∀ x y, @inner 𝕜 E _ (T x) y = @inner 𝕜 E _ x (T y)) :
    Continuous T := by
  apply T.continuous_of_seq_closed_graph
  intro u x y hx hy
  apply ext_inner_right 𝕜
  intro z
  have h₁ := hy.inner (tendsto_const_nhds (x := z)) (𝕜 := 𝕜)
  have h₂ := hx.inner (tendsto_const_nhds (x := T z)) (𝕜 := 𝕜)
  rw [h x z]
  exact tendsto_nhds_unique h₁ (h₂.congr (fun n ↦ (h (u n) z).symm))

end Axler.Chapter10
