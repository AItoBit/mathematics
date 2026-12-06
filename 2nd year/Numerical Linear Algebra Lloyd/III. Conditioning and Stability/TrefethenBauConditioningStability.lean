import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Trefethen and Bau, Part III: Conditioning and Stability -/

open Matrix Finset
open scoped BigOperators Matrix

namespace TrefethenBau.ConditioningStability

section Conditioning

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The spectral condition number of an invertible linear operator. -/
noncomputable def conditionNumber (A : E ≃L[ℝ] F) : ℝ :=
  ‖(A : E →L[ℝ] F)‖ * ‖(A.symm : F →L[ℝ] E)‖

/-- Lecture 12. Relative sensitivity of an invertible solve to perturbations of the right side. -/
theorem solve_relative_rhs_bound (A : E ≃L[ℝ] F) {x : E} (hx : x ≠ 0) (db : F) :
    ‖A.symm db‖ / ‖x‖ ≤ conditionNumber A * (‖db‖ / ‖A x‖) := by
  have hb : A x ≠ 0 := fun h => hx (A.injective (by simpa using h))
  apply (div_le_iff₀ (norm_pos_iff.mpr hx)).2
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  apply (le_div_iff₀ (norm_pos_iff.mpr hb)).2
  rw [conditionNumber]
  have h₁ := (A.symm : F →L[ℝ] E).le_opNorm db
  have h₂ := (A : E →L[ℝ] F).le_opNorm x
  calc
    ‖A.symm db‖ * ‖A x‖ ≤ (‖(A.symm : F →L[ℝ] E)‖ * ‖db‖) *
        (‖(A : E →L[ℝ] F)‖ * ‖x‖) :=
      mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
    _ = (‖(A : E →L[ℝ] F)‖ * ‖(A.symm : F →L[ℝ] E)‖) * ‖db‖ * ‖x‖ := by ring

/-- Relative sensitivity of multiplication by a fixed invertible operator. -/
theorem apply_relative_input_bound (A : E ≃L[ℝ] F) {x : E} (hx : x ≠ 0) (dx : E) :
    ‖A dx‖ / ‖A x‖ ≤ conditionNumber A * (‖dx‖ / ‖x‖) := by
  simpa [conditionNumber, mul_comm] using solve_relative_rhs_bound A.symm
    (x := A x) (show A x ≠ 0 from fun h => hx (A.injective (by simpa using h))) dx

/-- A relative backward-error certificate for input data. -/
def BackwardAccurate (f : E → F) (x : E) (computed : F) (ε : ℝ) : Prop :=
  ∃ dx, ‖dx‖ ≤ ε * ‖x‖ ∧ computed = f (x + dx)

/-- Lectures 14–15. An operator bound converts a backward error to a forward bound. -/
theorem forward_bound_of_backward {A : E →L[ℝ] F} {x : E} {y : F} {ε : ℝ}
    (h : BackwardAccurate A x y ε) :
    ‖y - A x‖ ≤ ‖A‖ * (ε * ‖x‖) := by
  obtain ⟨dx, hd, rfl⟩ := h
  rw [map_add, add_sub_cancel_left]
  exact (A.le_opNorm dx).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))

/-- For a solve, the residual is exactly the right-hand-side perturbation
that makes the computed vector an exact solution. -/
theorem solve_rhs_backward_iff (A : E →L[ℝ] F) (b : F) (x : E) (ε : ℝ) :
    (∃ db, ‖db‖ ≤ ε * ‖b‖ ∧ A x = b + db) ↔ ‖A x - b‖ ≤ ε * ‖b‖ := by
  constructor
  · rintro ⟨db, h, he⟩
    simpa [he] using h
  · intro h
    exact ⟨A x - b, h, by abel⟩

/-- Lecture 15. A relative backward bound for the right side gives the
condition-number-scaled relative forward bound for the computed solution. -/
theorem solve_forward_of_rhs_backward (A : E ≃L[ℝ] F) {x computed : E} {ε : ℝ}
    (hx : x ≠ 0) (h : ‖A computed - A x‖ ≤ ε * ‖A x‖) :
    ‖computed - x‖ / ‖x‖ ≤ conditionNumber A * ε := by
  have hb : 0 < ‖A x‖ := norm_pos_iff.mpr (fun hz => hx (A.injective (by simpa using hz)))
  calc
    _ ≤ conditionNumber A * (‖A computed - A x‖ / ‖A x‖) := by
      simpa using solve_relative_rhs_bound A hx (A computed - A x)
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).2 h) (show 0 ≤ conditionNumber A from mul_nonneg (norm_nonneg _) (norm_nonneg _))

end Conditioning

section Rounding

/-- Lecture 13. Abstract relative-error model, without overflow or underflow. -/
def RelativeRound (u exact rounded : ℝ) : Prop :=
  ∃ δ, |δ| ≤ u ∧ rounded = exact * (1 + δ)

theorem relativeRound_iff (u exact rounded : ℝ) (hu : 0 ≤ u) :
    RelativeRound u exact rounded ↔ |rounded - exact| ≤ u * |exact| := by
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    rw [show exact * (1 + δ) - exact = exact * δ by ring, abs_mul, mul_comm u]
    exact mul_le_mul_of_nonneg_left hδ (abs_nonneg _)
  · intro h
    by_cases hx : exact = 0
    · have hy : rounded = 0 := by
        exact abs_eq_zero.mp (le_antisymm (by simpa [hx] using h) (abs_nonneg _))
      exact ⟨0, by simpa using hu, by simp [hx, hy]⟩
    · refine ⟨(rounded - exact) / exact, ?_, ?_⟩
      · rw [abs_div, div_le_iff₀ (abs_pos.mpr hx)]
        exact h
      · field_simp; ring

/-- Two relative rounding factors compound to at most `u + v + u*v`. -/
theorem round_twice {u v x y z : ℝ} (h₁ : RelativeRound u x y)
    (h₂ : RelativeRound v y z) : RelativeRound (u + v + u * v) x z := by
  obtain ⟨a, ha, rfl⟩ := h₁
  obtain ⟨b, hb, rfl⟩ := h₂
  refine ⟨a + b + a * b, ?_, by ring⟩
  calc
    |a + b + a * b| ≤ (|a| + |b|) + |a * b| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ u + v + u * v := by
      rw [abs_mul]
      exact add_le_add (add_le_add ha hb) (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))

end Rounding

section MatrixCertificates

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A norm bound on a componentwise-certified triangular solve residual. -/
theorem componentwise_solve_residual {R dR : Matrix n n ℝ} {x b : n → ℝ} {η : ℝ}
    (hsolve : (R + dR) *ᵥ x = b) (hpert : ∀ i j, |dR i j| ≤ η * |R i j|) (i : n) :
    |b i - (R *ᵥ x) i| ≤ η * ∑ j, |R i j| * |x j| := by
  have h := congrFun hsolve i
  rw [add_mulVec, Pi.add_apply] at h
  rw [← h, add_sub_cancel_left]
  change |∑ j, dR i j * x j| ≤ _
  calc
    _ ≤ ∑ j, |dR i j * x j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (η * |R i j|) * |x j| := by
      simp only [abs_mul]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hpert i j) (abs_nonneg _)
    _ = _ := by simp [mul_sum, mul_assoc]

/-- A componentwise perturbation bound preserves triangular sparsity. -/
theorem upperTriangular_perturbation {ι : Type*} [LinearOrder ι]
    {R dR : Matrix ι ι ℝ} (hR : R.IsUpperTriangular) {η : ℝ}
    (hpert : ∀ i j, |dR i j| ≤ η * |R i j|) :
    (R + dR).IsUpperTriangular := by
  intro i j h
  have hr := hR h
  have hd : dR i j = 0 := abs_eq_zero.mp (le_antisymm
    (by simpa [hr] using hpert i j) (abs_nonneg _))
  change R i j + dR i j = 0
  rw [hr, hd, zero_add]

open scoped Matrix.Norms.L2Operator

/-- Lecture 16. A certificate for QR backward error is equivalent to a factorization residual. -/
theorem qr_backward_iff [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (Q : Matrix m m ℝ) (R : Matrix m n ℝ) (η : ℝ) :
    (∃ dA, ‖dA‖ ≤ η * ‖A‖ ∧ A + dA = Q * R) ↔ ‖Q * R - A‖ ≤ η * ‖A‖ := by
  constructor
  · rintro ⟨dA, hd, he⟩
    simpa [← he] using hd
  · intro h
    exact ⟨Q * R - A, h, by abel⟩

omit [Fintype n] in
/-- The perturbation expansion used when composing certified QR and solve stages. -/
theorem qr_combined_backward_error
    (A dA R dR : Matrix m n ℝ) (Q dQ : Matrix m m ℝ)
    (h : A + dA = Q * R) :
    (Q + dQ) * (R + dR) - A = dA + dQ * R + Q * dR + dQ * dR := by
  have hh : Q * R = A + dA := h.symm
  simp only [Matrix.add_mul, Matrix.mul_add, hh]
  abel

/-- Lecture 19. The spectral norm of the normal-equations matrix is squared. -/
theorem gram_spectralNorm [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    ‖Aᴴ * A‖ = ‖A‖ ^ 2 := by
  simpa only [pow_two] using Matrix.l2_opNorm_conjTranspose_mul_self A

end MatrixCertificates

section LeastSquares

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Lecture 18. Difference of two exact least-squares solutions with the same
design operator satisfies the normal equation for the perturbed right side. -/
theorem normalEquation_rhs_difference (A : E →L[𝕜] F) {x₁ x₂ : E} {b₁ b₂ : F}
    (h₁ : A.adjoint (A x₁) = A.adjoint b₁) (h₂ : A.adjoint (A x₂) = A.adjoint b₂) :
    A.adjoint (A (x₂ - x₁)) = A.adjoint (b₂ - b₁) := by simp [h₁, h₂]

/-- Fixed-design absolute sensitivity via a left inverse of the normal operator. -/
theorem normalEquation_rhs_bound (A : E →L[𝕜] F) (G : E →L[𝕜] E)
    (hG : ∀ x, G (A.adjoint (A x)) = x) {x₁ x₂ : E} {b₁ b₂ : F}
    (h₁ : A.adjoint (A x₁) = A.adjoint b₁) (h₂ : A.adjoint (A x₂) = A.adjoint b₂) :
    ‖x₂ - x₁‖ ≤ ‖G.comp A.adjoint‖ * ‖b₂ - b₁‖ := by
  have hd := congrArg G (normalEquation_rhs_difference A h₁ h₂)
  rw [hG] at hd
  simpa only [← ContinuousLinearMap.comp_apply, hd] using (G.comp A.adjoint).le_opNorm (b₂ - b₁)

omit [CompleteSpace E] [CompleteSpace F] in
/-- The fixed-design fitted-response bound, written without the angle parametrization. -/
theorem fittedResponse_relative_bound (A : E →L[𝕜] F) [A.range.HasOrthogonalProjection]
    (b db : F) (hb : A.range.starProjection b ≠ 0) :
    ‖A.range.starProjection (b + db) - A.range.starProjection b‖ / ‖A.range.starProjection b‖
      ≤ ‖b‖ / ‖A.range.starProjection b‖ * (‖db‖ / ‖b‖) := by
  have hn : ‖b‖ ≠ 0 := fun hz => hb (by simp [norm_eq_zero.mp hz])
  rw [map_add, add_sub_cancel_left]
  calc
    _ ≤ ‖db‖ / ‖A.range.starProjection b‖ :=
      div_le_div_of_nonneg_right (A.range.norm_starProjection_apply_le db) (norm_nonneg _)
    _ = _ := by field_simp

omit [CompleteSpace E] [CompleteSpace F] in
theorem fittedResponse_bound_sharp_along_range (A : E →L[𝕜] F)
    [A.range.HasOrthogonalProjection] (b db : F) (hdb : db ∈ A.range) :
    A.range.starProjection (b + db) - A.range.starProjection b = db := by
  rw [map_add, add_sub_cancel_left, Submodule.starProjection_eq_self_iff.mpr hdb]

end LeastSquares
end TrefethenBau.ConditioningStability
