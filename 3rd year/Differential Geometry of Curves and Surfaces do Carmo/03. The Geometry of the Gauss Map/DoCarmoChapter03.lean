import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

open Set MeasureTheory
open scoped Matrix InnerProductSpace Interval

namespace DoCarmo.Chapter03

section Differential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative of a unit normal is perpendicular to the normal. -/
theorem gauss_derivative_tangent {N : ℝ → E} {t : ℝ} {n' : E}
    (hN : HasDerivAt N n' t) (hunit : ∀ s, ‖N s‖ = 1) : ⟪N t, n'⟫_ℝ = 0 := by
  have h := hN.norm_sq.deriv
  simp_rw [hunit] at h
  simp at h
  linarith

/-- Differentiating the orthogonality of a normal and a tangent field. -/
theorem normal_derivative_pairing {N V : ℝ → E} {t : ℝ} {n' v' : E}
    (hN : HasDerivAt N n' t) (hV : HasDerivAt V v' t)
    (ho : ∀ s, ⟪N s, V s⟫_ℝ = 0) :
    -⟪n', V t⟫_ℝ = ⟪N t, v'⟫_ℝ := by
  have hd := (HasDerivAt.inner ℝ hN hV).deriv
  simp_rw [ho] at hd
  simp at hd
  linarith

/-- Meusnier's identity along a unit-speed surface curve: the normal
component of acceleration equals the quadratic form of −dN. -/
theorem normal_curvature_acceleration {γ N : ℝ → E} {t : ℝ} {a n' : E}
    (ha : HasDerivAt (deriv γ) a t) (hN : HasDerivAt N n' t)
    (ho : ∀ s, ⟪N s, deriv γ s⟫_ℝ = 0) :
    -⟪n', deriv γ t⟫_ℝ = ⟪N t, a⟫_ℝ :=
  normal_derivative_pairing hN ha ho

/-- The mixed entries of the differential of the normal agree when the
two mixed derivatives of the parametrization agree. -/
theorem gauss_mixed_symmetry {Nu Nv U V : ℝ → E} {t : ℝ} {nu nv uv : E}
    (hnu : HasDerivAt Nu nu t) (hnv : HasDerivAt Nv nv t)
    (hu : HasDerivAt U uv t) (hv : HasDerivAt V uv t)
    (hN : Nu t = Nv t)
    (h₁ : ∀ s, ⟪Nu s, V s⟫_ℝ = 0) (h₂ : ∀ s, ⟪Nv s, U s⟫_ℝ = 0) :
    ⟪nu, V t⟫_ℝ = ⟪nv, U t⟫_ℝ := by
  have h := normal_derivative_pairing hnu hv h₁
  rw [hN] at h
  linarith [normal_derivative_pairing hnv hu h₂]

/-- Appendix spectral theorem, specialized to real tangent planes. -/
theorem principal_basis [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) :
    ∃ (B : OrthonormalBasis (Fin 2) ℝ E) (κ : Fin 2 → ℝ),
      ∀ i, A (B i) = κ i • B i :=
  ⟨hA.eigenvectorBasis hdim, hA.eigenvalues hdim, hA.apply_eigenvectorBasis hdim⟩

end Differential

/-- The matrix I⁻¹ II of the shape operator −dN in chart coordinates. -/
noncomputable def shapeMatrix (E F G e f g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(G * e - F * f) / (E * G - F ^ 2), (G * f - F * g) / (E * G - F ^ 2);
     (E * f - F * e) / (E * G - F ^ 2), (E * g - F * f) / (E * G - F ^ 2)]

noncomputable def gaussian (E F G e f g : ℝ) : ℝ :=
  (e * g - f ^ 2) / (E * G - F ^ 2)

noncomputable def mean (E F G e f g : ℝ) : ℝ :=
  (G * e - 2 * F * f + E * g) / (2 * (E * G - F ^ 2))

/-- Multiplying the shape matrix by the metric recovers the symmetric
second fundamental form, including in a nonorthogonal chart. -/
theorem metric_mul_shape (E F G e f g : ℝ) (h : E * G - F ^ 2 ≠ 0) :
    !![E, F; F, G] * shapeMatrix E F G e f g = !![e, f; f, g] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, shapeMatrix] <;> field_simp <;> ring

theorem shape_determinant (E F G e f g : ℝ) (h : E * G - F ^ 2 ≠ 0) :
    (shapeMatrix E F G e f g).det = gaussian E F G e f g := by
  simp only [shapeMatrix, gaussian, Matrix.det_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp
  ring

theorem shape_trace (E F G e f g : ℝ) :
    (shapeMatrix E F G e f g).trace / 2 = mean E F G e f g := by
  simp only [shapeMatrix, mean, Matrix.trace_fin_two_of, ← add_div, div_div]
  rw [mul_comm (E * G - F ^ 2) (2 : ℝ)]
  congr 1
  ring

theorem gaussian_orientation_reversal (E F G e f g : ℝ) :
    gaussian E F G (-e) (-f) (-g) = gaussian E F G e f g := by
  unfold gaussian
  ring

theorem mean_orientation_reversal (E F G e f g : ℝ) :
    mean E F G (-e) (-f) (-g) = -mean E F G e f g := by
  unfold mean
  ring

theorem isothermal_mean (l e f g : ℝ) :
    mean l 0 l e f g = (e + g) / (2 * l) := by
  by_cases h : l = 0
  · simp [h, mean]
  · unfold mean
    field_simp
    ring

noncomputable def normalCurvature (k₁ k₂ θ : ℝ) : ℝ :=
  k₁ * Real.cos θ ^ 2 + k₂ * Real.sin θ ^ 2

/-- Euler's curvature bounds in principal coordinates. -/
theorem normal_curvature_bounds (k₁ k₂ θ : ℝ) :
    min k₁ k₂ ≤ normalCurvature k₁ k₂ θ ∧
      normalCurvature k₁ k₂ θ ≤ max k₁ k₂ := by
  unfold normalCurvature
  constructor
  · nlinarith [Real.sin_sq_add_cos_sq θ,
      mul_nonneg (sub_nonneg.mpr (min_le_left k₁ k₂)) (sq_nonneg (Real.cos θ)),
      mul_nonneg (sub_nonneg.mpr (min_le_right k₁ k₂)) (sq_nonneg (Real.sin θ)),
      congrArg (fun x => min k₁ k₂ * x) (Real.sin_sq_add_cos_sq θ)]
  · nlinarith [Real.sin_sq_add_cos_sq θ,
      mul_nonneg (sub_nonneg.mpr (le_max_left k₁ k₂)) (sq_nonneg (Real.cos θ)),
      mul_nonneg (sub_nonneg.mpr (le_max_right k₁ k₂)) (sq_nonneg (Real.sin θ)),
      congrArg (fun x => max k₁ k₂ * x) (Real.sin_sq_add_cos_sq θ)]

/-- Section 3-2, Exercise 5. The angular average of the normal curvature. -/
theorem mean_angular_average (k₁ k₂ : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, normalCurvature k₁ k₂ θ) / Real.pi = (k₁ + k₂) / 2 := by
  unfold normalCurvature
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq]
  · simp
    field_simp [Real.pi_ne_zero]
    ring
  · exact (by fun_prop : Continuous (fun θ => k₁ * Real.cos θ ^ 2)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun θ => k₂ * Real.sin θ ^ 2)).intervalIntegrable _ _

theorem mean_angular_average_shifted (k₁ k₂ α : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, normalCurvature k₁ k₂ (θ + α)) / Real.pi =
      (k₁ + k₂) / 2 := by
  rw [intervalIntegral.integral_comp_add_right]
  unfold normalCurvature
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq]
  · simp only [zero_add, add_comm Real.pi α, Real.cos_add_pi, Real.sin_add_pi, neg_mul,
      mul_neg, neg_neg]
    field_simp [Real.pi_ne_zero]
    ring
  · exact (by fun_prop : Continuous (fun θ => k₁ * Real.cos θ ^ 2)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun θ => k₂ * Real.sin θ ^ 2)).intervalIntegrable _ _

/-- Section 3-2, Exercise 6. Orthogonal directions have constant sum. -/
theorem orthogonal_normal_curvatures (k₁ k₂ θ : ℝ) :
    normalCurvature k₁ k₂ θ + normalCurvature k₁ k₂ (θ + Real.pi / 2) = k₁ + k₂ := by
  simp only [normalCurvature, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_sq]
  linear_combination (k₁ + k₂) * Real.sin_sq_add_cos_sq θ

/-- Section 3-2, Exercise 7. The two diagonal directions are orthogonal
and asymptotic when the principal curvatures have zero sum. -/
theorem minimal_asymptotic_directions (k₁ k₂ : ℝ) (h : k₁ + k₂ = 0) :
    k₁ * (1 : ℝ) ^ 2 + k₂ * (1 : ℝ) ^ 2 = 0 ∧
    k₁ * (1 : ℝ) ^ 2 + k₂ * (-1 : ℝ) ^ 2 = 0 ∧
    (![1, 1] : Fin 2 → ℝ) ⬝ᵥ ![1, -1] = 0 := by
  constructor
  · simpa using h
  · constructor
    · simpa using h
    · norm_num [dotProduct, Fin.sum_univ_two]

/-- Section 3-3, Exercise 1. At the origin of z = axy, I is the
identity and II has mixed coefficient a. -/
theorem saddle_origin_curvatures (a : ℝ) :
    gaussian 1 0 1 0 a 0 = -a ^ 2 ∧ mean 1 0 1 0 a 0 = 0 := by
  norm_num [gaussian, mean]

/-- Section 3-4, Exercise 4. Orthogonality equation for the field (b,−a). -/
theorem orthogonal_field_equation (E F G a b u v : ℝ) :
    E * b * u + F * (b * v + (-a) * u) + G * (-a) * v =
      (E * b - F * a) * u + (F * b - G * a) * v := by ring

/-- The regular ruled surface has Gaussian curvature at most zero
because its second fundamental coefficient in the ruling direction vanishes. -/
theorem ruled_gaussian_nonpos (E F G e f : ℝ) (h : 0 < E * G - F ^ 2) :
    gaussian E F G e f 0 ≤ 0 := by
  unfold gaussian
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg f]) h.le

/-- Section 3-5, Exercise 1. The helicoid has a straight ruling at each u. -/
theorem helicoid_ruling (c u v : ℝ) :
    (![v * Real.cos u, v * Real.sin u, c * u] : Fin 3 → ℝ) =
      ![0, 0, c * u] + v • ![Real.cos u, Real.sin u, 0] := by
  ext i
  fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

section Enneper

abbrev Vec3 := Fin 3 → ℝ

noncomputable def enneper (u v : ℝ) : Vec3 :=
  ![u - u ^ 3 / 3 + u * v ^ 2, v - v ^ 3 / 3 + v * u ^ 2, u ^ 2 - v ^ 2]

def enneperU (u v : ℝ) : Vec3 := ![1 - u ^ 2 + v ^ 2, 2 * u * v, 2 * u]
def enneperV (u v : ℝ) : Vec3 := ![2 * u * v, 1 - v ^ 2 + u ^ 2, -2 * v]
def enneperScale (u v : ℝ) : ℝ := 1 + u ^ 2 + v ^ 2

noncomputable def enneperNormal (u v : ℝ) : Vec3 :=
  (enneperScale u v)⁻¹ • ![-2 * u, 2 * v, 1 - u ^ 2 - v ^ 2]

theorem enneper_partial_u (u v : ℝ) :
    HasDerivAt (fun t => enneper t v) (enneperU u v) u := by
  have h := hasDerivAt_id u
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert (h.sub ((h.pow 3).div_const 3)).add (h.mul_const (v ^ 2)) using 1
    dsimp [enneperU]; ring
  · convert ((h.pow 2).const_mul v).const_add (v - v ^ 3 / 3) using 1
    dsimp [enneperU]; ring
  · convert (h.pow 2).sub_const (v ^ 2) using 1
    dsimp [enneperU]; ring

theorem enneper_partial_v (u v : ℝ) :
    HasDerivAt (enneper u) (enneperV u v) v := by
  have h := hasDerivAt_id v
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert ((h.pow 2).const_mul u).const_add (u - u ^ 3 / 3) using 1
    dsimp [enneperV]; ring
  · convert (h.sub ((h.pow 3).div_const 3)).add (h.mul_const (u ^ 2)) using 1
    dsimp [enneperV]; ring
  · convert (h.pow 2).const_sub (u ^ 2) using 1
    dsimp [enneperV]; ring

/-- Section 3-3, Exercise 5(a). -/
theorem enneper_first_form (u v : ℝ) :
    enneperU u v ⬝ᵥ enneperU u v = enneperScale u v ^ 2 ∧
    enneperU u v ⬝ᵥ enneperV u v = 0 ∧
    enneperV u v ⬝ᵥ enneperV u v = enneperScale u v ^ 2 := by
  simp only [enneperU, enneperV, enneperScale, Matrix.vec3_dotProduct,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact ⟨by ring, by ring, by ring⟩

theorem enneper_cross_normal (u v : ℝ) :
    enneperU u v ×₃ enneperV u v = enneperScale u v ^ 2 • enneperNormal u v := by
  have h : 1 + u ^ 2 + v ^ 2 ≠ 0 := by positivity
  ext i
  fin_cases i <;> simp [cross_apply, enneperNormal, enneperU, enneperV, Pi.smul_apply,
    smul_eq_mul, enneperScale] <;> field_simp <;> ring

theorem enneper_unit_normal (u v : ℝ) :
    enneperNormal u v ⬝ᵥ enneperNormal u v = 1 := by
  have h : 1 + u ^ 2 + v ^ 2 ≠ 0 := by positivity
  simp only [enneperNormal, enneperScale, Pi.smul_apply, smul_eq_mul,
    Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem enneper_partial_uu (u v : ℝ) :
    HasDerivAt (fun t => enneperU t v) ![-2 * u, 2 * v, 2] u := by
  have h := hasDerivAt_id u
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert ((h.pow 2).const_sub 1).add_const (v ^ 2) using 1
    dsimp; ring
  · convert (h.const_mul 2).mul_const v using 1
    simp
  · simpa using h.const_mul 2

theorem enneper_partial_uv (u v : ℝ) :
    HasDerivAt (enneperU u) ![2 * v, 2 * u, 0] v := by
  have h := hasDerivAt_id v
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert (h.pow 2).const_add (1 - u ^ 2) using 1
    dsimp; ring
  · simpa using h.const_mul (2 * u)
  · exact hasDerivAt_const v (2 * u)

theorem enneper_partial_vv (u v : ℝ) :
    HasDerivAt (enneperV u) ![2 * u, -2 * v, -2] v := by
  have h := hasDerivAt_id v
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa using h.const_mul (2 * u)
  · convert ((h.pow 2).const_sub 1).add_const (u ^ 2) using 1
    dsimp; ring
  · simpa [enneperV, neg_mul] using h.const_mul (-2 : ℝ)

/-- Section 3-3, Exercise 5(b), pairing the second partials with the unit normal. -/
theorem enneper_second_form (u v : ℝ) :
    enneperNormal u v ⬝ᵥ ![-2 * u, 2 * v, 2] = 2 ∧
    enneperNormal u v ⬝ᵥ ![2 * v, 2 * u, 0] = 0 ∧
    enneperNormal u v ⬝ᵥ ![2 * u, -2 * v, -2] = -2 := by
  have h : 1 + u ^ 2 + v ^ 2 ≠ 0 := by positivity
  simp only [enneperNormal, enneperScale, Pi.smul_apply, smul_eq_mul,
    Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact ⟨by field_simp; ring, by ring, by field_simp; ring⟩

/-- Section 3-3, Exercise 5(c–d). The shape matrix is diagonal in the
parametrization's basis, with the claimed principal curvatures. -/
theorem enneper_principal_matrix (u v : ℝ) :
    shapeMatrix (enneperScale u v ^ 2) 0 (enneperScale u v ^ 2) 2 0 (-2) =
      !![2 / enneperScale u v ^ 2, 0; 0, -2 / enneperScale u v ^ 2] := by
  have h : enneperScale u v ≠ 0 := by unfold enneperScale; positivity
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shapeMatrix] <;> field_simp <;> ring

/-- Section 3-3, Exercise 5(e), the pointwise condition on a tangent direction. -/
theorem enneper_asymptotic_directions (du dv : ℝ) :
    2 * du ^ 2 - 2 * dv ^ 2 = 0 ↔ du = dv ∨ du = -dv := by
  have h : 2 * du ^ 2 - 2 * dv ^ 2 = 2 * ((du - dv) * (du + dv)) := by ring
  rw [h, mul_eq_zero, mul_eq_zero]
  simp [sub_eq_zero, add_eq_zero_iff_eq_neg]

end Enneper
end DoCarmo.Chapter03
