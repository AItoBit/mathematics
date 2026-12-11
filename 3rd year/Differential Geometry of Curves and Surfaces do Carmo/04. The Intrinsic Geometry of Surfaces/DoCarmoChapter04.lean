import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic

open MeasureTheory
open scoped InnerProductSpace Interval

namespace DoCarmo.Chapter04

section InnerProduct
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Section 4-2, Exercise 7. Norm preservation of a linear map determines
inner products by real polarization. -/
theorem linear_preserves_inner_iff_norm (A : E →ₗ[ℝ] F) :
    (∀ x y, ⟪A x, A y⟫_ℝ = ⟪x, y⟫_ℝ) ↔ ∀ x, ‖A x‖ = ‖x‖ := by
  constructor
  · intro h x
    have hs := h x x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hs
    nlinarith [norm_nonneg (A x), norm_nonneg x]
  · intro h x y
    have hs := norm_add_sq_real x y
    have ht := norm_add_sq_real (A x) (A y)
    rw [← map_add, h (x + y), h x, h y] at ht
    linarith

/-- A linear isometry preserves speed and therefore the arc length integral. -/
theorem linear_isometry_arc_length (A : E →ₗᵢ[ℝ] F)
    {γ : ℝ → E} (hγ : Differentiable ℝ γ) (a b : ℝ) :
    (∫ t in a..b, ‖deriv (fun s => A (γ s)) t‖) = ∫ t in a..b, ‖deriv γ t‖ := by
  have h (t : ℝ) : deriv (fun s => A (γ s)) t = A (deriv γ t) :=
    (A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hγ t).hasDerivAt).deriv
  simp only [h, LinearIsometry.norm_map]

/-- The tangent developable of a unit-speed curve has coefficients
E = 1+v²κ², F = 1, G = 1, expressed in terms of tangent and acceleration. -/
theorem tangent_surface_metric (t a : E) (v : ℝ) (ht : ‖t‖ = 1)
    (ha : ⟪t, a⟫_ℝ = 0) :
    ⟪t + v • a, t + v • a⟫_ℝ = 1 + v ^ 2 * ‖a‖ ^ 2 ∧
      ⟪t + v • a, t⟫_ℝ = 1 ∧ ⟪t, t⟫_ℝ = 1 := by
  have hat : ⟪a, t⟫_ℝ = 0 := (real_inner_comm t a).trans ha
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    ha, hat, real_inner_self_eq_norm_sq, ht, one_pow, mul_zero, add_zero, zero_add]
  constructor
  · rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  · simp

/-- Section 4-4, Exercise 4. The derivative of the inner product can be
computed with the tangential derivatives: normal errors pair to zero. -/
theorem metric_compatibility_along_curve {v w : ℝ → E} {t : ℝ}
    {v' w' Dv Dw : E} (hv : HasDerivAt v v' t) (hw : HasDerivAt w w' t)
    (h₁ : ⟪v' - Dv, w t⟫_ℝ = 0) (h₂ : ⟪v t, w' - Dw⟫_ℝ = 0) :
    HasDerivAt (fun s => ⟪v s, w s⟫_ℝ) (⟪Dv, w t⟫_ℝ + ⟪v t, Dw⟫_ℝ) t := by
  simp only [inner_sub_left, inner_sub_right, sub_eq_zero] at h₁ h₂
  simpa only [h₁, h₂, add_comm] using HasDerivAt.inner ℝ hv hw

/-- Section 4-4, Proposition 1. Parallel fields preserve inner product. -/
theorem parallel_inner_constant {v w : ℝ → E}
    (hv : Differentiable ℝ v) (hw : Differentiable ℝ w)
    (h₁ : ∀ t, ⟪deriv v t, w t⟫_ℝ = 0) (h₂ : ∀ t, ⟪v t, deriv w t⟫_ℝ = 0) (t s : ℝ) :
    ⟪v t, w t⟫_ℝ = ⟪v s, w s⟫_ℝ := by
  have hd (x : ℝ) : HasDerivAt (fun y => ⟪v y, w y⟫_ℝ) 0 x := by
    simpa [h₁ x, h₂ x] using HasDerivAt.inner ℝ (hv x).hasDerivAt (hw x).hasDerivAt
  exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) t s

/-- Section 4-4, Exercise 2, at the level of the orthogonal decomposition:
a geodesic that is also asymptotic has zero acceleration. -/
theorem geodesic_asymptotic_zero_acceleration (a n : E) (k : ℝ)
    (hn : ‖n‖ = 1) (hg : a = k • n) (ha : ⟪n, a⟫_ℝ = 0) : a = 0 := by
  rw [hg, real_inner_smul_right, real_inner_self_eq_norm_sq, hn] at ha
  simp [hg, show k = 0 by simpa using ha]

end InnerProduct

/-- The two upper-index Christoffel symbols for one pair of lower indices.
The right-hand sides are the two pairings with the coordinate vectors. -/
noncomputable def christoffelPair (E F G p q : ℝ) : ℝ × ℝ :=
  ((G * p - F * q) / (E * G - F ^ 2), (E * q - F * p) / (E * G - F ^ 2))

/-- The three lower-index pairs in the metric system of Section 4-3. -/
noncomputable def christoffel11 (E F G Eu Ev Fu : ℝ) :=
  christoffelPair E F G (Eu / 2) (Fu - Ev / 2)

noncomputable def christoffel12 (E F G Ev Gu : ℝ) :=
  christoffelPair E F G (Ev / 2) (Gu / 2)

noncomputable def christoffel22 (E F G Gu Fv Gv : ℝ) :=
  christoffelPair E F G (Fv - Gu / 2) (Gv / 2)

theorem christoffel_metric_system (E F G p q : ℝ) (h : E * G - F ^ 2 ≠ 0) :
    let c := christoffelPair E F G p q
    E * c.1 + F * c.2 = p ∧ F * c.1 + G * c.2 = q := by
  dsimp [christoffelPair]
  exact ⟨by field_simp; ring, by field_simp; ring⟩

theorem christoffel_unique (E F G p q x y : ℝ) (h : E * G - F ^ 2 ≠ 0)
    (hx : E * x + F * y = p) (hy : F * x + G * y = q) :
    christoffelPair E F G p q = (x, y) := by
  apply Prod.ext
  · change (G * p - F * q) / (E * G - F ^ 2) = x
    apply (div_eq_iff h).mpr
    rw [← hx, ← hy]
    ring
  · change (E * q - F * p) / (E * G - F ^ 2) = y
    apply (div_eq_iff h).mpr
    rw [← hx, ← hy]
    ring

/-- The isothermal metric has the expected Christoffel symbols. -/
theorem isothermal_christoffel (l lu lv : ℝ) (hl : l ≠ 0) :
    christoffel11 l 0 l lu lv 0 = (lu / (2 * l), -lv / (2 * l)) ∧
    christoffel12 l 0 l lv lu = (lv / (2 * l), lu / (2 * l)) ∧
    christoffel22 l 0 l lu 0 lv = (-lu / (2 * l), lv / (2 * l)) := by
  simp [christoffel11, christoffel12, christoffel22, christoffelPair]
  repeat' constructor <;> field_simp <;> ring

/-- Section 4-3, Exercise 8. The polar coordinate metric is du² + u²dv². -/
theorem polar_christoffel (r : ℝ) (hr : r ≠ 0) :
    christoffelPair 1 0 (r ^ 2) 0 0 = (0, 0) ∧
    christoffelPair 1 0 (r ^ 2) 0 r = (0, 1 / r) ∧
    christoffelPair 1 0 (r ^ 2) (-r) 0 = (-r, 0) := by
  refine ⟨by simp [christoffelPair], ?_, ?_⟩
  · apply christoffel_unique _ _ _ _ _ _ _ (by simpa using pow_ne_zero 2 hr)
    · ring
    · field_simp; ring
  · apply christoffel_unique _ _ _ _ _ _ _ (by simpa using pow_ne_zero 2 hr)
    · ring
    · ring

theorem cartesian_christoffel : christoffelPair 1 0 1 0 0 = (0, 0) := by
  norm_num [christoffelPair]

/-- The curvature expression for the warped metric du² + r(u)² dv².
The numerator uses the derivative of Γ¹₂₂ = −r r′ and the mixed product
−Γ¹₂₂ Γ²₁₂. -/
noncomputable def warpedCurvature (r dr ddr : ℝ) : ℝ :=
  (-(dr ^ 2 + r * ddr) - (-r * dr) * (dr / r)) / r ^ 2

theorem warped_curvature_formula (r dr ddr : ℝ) (hr : r ≠ 0) :
    warpedCurvature r dr ddr = -ddr / r := by
  unfold warpedCurvature
  field_simp
  ring

theorem polar_plane_flat (r : ℝ) (hr : r ≠ 0) :
    warpedCurvature r 1 0 = 0 := by simp [warped_curvature_formula r 1 0 hr]

theorem sphere_warped_curvature (u : ℝ) (hu : Real.sin u ≠ 0) :
    warpedCurvature (Real.sin u) (Real.cos u) (-Real.sin u) = 1 := by
  rw [warped_curvature_formula _ _ _ hu, neg_neg, div_self hu]

/-- Section 4-3, Exercise 6. For the stated first and second fundamental
forms, the extrinsic Gauss determinant is −1, incompatible with flatness. -/
theorem incompatible_flat_fundamental_forms : (0 : ℝ) ≠ (1 * (-1) - 0 ^ 2) / (1 * 1 - 0 ^ 2) := by
  norm_num

/-- Section 4-6, Exercise 2. The two geodesic equations obtained by
inserting the geodesic-polar Christoffel symbols into the coordinate ODE. -/
theorem polar_geodesic_equations (G Gr Gθ r' θ' r'' θ'' : ℝ) (hG : G ≠ 0) :
    (r'' + (christoffelPair 1 0 G (-Gr / 2) (Gθ / 2)).1 * θ' ^ 2 = 0 ∧
      θ'' + 2 * (christoffelPair 1 0 G 0 (Gr / 2)).2 * r' * θ' +
        (christoffelPair 1 0 G (-Gr / 2) (Gθ / 2)).2 * θ' ^ 2 = 0) ↔
    (r'' - Gr / 2 * θ' ^ 2 = 0 ∧ θ'' + Gr / G * r' * θ' + Gθ / (2 * G) * θ' ^ 2 = 0) := by
  have h₁ : christoffelPair 1 0 G (-Gr / 2) (Gθ / 2) =
      (-Gr / 2, Gθ / (2 * G)) := by
    apply christoffel_unique _ _ _ _ _ _ _ (by simpa using hG)
    · ring
    · field_simp; ring
  have h₂ : christoffelPair 1 0 G 0 (Gr / 2) = (0, Gr / (2 * G)) := by
    apply christoffel_unique _ _ _ _ _ _ _ (by simpa using hG)
    · ring
    · field_simp; ring
  rw [h₁, h₂]
  simp only [neg_div, ← sub_eq_add_neg]
  have h₃ : 2 * (Gr / (2 * G)) = Gr / G := by ring
  simp only [sub_eq_add_neg, neg_mul]
  rw [h₃]

/-- Geodesic speed is constant when the tangential acceleration vanishes,
expressed through the orthogonality of acceleration and velocity. -/
theorem geodesic_squared_speed_constant {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ → E}
    (hd : Differentiable ℝ (deriv γ)) (h : ∀ t, ⟪deriv γ t, deriv (deriv γ) t⟫_ℝ = 0)
    (s t : ℝ) : ‖deriv γ s‖ ^ 2 = ‖deriv γ t‖ ^ 2 := by
  have hv (x : ℝ) : HasDerivAt (fun y => ‖deriv γ y‖ ^ 2) 0 x := by
    simpa [h x] using (hd x).hasDerivAt.norm_sq
  exact is_const_of_deriv_eq_zero (fun x => (hv x).differentiableAt)
    (fun x => (hv x).deriv) s t

/-- In conformal coordinates the first-derivative products cancel in
the relevant curvature component. This is the algebraic reduction to
the Laplacian of log l, with lu, lv, luu and lvv the metric derivatives. -/
theorem conformal_log_laplacian_reduction (l lu lv luu lvv : ℝ) (hl : l ≠ 0) :
    ((-(luu * l - lu ^ 2) / (2 * l ^ 2) -
        (lvv * l - lv ^ 2) / (2 * l ^ 2)) +
        ((lu / (2 * l)) * (-lu / (2 * l)) + (lv / (2 * l)) ^ 2) -
        ((lv / (2 * l)) ^ 2 + (-lu / (2 * l)) * (lu / (2 * l)))) / l =
      -((luu / l - (lu / l) ^ 2) + (lvv / l - (lv / l) ^ 2)) / (2 * l) := by
  field_simp
  ring

/-- Section 4-3, Exercise 2. The scalar calculation for the conformal metric
with factor (u²+v²+c)⁻², after substituting the two log-factor derivatives. -/
theorem conformal_example_curvature (u v c : ℝ) (h : u ^ 2 + v ^ 2 + c ≠ 0) :
    let d := u ^ 2 + v ^ 2 + c;
    -((-4 / d + 8 * u ^ 2 / d ^ 2) + (-4 / d + 8 * v ^ 2 / d ^ 2)) /
      (2 * (d ^ 2)⁻¹) = 4 * c := by
  dsimp only
  field_simp
  ring

private theorem log_metric_second_derivative (b x : ℝ) (hb : 0 < b) :
    deriv (deriv (fun t : ℝ => -2 * Real.log (t ^ 2 + b))) x =
      -4 / (x ^ 2 + b) + 8 * x ^ 2 / (x ^ 2 + b) ^ 2 := by
  have hp (t : ℝ) : HasDerivAt (fun z : ℝ => z ^ 2 + b) (2 * t) t := by
    simpa using ((hasDerivAt_id t).pow 2).add_const b
  have hn (t : ℝ) : t ^ 2 + b ≠ 0 := by positivity
  have he : deriv (fun t : ℝ => -2 * Real.log (t ^ 2 + b)) =
      fun t => (-4 * t) / (t ^ 2 + b) := by
    funext t
    rw [(((hp t).log (hn t)).const_mul (-2 : ℝ)).deriv]
    ring
  have hh := (((hasDerivAt_id x).const_mul (-4 : ℝ)).div (hp x) (hn x)).deriv
  simp only [id_eq] at hh
  rw [he, hh]
  field_simp
  ring

/-- The value 4c obtained from the actual log metric derivatives, for c > 0.
Here the log metric factor is −2 log(u²+v²+c). -/
theorem conformal_example_from_derivatives (u v c : ℝ) (hc : 0 < c) :
    -(deriv (deriv (fun t : ℝ => -2 * Real.log (t ^ 2 + (v ^ 2 + c)))) u +
      deriv (deriv (fun t : ℝ => -2 * Real.log (t ^ 2 + (u ^ 2 + c)))) v) /
      (2 * ((u ^ 2 + v ^ 2 + c) ^ 2)⁻¹) = 4 * c := by
  rw [log_metric_second_derivative _ _ (by positivity),
    log_metric_second_derivative _ _ (by positivity)]
  simpa only [← add_assoc, add_comm (v ^ 2) (u ^ 2)] using
    conformal_example_curvature u v c (by positivity)

/-- Section 4-5, Exercise 2. Integrating the torus density K dσ reduces
to the signed cosine integral in the meridian parameter. -/
theorem torus_curvature_meridian_integral (r R : ℝ) (hr : r ≠ 0)
    (hR : ∀ u : ℝ, R + r * Real.cos u ≠ 0) :
    (∫ u in (0 : ℝ)..2 * Real.pi,
      (Real.cos u / (r * (R + r * Real.cos u))) * (r * (R + r * Real.cos u))) = 0 := by
  have he (u : ℝ) :
      (Real.cos u / (r * (R + r * Real.cos u))) * (r * (R + r * Real.cos u)) =
        Real.cos u := div_mul_cancel₀ _ (mul_ne_zero hr (hR u))
  simp only [he, integral_cos, Real.sin_two_pi, Real.sin_zero, sub_zero]

/-- Section 4-5, Exercise 5. The spherical cap area equals the stated angle. -/
theorem spherical_cap_area (φ : ℝ) :
    2 * Real.pi * (∫ θ in (0 : ℝ)..φ, Real.sin θ) = 2 * Real.pi * (1 - Real.cos φ) := by
  simp only [integral_sin, Real.cos_zero]

end DoCarmo.Chapter04
