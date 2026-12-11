import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic

open MeasureTheory Set
open scoped InnerProductSpace Interval Matrix

namespace DoCarmo.Chapter01

section Curves
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def RegularOn (α : ℝ → E) (I : Set ℝ) : Prop :=
  DifferentiableOn ℝ α I ∧ ∀ t ∈ I, derivWithin α I t ≠ 0

noncomputable def arcLength (α : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ‖deriv α t‖

theorem hasDerivAt_arcLength {α : ℝ → E} (h : Continuous (deriv α)) (a b : ℝ) :
    HasDerivAt (arcLength α a) ‖deriv α b‖ b :=
  intervalIntegral.integral_hasDerivAt_right (h.norm.intervalIntegrable a b)
    h.norm.aestronglyMeasurable.stronglyMeasurableAtFilter h.norm.continuousAt

theorem unit_speed_length {α : ℝ → E} (h : ∀ t, ‖deriv α t‖ = 1) (a b : ℝ) :
    arcLength α a b = b - a := by simp [arcLength, h]

/-- Exercise 1-2.2. At an interior local minimum of distance, the
position vector is perpendicular to the velocity. -/
theorem closest_point_orthogonal {α : ℝ → E} {t : ℝ} {v : E}
    (hv : HasDerivAt α v t) (hmin : IsLocalMin (fun s => ‖α s‖ ^ 2) t) :
    ⟪α t, v⟫_ℝ = 0 := by
  have h := hv.norm_sq.deriv
  rw [hmin.deriv_eq_zero] at h
  linarith

/-- Exercise 1-2.3 for curves defined on the real line. -/
theorem zero_acceleration_affine {α : ℝ → E} (hα : Differentiable ℝ α)
    (hv : Differentiable ℝ (deriv α)) (ha : ∀ t, deriv (deriv α) t = 0) (t : ℝ) :
    α t = α 0 + t • deriv α 0 := by
  have hc (x : ℝ) := is_const_of_deriv_eq_zero hv ha x 0
  have hd (x : ℝ) : HasDerivAt (fun s => α s - s • deriv α 0) 0 x := by
    simpa [hc x] using (hα x).hasDerivAt.sub ((hasDerivAt_id x).smul_const (deriv α 0))
  have h := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) t 0
  simpa [add_comm] using sub_eq_iff_eq_add.mp (by simpa using h : α t - t • deriv α 0 = α 0)

/-- Exercise 1-2.4 for curves defined on the real line. -/
theorem orthogonal_velocity_fixed_normal {α : ℝ → E} (hα : Differentiable ℝ α)
    (v : E) (h : ∀ t, ⟪deriv α t, v⟫_ℝ = 0) (h₀ : ⟪α 0, v⟫_ℝ = 0) (t : ℝ) :
    ⟪α t, v⟫_ℝ = 0 := by
  have hd (x : ℝ) : HasDerivAt (fun s => ⟪α s, v⟫_ℝ) 0 x := by
    simpa [h x] using HasDerivAt.inner ℝ (hα x).hasDerivAt (hasDerivAt_const x v)
  exact (is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) t 0).trans h₀

/-- Exercise 1-2.5. Orthogonal position and velocity give constant radius. -/
theorem constant_radius_iff {α : ℝ → E} (hα : Differentiable ℝ α) :
    (∀ t, ‖α t‖ = ‖α 0‖) ↔ ∀ t, ⟪α t, deriv α t⟫_ℝ = 0 := by
  constructor
  · intro h t
    have hd := (hα t).hasDerivAt.norm_sq.deriv
    simp_rw [h] at hd
    simp at hd
    linarith
  · intro h t
    have hd (x : ℝ) : HasDerivAt (fun s => ‖α s‖ ^ 2) 0 x := by
      simpa [h x] using (hα x).hasDerivAt.norm_sq
    have he := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
      (fun x => (hd x).deriv) t 0
    nlinarith [norm_nonneg (α t), norm_nonneg (α 0)]

/-- The tangent and its derivative are perpendicular for a unit-speed curve. -/
theorem tangent_orthogonal_acceleration {α : ℝ → E}
    (h : ∀ t, ‖deriv α t‖ = 1) (hd : Differentiable ℝ (deriv α)) (t : ℝ) :
    ⟪deriv α t, deriv (deriv α) t⟫_ℝ = 0 :=
  (constant_radius_iff hd).mp (fun s => (h s).trans (h 0).symm) t

noncomputable def curvature (α : ℝ → E) (t : ℝ) : ℝ := ‖deriv (deriv α) t‖

theorem curvature_nonnegative (α : ℝ → E) (t : ℝ) :
    0 ≤ curvature α t := norm_nonneg _

/-- A regular curve with orthogonal position and velocity lies on a sphere
of positive radius. -/
theorem positive_constant_radius_iff {α : ℝ → E} (hα : Differentiable ℝ α)
    (hr : ∀ t, deriv α t ≠ 0) :
    (∃ r > 0, ∀ t, ‖α t‖ = r) ↔ ∀ t, ⟪α t, deriv α t⟫_ℝ = 0 := by
  constructor
  · rintro ⟨r, _, h⟩
    exact (constant_radius_iff hα).mp (fun t => (h t).trans (h 0).symm)
  · intro h
    have hc := (constant_radius_iff hα).mpr h
    refine ⟨‖α 0‖, norm_pos_iff.mpr ?_, hc⟩
    intro hz
    have he : α = fun _ => 0 := by
      funext t
      exact norm_eq_zero.mp (by simpa [hz] using hc t)
    exact hr 0 (by rw [he, deriv_const])

/-- The closest point on a plane with nonzero normal, and its distance
from the origin (Section 1-4, Exercise 2). -/
theorem plane_distance (v : E) (d : ℝ) (hv : v ≠ 0) :
    ∃ p : E, ⟪v, p⟫_ℝ + d = 0 ∧ ‖p‖ = |d| / ‖v‖ ∧
      ∀ q : E, ⟪v, q⟫_ℝ + d = 0 → ‖p‖ ≤ ‖q‖ := by
  have hn := norm_pos_iff.mpr hv
  let p : E := (-d / ‖v‖ ^ 2) • v
  have hp : ⟪v, p⟫_ℝ + d = 0 := by
    rw [show p = (-d / ‖v‖ ^ 2) • v from rfl, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
  have hd : ‖p‖ = |d| / ‖v‖ := by
    dsimp [p]
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (sq_nonneg ‖v‖)]
    field_simp <;> ring
  refine ⟨p, hp, hd, fun q hq => ?_⟩
  rw [hd, div_le_iff₀ hn, mul_comm]
  have he : ⟪v, q⟫_ℝ = -d := by linarith
  simpa only [he, abs_neg] using abs_real_inner_le_norm v q

end Curves

abbrev Vec3 := Fin 3 → ℝ

/-- The cross product is perpendicular to both factors. -/
theorem cross_perpendicular (u v : Vec3) :
    u ⬝ᵥ (u ×₃ v) = 0 ∧ v ⬝ᵥ (u ×₃ v) = 0 :=
  ⟨dot_self_cross u v, dot_cross_self u v⟩

theorem cross_squared (u v : Vec3) :
    (u ×₃ v) ⬝ᵥ (u ×₃ v) = (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 := by
  rw [cross_dot_cross, dotProduct_comm v u, pow_two]

theorem scalar_triple_product (u v w : Vec3) :
    u ⬝ᵥ (v ×₃ w) = Matrix.det ![u, v, w] :=
  triple_product_eq_det u v w

/-- Section 1-4, Exercise 1. Determinants of the two listed ordered bases. -/
theorem exercise_plane_basis_orientation :
    Matrix.det (!![1, 3; 4, 2] : Matrix (Fin 2) (Fin 2) ℝ) = -10 := by
  norm_num [Matrix.det_fin_two]

theorem exercise_space_basis_orientation :
    Matrix.det (!![1, 3, 5; 2, 3, 7; 4, 8, 3] : Matrix (Fin 3) (Fin 3) ℝ) = 39 := by
  rw [Matrix.det_fin_three]
  change (1 : ℝ) * 3 * 3 - 1 * 7 * 8 - 3 * 2 * 3 + 3 * 7 * 4 + 5 * 2 * 8 - 5 * 3 * 4 = 39
  norm_num

/-- Section 1-4, Exercise 2. The plane's normal annihilates displacements in it. -/
theorem plane_normal (v p q : Vec3) (d : ℝ)
    (hp : v ⬝ᵥ p + d = 0) (hq : v ⬝ᵥ q + d = 0) :
    v ⬝ᵥ (p - q) = 0 := by
  rw [dotProduct_sub]
  linarith

/-- Section 1-4, Exercise 6. The proposed parametrization lies in both planes. -/
theorem plane_intersection_param (u v p : Vec3) (t : ℝ) :
    u ⬝ᵥ (p + t • (u ×₃ v)) = u ⬝ᵥ p ∧
    v ⬝ᵥ (p + t • (u ×₃ v)) = v ⬝ᵥ p := by
  simp [dotProduct_add, dotProduct_smul, dot_self_cross, dot_cross_self]

/-- Section 1-2, Exercise 1. At t = 0 the curve starts at (0,1)
with velocity (1,0), the clockwise tangent. -/
theorem clockwise_unit_circle (t : ℝ) :
    Real.sin t ^ 2 + Real.cos t ^ 2 = 1 ∧
    HasDerivAt (fun s => (Real.sin s, Real.cos s)) (Real.cos t, -Real.sin t) t :=
  ⟨Real.sin_sq_add_cos_sq t, (Real.hasDerivAt_sin t).prodMk (Real.hasDerivAt_cos t)⟩

noncomputable def cycloid (t : ℝ) : ℝ × ℝ := (t - Real.sin t, 1 - Real.cos t)

theorem cycloid_velocity (t : ℝ) :
    HasDerivAt cycloid (1 - Real.cos t, Real.sin t) t := by
  simpa [cycloid] using
    ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t)).prodMk
      ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t))

/-- Section 1-3, Exercise 2(a). -/
theorem cycloid_singular_iff (t : ℝ) :
    deriv cycloid t = 0 ↔ ∃ k : ℤ, (k : ℝ) * (2 * Real.pi) = t := by
  rw [(cycloid_velocity t).deriv, ← Real.cos_eq_one_iff]
  constructor
  · intro h
    have h' := congrArg Prod.fst h
    change 1 - Real.cos t = 0 at h'
    linarith
  · intro h
    have hs : Real.sin t = 0 := by nlinarith [Real.sin_sq_add_cos_sq t]
    exact Prod.ext (by simp [h]) (by simp [hs])

/-- Euclidean speed of the cycloid, expressed in its two coordinates. -/
noncomputable def cycloidSpeed (t : ℝ) : ℝ :=
  Real.sqrt ((deriv cycloid t).1 ^ 2 + (deriv cycloid t).2 ^ 2)

theorem cycloid_speed (t : ℝ) :
    cycloidSpeed t = 2 * |Real.sin (t / 2)| := by
  rw [cycloidSpeed, (cycloid_velocity t).deriv]
  have hc := Real.cos_two_mul' (t / 2)
  have he : 2 * (t / 2) = t := by ring
  rw [he] at hc
  have hs := Real.sin_sq_add_cos_sq t
  have h : (1 - Real.cos t) ^ 2 + Real.sin t ^ 2 = (2 * Real.sin (t / 2)) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  rw [h, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]

/-- Section 1-3, Exercise 2(b). The length over one revolution is eight. -/
theorem cycloid_length_one_turn :
    (∫ t in (0 : ℝ)..2 * Real.pi, cycloidSpeed t) = 8 := by
  have he : (∫ t in (0 : ℝ)..2 * Real.pi, cycloidSpeed t) =
      ∫ t in (0 : ℝ)..2 * Real.pi, 2 * Real.sin (t / 2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by positivity)] at ht
    rw [cycloid_speed, abs_of_nonneg]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
  rw [he, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div
    Real.sin (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num [integral_sin]

noncomputable def helix (a b c s : ℝ) : Vec3 :=
  ![a * Real.cos (s / c), a * Real.sin (s / c), b * (s / c)]

noncomputable def helixVelocity (a b c s : ℝ) : Vec3 :=
  ![-a * Real.sin (s / c) / c, a * Real.cos (s / c) / c, b / c]

theorem helix_derivative (a b c s : ℝ) :
    HasDerivAt (helix a b c) (helixVelocity a b c s) s := by
  have h := (hasDerivAt_id s).div_const c
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [helix, helixVelocity, div_eq_mul_inv, mul_assoc, neg_mul] using h.cos.const_mul a
  · simpa [helix, helixVelocity, div_eq_mul_inv, mul_assoc] using h.sin.const_mul a
  · simpa [helix, helixVelocity, div_eq_mul_inv] using h.const_mul b

/-- Section 1-5, Exercise 1(a). The squared Euclidean speed is one. -/
theorem helix_unit_speed (a b c s : ℝ) (hc : c ≠ 0) (h : c ^ 2 = a ^ 2 + b ^ 2) :
    helixVelocity a b c s ⬝ᵥ helixVelocity a b c s = 1 := by
  rw [Matrix.vec3_dotProduct]
  simp only [helixVelocity, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  field_simp
  nlinarith [congrArg (fun x => a ^ 2 * x) (Real.sin_sq_add_cos_sq (s / c))]

/-- Section 1-7, Exercise 3. The signed curvature numerator of the ellipse
is the determinant of its velocity and acceleration. -/
theorem ellipse_curvature_numerator (a b t : ℝ) :
    (-a * Real.sin t) * (-b * Real.sin t) -
      (b * Real.cos t) * (-a * Real.cos t) = a * b := by
  linear_combination a * b * Real.sin_sq_add_cos_sq t

/-- Section 1-7, Exercise 7(a). A curve escaping to infinity in both
directions attains a minimum distance to the origin. -/
theorem closest_point_exists {E : Type*} [NormedAddCommGroup E] {α : ℝ → E}
    (hα : Continuous α)
    (hp : Filter.Tendsto (fun t => ‖α t‖) Filter.atTop Filter.atTop)
    (hm : Filter.Tendsto (fun t => ‖α t‖) Filter.atBot Filter.atTop) :
    ∃ x, ∀ y, ‖α x‖ ≤ ‖α y‖ := by
  apply hα.norm.exists_forall_le
  rw [cocompact_eq_atBot_atTop]
  exact hm.sup hp

/-- The clockwise example traces the entire circle. -/
theorem clockwise_circle_trace (x y : ℝ) :
    (∃ t : ℝ, (Real.sin t, Real.cos t) = (x, y)) ↔ x ^ 2 + y ^ 2 = 1 := by
  constructor
  · rintro ⟨t, ht⟩
    have hx := congrArg Prod.fst ht
    have hy := congrArg Prod.snd ht
    change Real.sin t = x at hx
    change Real.cos t = y at hy
    rw [← hx, ← hy]
    exact Real.sin_sq_add_cos_sq t
  · intro h
    let z : ℂ := ⟨y, x⟩
    have hn : ‖z‖ = 1 := by
      have hs : ‖z‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        change y * y + x * x = 1
        nlinarith
      nlinarith [norm_nonneg z]
    have hz : z ≠ 0 := by
      intro he
      simp [he] at hn
    refine ⟨Complex.arg z, Prod.ext ?_ ?_⟩
    · rw [Complex.sin_arg, hn, div_one]
    · rw [Complex.cos_arg hz, hn, div_one]

/-- Exercise 1-7.7(b). The exponential curve escapes at +∞ but has
no point of minimum distance to the origin. -/
theorem one_sided_escape_counterexample :
    Filter.Tendsto (fun t => ‖Real.exp t‖) Filter.atTop Filter.atTop ∧
      ¬ ∃ x : ℝ, ∀ y, ‖Real.exp x‖ ≤ ‖Real.exp y‖ := by
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine ⟨Real.tendsto_exp_atTop, ?_⟩
  rintro ⟨x, hx⟩
  exact (not_lt_of_ge (hx (x - 1))) (Real.exp_lt_exp.mpr (by linarith))

/-- The binormal of an orthonormal tangent-normal pair has unit squared norm. -/
theorem binormal_unit (t n : Vec3)
    (ht : t ⬝ᵥ t = 1) (hn : n ⬝ᵥ n = 1) (hto : t ⬝ᵥ n = 0) :
    (t ×₃ n) ⬝ᵥ (t ×₃ n) = 1 := by
  rw [cross_squared, ht, hn, hto]
  norm_num

/-- The minus sign in do Carmo's torsion convention, in the Frenet frame.
Here a₂ and a₃ stand for acceleration and its derivative. -/
theorem torsion_from_frenet_jet (t n : Vec3) (κ κ' τ : ℝ)
    (ht : t ⬝ᵥ t = 1) (hn : n ⬝ᵥ n = 1) (hto : t ⬝ᵥ n = 0) (hk : κ ≠ 0) :
    let a₂ := κ • n
    let a₃ := κ' • n + κ • ((-κ) • t - τ • (t ×₃ n));
    -((t ×₃ a₂) ⬝ᵥ a₃) / κ ^ 2 = τ := by
  dsimp only
  have hb : t ×₃ (κ • n) = κ • (t ×₃ n) := by
    ext i
    fin_cases i <;> simp [cross_apply, Pi.smul_apply, smul_eq_mul]
  rw [hb, smul_dotProduct, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_sub, dotProduct_smul, dotProduct_smul,
    dotProduct_comm (t ×₃ n) n, dot_cross_self,
    dotProduct_comm (t ×₃ n) t, dot_self_cross, binormal_unit t n ht hn hto]
  simp only [smul_eq_mul]
  field_simp
  ring

end DoCarmo.Chapter01
