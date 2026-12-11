import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

open Set Filter MeasureTheory
open scoped Matrix InnerProductSpace Topology

namespace DoCarmo.Chapter02

abbrev Vec3 := Fin 3 → ℝ

section Graph
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The graph chart and its inverse are the graph map and the first projection. -/
def graphChart (f : X → ℝ) (hf : Continuous f) (U : Set X) :
    U ≃ₜ {p : X × ℝ | p.1 ∈ U ∧ p.2 = f p.1} where
  toFun x := ⟨(x, f x), x.property, rfl⟩
  invFun p := ⟨p.val.1, p.property.1⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl p.property.2.symm)
  continuous_toFun := (continuous_subtype_val.prodMk (hf.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _

/-- The derivative of the graph map is injective, and its image is the graph
of the derivative of the height function. -/
theorem graph_derivative {f : X → ℝ} {L : X →L[ℝ] ℝ} {x : X}
    (hf : HasFDerivAt f L x) :
    HasFDerivAt (fun y => (y, f y)) ((ContinuousLinearMap.id ℝ X).prod L) x ∧
      Function.Injective ((ContinuousLinearMap.id ℝ X).prod L) := by
  refine ⟨(hasFDerivAt_id x).prodMk hf, ?_⟩
  intro y z h
  exact congrArg Prod.fst h

/-- Section 2-4, Exercise 3, expressed as an affine graph. -/
theorem tangent_graph_equation (f : X → ℝ) (L : X →L[ℝ] ℝ) (x y : X) (z : ℝ) :
    (∃ v : X, (y, z) = (x + v, f x + L v)) ↔ z = f x + L (y - x) := by
  constructor
  · rintro ⟨v, h⟩
    have hy : y = x + v := congrArg Prod.fst h
    have hz : z = f x + L v := congrArg Prod.snd h
    rw [hy, add_sub_cancel_left]
    exact hz
  · intro h
    exact ⟨y - x, Prod.ext (by change y = x + (y - x); rw [add_comm x, sub_add_cancel]) h⟩

end Graph

section LevelSets
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every velocity of a curve lying on a level set lies in the kernel of
the defining function's derivative. -/
theorem level_tangent_in_kernel {f : X → ℝ} {L : X →L[ℝ] ℝ}
    {γ : ℝ → X} {t : ℝ} {v : X} {c : ℝ}
    (hf : HasFDerivAt f L (γ t)) (hγ : HasDerivAt γ v t)
    (hc : ∀ s, f (γ s) = c) : L v = 0 := by
  have hd := (hf.comp_hasDerivAt t hγ).deriv
  have he : f ∘ γ = fun _ => c := funext hc
  simpa [he] using hd.symm

/-- The implicit-function chart on a regular level set fixes the level
coordinate and uses the derivative's kernel as local parameters. -/
theorem level_chart_preserves_value [CompleteSpace X]
    {f : X → ℝ} {L : X →L[ℝ] ℝ} {p : X}
    (hf : HasStrictFDerivAt f L p) (hr : LinearMap.range L = ⊤) :
    ∀ᶠ k : LinearMap.ker L in 𝓝 0,
      f (hf.implicitFunction f L hr (f p) k) = f p := by
  have h : Tendsto (fun k : LinearMap.ker L => (f p, k)) (𝓝 0) (𝓝 (f p, 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact h.eventually (hf.map_implicitFunction_eq hr)

theorem level_chart_recovers_nearby_points [CompleteSpace X]
    {f : X → ℝ} {L : X →L[ℝ] ℝ} {p : X}
    (hf : HasStrictFDerivAt f L p) (hr : LinearMap.range L = ⊤) :
    ∀ᶠ x in 𝓝 p, f x = f p →
      hf.implicitFunction f L hr (f p) (hf.implicitToPartialHomeomorph f L hr x).2 = x := by
  filter_upwards [hf.eq_implicitFunction hr] with x hx he
  rwa [he] at hx

end LevelSets

/-- Section 2-2, Exercise 8, stated for the differential's two columns. -/
theorem regular_columns_iff_cross_ne_zero (u v : Vec3) :
    LinearIndependent ℝ ![u, v] ↔ u ×₃ v ≠ 0 :=
  crossProduct_ne_zero_iff_linearIndependent.symm

def firstE (u : Vec3) : ℝ := u ⬝ᵥ u
def firstF (u v : Vec3) : ℝ := u ⬝ᵥ v
def firstG (v : Vec3) : ℝ := v ⬝ᵥ v

theorem regular_differential_iff (u v : Vec3) :
    Function.Injective (Fintype.linearCombination ℝ ![u, v]) ↔ u ×₃ v ≠ 0 := by
  rw [← linearIndependent_iff_injective_fintypeLinearCombination]
  exact regular_columns_iff_cross_ne_zero u v

theorem first_fundamental_form (u v : Vec3) (a b : ℝ) :
    (a • u + b • v) ⬝ᵥ (a • u + b • v) =
      firstE u * a ^ 2 + 2 * firstF u v * a * b + firstG v * b ^ 2 := by
  simp only [firstE, firstF, firstG, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm v u]
  ring

theorem first_form_determinant (u v : Vec3) :
    firstE u * firstG v - firstF u v ^ 2 = (u ×₃ v) ⬝ᵥ (u ×₃ v) := by
  rw [cross_dot_cross, firstE, firstF, firstG, dotProduct_comm v u, pow_two]

theorem first_form_determinant_pos (u v : Vec3) :
    0 < firstE u * firstG v - firstF u v ^ 2 ↔ u ×₃ v ≠ 0 := by
  rw [first_form_determinant]
  have hn : 0 ≤ (u ×₃ v) ⬝ᵥ (u ×₃ v) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg ((u ×₃ v) i)
  have he : ((u ×₃ v) ⬝ᵥ (u ×₃ v)) = 0 ↔ u ×₃ v = 0 := by
    unfold dotProduct
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg ((u ×₃ v) i))]
    simp [funext_iff]
  exact (lt_iff_le_and_ne.trans (and_iff_right hn)).trans (not_congr (eq_comm.trans he))

noncomputable def areaDensity (u v : Vec3) : ℝ :=
  Real.sqrt (firstE u * firstG v - firstF u v ^ 2)

/-- Section 2-5, Exercise 5. The graph area density is the stated integrand. -/
theorem graph_area_density (fx fy : ℝ) :
    areaDensity ![1, 0, fx] ![0, 1, fy] = Real.sqrt (1 + fx ^ 2 + fy ^ 2) := by
  unfold areaDensity firstE firstF firstG
  simp only [Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  congr 1
  ring

theorem graph_area_integral (Q : Set (ℝ × ℝ)) (fx fy : ℝ × ℝ → ℝ) :
    (∫ p in Q, areaDensity ![1, 0, fx p] ![0, 1, fy p]) =
      ∫ p in Q, Real.sqrt (1 + fx p ^ 2 + fy p ^ 2) := by
  simp only [graph_area_density]

/-- The ordered chart normal multiplies by the coordinate Jacobian. -/
theorem change_of_normal (u v : Vec3) (a b c d : ℝ) :
    (a • u + b • v) ×₃ (c • u + d • v) = (a * d - b * c) • (u ×₃ v) := by
  ext i
  fin_cases i <;> simp [cross_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Section 2-3, Exercise 1. Negation is a smooth involution of the unit sphere. -/
theorem antipodal_preserves_sphere (p : Vec3) : firstE (-p) = firstE p := by
  simp [firstE]

theorem antipodal_involution : Function.Involutive (fun p : Vec3 => -p) :=
  neg_neg

/-- Section 2-2, Exercise 4. The level set of z² at zero is the plane z=0. -/
theorem squared_height_zero (p : Vec3) : p 2 ^ 2 = 0 ↔ p 2 = 0 :=
  sq_eq_zero_iff

theorem squared_height_derivative_zero {z : ℝ} (hz : z ^ 2 = 0) :
    HasDerivAt (fun x : ℝ => x ^ 2) 0 z := by
  have h := (hasDerivAt_id z).pow 2
  have hz' := sq_eq_zero_iff.mp hz
  simpa [hz'] using h

section SphereMetric

noncomputable def sphereU (u v : ℝ) : Vec3 :=
  ![Real.cos u * Real.cos v, Real.cos u * Real.sin v, -Real.sin u]

noncomputable def sphereV (u v : ℝ) : Vec3 :=
  ![-Real.sin u * Real.sin v, Real.sin u * Real.cos v, 0]

/-- The sphere special case of Section 2-5, Exercise 1(a). -/
theorem sphere_metric (u v : ℝ) :
    firstE (sphereU u v) = 1 ∧ firstF (sphereU u v) (sphereV u v) = 0 ∧
      firstG (sphereV u v) = Real.sin u ^ 2 := by
  simp only [firstE, firstF, firstG, sphereU, sphereV, Matrix.vec3_dotProduct,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination Real.cos u ^ 2 * Real.sin_sq_add_cos_sq v + Real.sin_sq_add_cos_sq u
  · ring
  · linear_combination Real.sin u ^ 2 * Real.sin_sq_add_cos_sq v

theorem sphere_chart_has_rank_two {u v : ℝ} (h : Real.sin u ≠ 0) :
    sphereU u v ×₃ sphereV u v ≠ 0 := by
  intro hz
  have hd := first_form_determinant (sphereU u v) (sphereV u v)
  obtain ⟨hE, hF, hG⟩ := sphere_metric u v
  simp [hE, hF, hG, hz, h] at hd

noncomputable def spherePoint (u v : ℝ) : Vec3 :=
  ![Real.sin u * Real.cos v, Real.sin u * Real.sin v, Real.cos u]

theorem sphere_partial_u (u v : ℝ) : HasDerivAt (fun s => spherePoint s v) (sphereU u v) u := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_sin u).mul_const (Real.cos v)
  · exact (Real.hasDerivAt_sin u).mul_const (Real.sin v)
  · exact Real.hasDerivAt_cos u

theorem sphere_partial_v (u v : ℝ) : HasDerivAt (spherePoint u) (sphereV u v) v := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [sphereV, mul_neg, neg_mul] using (Real.hasDerivAt_cos v).const_mul (Real.sin u)
  · exact (Real.hasDerivAt_sin v).const_mul (Real.sin u)
  · exact hasDerivAt_const v (Real.cos u)

theorem sphere_area_density (u v : ℝ) :
    areaDensity (sphereU u v) (sphereV u v) = |Real.sin u| := by
  obtain ⟨hE, hF, hG⟩ := sphere_metric u v
  simp [areaDensity, hE, hF, hG, Real.sqrt_sq_eq_abs]

noncomputable def ellipsoidPoint (a b c u v : ℝ) : Vec3 :=
  ![a * (Real.sin u * Real.cos v), b * (Real.sin u * Real.sin v), c * Real.cos u]

noncomputable def ellipsoidU (a b c u v : ℝ) : Vec3 :=
  ![a * (Real.cos u * Real.cos v), b * (Real.cos u * Real.sin v), -c * Real.sin u]

noncomputable def ellipsoidV (a b u v : ℝ) : Vec3 :=
  ![-a * (Real.sin u * Real.sin v), b * (Real.sin u * Real.cos v), 0]

theorem ellipsoid_partial_u (a b c u v : ℝ) :
    HasDerivAt (fun s => ellipsoidPoint a b c s v) (ellipsoidU a b c u v) u := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact ((Real.hasDerivAt_sin u).mul_const (Real.cos v)).const_mul a
  · exact ((Real.hasDerivAt_sin u).mul_const (Real.sin v)).const_mul b
  · simpa [ellipsoidU, mul_neg, neg_mul] using (Real.hasDerivAt_cos u).const_mul c

theorem ellipsoid_partial_v (a b c u v : ℝ) :
    HasDerivAt (ellipsoidPoint a b c u) (ellipsoidV a b u v) v := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [ellipsoidV, mul_neg, neg_mul] using
      ((Real.hasDerivAt_cos v).const_mul (Real.sin u)).const_mul a
  · exact ((Real.hasDerivAt_sin v).const_mul (Real.sin u)).const_mul b
  · exact hasDerivAt_const v (c * Real.cos u)

/-- Section 2-5, Exercise 1(a). The first fundamental form of the ellipsoid. -/
theorem ellipsoid_metric (a b c u v : ℝ) :
    firstE (ellipsoidU a b c u v) =
      Real.cos u ^ 2 * (a ^ 2 * Real.cos v ^ 2 + b ^ 2 * Real.sin v ^ 2) +
        c ^ 2 * Real.sin u ^ 2 ∧
    firstF (ellipsoidU a b c u v) (ellipsoidV a b u v) =
      (b ^ 2 - a ^ 2) * Real.cos u * Real.sin u * Real.cos v * Real.sin v ∧
    firstG (ellipsoidV a b u v) =
      Real.sin u ^ 2 * (a ^ 2 * Real.sin v ^ 2 + b ^ 2 * Real.cos v ^ 2) := by
  simp only [firstE, firstF, firstG, ellipsoidU, ellipsoidV, Matrix.vec3_dotProduct,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact ⟨by ring, by ring, by ring⟩

end SphereMetric

section Exercises

/-- The four half-cylinder graph patches in Exercise 2-2.1. The height
functions are ±sqrt(1-t²), with the roles of x and y interchanged. -/
theorem cylinder_graph_cover (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) :
    (|x| < 1 ∧ (y = Real.sqrt (1 - x ^ 2) ∨ y = -Real.sqrt (1 - x ^ 2))) ∨
    (|y| < 1 ∧ (x = Real.sqrt (1 - y ^ 2) ∨ x = -Real.sqrt (1 - y ^ 2))) := by
  have hsY : Real.sqrt (1 - x ^ 2) = |y| := by
    rw [show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  have hsX : Real.sqrt (1 - y ^ 2) = |x| := by
    rw [show 1 - y ^ 2 = x ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hy : y = 0
  · right
    refine ⟨by simp [hy], ?_⟩
    rw [hsX]
    by_cases hx : 0 ≤ x
    · exact Or.inl (abs_of_nonneg hx).symm
    · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge hx), neg_neg])
  · left
    have hy2 := sq_pos_of_ne_zero hy
    refine ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [hsY]
    by_cases hy' : 0 ≤ y
    · exact Or.inl (abs_of_nonneg hy').symm
    · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge hy'), neg_neg])

theorem cylinder_graph_smooth :
    ContDiffOn ℝ ⊤ (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (Ioo (-1) 1) := by
  apply ContDiffOn.sqrt
  · exact (contDiff_const.sub (contDiff_id.pow 2)).contDiffOn
  · rintro t ⟨hl, hu⟩
    nlinarith [mul_pos (show 0 < 1 - t by linarith) (show 0 < 1 + t by linarith)]

/-- Section 2-3, Exercise 3. The paraboloid graph chart has smooth
ambient parametrization and smooth inverse projection. -/
theorem paraboloid_smooth :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (p, p.1 ^ 2 + p.2 ^ 2)) ∧
    ContDiff ℝ ⊤ (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) := by
  constructor <;> fun_prop

def paraboloidHomeomorph :
    (ℝ × ℝ) ≃ₜ {p : (ℝ × ℝ) × ℝ | p.2 = p.1.1 ^ 2 + p.1.2 ^ 2} where
  toFun p := ⟨(p, p.1 ^ 2 + p.2 ^ 2), rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl p.property.symm)
  continuous_toFun := paraboloid_smooth.1.continuous.subtype_mk _
  continuous_invFun := paraboloid_smooth.2.continuous.comp continuous_subtype_val

def sphereAntipodal : {p : Vec3 | firstE p = 1} ≃ₜ {p : Vec3 | firstE p = 1} where
  toFun p := ⟨-p.val, (antipodal_preserves_sphere p.val).trans p.property⟩
  invFun p := ⟨-p.val, (antipodal_preserves_sphere p.val).trans p.property⟩
  left_inv p := Subtype.ext (neg_neg p.val)
  right_inv p := Subtype.ext (neg_neg p.val)
  continuous_toFun := continuous_subtype_val.neg.subtype_mk _
  continuous_invFun := continuous_subtype_val.neg.subtype_mk _

theorem antipodal_smooth : ContDiff ℝ ⊤ (fun p : Vec3 => -p) := by fun_prop

/-- Section 2-4, Exercise 7, along any differentiable curve through the point. -/
theorem squared_distance_derivative {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {t : ℝ} {w : E} (hγ : HasDerivAt γ w t) (p₀ : E) :
    HasDerivAt (fun s => ‖γ s - p₀‖ ^ 2) (2 * ⟪γ t - p₀, w⟫_ℝ) t := by
  simpa using (hγ.sub (hasDerivAt_const t p₀)).norm_sq

theorem squared_distance_differential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p p₀ : E) :
    HasFDerivAt (fun x : E => ‖x - p₀‖ ^ 2) (2 • innerSL ℝ (p - p₀)) p := by
  simpa only [ContinuousLinearMap.comp_id] using
    (hasFDerivAt_sub_const (𝕜 := ℝ) (x := p) p₀).norm_sq

end Exercises
end DoCarmo.Chapter02
