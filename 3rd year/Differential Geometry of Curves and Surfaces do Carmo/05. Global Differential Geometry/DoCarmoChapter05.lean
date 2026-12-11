import Mathlib.Topology.Covering
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic

open Set Filter MeasureTheory
open scoped InnerProductSpace Interval Topology

namespace DoCarmo.Chapter05

section Metric

/-- The ambient-distance lower bound for a curve's length (Section 5-3). -/
theorem chord_le_curve_length {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (γ v : ℝ → E) {a b : ℝ} (hab : a ≤ b)
    (hv : Continuous v) (hγ : ∀ t ∈ uIcc a b, HasDerivAt γ (v t) t) :
    dist (γ a) (γ b) ≤ ∫ t in a..b, ‖v t‖ := by
  rw [dist_comm, dist_eq_norm, ← intervalIntegral.integral_eq_sub_of_hasDerivAt hγ
    (hv.intervalIntegrable a b)]
  exact intervalIntegral.norm_integral_le_integral_norm hab

/-- Straight segments attain that bound. -/
theorem segment_length {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) : (∫ _ : ℝ in (0 : ℝ)..1, ‖y - x‖) = dist x y := by
  simp [dist_comm x y, dist_eq_norm]

/-- The closed-subspace completeness result for the ambient metric. -/
theorem closed_ambient_complete {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : Set X} (hS : IsClosed S) : IsComplete S :=
  hS.isComplete

/-- Appendix: Euclidean Heine–Borel, in the proper metric formulation. -/
theorem heine_borel {X : Type*} [MetricSpace X] [ProperSpace X] {S : Set X} :
    IsCompact S ↔ IsClosed S ∧ Bornology.IsBounded S :=
  Metric.isCompact_iff_isClosed_bounded

/-- Once every point is in one bounded ball, properness yields compactness. -/
theorem compact_of_uniform_distance_bound {X : Type*} [MetricSpace X] [ProperSpace X]
    (p : X) (R : ℝ) (h : ∀ q, dist q p ≤ R) : CompactSpace X := by
  refine ⟨?_⟩
  have he : Metric.closedBall p R = univ := eq_univ_of_forall h
  exact he ▸ isCompact_closedBall p R

end Metric

section Variation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Integration by parts along a curve, keeping the boundary terms of
the first variation (Section 5-4, Exercise 3(a)). -/
theorem first_variation_boundary_identity (T V dT dV : ℝ → E) (a b : ℝ)
    (hT : ∀ t, HasDerivAt T (dT t) t) (hV : ∀ t, HasDerivAt V (dV t) t)
    (hi : IntervalIntegrable (fun t => ⟪dT t, V t⟫_ℝ) volume a b)
    (hj : IntervalIntegrable (fun t => ⟪T t, dV t⟫_ℝ) volume a b) :
    (∫ t in a..b, ⟪T t, dV t⟫_ℝ) =
      ⟪T b, V b⟫_ℝ - ⟪T a, V a⟫_ℝ - ∫ t in a..b, ⟪dT t, V t⟫_ℝ := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => HasDerivAt.inner ℝ (hT t) (hV t)) (hj.add hi)
  rw [intervalIntegral.integral_add hj hi] at h
  linarith

end Variation

section Jacobi

/-- The scalar normal Jacobi equation in a parallel orthonormal frame. -/
def ScalarJacobi (K u : ℝ → ℝ) : Prop :=
  Differentiable ℝ u ∧ Differentiable ℝ (deriv u) ∧
    ∀ s, deriv (deriv u) s + K s * u s = 0

/-- Section 5-5, Proposition 3, in scalar normal coordinates. -/
theorem jacobi_wronskian_constant {K u v : ℝ → ℝ}
    (hu : ScalarJacobi K u) (hv : ScalarJacobi K v) (s t : ℝ) :
    u s * deriv v s - deriv u s * v s = u t * deriv v t - deriv u t * v t := by
  have hd (x : ℝ) :
      HasDerivAt (fun r => u r * deriv v r - deriv u r * v r) 0 x := by
    convert (((hu.1 x).hasDerivAt.mul (hv.2.1 x).hasDerivAt).sub
      ((hu.2.1 x).hasDerivAt.mul (hv.1 x).hasDerivAt)) using 1
    have h₁ : deriv (deriv u) x = -(K x * u x) := by linarith [hu.2.2 x]
    have h₂ : deriv (deriv v) x = -(K x * v x) := by linarith [hv.2.2 x]
    rw [h₁, h₂]
    ring
  exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) s t

/-- The flat normalized Jacobi solution has no nonzero root. -/
theorem flat_normal_jacobi :
    ScalarJacobi (fun _ => 0) id ∧ id (0 : ℝ) = 0 ∧ deriv id (0 : ℝ) = 1 ∧
      ∀ t : ℝ, id t = 0 → t = 0 := by
  simp [ScalarJacobi, differentiable_id]

noncomputable def positiveJacobi (k s : ℝ) : ℝ := Real.sin (k * s) / k

theorem positive_jacobi_derivative {k : ℝ} (hk : k ≠ 0) (s : ℝ) :
    HasDerivAt (positiveJacobi k) (Real.cos (k * s)) s := by
  have h := (((hasDerivAt_id s).const_mul k).sin).div_const k
  convert h using 1
  simp only [id_eq, mul_one]
  field_simp

/-- Positive constant curvature k², with initial conditions u(0)=0, u′(0)=1. -/
theorem positive_normal_jacobi {k : ℝ} (hk : 0 < k) :
    ScalarJacobi (fun _ => k ^ 2) (positiveJacobi k) ∧
      positiveJacobi k 0 = 0 ∧ deriv (positiveJacobi k) 0 = 1 := by
  have hd : deriv (positiveJacobi k) = fun s => Real.cos (k * s) :=
    funext fun s => (positive_jacobi_derivative hk.ne' s).deriv
  refine ⟨⟨fun s => (positive_jacobi_derivative hk.ne' s).differentiableAt, ?_, ?_⟩, ?_, ?_⟩
  · rw [hd]
    fun_prop
  · intro s
    have he := (((hasDerivAt_id s).const_mul k).cos).deriv
    simp only [id_eq, mul_one] at he
    rw [hd, he]
    simp only [positiveJacobi]
    field_simp
    ring
  · simp [positiveJacobi]
  · simp [hd]

theorem positive_jacobi_first_zero {k : ℝ} (hk : 0 < k) :
    positiveJacobi k (Real.pi / k) = 0 ∧
      ∀ s ∈ Ioo 0 (Real.pi / k), 0 < positiveJacobi k s := by
  constructor
  · have he : k * (Real.pi / k) = Real.pi := by field_simp
    simp [positiveJacobi, he]
  · rintro s ⟨hs, ht⟩
    refine div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hk hs) ?_) hk
    rwa [mul_comm, ← lt_div_iff₀ hk]

noncomputable def negativeJacobi (k s : ℝ) : ℝ := Real.sinh (k * s) / k

/-- Negative constant curvature −k² gives the normalized hyperbolic-sine
Jacobi solution, which never vanishes for positive parameter. -/
theorem negative_normal_jacobi {k : ℝ} (hk : 0 < k) :
    ScalarJacobi (fun _ => -(k ^ 2)) (negativeJacobi k) ∧
      negativeJacobi k 0 = 0 ∧ deriv (negativeJacobi k) 0 = 1 ∧
      ∀ t > 0, 0 < negativeJacobi k t := by
  have hh (s : ℝ) : HasDerivAt (negativeJacobi k) (Real.cosh (k * s)) s := by
    convert ((((hasDerivAt_id s).const_mul k).sinh).div_const k) using 1
    simp only [id_eq, mul_one]
    field_simp
  have hd : deriv (negativeJacobi k) = fun s => Real.cosh (k * s) :=
    funext fun s => (hh s).deriv
  refine ⟨⟨fun s => (hh s).differentiableAt, ?_, ?_⟩, by simp [negativeJacobi],
    by simp [hd], ?_⟩
  · rw [hd]
    fun_prop
  · intro s
    have he := (((hasDerivAt_id s).const_mul k).cosh).deriv
    simp only [id_eq, mul_one] at he
    rw [hd, he]
    simp only [negativeJacobi]
    field_simp
    ring
  · intro t ht
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hk ht)) hk

theorem index_nonnegative_nonpositive_curvature (K u du : ℝ → ℝ) {a b : ℝ}
    (hab : a ≤ b) (hK : ∀ s ∈ Icc a b, K s ≤ 0) :
    0 ≤ ∫ s in a..b, du s ^ 2 - K s * u s ^ 2 := by
  apply intervalIntegral.integral_nonneg hab
  intro s hs
  nlinarith [sq_nonneg (du s), mul_nonpos_of_nonpos_of_nonneg (hK s hs) (sq_nonneg (u s))]

/-- Exact sine test in Bonnet's index-form argument. -/
theorem bonnet_sine_test {l : ℝ} (hl : 0 < l) (δ : ℝ) :
    (∫ s in (0 : ℝ)..l,
      (Real.pi / l) ^ 2 * Real.cos (Real.pi / l * s) ^ 2 -
        δ * Real.sin (Real.pi / l * s) ^ 2) =
      (l / 2) * ((Real.pi / l) ^ 2 - δ) := by
  have hk : Real.pi / l ≠ 0 := (div_pos Real.pi_pos hl).ne'
  have he : Real.pi / l * l = Real.pi := div_mul_cancel₀ _ hl.ne'
  have hc : (∫ s in (0 : ℝ)..l, Real.cos (Real.pi / l * s) ^ 2) = l / 2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) hk, mul_zero, he,
      integral_cos_sq]
    simp
    field_simp [Real.pi_ne_zero, hl.ne']
  have hs : (∫ s in (0 : ℝ)..l, Real.sin (Real.pi / l * s) ^ 2) = l / 2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hk, mul_zero, he,
      integral_sin_sq]
    simp
    field_simp [Real.pi_ne_zero, hl.ne']
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hc, hs]
  · ring
  · exact (by fun_prop : Continuous (fun s => (Real.pi / l) ^ 2 *
      Real.cos (Real.pi / l * s) ^ 2)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun s => δ * Real.sin (Real.pi / l * s) ^ 2)).intervalIntegrable _ _

theorem bonnet_length_bound_from_index {l δ : ℝ} (hl : 0 < l) (hδ : 0 < δ)
    (h : 0 ≤ (∫ s in (0 : ℝ)..l,
      (Real.pi / l) ^ 2 * Real.cos (Real.pi / l * s) ^ 2 -
        δ * Real.sin (Real.pi / l * s) ^ 2)) :
    l ≤ Real.pi / Real.sqrt δ := by
  rw [bonnet_sine_test hl] at h
  have hsq : δ ≤ (Real.pi / l) ^ 2 := by
    by_contra! hh
    exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hh))
  have hroot : Real.sqrt δ ≤ Real.pi / l := by
    nlinarith [Real.sq_sqrt hδ.le, Real.sqrt_nonneg δ, div_pos Real.pi_pos hl]
  exact (le_div_iff₀ (Real.sqrt_pos.2 hδ)).mpr
    (mul_comm l (Real.sqrt δ) ▸ (le_div_iff₀ hl).mp hroot)

end Jacobi

section Covering

/-- Section 5-6, Proposition 2, uniqueness of a lift with a prescribed
initial value, once both lifts exist. -/
theorem covering_lift_unique {X Y A : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace A] [PreconnectedSpace A] {π : X → Y} (hπ : IsCoveringMap π)
    {f g : A → X} (hf : Continuous f) (hg : Continuous g)
    (h : π ∘ f = π ∘ g) (a : A) (ha : f a = g a) : f = g :=
  hπ.eq_of_comp_eq hf hg h a ha

/-- The local homeomorphism in the circle covering exercise. -/
theorem circle_exponential_local_homeomorphism : IsLocalHomeomorph Circle.exp :=
  isLocalHomeomorph_circleExp

theorem circle_exponential_fibers (s t : ℝ) :
    Circle.exp s = Circle.exp t ↔ ∃ n : ℤ, s = t + n * (2 * Real.pi) :=
  Circle.exp_eq_exp

/-- Section 5-6, Exercise 6, using the straight-line contraction of a
real topological vector space. -/
theorem plane_simply_connected : SimplyConnectedSpace (ℝ × ℝ) :=
  inferInstance

end Covering

section Revolution

/-- Section 5-2, Exercise 3(a). For an arclength profile satisfying
φ″ + Kφ = 0, integrate (Kφ² + (φ′)²)′ = K′φ² between the poles. -/
theorem kazdan_warner_identity (φ dφ K dK : ℝ → ℝ) (a b : ℝ)
    (hφ : ∀ s, HasDerivAt φ (dφ s) s)
    (hφ' : ∀ s, HasDerivAt dφ (-(K s * φ s)) s)
    (hK : ∀ s, HasDerivAt K (dK s) s)
    (hi : IntervalIntegrable (fun s => dK s * φ s ^ 2) volume a b)
    (ha : φ a = 0) (hb : φ b = 0) (hda : dφ a = 1) (hdb : dφ b = -1) :
    (∫ s in a..b, dK s * φ s ^ 2) = 0 := by
  have hd (s : ℝ) :
      HasDerivAt (fun t => K t * φ t ^ 2 + dφ t ^ 2) (dK s * φ s ^ 2) s := by
    convert ((hK s).mul ((hφ s).pow 2)).add ((hφ' s).pow 2) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi]
  norm_num [ha, hb, hda, hdb]

/-- A strictly positive curvature derivative throughout the profile
interior contradicts the pole identity in Exercise 5-2.3. -/
theorem no_positive_curvature_derivative_at_every_interior_point
    (φ dφ K dK : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hφ : ∀ s, HasDerivAt φ (dφ s) s)
    (hφ' : ∀ s, HasDerivAt dφ (-(K s * φ s)) s)
    (hK : ∀ s, HasDerivAt K (dK s) s)
    (hi : IntervalIntegrable (fun s => dK s * φ s ^ 2) volume a b)
    (ha : φ a = 0) (hb : φ b = 0) (hda : dφ a = 1) (hdb : dφ b = -1)
    (hpos : ∀ s ∈ Ioo a b, 0 < φ s) :
    ¬ ∀ s ∈ Ioo a b, 0 < dK s := by
  intro hk
  have hp := intervalIntegral.intervalIntegral_pos_of_pos_on hi
    (fun s hs => mul_pos (hk s hs) (sq_pos_of_pos (hpos s hs))) hab
  rw [kazdan_warner_identity φ dφ K dK a b hφ hφ' hK hi ha hb hda hdb] at hp
  exact (lt_irrefl 0) hp

end Revolution
end DoCarmo.Chapter05
