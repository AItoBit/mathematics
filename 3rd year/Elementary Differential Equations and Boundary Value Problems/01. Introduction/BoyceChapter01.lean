import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Selected results from Chapter 1 of Boyce, DiPrima, and Meade. -/

open Filter Set
open scoped Topology

namespace Boyce.Chapter01

/-- The autonomous equation y' = a y - b on the real line. -/
def SolvesAffine (a b : ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt y (a * y t - b) t

/-- The formula with initial data at an arbitrary initial time. -/
noncomputable def affineSolution (a b t₀ y₀ t : ℝ) : ℝ :=
  b / a + (y₀ - b / a) * Real.exp (a * (t - t₀))

theorem affine_slope (a b y : ℝ) (ha : a ≠ 0) :
    a * y - b = a * (y - b / a) := by
  field_simp

theorem affine_equilibrium (a b y : ℝ) (ha : a ≠ 0) :
    SolvesAffine a b (fun _ ↦ y) ↔ y = b / a := by
  constructor
  · intro h
    have hz := (h 0).deriv
    simp only [deriv_const] at hz
    exact (eq_div_iff ha).mpr (by linarith)
  · intro h t
    rw [affine_slope a b y ha, h, sub_self, mul_zero]
    exact hasDerivAt_const t (b / a)

theorem affine_initial_value (a b t₀ y₀ : ℝ) :
    affineSolution a b t₀ y₀ t₀ = y₀ := by
  simp [affineSolution]

theorem affine_solution (a b t₀ y₀ : ℝ) (ha : a ≠ 0) :
    SolvesAffine a b (affineSolution a b t₀ y₀) := by
  intro t
  have h := (((hasDerivAt_id t).sub_const t₀).const_mul a).exp
  rw [affine_slope _ _ _ ha]
  have hh := (h.const_mul (y₀ - b / a)).const_add (b / a)
  change HasDerivAt (affineSolution a b t₀ y₀) _ t at hh
  convert hh using 1
  dsimp [affineSolution, id]
  ring

/-- An integrating factor turns the difference of two solutions into a constant. -/
theorem affine_solution_unique {a b t₀ : ℝ} {y z : ℝ → ℝ}
    (hy : SolvesAffine a b y) (hz : SolvesAffine a b z) (h₀ : y t₀ = z t₀) : y = z := by
  let w : ℝ → ℝ := fun t ↦ Real.exp (-a * t) * (y t - z t)
  have hw (t : ℝ) : HasDerivAt w 0 t := by
    have h := (((hasDerivAt_id t).const_mul (-a)).exp).mul ((hy t).sub (hz t))
    change HasDerivAt w _ t at h
    convert h using 1
    simp only [id_eq, Pi.sub_apply]
    ring
  have hconst (t : ℝ) : w t = w t₀ :=
    is_const_of_deriv_eq_zero (fun s ↦ (hw s).differentiableAt) (fun s ↦ (hw s).deriv) t t₀
  funext t
  have ht : Real.exp (-a * t) * (y t - z t) = 0 := by
    simpa [w, h₀] using hconst t
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (Real.exp_ne_zero _))

theorem affine_ivp {a : ℝ} (ha : a ≠ 0) (b t₀ y₀ : ℝ) :
    ∃! y : ℝ → ℝ, SolvesAffine a b y ∧ y t₀ = y₀ :=
  ⟨affineSolution a b t₀ y₀, ⟨affine_solution a b t₀ y₀ ha, affine_initial_value a b t₀ y₀⟩,
    fun _ hy ↦ affine_solution_unique hy.1 (affine_solution a b t₀ y₀ ha)
      (hy.2.trans (affine_initial_value a b t₀ y₀).symm)⟩

theorem constant_slope_ivp (b t₀ y₀ : ℝ) :
    ∃! y : ℝ → ℝ, SolvesAffine 0 b y ∧ y t₀ = y₀ := by
  have hsolve : SolvesAffine 0 b (fun t ↦ y₀ - b * (t - t₀)) := by
    intro t
    simpa using (((hasDerivAt_id t).sub_const t₀).const_mul b).const_sub y₀
  refine ⟨fun t ↦ y₀ - b * (t - t₀), ⟨hsolve, by simp⟩, ?_⟩
  intro y hy
  exact affine_solution_unique (t₀ := t₀) hy.1 hsolve (by simpa using hy.2)

theorem stable_affine_limit {a : ℝ} (ha : a < 0) (b y₀ : ℝ) :
    Tendsto (affineSolution a b 0 y₀) atTop (𝓝 (b / a)) := by
  have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)
  change Tendsto (fun t : ℝ ↦ b / a + (y₀ - b / a) * Real.exp (a * (t - 0))) atTop _
  simpa [Function.comp_def] using
    (h.const_mul (y₀ - b / a)).const_add (b / a)

theorem affine_deviation_sign (a b t₀ y₀ t : ℝ) :
    affineSolution a b t₀ y₀ t < b / a ↔ y₀ < b / a := by
  unfold affineSolution
  have he := Real.exp_pos (a * (t - t₀))
  have hh : (y₀ - b / a) * Real.exp (a * (t - t₀)) < 0 ↔ y₀ < b / a := by
    rw [mul_neg_iff, sub_neg]
    simp [he, not_lt_of_ge he.le]
  constructor
  · intro h
    exact hh.mp (by linarith)
  · intro h
    have := hh.mpr h
    linarith

theorem falling_terminal_slope (g c v : ℝ) (hc : 0 < c) :
    (0 < g - c * v ↔ v < g / c) ∧ (g - c * v < 0 ↔ g / c < v) := by
  constructor
  · rw [lt_div_iff₀ hc]
    constructor <;> intro h <;> linarith
  · rw [div_lt_iff₀ hc]
    constructor <;> intro h <;> linarith

theorem population_equilibrium_slope (r k p : ℝ) (hr : 0 < r) :
    (0 < r * p - k ↔ k / r < p) ∧ (r * p - k < 0 ↔ p < k / r) := by
  constructor
  · rw [div_lt_iff₀ hr]
    constructor <;> intro h <;> linarith
  · rw [lt_div_iff₀ hr]
    constructor <;> intro h <;> linarith

theorem mouse_population (p₀ : ℝ) :
    SolvesAffine (1 / 2) 450 (fun t ↦ 900 + (p₀ - 900) * Real.exp (t / 2)) ∧
      (900 + (p₀ - 900) * Real.exp (0 / 2)) = p₀ := by
  have he : affineSolution (1 / 2) 450 0 p₀ =
      fun t ↦ 900 + (p₀ - 900) * Real.exp (t / 2) := by
    funext t
    norm_num [affineSolution]
    ring_nf; simp
  refine ⟨he ▸ affine_solution (1 / 2) 450 0 p₀ (by norm_num), ?_⟩
  norm_num

noncomputable def fallingVelocity (t : ℝ) : ℝ := 49 * (1 - Real.exp (-t / 5))

noncomputable def fallingDistance (t : ℝ) : ℝ := 49 * t + 245 * Real.exp (-t / 5) - 245

theorem falling_velocity_initial : fallingVelocity 0 = 0 := by simp [fallingVelocity]

theorem falling_velocity_equation (t : ℝ) :
    HasDerivAt fallingVelocity (49 / 5 - fallingVelocity t / 5) t := by
  have h := ((((hasDerivAt_id t).neg.div_const 5).exp).const_sub 1).const_mul 49
  change HasDerivAt fallingVelocity _ t at h
  convert h using 1
  simp only [fallingVelocity, id_eq, Pi.neg_apply]
  ring

theorem falling_distance_initial : fallingDistance 0 = 0 := by norm_num [fallingDistance]

theorem falling_distance_derivative (t : ℝ) :
    HasDerivAt fallingDistance (fallingVelocity t) t := by
  have h := (((hasDerivAt_id t).const_mul 49).add
    (((hasDerivAt_id t).neg.div_const 5).exp.const_mul 245)).sub_const 245
  change HasDerivAt fallingDistance _ t at h
  convert h using 1
  simp only [fallingVelocity, id_eq, Pi.neg_apply]
  ring

/-- The harmonic equation is the second-order equation y'' + y = 0. -/
def SolvesHarmonic (y : ℝ → ℝ) : Prop :=
  Differentiable ℝ y ∧ ∀ t, HasDerivAt (deriv y) (-y t) t

theorem cosine_solves_harmonic : SolvesHarmonic Real.cos := by
  refine ⟨Real.differentiable_cos, fun t ↦ ?_⟩
  rw [show deriv Real.cos = fun x ↦ -Real.sin x from funext (fun _ ↦ Real.deriv_cos)]
  exact (Real.hasDerivAt_sin t).neg

theorem sine_solves_harmonic : SolvesHarmonic Real.sin := by
  refine ⟨Real.differentiable_sin, fun t ↦ ?_⟩
  rw [Real.deriv_sin]
  exact Real.hasDerivAt_cos t

/-- Nonlinearity of the pendulum's restoring term as a function of angle. -/
theorem sine_restoring_term_not_additive :
    ¬ ∀ x y : ℝ, Real.sin (x + y) = Real.sin x + Real.sin y := by
  intro h
  have hπ := h (Real.pi / 2) (Real.pi / 2)
  rw [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring, Real.sin_pi, Real.sin_pi_div_two] at hπ
  norm_num at hπ

/-- The first-order approximation used in the pendulum example. -/
theorem pendulum_small_angle :
    Tendsto (fun θ : ℝ ↦ Real.sin θ / θ) (𝓝[≠] 0) (𝓝 1) :=
  Real.tendsto_sin_div_nhdsNE_zero

end Boyce.Chapter01
