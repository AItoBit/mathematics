import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Selected results from Chapter 8 of Boyce, DiPrima, and Meade. -/

open Filter Set
open scoped Topology BigOperators

namespace Boyce.Chapter08

section StepMethods

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def eulerStep (f : ℝ → E → E) (h t : ℝ) (y : E) : E :=
  y + h • f t y

def backwardEuler (f : ℝ → E → E) (h t : ℝ) (y next : E) : Prop :=
  next = y + h • f (t+h) next

noncomputable def heunStep (f : ℝ → E → E) (h t : ℝ) (y : E) : E :=
  y + (h/2) • (f t y + f (t+h) (eulerStep f h t y))

noncomputable def rk4Step (f : ℝ → E → E) (h t : ℝ) (y : E) : E :=
  let k₁ := f t y
  let k₂ := f (t+h/2) (y + (h/2) • k₁)
  let k₃ := f (t+h/2) (y + (h/2) • k₂)
  let k₄ := f (t+h) (y + h • k₃)
  y + (h/6) • (k₁ + 2 • k₂ + 2 • k₃ + k₄)

def iterateSteps (step : ℝ → E → E) (h t₀ : ℝ) (y₀ : E) : ℕ → E
  | 0 => y₀
  | n+1 => step (t₀+n*h) (iterateSteps step h t₀ y₀ n)

omit [AddCommGroup E] [Module ℝ E] in
theorem iterate_initial (step : ℝ → E → E) (h t₀ : ℝ) (y₀ : E) :
    iterateSteps step h t₀ y₀ 0 = y₀ := rfl

theorem rk4_zero_step (f : ℝ → E → E) (t : ℝ) (y : E) :
    rk4Step f 0 t y = y := by simp [rk4Step]

end StepMethods

noncomputable def adamsBashforth2 (h y f₀ f₁ : ℝ) : ℝ := y + (h/2) * (3*f₀-f₁)

noncomputable def adamsBashforth4 (h y f₀ f₁ f₂ f₃ : ℝ) : ℝ :=
  y + (h/24) * (55*f₀-59*f₁+37*f₂-9*f₃)

def adamsMoulton2 (f : ℝ → ℝ → ℝ) (h t y next : ℝ) : Prop :=
  next = y + (h/2) * (f t y + f (t+h) next)

/-- Given a slope at the new node, the Adams–Moulton corrector gives an updated value. -/
noncomputable def adamsMoulton4 (h y fNext f₀ f₁ f₂ : ℝ) : ℝ :=
  y + (h/24) * (9*fNext+19*f₀-5*f₁+f₂)

noncomputable def predictorCorrector4 (f : ℝ → ℝ → ℝ) (h t y f₀ f₁ f₂ f₃ : ℝ) : ℝ :=
  adamsMoulton4 h y (f (t+h) (adamsBashforth4 h y f₀ f₁ f₂ f₃)) f₀ f₁ f₂

def bdf2 (f : ℝ → ℝ → ℝ) (h t y₀ y₁ next : ℝ) : Prop :=
  next = (4*y₀-y₁+2*h*f (t+h) next)/3

def bdf4 (f : ℝ → ℝ → ℝ) (h t y₀ y₁ y₂ y₃ next : ℝ) : Prop :=
  next = (48*y₀-36*y₁+16*y₂-3*y₃+12*h*f (t+h) next)/25

theorem bdf2_constant_rhs (a h t y : ℝ) :
    bdf2 (fun _ _ ↦ a) h t y (y-h*a) (y+h*a) := by
  unfold bdf2
  ring

theorem bdf4_constant_rhs (a h t y : ℝ) :
    bdf4 (fun _ _ ↦ a) h t y (y-h*a) (y-2*h*a) (y-3*h*a) (y+h*a) := by
  unfold bdf4
  ring

theorem euler_system_coordinate {ι : Type*} (f : ℝ → (ι → ℝ) → ι → ℝ)
    (h t : ℝ) (y : ι → ℝ) (i : ι) :
    eulerStep f h t y i = y i + h * f t y i := rfl

/-- Two forward Euler steps from the coupled system in §8.5, Example 1. -/
theorem coupled_euler_example :
    iterateSteps (eulerStep (fun _ (z : ℝ × ℝ) ↦ (z.1 - 4*z.2, -z.1+z.2)) (1/10))
        (1/10) 0 (1,0) 2 = (5/4,-11/50) := by
  norm_num [iterateSteps, eulerStep, Prod.add_def, Prod.smul_def, smul_eq_mul]

/-- On the unit step, Adams–Bashforth integrates the first four monomials exactly. -/
theorem adams_bashforth4_moments {k : ℕ} (hk : k ≤ 3) :
    (55*(0 : ℝ)^k-59*(-1 : ℝ)^k+37*(-2 : ℝ)^k-9*(-3 : ℝ)^k)/24 = 1/(k+1 : ℝ) := by
  obtain _ | _ | _ | _ | k := k <;> norm_num at *
  omega

theorem adams_moulton4_moments {k : ℕ} (hk : k ≤ 3) :
    (9*(1 : ℝ)^k+19*(0 : ℝ)^k-5*(-1 : ℝ)^k+(-2 : ℝ)^k)/24 = 1/(k+1 : ℝ) := by
  obtain _ | _ | _ | _ | k := k <;> norm_num at *
  omega

theorem backward_euler_linear {a h t y next : ℝ} (ha : 1-h*a ≠ 0) :
    backwardEuler (fun _ z : ℝ ↦ a*z) h t y next ↔ next = y/(1-h*a) := by
  unfold backwardEuler
  rw [eq_div_iff ha]
  change next = y + h * (a * next) ↔ next * (1-h*a) = y
  constructor <;> intro he <;> nlinarith

theorem heun_linear (a h t y : ℝ) :
    heunStep (fun _ z : ℝ ↦ a*z) h t y =
      (1+h*a+(h*a)^2/2)*y := by
  simp only [heunStep, eulerStep, smul_eq_mul]
  ring

theorem rk4_linear (a h t y : ℝ) :
    rk4Step (fun _ z : ℝ ↦ a*z) h t y =
      (1+h*a+(h*a)^2/2+(h*a)^3/6+(h*a)^4/24)*y := by
  simp only [rk4Step, smul_eq_mul, two_nsmul]
  ring

theorem euler_linear_iterates (a h t₀ y₀ : ℝ) (n : ℕ) :
    iterateSteps (eulerStep (fun _ z : ℝ ↦ a*z) h) h t₀ y₀ n =
      (1+h*a)^n*y₀ := by
  induction n with
  | zero => simp [iterateSteps]
  | succ n ih =>
    rw [iterateSteps, ih, pow_succ]
    simp only [eulerStep, smul_eq_mul]
    ring

theorem euler_stability_interval {a h : ℝ} (ha : a < 0) (hh : 0 < h) :
    |1+h*a| < 1 ↔ h < 2/(-a) := by
  rw [abs_lt, lt_div_iff₀ (neg_pos.mpr ha)]
  have he : h*a < 0 := mul_neg_of_pos_of_neg hh ha
  constructor <;> intro h₁
  · linarith [h₁.1]
  · constructor <;> linarith

theorem euler_linear_decay {a h : ℝ} (ha : a < 0) (hh : 0 < h) (hs : h < 2/(-a))
    (t₀ y₀ : ℝ) :
    Tendsto (iterateSteps (eulerStep (fun _ z : ℝ ↦ a*z) h) h t₀ y₀) atTop (𝓝 0) := by
  have he : iterateSteps (eulerStep (fun _ z : ℝ ↦ a*z) h) h t₀ y₀ =
      fun n ↦ (1+h*a)^n*y₀ := funext (euler_linear_iterates a h t₀ y₀)
  rw [he]
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    ((euler_stability_interval ha hh).mpr hs)).mul_const y₀

theorem backward_euler_amplification_stable {a h : ℝ} (ha : a < 0) (hh : 0 < h) :
    |(1-h*a)⁻¹| < 1 := by
  have hq : 1 < 1-h*a := by linarith [mul_neg_of_pos_of_neg hh ha]
  rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans hq)), inv_lt_one₀ (zero_lt_one.trans hq)]
  exact hq

/-- Taylor's local Euler defect at a genuine slope, for a positive step. -/
theorem euler_local_defect {y : ℝ → ℝ} {t h d : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 2 y (uIcc t (t+h))) (hd : HasDerivAt y d t) :
    ∃ ξ ∈ uIoo t (t+h),
      y (t+h) - eulerStep (fun _ _ : ℝ ↦ d) h t (y t) =
        iteratedDeriv 2 y ξ * h^2 / 2 := by
  have ht : t ≠ t+h := by linarith
  obtain ⟨ξ, hξ, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) ht hy
  have hbase : taylorWithinEval y 0 (uIcc t (t+h)) t (t+h) = y t := by
    simp [taylorWithinEval, taylorWithin, taylorCoeffWithin]
  have hdiff : derivWithin y (uIcc t (t+h)) t = d :=
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_uIcc ht t left_mem_uIcc)
  refine ⟨ξ, hξ, ?_⟩
  rw [show (1 : ℕ) = 0+1 from rfl, taylorWithinEval_succ] at he
  simpa [hbase, hdiff, eulerStep, smul_eq_mul, Nat.factorial_succ] using he

/-- Propagate a bound on local defects along exact samples and Euler iterates. -/
theorem euler_global_error
    {f : ℝ → ℝ → ℝ} {h t₀ y₀ L C : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L) (hC : 0 ≤ C)
    {z : ℕ → ℝ} (hinit : z 0 = y₀)
    (hLip : ∀ t x y, |f t x-f t y| ≤ L*|x-y|)
    (hdef : ∀ n : ℕ, |z (n+1)-eulerStep f h (t₀+n*h) (z n)| ≤ C*h^2)
    (n : ℕ) :
    |z n - iterateSteps (eulerStep f h) h t₀ y₀ n| ≤
      ((n : ℝ)*(C*h^2)) * Real.exp ((n : ℝ)*(h*L)) := by
  let y := iterateSteps (eulerStep f h) h t₀ y₀
  let u := fun n ↦ |z n-y n|
  have hu₀ : u 0 = 0 := by simp [u, y, iterateSteps, hinit]
  have hu (k : ℕ) (_ : 0 ≤ k) : u (k+1) ≤ (1+h*L)*u k + C*h^2 := by
    let t := t₀+(k : ℝ)*h
    have hy : y (k+1) = eulerStep f h t (y k) := rfl
    have he : |eulerStep f h t (z k)-eulerStep f h t (y k)| ≤ (1+h*L)*u k := by
      change |z k + h*f t (z k) - (y k + h*f t (y k))| ≤ _
      rw [show z k + h*f t (z k) - (y k + h*f t (y k)) =
          (z k-y k)+h*(f t (z k)-f t (y k)) by ring]
      calc
        _ ≤ |z k-y k|+|h*(f t (z k)-f t (y k))| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul, abs_of_nonneg hh]
          have H := mul_le_mul_of_nonneg_left (hLip t (z k) (y k)) hh
          dsimp [u]
          nlinarith only [H]
    calc
      u (k+1) ≤ |z (k+1)-eulerStep f h t (z k)| +
          |eulerStep f h t (z k)-y (k+1)| := abs_sub_le _ _ _
      _ ≤ _ := by
        rw [hy]
        have H := add_le_add (hdef k) he
        simpa only [add_comm] using H
  have hb := discrete_gronwall (n₀ := 0) (u := u) (c := fun _ ↦ h*L)
    (b := fun _ ↦ C*h^2) (by rw [hu₀]) hu
    (fun _ _ ↦ mul_nonneg hh hL) (fun _ _ ↦ mul_nonneg hC (sq_nonneg h)) (Nat.zero_le n)
  simpa [hu₀, nsmul_eq_mul] using hb

end Boyce.Chapter08
