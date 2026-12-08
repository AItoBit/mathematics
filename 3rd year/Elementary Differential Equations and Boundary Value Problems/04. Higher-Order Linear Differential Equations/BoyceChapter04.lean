import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Selected results from Chapter 4 of Boyce, DiPrima, and Meade. -/

open MeasureTheory
open scoped BigOperators Interval

namespace Boyce.Chapter04

/-- Coefficients are indexed from the zeroth derivative to order n - 1. -/
abbrev Coefficients (n : ℕ) := Fin n → ℝ → ℝ

/-- Monic nth-order operator evaluated on the derivative components of a function. -/
def operator {n : ℕ} (p : Coefficients n) (Y : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  Y n t + ∑ i : Fin n, p i t * Y i t

/-- The components of Y up to order n are linked by genuine derivatives. -/
def Solves {n : ℕ} (p : Coefficients n) (g : ℝ → ℝ) (Y : ℕ → ℝ → ℝ) : Prop :=
  (∀ k < n, ∀ t, HasDerivAt (Y k) (Y (k+1) t) t) ∧ ∀ t, operator p Y t = g t

theorem operator_combination {n : ℕ} (p : Coefficients n) {ι : Type*} [Fintype ι]
    (Y : ι → ℕ → ℝ → ℝ) (c : ι → ℝ) (t : ℝ) :
    operator p (fun k s ↦ ∑ j, c j * Y j k s) t =
      ∑ j, c j * operator p (Y j) t := by
  simp only [operator, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem homogeneous_superposition {n : ℕ} {p : Coefficients n}
    {ι : Type*} [Fintype ι] {Y : ι → ℕ → ℝ → ℝ}
    (h : ∀ j, Solves p (fun _ ↦ 0) (Y j)) (c : ι → ℝ) :
    Solves p (fun _ ↦ 0) (fun k t ↦ ∑ j, c j * Y j k t) := by
  refine ⟨fun k hk t ↦ ?_, fun t ↦ ?_⟩
  · exact (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ ((h j).1 k hk t).const_mul (c j))
  · rw [operator_combination]
    simp [(h _).2]

theorem subtract_particular_solutions {n : ℕ} {p : Coefficients n}
    {g : ℝ → ℝ} {X Y : ℕ → ℝ → ℝ}
    (hX : Solves p g X) (hY : Solves p g Y) :
    Solves p (fun _ ↦ 0) (fun k t ↦ X k t - Y k t) := by
  refine ⟨fun k hk t ↦ (hX.1 k hk t).sub (hY.1 k hk t), fun t ↦ ?_⟩
  have he := congrArg₂ (· - ·) (hX.2 t) (hY.2 t)
  simpa only [operator, mul_sub, Finset.sum_sub_distrib, sub_self, add_sub_add_comm] using he

/-- The Wronskian matrix represents initial data for linear combinations. -/
def wronskianMatrix {n : ℕ} (Y : Fin n → ℕ → ℝ → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ Y j i t

theorem wronskian_initial_data {n : ℕ} (Y : Fin n → ℕ → ℝ → ℝ) (t : ℝ)
    (h : (wronskianMatrix Y t).det ≠ 0) (b : Fin n → ℝ) :
    ∃ c : Fin n → ℝ, ∀ i : Fin n, (∑ j, c j * Y j i t) = b i := by
  have hu := (Matrix.isUnit_iff_isUnit_det (wronskianMatrix Y t)).mpr (isUnit_iff_ne_zero.mpr h)
  obtain ⟨c, hc⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hu) b
  exact ⟨c, fun i ↦ by simpa [Matrix.mulVec, dotProduct, wronskianMatrix, mul_comm] using congrFun hc i⟩

/-- The spanning argument separates initial-data uniqueness from matrix inversion. -/
theorem fundamental_spanning_of_ivp_unique {n : ℕ} {p : Coefficients n}
    {Y : Fin n → ℕ → ℝ → ℝ} {X : ℕ → ℝ → ℝ} {t₀ : ℝ}
    (hY : ∀ j, Solves p (fun _ ↦ 0) (Y j)) (_hX : Solves p (fun _ ↦ 0) X)
    (hW : (wronskianMatrix Y t₀).det ≠ 0)
    (hunique : ∀ Z, Solves p (fun _ ↦ 0) Z →
      (∀ i : Fin n, Z i t₀ = X i t₀) → Z 0 = X 0) :
    ∃ c : Fin n → ℝ, ∀ t, X 0 t = ∑ j, c j * Y j 0 t := by
  obtain ⟨c, hc⟩ := wronskian_initial_data Y t₀ hW (fun i ↦ X i t₀)
  have he := hunique _ (homogeneous_superposition hY c) hc
  exact ⟨c, fun t ↦ (congrFun he t).symm⟩

noncomputable def exponentialJet (r : ℝ) (k : ℕ) (t : ℝ) : ℝ := r^k * Real.exp (r*t)

theorem exponential_jet_derivative (r : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (exponentialJet r k) (exponentialJet r (k+1) t) t := by
  have h := (((hasDerivAt_id t).const_mul r).exp).const_mul (r^k)
  change HasDerivAt (exponentialJet r k) _ t at h
  convert h using 1
  simp only [exponentialJet, id_eq, pow_succ, mul_one]
  ring

theorem characteristic_root_solution {n : ℕ} {a : Fin n → ℝ} {r : ℝ}
    (h : r^n + ∑ i : Fin n, a i * r^(i : ℕ) = 0) :
    Solves (fun i _ ↦ a i) (fun _ ↦ 0) (exponentialJet r) := by
  refine ⟨fun k _ t ↦ exponential_jet_derivative r k t, fun t ↦ ?_⟩
  have he : operator (fun i _ ↦ a i) (exponentialJet r) t =
      (r^n + ∑ i : Fin n, a i * r^(i : ℕ)) * Real.exp (r*t) := by
    simp only [operator, exponentialJet, add_mul, Finset.sum_mul, mul_assoc]
  rw [he, h, zero_mul]

/-- The characteristic response to an exponential also yields a particular solution. -/
theorem exponential_forcing {n : ℕ} (a : Fin n → ℝ) (r b : ℝ)
    (h : r^n + ∑ i : Fin n, a i * r^(i : ℕ) ≠ 0) :
    let c := b / (r^n + ∑ i : Fin n, a i * r^(i : ℕ))
    Solves (fun i _ ↦ a i) (fun t ↦ b * Real.exp (r*t))
      (fun k t ↦ c * exponentialJet r k t) := by
  dsimp only
  refine ⟨fun k _ t ↦ (exponential_jet_derivative r k t).const_mul _, fun t ↦ ?_⟩
  let D := r^n + ∑ i : Fin n, a i * r^(i : ℕ)
  have he : (b / D) * D = b := div_mul_cancel₀ b h
  have hf : operator (fun i _ ↦ a i) (fun k t ↦ (b/D) * exponentialJet r k t) t =
      ((b/D) * D) * Real.exp (r*t) := by
    simp only [operator, exponentialJet, D, mul_add, add_mul, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      ring
  exact hf.trans (by rw [he])

/-- The shifted first-order operator D - r. -/
noncomputable def shiftDerivative (r : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv f t - r * f t

noncomputable def exponentialMonomial (r : ℝ) (k : ℕ) (c t : ℝ) : ℝ :=
  c * t^k * Real.exp (r*t)

theorem shift_exponential_monomial (r c : ℝ) (k : ℕ) :
    shiftDerivative r (exponentialMonomial r (k+1) c) =
      exponentialMonomial r k (c * (k+1 : ℕ)) := by
  funext t
  have h := (((hasDerivAt_pow (k+1) t).const_mul c).mul
    (((hasDerivAt_id t).const_mul r).exp))
  change HasDerivAt (exponentialMonomial r (k+1) c) _ t at h
  unfold shiftDerivative
  rw [h.deriv]
  simp only [exponentialMonomial, id_eq, Nat.add_sub_cancel, mul_one]
  ring

theorem shift_exponential_constant (r c : ℝ) :
    shiftDerivative r (exponentialMonomial r 0 c) = fun _ ↦ 0 := by
  funext t
  have h := (((hasDerivAt_id t).const_mul r).exp).const_mul c
  have hh : HasDerivAt (exponentialMonomial r 0 c) (c * (Real.exp (r*t) * r)) t := by
    have he : exponentialMonomial r 0 c = fun u ↦ c * Real.exp (r*u) := by
      funext u
      simp [exponentialMonomial]
    rw [he]
    simpa only [id_eq, mul_one] using h
  unfold shiftDerivative
  rw [hh.deriv]
  simp only [exponentialMonomial, pow_zero, mul_one]
  ring

/-- The §4.3 resonant particular solution for (D-1)^3 y = 4 exp(t). -/
theorem resonant_cubic_example :
    shiftDerivative 1 (shiftDerivative 1 (shiftDerivative 1
      (exponentialMonomial 1 3 (2/3)))) = fun t ↦ 4 * Real.exp t := by
  rw [shift_exponential_monomial 1 _ 2, shift_exponential_monomial 1 _ 1,
    shift_exponential_monomial 1 _ 0]
  funext t
  norm_num [exponentialMonomial]

/-- Variation of parameters, with the Wronskian system expressed by its row equations. -/
theorem variation_of_parameters {n : ℕ} {p : Coefficients n} {g : ℝ → ℝ}
    {Y : Fin n → ℕ → ℝ → ℝ} {u w : Fin n → ℝ → ℝ}
    (hY : ∀ j, Solves p (fun _ ↦ 0) (Y j))
    (hu : ∀ j t, HasDerivAt (u j) (w j t) t)
    (hW : ∀ k < n, ∀ t, (∑ j, w j t * Y j k t) = if k+1 = n then g t else 0) :
    Solves p g (fun k t ↦ (∑ j, u j t * Y j k t) + if k = n then g t else 0) := by
  constructor
  · intro k hk t
    simp only [ite_eq_right (Nat.ne_of_lt hk), add_zero]
    have hd := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ (hu j t).mul ((hY j).1 k hk t)
    rw [Finset.sum_add_distrib, hW k hk t, add_comm] at hd
    simpa only [Pi.mul_apply] using hd
  · intro t
    have he := operator_combination p Y (fun j ↦ u j t) t
    have hz : operator p (fun k s ↦ ∑ j, u j t * Y j k s) t = 0 := by
      rw [he]
      simp [(hY _).2]
    unfold operator at hz ⊢
    have hlt (i : Fin n) : ¬ (i : ℕ) = n := Nat.ne_of_lt i.isLt
    simp only [ite_true, hlt, ite_false, add_zero]
    rw [add_right_comm, hz, zero_add]

/-- Integrating continuous coefficients obtained from the Wronskian row equations. -/
theorem variation_of_parameters_integral {n : ℕ} {p : Coefficients n} {g : ℝ → ℝ}
    {Y : Fin n → ℕ → ℝ → ℝ} {w : Fin n → ℝ → ℝ}
    (hY : ∀ j, Solves p (fun _ ↦ 0) (Y j)) (hw : ∀ j, Continuous (w j))
    (hW : ∀ k < n, ∀ t, (∑ j, w j t * Y j k t) = if k+1 = n then g t else 0)
    (t₀ : ℝ) :
    Solves p g (fun k t ↦ (∑ j, (∫ s in t₀..t, w j s) * Y j k t) +
      if k = n then g t else 0) :=
  variation_of_parameters hY
    (fun j t ↦ intervalIntegral.integral_hasDerivAt_right ((hw j).intervalIntegrable t₀ t)
      (hw j).aestronglyMeasurable.stronglyMeasurableAtFilter (hw j).continuousAt) hW

end Boyce.Chapter04
