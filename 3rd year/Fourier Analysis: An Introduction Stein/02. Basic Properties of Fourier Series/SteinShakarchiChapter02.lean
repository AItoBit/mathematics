import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
open MeasureTheory

namespace SteinShakarchi.Chapter02

noncomputable def finiteKernel {T : ℝ} (s : Finset ℤ) (x : AddCircle T) : ℂ :=
  ∑ n ∈ s, fourier n x

/-- Finite Fourier partial sums are convolution with the corresponding kernel.
Taking the frequency set to be [-N,N] gives the Dirichlet kernel. -/
theorem finite_partial_sum_convolution {T : ℝ} [Fact (0 < T)]
    (f : C(AddCircle T, ℂ)) (s : Finset ℤ) (x : AddCircle T) :
    (∑ n ∈ s, fourierCoeff f n * fourier n x) =
      ∫ y : AddCircle T, f y * finiteKernel s (x - y) ∂AddCircle.haarAddCircle := by
  unfold finiteKernel
  simp_rw [Finset.mul_sum]
  have hint (n : ℤ) :
      Integrable (fun y : AddCircle T => f y * fourier n (x - y)) AddCircle.haarAddCircle := by
    have hc : Continuous (fun y : AddCircle T => f y * fourier n (x - y)) :=
      f.continuous.mul ((fourier n).continuous.comp (continuous_const.sub continuous_id))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finset_sum s (fun n _ => hint n)]
  apply Finset.sum_congr rfl
  intro n _
  have hchar (y : AddCircle T) : fourier n (x - y) = fourier n x * fourier (-n) y := by
    simp only [fourier_apply, sub_eq_add_neg, zsmul_add, neg_smul, zsmul_neg, AddCircle.toCircle_add, Circle.coe_mul]
  simp_rw [hchar, show ∀ y : AddCircle T, f y * (fourier n x * fourier (-n) y) =
    fourier n x * (fourier (-n) y * f y) from fun y => by ring]
  rw [integral_const_mul, fourierCoeff]
  simp only [smul_eq_mul]
  ring

/-- The continuous uniqueness theorem follows by applying the summable series
theorem to the identically zero sequence of coefficients. -/
theorem continuous_zero_of_coefficients_zero {T : ℝ} [Fact (0 < T)]
    (f : C(AddCircle T, ℂ)) (h : ∀ n : ℤ, fourierCoeff f n = 0) :
    f = 0 := by
  have hz : Summable (fourierCoeff f) := by
    simp only [show fourierCoeff f = fun _ => 0 from funext h, summable_zero]
  have hs := hasSum_fourier_series_of_summable hz
  simp only [h, zero_smul] at hs
  exact hs.unique (hasSum_zero : HasSum (fun _ : ℤ => (0 : C(AddCircle T, ℂ))) 0)

/-- The Laurent polynomial for a centered Dirichlet kernel, evaluated at z ≠ 0. -/
def dirichletLaurent {K : Type*} [Field K] (N : ℕ) (z : K) : K :=
  (∑ j ∈ Finset.range (2 * N + 1), z ^ j) / z ^ N

theorem dirichlet_geometric_form {K : Type*} [Field K] (N : ℕ) (z : K) (hz : z ≠ 1) :
    dirichletLaurent N z = (z ^ (2 * N + 1) - 1) / ((z - 1) * z ^ N) := by
  unfold dirichletLaurent
  rw [geom_sum_eq hz, div_div]

theorem dirichlet_value_at_one {K : Type*} [Field K] (N : ℕ) :
    dirichletLaurent N (1 : K) = (2 * N + 1 : ℕ) := by
  simp [dirichletLaurent]

/-- The Fejér sine-square expression, away from zeros of sin(x/2). -/
noncomputable def fejerClosed (N : ℕ) (x : ℝ) : ℝ :=
  Real.sin ((N : ℝ) * x / 2) ^ 2 / ((N : ℝ) * Real.sin (x / 2) ^ 2)

theorem fejer_closed_nonnegative (N : ℕ) (x : ℝ) : 0 ≤ fejerClosed N x := by
  unfold fejerClosed
  positivity

theorem fejer_closed_bound {N : ℕ} {x c : ℝ} (hN : 0 < N) (hc : 0 < c)
    (hx : c ≤ Real.sin (x / 2) ^ 2) : fejerClosed N x ≤ 1 / ((N : ℝ) * c) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hm : Real.sin ((N : ℝ) * x / 2) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq ((N : ℝ) * x / 2)]
  unfold fejerClosed
  exact (div_le_div_of_nonneg_right hm (by positivity)).trans
    (one_div_le_one_div_of_le (mul_pos hn hc) (mul_le_mul_of_nonneg_left hx hn.le))

noncomputable def poissonKernel (r theta : ℝ) : ℝ :=
  (1 - r ^ 2) / (1 - 2 * r * Real.cos theta + r ^ 2)

theorem poisson_positive {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) (theta : ℝ) :
    0 < poissonKernel r theta := by
  unfold poissonKernel
  apply div_pos
  · nlinarith [mul_pos (sub_pos.mpr h₁) (show 0 < 1 + r by linarith)]
  · nlinarith [sq_pos_of_ne_zero (show 1 - r ≠ 0 by linarith),
      mul_nonneg h₀ (sub_nonneg.mpr (Real.cos_le_one theta))]

theorem poisson_at_zero_radius (theta : ℝ) : poissonKernel 0 theta = 1 := by
  simp [poissonKernel]

/-- Absolute summability of the coefficients implies uniform convergence
to the original function in the continuous-map norm. -/
theorem uniform_fourier_of_summable {T : ℝ} [Fact (0 < T)]
    (f : C(AddCircle T, ℂ)) (hf : Summable (fourierCoeff f)) :
    HasSum (fun n : ℤ => fourierCoeff f n • fourier n) f :=
  hasSum_fourier_series_of_summable hf

/-- Trigonometric polynomials are uniformly dense among continuous functions. -/
theorem trigonometric_polynomials_dense {T : ℝ} [Fact (0 < T)] :
    (Submodule.span ℂ (Set.range (@fourier T))).topologicalClosure = ⊤ :=
  span_fourier_closure_eq_top

end SteinShakarchi.Chapter02
