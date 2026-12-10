import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BurdenFaires.Chapter12

def poissonStencil {K : Type*} [Field K] (u : K → K → K) (x y h : K) : K :=
  (u (x + h) y + u (x - h) y + u x (y + h) + u x (y - h) - 4 * u x y) / h ^ 2

/-- The five-point Laplacian is exact for bivariate quadratic polynomials. -/
theorem poisson_quadratic (a b c d e f x y h : ℝ) (hh : h ≠ 0) :
    poissonStencil (fun s t => a*s^2 + b*s*t + c*t^2 + d*s + e*t + f) x y h =
      2 * a + 2 * c := by
  unfold poissonStencil
  field_simp
  ring

theorem harmonic_node_average (center left right lower upper : ℝ)
    (h : left + right + lower + upper - 4 * center = 0) :
    center = (left + right + lower + upper) / 4 := by
  linarith

def heatStep {K : Type*} [Ring K] (lam left center right : K) : K :=
  (1 - 2 * lam) * center + lam * left + lam * right

/-- The explicit heat update is a convex combination under the mesh-ratio bound. -/
theorem explicit_heat_bounds (lam left center right lo hi : ℝ)
    (h₀ : 0 ≤ lam) (h₁ : lam ≤ 1 / 2)
    (hl : lo ≤ left ∧ left ≤ hi) (hc : lo ≤ center ∧ center ≤ hi)
    (hr : lo ≤ right ∧ right ≤ hi) :
    lo ≤ heatStep lam left center right ∧ heatStep lam left center right ≤ hi := by
  have hw : 0 ≤ 1 - 2 * lam := by linarith
  unfold heatStep
  constructor <;> linarith [
    mul_le_mul_of_nonneg_left hl.1 h₀, mul_le_mul_of_nonneg_left hl.2 h₀,
    mul_le_mul_of_nonneg_left hc.1 hw, mul_le_mul_of_nonneg_left hc.2 hw,
    mul_le_mul_of_nonneg_left hr.1 h₀, mul_le_mul_of_nonneg_left hr.2 h₀]

/-- Amplification of a real spatial mode with nonpositive scaled Laplacian eigenvalue. -/
theorem crank_nicolson_amplification {z : ℝ} (hz : z ≤ 0) :
    |(1 + z / 2) / (1 - z / 2)| ≤ 1 := by
  have hd : 0 < 1 - z / 2 := by linarith
  rw [abs_div, abs_of_pos hd, div_le_one hd, abs_le]
  constructor <;> linarith

/-- The negative characteristic root of Richardson's heat recurrence is unstable. -/
theorem richardson_heat_unstable (a : ℝ) (ha : 0 < a) :
    let g := -a - Real.sqrt (1 + a ^ 2)
    g ^ 2 + 2 * a * g - 1 = 0 ∧ g < -1 := by
  have hrad : 0 ≤ 1 + a ^ 2 := by positivity
  have hs := Real.sq_sqrt hrad
  have hn := Real.sqrt_nonneg (1 + a ^ 2)
  have hone : 1 ≤ Real.sqrt (1 + a ^ 2) := by
    by_contra! h
    nlinarith [mul_pos (by linarith : 0 < 1 + Real.sqrt (1 + a ^ 2)) (sub_pos.mpr h),
      sq_nonneg a]
  dsimp only
  constructor
  · nlinarith
  · linarith

def waveStep {K : Type*} [Ring K] (ratio left center right previous : K) : K :=
  ratio * (left + right) + 2 * (1 - ratio) * center - previous

theorem wave_unit_ratio {K : Type*} [Ring K] (left center right previous : K) :
    waveStep 1 left center right previous = left + right - previous := by
  simp [waveStep]

/-- At unit squared mesh ratio, averaging the two traveling waves solves the stencil. -/
theorem wave_discrete_traveling_waves (f : ℤ → ℝ) (i j : ℤ) :
    let u := fun i j : ℤ => (f (i + j) + f (i - j)) / 2
    waveStep 1 (u (i - 1) j) (u i j) (u (i + 1) j) (u i (j - 1)) = u i (j + 1) := by
  dsimp only
  rw [wave_unit_ratio]
  rw [show i - 1 + j = i + (j - 1) by ring,
      show i + 1 - j = i - (j - 1) by ring,
      show i - 1 - j = i - (j + 1) by ring,
      show i + 1 + j = i + (j + 1) by ring]
  ring

/-- Affine basis functions printed in Exercise 12.4.1, in global node order. -/
def femBasisOne (x y : ℚ) : Fin 4 → ℚ :=
  ![4*x, -1 - 2*x + 2*y, 0, 2 - 2*x - 2*y]

def femBasisTwo (x y : ℚ) : Fin 4 → ℚ :=
  ![-2 + 4*y, 0, 1 + 2*x - 2*y, 2 - 2*x - 2*y]

theorem fem_nodal_values :
    femBasisOne (1 / 4) (3 / 4) = ![1, 0, 0, 0] ∧
    femBasisOne 0 1 = ![0, 1, 0, 0] ∧
    femBasisOne 0 (1 / 2) = ![0, 0, 0, 1] ∧
    femBasisTwo (1 / 4) (3 / 4) = ![1, 0, 0, 0] ∧
    femBasisTwo (1 / 2) (1 / 2) = ![0, 0, 1, 0] ∧
    femBasisTwo 0 (1 / 2) = ![0, 0, 0, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    norm_num [femBasisOne, femBasisTwo]

theorem fem_shared_edge (x : ℚ) :
    femBasisOne x (x + 1 / 2) = femBasisTwo x (x + 1 / 2) := by
  funext i
  fin_cases i <;> norm_num [femBasisOne, femBasisTwo] <;> ring

/-- The explicit heat stencil acts on a sine mode by its Fourier multiplier. -/
theorem explicit_heat_sine_mode (lam theta x : ℝ) :
    heatStep lam (Real.sin (x - theta)) (Real.sin x) (Real.sin (x + theta)) =
      (1 + 2 * lam * (Real.cos theta - 1)) * Real.sin x := by
  unfold heatStep
  rw [Real.sin_sub, Real.sin_add]
  ring

theorem fem_partition_of_unity (x y : ℚ) :
    (femBasisOne x y 0 + femBasisOne x y 1 + femBasisOne x y 2 + femBasisOne x y 3 = 1) ∧
    (femBasisTwo x y 0 + femBasisTwo x y 1 + femBasisTwo x y 2 + femBasisTwo x y 3 = 1) := by
  constructor <;> simp [femBasisOne, femBasisTwo] <;> ring

end BurdenFaires.Chapter12
