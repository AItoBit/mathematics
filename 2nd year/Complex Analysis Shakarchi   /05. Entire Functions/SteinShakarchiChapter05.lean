import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd

/-! # Stein and Shakarchi, Chapter 5: Entire Functions -/

open Complex Metric Set Filter Finset Function MeromorphicOn Asymptotics
open scoped Topology BigOperators

namespace SteinShakarchi.Chapter05

/-- An exponential growth majorant of order at most `ρ`. -/
def HasGrowthBound (f : ℂ → ℂ) (ρ : ℝ) : Prop :=
  ∃ A > 0, ∃ R > 0, ∀ z, R ≤ ‖z‖ → ‖f z‖ ≤ Real.exp (A * ‖z‖ ^ ρ)

/-- Jensen's formula, with multiplicities recorded by Mathlib's divisor. -/
theorem jensen_formula {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0) :
    Real.circleAverage (fun z => Real.log ‖f z‖) c R =
      (∑ᶠ u, (divisor f (closedBall c R) u : ℝ) * Real.log (R * ‖c - u‖⁻¹)) +
        Real.log ‖f c‖ := by
  have hJ := AnalyticOnNhd.circleAverage_log_norm (R := R)
    (by rw [abs_of_nonneg hR]; exact hf) hc
  rw [abs_of_nonneg hR] at hJ
  exact hJ

/-- The quantitative zero count on an inner closed disk. -/
theorem jensen_zero_count {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (hr : 0 < r)
    (h : r < R) (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hc : f c ≠ 0) (hb : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) :
    ((∑ᶠ u, divisor f (closedBall c r) u : ℤ) : ℝ) ≤
      Real.log (M / ‖f c‖) / Real.log (R / r) := by
  have hR := hr.le.trans h.le
  have hJ := AnalyticOnNhd.sum_divisor_le (r := r) (R := R) (c := c)
      (by simpa [abs_of_nonneg hr.le] using hr)
      (by simpa [abs_of_nonneg hr.le, abs_of_nonneg hR] using h)
      hM (by simpa [abs_of_nonneg hR] using hf) hc (by simpa [abs_of_nonneg hR] using hb)
  rw [abs_of_nonneg hr.le] at hJ
  exact hJ

/-- Applying Jensen on the circle of radius `2r` to an exponential growth bound. -/
theorem growth_zero_count {f : ℂ → ℂ} {ρ A r : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (hf : Differentiable ℂ f) (hc : f 0 ≠ 0)
    (h : ∀ z ∈ sphere (0 : ℂ) (2 * r), ‖f z‖ ≤ Real.exp (A * (2 * r) ^ ρ)) :
    ((∑ᶠ u, divisor f (closedBall 0 r) u : ℤ) : ℝ) ≤
      (A * (2 * r) ^ ρ - Real.log ‖f 0‖) / Real.log 2 := by
  have hM : 1 ≤ Real.exp (A * (2 * r) ^ ρ) := Real.one_le_exp (by positivity)
  have hJ := jensen_zero_count (c := 0) hr (by linarith : r < 2 * r) hM
    (fun z _ => hf.analyticAt z) hc h
  rw [Real.log_div (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr hc), Real.log_exp,
    mul_div_cancel_right₀ _ hr.ne'] at hJ
  exact hJ

theorem growth_zero_count_eventually {f : ℂ → ℂ} {ρ : ℝ}
    (hf : Differentiable ℂ f) (hc : f 0 ≠ 0) (hg : HasGrowthBound f ρ) :
    ∃ A > 0, ∀ᶠ r : ℝ in atTop,
      ((∑ᶠ u, divisor f (closedBall 0 r) u : ℤ) : ℝ) ≤
        (A * (2 * r) ^ ρ - Real.log ‖f 0‖) / Real.log 2 := by
  obtain ⟨A, hA, R, hR, h⟩ := hg
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_ge_atTop R] with r hr
  apply growth_zero_count (hR.trans_le hr) hA.le hf hc
  intro z hz
  have hnorm : ‖z‖ = 2 * r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  simpa only [hnorm] using h z (by rw [hnorm]; linarith)

/-- Proposition 3.1. Absolute summability of the perturbations gives a convergent product. -/
theorem infinite_product_converges {a : ℕ → ℂ} (h : Summable (fun n => ‖a n‖)) :
    Multipliable (fun n => 1 + a n) :=
  multipliable_one_add_of_summable h

theorem infinite_product_ne_zero {a : ℕ → ℂ} (h : Summable (fun n => ‖a n‖))
    (ha : ∀ n, 1 + a n ≠ 0) : (∏' n, (1 + a n)) ≠ 0 :=
  tprod_one_add_ne_zero_of_summable ha h

theorem infinite_product_zero_iff {a : ℕ → ℂ} (h : Summable (fun n => ‖a n‖)) :
    (∏' n, (1 + a n)) = 0 ↔ ∃ n, 1 + a n = 0 := by
  constructor
  · intro hz
    by_contra! hn
    exact infinite_product_ne_zero h hn hz
  · exact tprod_of_exists_eq_zero

/-- Proposition 3.2(i). A summable uniform majorant gives a holomorphic product. -/
theorem holomorphic_product {U : Set ℂ} (hU : IsOpen U) {f : ℕ → ℂ → ℂ} {u : ℕ → ℝ}
    (hu : Summable u) (hb : ∀ᶠ n in atTop, ∀ z ∈ U, ‖f n z‖ ≤ u n)
    (hf : ∀ n, DifferentiableOn ℂ (f n) U) :
    DifferentiableOn ℂ (fun z => ∏' n, (1 + f n z)) U := by
  have h := Summable.hasProdLocallyUniformlyOn_nat_one_add hU hu hb
    (fun n => (hf n).continuousOn)
  apply h.tendstoLocallyUniformlyOn_finsetRange.differentiableOn _ hU
  exact Eventually.of_forall fun n => DifferentiableOn.fun_finsetProd
    (fun i _ => (differentiableOn_const (1 : ℂ)).add (hf i))

/-- The Euler sine product, in the normalization used by Mathlib. -/
theorem euler_sine_product (z : ℂ) :
    Tendsto (fun n : ℕ => Real.pi * z * ∏ j ∈ range n, (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
      atTop (𝓝 (Complex.sin (Real.pi * z))) :=
  Complex.tendsto_euler_sin_prod z

/-- The elementary Weierstrass factor of genus `k`. -/
noncomputable def primaryFactor (k : ℕ) (z : ℂ) : ℂ :=
  (1 - z) * Complex.exp (∑ j ∈ range k, z ^ (j + 1) / ((j : ℂ) + 1))

theorem primaryFactor_entire (k : ℕ) : Differentiable ℂ (primaryFactor k) := by
  unfold primaryFactor
  fun_prop

theorem primaryFactor_zero_iff (k : ℕ) (z : ℂ) :
    primaryFactor k z = 0 ↔ z = 1 := by
  rw [primaryFactor, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _), sub_eq_zero, eq_comm]

theorem primaryFactor_zero_genus (z : ℂ) : primaryFactor 0 z = 1 - z := by
  simp [primaryFactor]

theorem primaryFactor_one_genus (z : ℂ) : primaryFactor 1 z = (1 - z) * Complex.exp z := by
  simp [primaryFactor]

/-- The genus-one case of the canonical factor estimate. -/
theorem primaryFactor_one_bound {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖primaryFactor 1 z - 1‖ ≤ 3 * ‖z‖ ^ 2 := by
  rw [primaryFactor_one_genus, show (1 - z) * Complex.exp z - 1 =
    (1 - z) * (Complex.exp z - 1 - z) - z ^ 2 by ring]
  calc
    _ ≤ ‖(1 - z) * (Complex.exp z - 1 - z)‖ + ‖z ^ 2‖ := norm_sub_le _ _
    _ ≤ (1 + ‖z‖) * ‖z‖ ^ 2 + ‖z‖ ^ 2 := by
      rw [norm_mul, norm_pow]
      apply add_le_add_left
      exact mul_le_mul (by simpa using norm_sub_le (1 : ℂ) z)
        (Complex.norm_exp_sub_one_sub_id_le (by linarith)) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_right hz (sq_nonneg ‖z‖)]

/-- A genus-one Weierstrass product for a sequence of nonzero roots with
summable squared reciprocal norms. -/
theorem weierstrass_genus_one (a : ℕ → ℂ) (ha : ∀ n, a n ≠ 0)
    (ht : Tendsto a atTop (Bornology.cobounded ℂ))
    (hs : Summable (fun n => ‖a n‖⁻¹ ^ 2)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ z, F z = 0 ↔ z ∈ Set.range a := by
  let f (n : ℕ) (z : ℂ) := primaryFactor 1 (z / a n) - 1
  have hdiff (n : ℕ) : Differentiable ℂ (f n) :=
    ((primaryFactor_entire 1).comp ((differentiable_id).div_const (a n))).sub_const 1
  let F (z : ℂ) := ∏' n, (1 + f n z)
  have hcontrol (R : ℝ) (hR : 0 < R) :
      ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) R, ‖f n z‖ ≤ (3 * R ^ 2) * ‖a n‖⁻¹ ^ 2 := by
    filter_upwards [ht.eventually (eventually_cobounded_le_norm (E := ℂ) (2 * R))] with n hn z hz
    have hzR : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
    have hnpos : 0 < ‖a n‖ := norm_pos_iff.mpr (ha n)
    have hsmall : ‖z / a n‖ ≤ 1 / 2 := by
      rw [norm_div, div_le_iff₀ hnpos]
      linarith
    calc
      _ ≤ 3 * ‖z / a n‖ ^ 2 := primaryFactor_one_bound hsmall
      _ = 3 * ‖z‖ ^ 2 * ‖a n‖⁻¹ ^ 2 := by rw [norm_div, div_eq_mul_inv, mul_pow]; ring
      _ ≤ _ := by
        gcongr
  refine ⟨F, ?_, fun z => ?_⟩
  · intro z
    let R : ℝ := ‖z‖ + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hmem : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by dsimp [R]; linarith)
    exact (holomorphic_product isOpen_ball (hs.mul_left (3 * R ^ 2))
      (hcontrol R hR) (fun n => (hdiff n).differentiableOn)).differentiableAt
        (isOpen_ball.mem_nhds hmem)
  · let R : ℝ := ‖z‖ + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hmem : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by dsimp [R]; linarith)
    have hs' : Summable (fun n => ‖f n z‖) :=
      (hs.mul_left (3 * R ^ 2)).of_norm_bounded_eventually_nat
        ((hcontrol R hR).mono fun n hn => by simpa [Real.norm_eq_abs] using hn z hmem)
    rw [show F z = ∏' n, (1 + f n z) from rfl, infinite_product_zero_iff hs']
    simp only [f, add_sub_cancel, primaryFactor_zero_iff, Set.mem_range]
    constructor <;> rintro ⟨n, hn⟩ <;> refine ⟨n, ?_⟩
    · exact (eq_of_div_eq_one hn).symm
    · exact (div_eq_iff (ha n)).2 (by simpa using hn.symm)

/-- Polynomial growth of an entire function forces it to be a polynomial,
a supporting lemma for the final factorization argument. -/
theorem entire_polynomial_of_polynomial_growth {f : ℂ → ℂ} {n : ℕ}
    (hf : Differentiable ℂ f) (hg : f =O[Bornology.cobounded ℂ] (· ^ n)) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧ f = p.eval :=
  hf.exists_eq_polynomial_eval_of_isBigO_pow hg

end SteinShakarchi.Chapter05
