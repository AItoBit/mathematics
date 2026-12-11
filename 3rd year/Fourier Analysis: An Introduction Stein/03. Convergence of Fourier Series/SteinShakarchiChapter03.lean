import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic

open Filter MeasureTheory
open scoped BigOperators Topology ComplexConjugate

namespace SteinShakarchi.Chapter03

variable {T : ℝ} [Fact (0 < T)]

/-- The circle with period T carries Haar measure normalized to total mass one. -/
noncomputable abbrev CircleL2 (T : ℝ) [Fact (0 < T)] :=
  Lp ℂ 2 (AddCircle.haarAddCircle (T := T))

/-- The frequencies from −N to N, including both endpoints. -/
def frequencies (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)

noncomputable def partialSum (f : CircleL2 T) (N : ℕ) : CircleL2 T :=
  ∑ n ∈ frequencies N, fourierCoeff f n • fourierLp 2 n

private theorem frequencies_cofinal : Tendsto frequencies atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro s
  refine ⟨s.sup Int.natAbs, fun N hN n hn => ?_⟩
  have h : n.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hn).trans hN
  simp only [frequencies, Finset.mem_Icc]
  omega

/-- Theorem 1.1 in the normalized L² norm. -/
theorem partialSum_tendsto (f : CircleL2 T) :
    Tendsto (partialSum f) atTop (𝓝 f) :=
  (hasSum_fourier_series_L2 f).comp frequencies_cofinal

theorem mean_square_error_tendsto_zero (f : CircleL2 T) :
    Tendsto (fun N => ‖f - partialSum f N‖ ^ 2) atTop (𝓝 0) := by
  simpa using ((tendsto_const_nhds (x := f)).sub (partialSum_tendsto f)).norm.pow 2

/-- Theorem 1.3(ii), with the normalized Haar integral. -/
theorem parseval (f : CircleL2 T) :
    (∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2) =
      ∫ t : AddCircle T, ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle :=
  tsum_sq_fourierCoeff f

private theorem inner_fourier (f : CircleL2 T) (n : ℤ) :
    @inner ℂ _ _ (fourierLp 2 n) f = fourierCoeff f n := by
  rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply, coe_fourierBasis]

/-- Finite Bessel inequality, for any frequency set. -/
theorem bessel (f : CircleL2 T) (s : Finset ℤ) :
    (∑ n ∈ s, ‖fourierCoeff f n‖ ^ 2) ≤ ‖f‖ ^ 2 := by
  simpa only [inner_fourier] using
    (orthonormal_fourier (T := T)).sum_inner_products_le (s := s) (x := f)

/-- The L² form of Theorem 1.4. Cofinite convergence allows both signs of n. -/
theorem fourierCoeff_tendsto_zero (f : CircleL2 T) :
    Tendsto (fourierCoeff f) cofinite (𝓝 0) := by
  have hs : Summable (fun n : ℤ => ‖fourierCoeff f n‖ ^ 2) := by
    simpa only [inner_fourier] using (orthonormal_fourier (T := T)).inner_products_summable f
  have h := hs.tendsto_cofinite_zero
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  filter_upwards [h (ε ^ 2) (sq_pos_of_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg (‖fourierCoeff f n‖))] at hn
  rw [dist_zero_right]
  nlinarith [norm_nonneg (fourierCoeff f n)]

/-- Lemma 1.5 in inner-product form, with the first function conjugated. -/
theorem mixed_parseval (f g : CircleL2 T) :
    HasSum (fun n : ℤ => conj (fourierCoeff f n) * fourierCoeff g n)
      (@inner ℂ _ _ f g) := by
  have h := (fourierBasis (T := T)).hasSum_inner_mul_inner f g
  simp only [coe_fourierBasis] at h
  convert h using 1
  funext n
  rw [← inner_conj_symm, inner_fourier, inner_fourier]

/-- The Pythagorean identity underlying Lemma 1.2. The Fourier partial sum
minimizes the approximation error among polynomials with these frequencies. -/
theorem best_approximation_identity (f : CircleL2 T) (N : ℕ) (c : ℤ → ℂ) :
    let p : CircleL2 T := ∑ n ∈ frequencies N, c n • fourierLp 2 n
    ‖f - p‖ ^ 2 = ‖f - partialSum f N‖ ^ 2 + ‖partialSum f N - p‖ ^ 2 := by
  let p : CircleL2 T := ∑ n ∈ frequencies N, c n • fourierLp 2 n
  change ‖f - p‖ ^ 2 = _
  have hz (n : ℤ) (hn : n ∈ frequencies N) :
      @inner ℂ _ _ (fourierLp 2 n) (f - partialSum f N) = 0 := by
    rw [inner_sub_right, inner_fourier, partialSum,
      (orthonormal_fourier (T := T)).inner_right_sum _ hn, sub_self]
  have ha (a : ℤ → ℂ) :
      @inner ℂ _ _ (∑ n ∈ frequencies N, a n • fourierLp 2 n) (f - partialSum f N) = 0 := by
    rw [sum_inner]
    exact Finset.sum_eq_zero fun n hn => by rw [inner_smul_left, hz n hn, mul_zero]
  have ho : @inner ℂ _ _ (partialSum f N - p) (f - partialSum f N) = 0 := by
    rw [inner_sub_left]
    exact sub_eq_zero.mpr ((ha (fourierCoeff f)).trans (ha c).symm)
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (partialSum f N - p) (f - partialSum f N) ho
  rw [show partialSum f N - p + (f - partialSum f N) = f - p by abel, add_comm] at hp
  simpa only [pow_two] using hp

theorem best_approximation (f : CircleL2 T) (N : ℕ) (c : ℤ → ℂ) :
    ‖f - partialSum f N‖ ≤
      ‖f - ∑ n ∈ frequencies N, c n • fourierLp 2 n‖ := by
  have h := best_approximation_identity f N c
  dsimp only at h
  nlinarith [sq_nonneg ‖partialSum f N - ∑ n ∈ frequencies N, c n • fourierLp 2 n‖,
    norm_nonneg (f - ∑ n ∈ frequencies N, c n • fourierLp 2 n)]

/-- Equality in best approximation holds exactly at the Fourier coefficients
for the frequencies included in the partial sum. -/
theorem best_approximation_eq_iff (f : CircleL2 T) (N : ℕ) (c : ℤ → ℂ) :
    ‖f - partialSum f N‖ =
      ‖f - ∑ n ∈ frequencies N, c n • fourierLp 2 n‖ ↔
    ∀ n ∈ frequencies N, c n = fourierCoeff f n := by
  constructor
  · intro he
    have h := best_approximation_identity f N c
    dsimp only at h
    rw [← he, left_eq_add, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h
    intro n hn
    have hi := congrArg (fun g : CircleL2 T => @inner ℂ _ _ (fourierLp 2 n) g) h
    change @inner ℂ _ _ (fourierLp 2 n) (∑ j ∈ frequencies N, fourierCoeff f j • fourierLp 2 j) =
      @inner ℂ _ _ (fourierLp 2 n) (∑ j ∈ frequencies N, c j • fourierLp 2 j) at hi
    rw [(orthonormal_fourier (T := T)).inner_right_sum _ hn,
      (orthonormal_fourier (T := T)).inner_right_sum _ hn] at hi
    exact hi.symm
  · intro hc
    congr 2
    exact Finset.sum_congr rfl fun n hn => by rw [hc n hn]

end SteinShakarchi.Chapter03
