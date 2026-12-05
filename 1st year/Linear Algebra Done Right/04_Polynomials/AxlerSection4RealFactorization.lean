import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Axler Chapter 4 — Factorization over the real numbers (§4.14–4.16) -/

namespace Axler.Chapter4.RealFactorization

open Polynomial
open scoped ComplexConjugate Classical

theorem conjugate_of_root (p : ℝ[X]) (z : ℂ) (h : aeval z p = 0) :
    aeval (conj z) p = 0 := by
  simpa only [h, map_zero] using (Polynomial.aeval_conj (K := ℂ) p z)

theorem nonreal_root_gives_quadratic_factor (p : ℝ[X]) (z : ℂ)
    (h : aeval z p = 0) (hz : z.im ≠ 0) :
    X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) ∣ p :=
  p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero h hz

theorem negative_discriminant_no_real_root (b c : ℝ) (h : b ^ 2 < 4 * c) (x : ℝ) :
    0 < (X ^ 2 + C b * X + C c).eval x := by
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  nlinarith only [h, sq_nonneg (2 * x + b)]

/-- The normalized factor multiset consists of monic irreducible linear or
quadratic real polynomials. Its product times the leading coefficient recovers the polynomial. -/
theorem real_normalized_factorization (p : ℝ[X]) :
    p = C p.leadingCoeff * (UniqueFactorizationMonoid.normalizedFactors p).prod ∧
      ∀ f ∈ UniqueFactorizationMonoid.normalizedFactors p,
        f.Monic ∧ Irreducible f ∧ (f.natDegree = 1 ∨ f.natDegree = 2) := by
  refine ⟨(leadingCoeff_mul_prod_normalizedFactors p).symm, ?_⟩
  intro f hf
  have hi := UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf
  have hpos := hi.natDegree_pos
  have hle := hi.natDegree_le_two
  refine ⟨?_, hi, by omega⟩
  exact (normalize_eq_self_iff_monic hi.ne_zero).mp
    (UniqueFactorizationMonoid.normalize_normalized_factor f hf)

end Axler.Chapter4.RealFactorization
