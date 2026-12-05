import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Axler Chapter 4 — Factorization over the complex numbers (§4.12–4.13) -/

namespace Axler.Chapter4.ComplexFactorization

open Polynomial

theorem nonconstant_has_root (p : ℂ[X]) (hp : 0 < p.degree) :
    ∃ z : ℂ, p.eval z = 0 := IsAlgClosed.exists_root p hp.ne'

theorem factorization_by_roots (p : ℂ[X]) :
    p = C p.leadingCoeff * (p.roots.map fun z => X - C z).prod :=
  (IsAlgClosed.splits p).eq_prod_roots

theorem root_count_with_multiplicity (p : ℂ[X]) :
    p.roots.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree

/-- For a nonzero scalar factor, the scalar and multiset are determined by the polynomial. -/
theorem factorization_unique (p : ℂ[X]) (c : ℂ) (hc : c ≠ 0) (s : Multiset ℂ)
    (h : p = C c * (s.map fun z => X - C z).prod) :
    c = p.leadingCoeff ∧ s = p.roots := by
  constructor
  · rw [h, (monic_multisetProd_X_sub_C s).leadingCoeff_C_mul]
  · rw [h, roots_C_mul _ hc, roots_multiset_prod_X_sub_C]

end Axler.Chapter4.ComplexFactorization
