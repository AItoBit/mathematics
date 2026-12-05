import Mathlib.Algebra.Polynomial.Roots

/-! # Axler Chapter 4 — Zeros of polynomials (§4.6 and §4.8)

Selected results from Sheldon Axler's *Linear Algebra Done Right*, fourth edition.
-/

namespace Axler.Chapter4.Zeros

open Polynomial
variable {F : Type*} [Field F]

theorem root_iff_linear_factor (p : F[X]) (a : F) :
    p.eval a = 0 ↔ X - C a ∣ p :=
  dvd_iff_isRoot.symm

theorem root_count_with_multiplicity_le_degree (p : F[X]) :
    p.roots.card ≤ p.natDegree := card_roots' p

open scoped Classical in
/-- Mathlib enumerates no roots for the zero polynomial by convention. -/
theorem distinct_root_count_le_degree (p : F[X]) :
    (p.roots.toFinset.card) ≤ p.natDegree :=
  (Multiset.toFinset_card_le _).trans (card_roots' p)

end Axler.Chapter4.Zeros
