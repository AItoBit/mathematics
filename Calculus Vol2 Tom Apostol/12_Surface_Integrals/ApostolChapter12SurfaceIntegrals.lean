import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Apostol, Calculus II, Chapter 12: surface integrals

The fundamental vector product gives the oriented area vector of a
parametrization. The divergence theorem below treats rectangular solids.
-/

namespace Apostol.Chapter12.SurfaceIntegrals

open MeasureTheory Set
open scoped Matrix

/-- The oriented area vector is the cross product of the two parameter derivatives. -/
def areaVector (D : (ℝ × ℝ) →L[ℝ] (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  D (1, 0) ⨯₃ D (0, 1)

/-- The area vector is orthogonal to both parameter tangents (§12.3). -/
theorem areaVector_orthogonal (D : (ℝ × ℝ) →L[ℝ] (Fin 3 → ℝ)) :
    D (1, 0) ⬝ᵥ areaVector D = 0 ∧ D (0, 1) ⬝ᵥ areaVector D = 0 :=
  ⟨dot_self_cross _ _, dot_cross_self _ _⟩

/-- In a smooth reparametrization the area vector scales by the signed
Jacobian determinant (Theorem 12.1, in terms of the differential maps). -/
theorem areaVector_comp (D : (ℝ × ℝ) →L[ℝ] (Fin 3 → ℝ))
    (J : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    areaVector (D.comp J) =
      ((J (1, 0)).1 * (J (0, 1)).2 - (J (0, 1)).1 * (J (1, 0)).2) • areaVector D := by
  have h (p : ℝ × ℝ) : D p = p.1 • D (1, 0) + p.2 • D (0, 1) := by
    have hp : p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) = p := by
      ext <;> simp
    conv_lhs => rw [← hp]
    rw [map_add, map_smul, map_smul]
  ext i
  fin_cases i <;>
    simp [areaVector, cross_apply, h (J (1, 0)), h (J (0, 1)), smul_eq_mul] <;> ring

/-- For a graph `(u,v) ↦ (u,v,g(u,v))`, the upward area vector has
coordinates `(-gᵤ,-gᵥ,1)` (§12.2). -/
theorem graph_areaVector (D : (ℝ × ℝ) →L[ℝ] (Fin 3 → ℝ)) {p q : ℝ}
    (hu : D (1, 0) = ![1, 0, p]) (hv : D (0, 1) = ![0, 1, q]) :
    areaVector D = ![-p, -q, 1] := by
  rw [areaVector, hu, hv, cross_apply]
  ext i
  fin_cases i <;> simp

/-- Swapping the two tangent directions reverses the flux density (§12.7). -/
theorem flux_density_swap (F u v : Fin 3 → ℝ) :
    F ⬝ᵥ (v ⨯₃ u) = -(F ⬝ᵥ (u ⨯₃ v)) := by
  rw [← cross_anticomm u v, dotProduct_neg]

/-- Reversing the orientation of a parametrized patch reverses its flux.
Here `F` is the vector field pulled back to the parameter domain. -/
theorem flux_integral_swap (s : Set (ℝ × ℝ)) (F u v : (ℝ × ℝ) → (Fin 3 → ℝ)) :
    (∫ z in s, F z ⬝ᵥ (v z ⨯₃ u z)) = -(∫ z in s, F z ⬝ᵥ (u z ⨯₃ v z)) := by
  calc
    _ = ∫ z in s, -(F z ⬝ᵥ (u z ⨯₃ v z)) := by
      congr 1
      funext z
      exact flux_density_swap (F z) (u z) (v z)
    _ = _ := integral_neg _

/-- Gauss's theorem for a rectangular solid. The upper face in each
coordinate contributes positively, and the lower face contributes negatively. -/
theorem divergence_eq_box_flux (F : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (DF : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
    {a b : Fin 3 → ℝ} (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Set.pi univ (fun i => Ioo (a i) (b i)), HasFDerivAt F (DF x) x)
    (hi : IntegrableOn (fun x => ∑ i, DF x (Pi.single i 1) i) (Icc a b)) :
    (∫ x in Icc a b, ∑ i, DF x (Pi.single i 1) i) =
      ∑ i : Fin 3,
        ((∫ y in Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
            F (Fin.insertNth i (b i) y) i) -
         ∫ y in Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
            F (Fin.insertNth i (a i) y) i) := by
  exact integral_divergence_of_hasFDerivAt_off_countable (n := 2) a b hab F DF ∅
    countable_empty hc (by simpa only [diff_empty] using hd) hi

end Apostol.Chapter12.SurfaceIntegrals
