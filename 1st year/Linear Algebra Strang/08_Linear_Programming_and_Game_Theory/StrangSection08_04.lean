import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith

/-! # Strang §8.4 — Network Models
Fourth edition. Flow certificates and two matching problems.
-/
namespace Strang.Section08_04
open Matrix
open scoped Matrix

/-- A flow entering a sink is bounded by the capacity of the sink cut. -/
theorem sink_cut_bound {n : Type*} [Fintype n] (F C : Matrix n n ℚ) (t : n)
    (h : ∀ i, F i t ≤ C i t) : (∑ i, F i t) ≤ ∑ i, C i t :=
  Finset.sum_le_sum (fun i _ => h i)

/-- Weak flow-cut duality for any cut: sum the net outflow over the source
side of the cut; internal arcs cancel in pairs by antisymmetry. -/
theorem cut_bound {n : Type*} [Fintype n] [DecidableEq n] (S : Finset n)
    (F C : n → n → ℚ) (hF : ∀ i j, F i j = -F j i)
    (hC : ∀ i j, i ∈ S → j ∉ S → F i j ≤ C i j) :
    (∑ i ∈ S, ∑ j, F i j) ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, C i j := by
  have hzero : (∑ i ∈ S, ∑ j ∈ S, F i j) = 0 := by
    have he : (∑ i ∈ S, ∑ j ∈ S, F i j) = -(∑ i ∈ S, ∑ j ∈ S, F i j) := by
      calc
        _ = ∑ j ∈ S, ∑ i ∈ S, F i j := Finset.sum_comm
        _ = _ := by
          simp_rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun i _ =>
            Finset.sum_congr rfl (fun j _ => hF j i))
    linarith
  calc
    _ = (∑ i ∈ S, ∑ j ∈ S, F i j) + (∑ i ∈ S, ∑ j ∈ Sᶜ, F i j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => (Finset.sum_add_sum_compl S (F i)).symm)
    _ ≤ _ := by
      rw [hzero, zero_add]
      exact Finset.sum_le_sum (fun i hi =>
        Finset.sum_le_sum (fun j hj => hC i j hi (Finset.mem_compl.mp hj)))

abbrev Mat5 := Matrix (Fin 5) (Fin 5) ℕ

def matchingA : Mat5 := !![0,0,1,0,0;1,1,0,1,1;0,1,1,0,1;0,0,1,1,0;0,0,0,1,0]
def matchingB : Mat5 := !![1,1,0,0,0;0,1,0,1,0;0,0,1,0,1;1,1,1,0,0;1,0,0,0,0]

/-- Exercise 6. A four-edge matching for A. The unused row is the fifth row. -/
theorem exercise06_A :
    let f : Fin 4 → Fin 5 := ![2,0,1,3]
    (∀ i j, f i = f j → i = j) ∧ ∀ i, matchingA (Fin.castSucc i) (f i) = 1 := by
  decide +kernel

/-- Exercise 6. A complete matching for B, expressed as a bijective column assignment. -/
theorem exercise06_B :
    let f : Fin 5 → Fin 5 := ![1,3,4,2,0]
    (∀ i j, f i = f j → i = j) ∧ (∀ j, ∃ i, f i = j) ∧
    ∀ i, matchingB i (f i) = 1 := by
  decide +kernel

/-- Exercise 7. Rows 1, 4, and 5 have neighbors only in columns 3 and 4.
This proves the four-edge matching is maximum. -/
theorem exercise07_no_complete_matching :
    ¬ ∃ f : Fin 5 → Fin 5, Function.Injective f ∧ ∀ i, matchingA i (f i) = 1 := by
  rintro ⟨f,hf,h⟩
  have h₀ : ∀ j, matchingA 0 j = 1 → j = 2 := by decide +kernel
  have h₄ : ∀ j, matchingA 4 j = 1 → j = 3 := by decide +kernel
  have h₃ : ∀ j, matchingA 3 j = 1 → j = 2 ∨ j = 3 := by decide +kernel
  rcases h₃ (f 3) (h 3) with hl | hr
  · have eq := hf (hl.trans (h₀ (f 0) (h 0)).symm)
    exact (by decide : (3 : Fin 5) ≠ 0) eq
  · have eq := hf (hr.trans (h₄ (f 4) (h 4)).symm)
    exact (by decide : (3 : Fin 5) ≠ 4) eq

/-- Exercise 4. Nodes are zero-indexed here, so the source and sink are 0 and 3.
The displayed directed flow obeys capacities, conserves flow at intermediate
nodes, and saturates the sink cut of capacity 7. -/
theorem exercise04_certificate :
    let C : Mat5 := !![0,1,2,3,4;1,0,1,2,3;2,1,0,1,2;3,2,1,0,1;4,3,2,1,0]
    let F : Mat5 := !![0,1,1,3,2;0,0,0,2,0;0,0,0,1,0;0,0,0,0,0;0,1,0,1,0]
    (∀ i j, F i j ≤ C i j) ∧
    (∀ i, i ≠ 0 → i ≠ 3 → (∑ j, F j i) = ∑ j, F i j) ∧
    (∑ j, F j 3) = 7 ∧ (∑ j, C j 3) = 7 := by
  decide +kernel

end Strang.Section08_04
