import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace BurdenFaires.Chapter03

def lagrangeBasis {I K : Type*} [DecidableEq I] [Field K]
    (s : Finset I) (x : I → K) (i : I) (t : K) : K :=
  ∏ j ∈ s.erase i, (t - x j) / (x i - x j)

def lagrangeValue {I K : Type*} [DecidableEq I] [Field K]
    (s : Finset I) (x y : I → K) (t : K) : K :=
  ∑ i ∈ s, y i * lagrangeBasis s x i t

theorem lagrange_interpolates {I K : Type*} [DecidableEq I] [Field K]
    (s : Finset I) (x y : I → K) (hx : Set.InjOn x (↑s : Set I))
    {k : I} (hk : k ∈ s) : lagrangeValue s x y (x k) = y k := by
  unfold lagrangeValue
  rw [Finset.sum_eq_single_of_mem k hk]
  · have h : lagrangeBasis s x k (x k) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      obtain ⟨hjk, hjs⟩ := Finset.mem_erase.mp hj
      exact div_self (sub_ne_zero.mpr (fun e => hjk (hx hk hjs e).symm))
    rw [h, mul_one]
  · intro i _ hik
    have h : lagrangeBasis s x i (x k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hik, hk⟩) (by simp)
    rw [h, mul_zero]

/-- The two-stencil combination in Neville's recurrence. -/
def neville {K : Type*} [Field K] (a b left right t : K) : K :=
  ((t - a) * right - (t - b) * left) / (b - a)

theorem neville_endpoints {K : Type*} [Field K] {a b left right : K} (h : a ≠ b) :
    neville a b left right a = left ∧ neville a b left right b = right := by
  have hz : b - a ≠ 0 := sub_ne_zero.mpr h.symm
  constructor <;> unfold neville <;> field_simp <;> ring

/-- Updating a Newton interpolant leaves old interpolation conditions intact. -/
def newtonUpdate {K : Type*} [Field K] (nodes : List K) (p : K → K)
    (coefficient t : K) : K :=
  p t + coefficient * (nodes.map (t - ·)).prod

theorem newton_update_at_old_node {K : Type*} [Field K] (nodes : List K)
    (p : K → K) (coefficient t : K) (ht : t ∈ nodes) :
    newtonUpdate nodes p coefficient t = p t := by
  have hzero : (0 : K) ∈ nodes.map (t - ·) := List.mem_map.mpr ⟨t, ht, sub_self _⟩
  simp [newtonUpdate, List.prod_eq_zero hzero]

/-- Cubic Hermite interpolant on the normalized interval [0,1]. -/
def hermite {R : Type*} [Ring R] (p q m n t : R) : R :=
  p + m * t + (3 * (q - p) - 2 * m - n) * t ^ 2 + (2 * (p - q) + m + n) * t ^ 3

theorem hermite_endpoint_values {R : Type*} [CommRing R] (p q m n : R) :
    hermite p q m n 0 = p ∧ hermite p q m n 1 = q := by
  constructor <;> unfold hermite <;> ring

theorem hermite_hasDerivAt (p q m n t : ℝ) :
    HasDerivAt (hermite p q m n)
      (m + (3 * (q - p) - 2 * m - n) * (2 * t) +
        (2 * (p - q) + m + n) * (3 * t ^ 2)) t := by
  let A := 3 * (q - p) - 2 * m - n
  let B := 2 * (p - q) + m + n
  have ht := hasDerivAt_id t
  have h := HasDerivAt.add (HasDerivAt.add (HasDerivAt.add (hasDerivAt_const t p) (ht.const_mul m))
    ((ht.pow 2).const_mul A)) ((ht.pow 3).const_mul B)
  change HasDerivAt (hermite p q m n)
    (0 + m * 1 + A * ((2 : ℕ) * t ^ 1 * 1) + B * ((3 : ℕ) * t ^ 2 * 1)) t at h
  simpa only [zero_add, mul_one, pow_one, Nat.cast_ofNat, mul_assoc] using h

theorem hermite_endpoint_tangents (p q m n : ℝ) :
    HasDerivAt (hermite p q m n) m 0 ∧ HasDerivAt (hermite p q m n) n 1 := by
  constructor
  · convert hermite_hasDerivAt p q m n 0 using 1; ring
  · convert hermite_hasDerivAt p q m n 1 using 1; ring

/-- Natural spline matching for the linear data in Exercise 3.5.1.
The second derivative is zero throughout the interval. -/
theorem linear_spline_second_derivative (x : ℝ) :
    deriv (deriv (fun t : ℝ => t)) x = 0 := by
  have h : (deriv fun t : ℝ => t) = fun _ => 1 := by
    funext t
    exact (hasDerivAt_id t).deriv
  rw [h]
  exact (hasDerivAt_const x (1 : ℝ)).deriv

def bezier {R : Type*} [Ring R] (p q r s t : R) : R :=
  p * (1 - t) ^ 3 + 3 * q * (1 - t) ^ 2 * t + 3 * r * (1 - t) * t ^ 2 + s * t ^ 3

theorem bezier_as_hermite {R : Type*} [CommRing R] (p q r s t : R) :
    bezier p q r s t = hermite p s (3 * (q - p)) (3 * (s - r)) t := by
  unfold bezier hermite
  ring

/-- Coordinate polynomials displayed in Exercise 3.6.2(a). -/
theorem bezier_example (t : ℝ) :
    bezier 0 1 6 5 t = -10 * t ^ 3 + 12 * t ^ 2 + 3 * t ∧
    bezier 0 1 1 2 t = 2 * t ^ 3 - 3 * t ^ 2 + 3 * t := by
  constructor <;> unfold bezier <;> ring

/-- Exercise 3.2.4, with the unknown datum at the second node. -/
theorem neville_missing_datum (y : ℚ) :
    let t := (3 / 2 : ℚ)
    let p01 := neville 0 (1 / 2) 0 y t
    let p12 := neville (1 / 2) 1 y 3 t
    let p23 := neville 1 2 3 2 t
    let p02 := neville 0 1 p01 p12 t
    let p13 := neville (1 / 2) 2 p12 p23 t
    neville 0 2 p02 p13 t = 0 ↔ y = 5 := by
  dsimp only
  unfold neville
  constructor <;> intro h <;> ring_nf at h ⊢ <;> linarith

/-- Exercise 3.3.19: Newton's quadratic form interpolates its three data values. -/
theorem newton_quadratic_at_nodes {x₀ x₁ x₂ : ℚ}
    (h01 : x₁ - x₀ ≠ 0) (h02 : x₂ - x₀ ≠ 0) (h12 : x₂ - x₁ ≠ 0)
    (y₀ y₁ y₂ : ℚ) :
    let d₀ := (y₁ - y₀) / (x₁ - x₀)
    let d₁ := (y₂ - y₁) / (x₂ - x₁)
    let P := fun t => y₀ + d₀ * (t - x₀) +
      ((d₁ - d₀) / (x₂ - x₀)) * (t - x₀) * (t - x₁)
    P x₀ = y₀ ∧ P x₁ = y₁ ∧ P x₂ = y₂ := by
  dsimp only
  constructor
  · simp
  constructor
  · simp only [sub_self, mul_zero, add_zero]
    field_simp
    ring
  · field_simp
    ring

end BurdenFaires.Chapter03
