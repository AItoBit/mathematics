import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic

open scoped BigOperators FourierTransform DirectSum ComplexConjugate
open Finset

namespace SteinShakarchi.Chapter07

noncomputable section
variable {N : ℕ} [NeZero N]

/-- The book puts the factor 1/N in the forward transform. -/
def cyclicCoeff (f : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * ZMod.dft f k

theorem cyclic_inversion (f : ZMod N → ℂ) (x : ZMod N) :
    (∑ k : ZMod N, ZMod.stdAddChar (x * k) * cyclicCoeff f k) = f x := by
  have h := congrFun ((ZMod.dft (N := N) (E := ℂ)).symm_apply_apply f) x
  rw [ZMod.invDFT_apply] at h
  simp only [cyclicCoeff, smul_eq_mul, mul_left_comm (ZMod.stdAddChar _), ← mul_sum]
  simpa only [smul_eq_mul, mul_comm x] using h

section FiniteAbelian
variable {G : Type*} [AddCommGroup G] [Fintype G]

def coefficient (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x, f x * χ (-x)

theorem character_orthogonality (χ ψ : AddChar G ℂ) :
    (Fintype.card G : ℂ)⁻¹ * ∑ x, χ x * ψ (-x) = if χ = ψ then 1 else 0 := by
  classical
  have h := AddChar.expect_eq_ite (χ - ψ)
  simpa [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, mul_comm ((Fintype.card G : ℂ)⁻¹), smul_eq_mul, AddChar.sub_apply, sub_eq_zero] using h

theorem characters_basis :
    ∃ B : Basis (AddChar G ℂ) ℂ (G → ℂ), ∀ χ x, B χ x = χ x :=
  ⟨AddChar.complexBasis G, fun χ x => congrFun (AddChar.complexBasis_apply χ) x⟩

/-- Exercise 13(b,c). The sum of all characters is the mass-one delta
for normalized counting measure. -/
theorem character_kernel [DecidableEq G] (x : G) :
    (∑ χ : AddChar G ℂ, χ x) = if x = 0 then (Fintype.card G : ℂ) else 0 := by
  classical exact AddChar.sum_apply_eq_ite x

theorem abelian_inversion (f : G → ℂ) (x : G) :
    (∑ χ : AddChar G ℂ, coefficient f χ * χ x) = f x := by
  classical
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ χ : AddChar G ℂ, ∑ y, f y * χ (-y + x) := by
      simp only [coefficient, mul_assoc, sum_mul, ← AddChar.map_add_eq_mul, mul_sum]
    _ = (Fintype.card G : ℂ)⁻¹ * (f x * (Fintype.card G : ℂ)) := by
      congr 1
      rw [sum_comm]
      simp only [← mul_sum, character_kernel, neg_add_eq_zero, mul_ite, mul_zero]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy
        simp [hy, Ne.symm hy]
      · simp
    _ = _ := by field_simp

/-- Exercise 12. A multiplicative function is either zero everywhere or
its values are roots of unity of order dividing the cardinality. -/
theorem multiplicative_zero_or_roots (e : G → ℂ)
    (he : ∀ x y, e (x + y) = e x * e y) :
    (∀ x, e x = 0) ∨ ∀ x, e x ^ Fintype.card G = 1 := by
  by_cases h : e 0 = 0
  · left
    intro x
    simpa [h] using he 0 x
  · right
    have h₁ : e 0 = 1 :=
      mul_left_cancel₀ h (by simpa using (he 0 0).symm)
    let χ : AddChar G ℂ := ⟨e, h₁, he⟩
    intro x
    change χ x ^ Fintype.card G = 1
    rw [← χ.map_nsmul_eq_pow, card_nsmul_eq_zero, χ.map_zero_eq_one]

/-- Parseval's identity in its polarized form. -/
theorem abelian_parseval (f g : G → ℂ) :
    (∑ χ : AddChar G ℂ, coefficient f χ * conj (coefficient g χ)) =
      (Fintype.card G : ℂ)⁻¹ * ∑ x, f x * conj (g x) := by
  classical
  have h (x : G) :
      (∑ χ : AddChar G ℂ, χ (-x) * conj (coefficient g χ)) = conj (g x) := by
    rw [← abelian_inversion g x, map_sum]
    apply Finset.sum_congr rfl
    intro χ _
    rw [map_mul, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, mul_comm]
  have hf (χ : AddChar G ℂ) :
      coefficient f χ * conj (coefficient g χ) =
        (Fintype.card G : ℂ)⁻¹ * ∑ x, f x * (χ (-x) * conj (coefficient g χ)) := by
    simp only [coefficient, mul_assoc, sum_mul]
  -- Expand only the first coefficient.
  simp_rw [hf]
  rw [← mul_sum, sum_comm]
  simp_rw [← mul_sum, h]

theorem abelian_plancherel (f : G → ℂ) :
    (∑ χ : AddChar G ℂ, ‖coefficient f χ‖ ^ 2) =
      (Fintype.card G : ℝ)⁻¹ * ∑ x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simpa only [Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_pow] using abelian_parseval f f

/-- Exercise 13(c). Convolution with the character kernel recovers the function. -/
theorem delta_convolution (f : G → ℂ) (x : G) :
    (Fintype.card G : ℂ)⁻¹ * ∑ y : G, f y * (∑ χ : AddChar G ℂ, χ (x - y)) = f x := by
  classical
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [character_kernel, sub_eq_zero, mul_ite, mul_zero]
  rw [Finset.sum_eq_single x]
  · field_simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

theorem character_kernel_mass :
    ((Fintype.card G : ℂ)⁻¹ * ∑ x : G, ∑ χ : AddChar G ℂ, χ x) = 1 := by
  classical
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [character_kernel, hc]

def convolution (f g : G → ℂ) (x : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ y, f y * g (x - y)

/-- Exercise 13(a). The Fourier coefficient of a convolution is a product. -/
theorem coefficient_convolution (f g : G → ℂ) (χ : AddChar G ℂ) :
    coefficient (convolution f g) χ = coefficient f χ * coefficient g χ := by
  classical
  unfold coefficient convolution
  simp only [mul_assoc, sum_mul, ← mul_sum]
  congr 1
  rw [sum_comm]
  simp only [mul_sum, mul_assoc]
  apply sum_congr rfl
  intro y _
  have h := Fintype.sum_equiv (Equiv.addRight y)
    (fun x : G => g ((x + y) - y) * χ (-(x + y)))
    (fun x : G => g (x - y) * χ (-x)) (fun _ => rfl)
  simp only [add_sub_cancel_right, neg_add, AddChar.map_add_eq_mul, ← mul_assoc, ← sum_mul] at h
  calc
    _ = ((Fintype.card G : ℂ)⁻¹ * f y) * ∑ x : G, g (x - y) * χ (-x) := by
      simp only [mul_sum, mul_assoc]
    _ = (f y * χ (-y) * (Fintype.card G : ℂ)⁻¹) * ∑ x : G, g x * χ (-x) := by
      rw [← h]
      ring
    _ = _ := by simp only [mul_sum, mul_assoc]

end FiniteAbelian

/-- Exercise 1(a). Sampling frequencies are periodic modulo N. -/
theorem sampling_periodic (f : ZMod N → ℂ) (k : ℤ) :
    cyclicCoeff f (↑(k + (N : ℤ)) : ZMod N) = cyclicCoeff f (k : ZMod N) := by
  simp

/-- Exercise 4 and Problem 3(a). -/
def cyclicDual : ZMod N ≃+ AddChar (ZMod N) ℂ := AddChar.zmodAddEquiv

theorem cyclicDual_apply (k x : ZMod N) :
    cyclicDual k x = ZMod.stdAddChar (k * x) := rfl

theorem cyclicCoeff_eq_coefficient (f : ZMod N → ℂ) (k : ZMod N) :
    cyclicCoeff f k = coefficient f (cyclicDual k) := by
  simp only [cyclicCoeff, coefficient, ZMod.card, ZMod.dft_apply, cyclicDual_apply, smul_eq_mul]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [mul_comm (f x), mul_neg, mul_comm k x]

theorem cyclic_plancherel (f : ZMod N → ℂ) :
    (∑ k : ZMod N, ‖cyclicCoeff f k‖ ^ 2) = (N : ℝ)⁻¹ * ∑ x, ‖f x‖ ^ 2 := by
  classical
  simp_rw [cyclicCoeff_eq_coefficient]
  rw [Fintype.sum_equiv cyclicDual.toEquiv
    (fun k => ‖coefficient f (cyclicDual k)‖ ^ 2)
    (fun χ => ‖coefficient f χ‖ ^ 2) (fun _ => rfl), abelian_plancherel, ZMod.card]

theorem cyclic_character_unique (χ : AddChar (ZMod N) ℂ) :
    ∃! k : ZMod N, (cyclicDual (N := N)) k = χ :=
  ⟨cyclicDual.symm χ, cyclicDual.apply_symm_apply χ,
    fun _ hk => cyclicDual.injective (hk.trans (cyclicDual.apply_symm_apply χ).symm)⟩

/-- Exercise 10. A finite cyclic group is the cyclic group of its cardinality. -/
def cyclicClassification (G : Type*) [AddGroup G] (h : IsAddCyclic G) :
    ZMod (Nat.card G) ≃+ G := zmodAddCyclicAddEquiv h

theorem cyclic_iff_zmod (G : Type*) [AddGroup G] [Finite G] :
    IsAddCyclic G ↔ ∃ n : ℕ, Nonempty (ZMod n ≃+ G) := by
  constructor
  · intro h
    exact ⟨Nat.card G, ⟨cyclicClassification G h⟩⟩
  · rintro ⟨n, ⟨e⟩⟩
    exact isAddCyclic_of_surjective e.toAddMonoidHom e.surjective

/-- Problem 1. -/
def chineseRemainder {m n : ℕ} (h : m.Coprime n) :
    ZMod (m * n) ≃+ ZMod m × ZMod n := (ZMod.chineseRemainder h).toAddEquiv

/-- Existence of the prime-power decomposition in Problem 2. -/
theorem prime_power_decomposition (G : Type) [AddCommGroup G] [Finite G] :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℕ) (_ : ∀ i, Nat.Prime (p i)) (e : ι → ℕ),
      Nonempty (G ≃+ ⨁ i : ι, ZMod (p i ^ e i)) :=
  AddCommGroup.equiv_directSum_zmod_of_finite G

/-- Cyclicity assertion of Problem 4. -/
theorem prime_unit_group_cyclic (p : ℕ) [Fact p.Prime] : IsCyclic (ZMod p)ˣ := by
  infer_instance

def prime_unit_group_equiv (p : ℕ) [Fact p.Prime] :
    Multiplicative (ZMod (p - 1)) ≃* (ZMod p)ˣ := by
  have hc : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  rw [← hc]
  exact zmodCyclicMulEquiv (prime_unit_group_cyclic p)

/-- Splitting the unnormalized DFT sum into the two half-length transforms. -/
theorem radix_two_split (z : ℂ) (f : ℕ → ℂ) (m : ℕ) :
    (∑ j ∈ range (2 * m), f j * z ^ j) =
      (∑ j ∈ range m, f (2 * j) * (z ^ 2) ^ j) +
        z * ∑ j ∈ range m, f (2 * j + 1) * (z ^ 2) ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, sum_range_succ, sum_range_succ, ih]
    simp only [sum_range_succ, pow_mul, pow_succ z (2 * m)]
    ring

/-- Solving the operation-count recurrence in Theorem 1.3.
The recurrence is the hypothesis supplied by the FFT implementation. -/
theorem radix_two_cost (cost : ℕ → ℕ) (h₀ : cost 0 = 0)
    (hstep : ∀ n, cost (n + 1) ≤ 2 * cost n + 8 * 2 ^ n) (n : ℕ) :
    cost n ≤ 4 * 2 ^ n * n := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    calc
      _ ≤ 2 * cost n + 8 * 2 ^ n := hstep n
      _ ≤ 2 * (4 * 2 ^ n * n) + 8 * 2 ^ n := by omega
      _ = _ := by rw [pow_succ]; ring

/-- Exercise 11. Rows and columns are indexed by the reduced residues,
in ascending order. -/
def unitResidues (n : ℕ) : List ℕ :=
  (List.range n).filter (fun a => Nat.Coprime a n)

def unitMultiplicationTable (n : ℕ) : List (List ℕ) :=
  (unitResidues n).map fun a => (unitResidues n).map fun b => (a * b) % n

theorem unit_table_3 : unitMultiplicationTable 3 = [[1, 2], [2, 1]] := by decide
theorem unit_table_4 : unitMultiplicationTable 4 = [[1, 3], [3, 1]] := by decide
theorem unit_table_5 : unitMultiplicationTable 5 = [[1, 2, 3, 4], [2, 4, 1, 3], [3, 1, 4, 2], [4, 3, 2, 1]] := by decide
theorem unit_table_6 : unitMultiplicationTable 6 = [[1, 5], [5, 1]] := by decide
theorem unit_table_8 : unitMultiplicationTable 8 = [[1, 3, 5, 7], [3, 1, 7, 5], [5, 7, 1, 3], [7, 5, 3, 1]] := by decide
theorem unit_table_9 : unitMultiplicationTable 9 = [[1, 2, 4, 5, 7, 8], [2, 4, 8, 1, 5, 7], [4, 8, 7, 2, 1, 5], [5, 1, 2, 7, 8, 4], [7, 5, 1, 8, 4, 2], [8, 7, 5, 4, 2, 1]] := by decide


/-- Testing whether a reduced residue generates all the reduced residues. -/
def hasUnitGenerator (n : ℕ) : Bool :=
  (unitResidues n).any fun a =>
    (unitResidues n).all fun b =>
      (List.range (unitResidues n).length).any fun k => a ^ k % n == b

theorem exercise11_cyclicity :
    [3, 4, 5, 6, 8, 9].map hasUnitGenerator =
      [true, true, true, true, false, true] := by decide

end
end SteinShakarchi.Chapter07
