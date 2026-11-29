import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic

/-!
# Chapter 8: Symbols and alphabetical index

A Lean 4 companion to the appendix of Delgado Pineda and Muñoz Bouzo,
*Lenguaje matemático, conjuntos y números*, pp. 271–279.
The names below are grouped by topic. The checked examples distinguish symbols
that the book reuses. Check from Mathlib v4.28.0 with
`lake env lean /path/to/Chapter08.lean`.

| Book topic | Lean vocabulary | Earlier chapter |
| --- | --- | --- |
| Connectives, quantifiers, predicates, truth tables, inference | `Prop`, `Bool`, `Decidable`, `∀`, `∃` | 1–2 |
| Sets, set families, membership, inclusion | `Set`, `Set.Nonempty`, `Set.Disjoint`, `Set.powerset` | 2 |
| Relations, equivalence classes, partitions, quotients | `α → β → Prop`, `Setoid`, `Quotient`, `Quotient.mk` | 3 |
| Order, intervals, bounds, extrema | `PartialOrder`, `LinearOrder`, `Set.Icc`, `IsLUB`, `IsGLB`, `IsGreatest`, `IsLeast` | 3, 6 |
| Maps, domain and range, inverse, image and preimage | `α → β`, `Set.range`, `Equiv.symm`, `f '' A`, `f ⁻¹' B` | 3 |
| Equipotence, embeddings, finite and infinite cardinals | `Equiv`, `Function.Embedding`, `Finite`, `Infinite`, `Cardinal.mk` | 3, 5 |
| Groups, rings, fields, substructures, homomorphisms | `Group`, `Ring`, `Field`, `Subgroup`, `Subring`, `Subfield`, `MonoidHom`, `RingHom` | 4 |
| Induction, integer division, gcd, lcm, Bézout | `Nat.rec`, `Nat.strongRecOn`, `Int.ediv`, `Int.emod`, `Int.gcd`, `Int.lcm`, `Int.gcd_eq_gcd_ab` | 5 |
| Decimal rationals, floor, density, completeness, Dedekind cuts | `TerminatingDecimal`, `Int.floor`, `Dense`, `isLUB_csSup`, `Chapter06.DedekindUpperCut` | 6 |
| Complex coordinates, modulus, argument, roots and Gauss integers | `Complex.re`, `Complex.im`, `‖z‖`, `Complex.arg`, `nthRoots`, `GaussianInt` | 7 |

The book's PM denotes a named axiomatic system for propositional logic.
The examples here use Lean's propositions and proof rules directly. Implication
and biconditional use `→` and `↔`. Entailment is expressed by the hypotheses and
conclusion of a theorem. The types `ℕ`, `ℤ`, `ℚ`, `ℝ`, and `ℂ` denote the
book's standard number systems.
-/

namespace MathematicalLanguage.Chapter08

open Set Function
open scoped BigOperators symmDiff ComplexConjugate Cardinal

/-! ## Logic, predicates and mappings -/

section Logic

variable {α β : Type*} {P Q : Prop}

/-- The book's exclusive disjunction is propositional `Xor'`. -/
theorem exclusive_or : Xor' P Q ↔ (P ∧ ¬Q) ∨ (Q ∧ ¬P) := Iff.rfl

theorem biconditional : (P ↔ Q) ↔ (P → Q) ∧ (Q → P) :=
  ⟨fun h => ⟨h.mp, h.mpr⟩, fun h => ⟨h.1, h.2⟩⟩

theorem modus_ponens (hp : P) (hpq : P → Q) : Q := hpq hp

theorem quantified_implication {p q : α → Prop} (h : ∀ x, p x → q x) :
    (∃ x, p x) → ∃ x, q x := by
  rintro ⟨x, hx⟩
  exact ⟨x, h x hx⟩

/-- The notation for the class of x denotes a quotient element. -/
theorem class_equality (s : Setoid α) (x y : α) :
    Quotient.mk s x = Quotient.mk s y ↔ s.r x y := Quotient.eq

/-- The book's \(B^A\) is the function type `A → B`. For sets, use their subtypes. -/
abbrev MapsBetween (A B : Type*) := A → B

abbrev SelfMaps (A : Type*) := MapsBetween A A

theorem graph_membership (f : α → β) (A : Set α) (x : α) (y : β) :
    (x, y) ∈ graphOn f A ↔ x ∈ A ∧ f x = y := by
  simp [graphOn]

theorem image_membership (f : α → β) (A : Set α) (y : β) :
    y ∈ f '' A ↔ ∃ x ∈ A, f x = y := Iff.rfl

theorem preimage_membership (f : α → β) (B : Set β) (x : α) :
    x ∈ f ⁻¹' B ↔ f x ∈ B := Iff.rfl

end Logic

/-! ## Set operations and indexed families -/

section Sets

variable {α ι : Type*} (A B U : Set α) (x : α)

theorem set_membership :
    (x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B) ∧
    (x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B) ∧
    (x ∈ U \ A ↔ x ∈ U ∧ x ∉ A) ∧
    (x ∈ Aᶜ ↔ x ∉ A) ∧
    (x ∈ A ∆ B ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A)) ∧
    x ∉ (∅ : Set α) := by
  simp [symmDiff_def]

/-- `A ⊆ B` permits equality. Strict inclusion is written `A ⊂ B`. -/
theorem subset_notation : (A ⊆ B) ↔ (∀ x ∈ A, x ∈ B) := Iff.rfl

theorem indexed_intersection (F : ι → Set α) :
    x ∈ ⋂ i, F i ↔ ∀ i, x ∈ F i := mem_iInter

theorem indexed_union (F : ι → Set α) :
    x ∈ ⋃ i, F i ↔ ∃ i, x ∈ F i := mem_iUnion

theorem family_intersection (G : Set (Set α)) :
    x ∈ ⋂₀ G ↔ ∀ F ∈ G, x ∈ F := mem_sInter

theorem family_union (G : Set (Set α)) :
    x ∈ ⋃₀ G ↔ ∃ F ∈ G, x ∈ F := mem_sUnion

/-- A bounded family can be indexed with the subtype of valid indices. -/
theorem finite_family (n : ℕ) (F : ℕ → Set α) :
    (x ∈ ⋂ i : ↥(Finset.Icc 1 n), F i ↔ ∀ i, 1 ≤ i → i ≤ n → x ∈ F i) ∧
    (x ∈ ⋃ i : ↥(Finset.Icc 1 n), F i ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ x ∈ F i) := by
  simp only [mem_iInter, mem_iUnion, Subtype.forall, Subtype.exists, Finset.mem_Icc]
  tauto

/-- `Set α` is the type of subsets of α. `𝒫 A` collects subsets of a given set A. -/
theorem powerset_membership : B ∈ 𝒫 A ↔ B ⊆ A := Iff.rfl

theorem cartesian_membership {β : Type*} (C : Set β) (y : β) :
    (x, y) ∈ A ×ˢ C ↔ x ∈ A ∧ y ∈ C := Iff.rfl

end Sets

/-! ## Number systems and arithmetic -/

/-- A star on a number system in the book excludes zero. Mathlib's `Kˣ`
denotes multiplicative units, which has a different meaning in a ring such as ℤ. -/
abbrev NonzeroElements (K : Type*) [Zero K] := {x : K // x ≠ 0}

abbrev PositiveNaturals := NonzeroElements ℕ

abbrev IntegerResidues (p : ℕ) := ZMod p

/-- The additive quotient ℝ modulo the subgroup of integer multiples of 2π. -/
abbrev RealModuloTwoPi := Real.Angle

theorem real_modulo_two_pi_eq (x y : ℝ) :
    (x : RealModuloTwoPi) = (y : RealModuloTwoPi) ↔
      ∃ k : ℤ, x - y = 2 * Real.pi * (k : ℝ) :=
  Real.Angle.angle_eq_iff_two_pi_dvd_sub

def TerminatingDecimal (q : ℚ) : Prop := ∃ a : ℤ, ∃ n : ℕ, q = (a : ℚ) / 10 ^ n

def integerSqrtTwo : Set ℝ := {x | ∃ a b : ℤ, x = (a : ℝ) + (b : ℝ) * √2}

theorem integer_multiples (n x : ℤ) :
    x ∈ AddSubgroup.zmultiples n ↔ n ∣ x := Int.mem_zmultiples_iff

theorem multiples_as_products (n x : ℤ) :
    x ∈ AddSubgroup.zmultiples n ↔ ∃ k : ℤ, x = k * n := by
  rw [Int.mem_zmultiples_iff]
  exact exists_congr fun k => by rw [mul_comm k n]

/-- The book's nonnegative cone includes zero. -/
theorem nonnegative_part {G : Type*} [Preorder G] [Zero G] (x : G) :
    x ∈ Ici (0 : G) ↔ 0 ≤ x := Iff.rfl

/-- Floor uses `⌊x⌋` or `Int.floor x`, in contrast to the quotient class notation. -/
theorem integer_part (x : ℝ) (n : ℤ) :
    ⌊x⌋ = n ↔ (n : ℝ) ≤ x ∧ x < (n : ℝ) + 1 := Int.floor_eq_iff

theorem countable_cardinal : Cardinal.mk ℕ = ℵ₀ := Cardinal.mk_nat

/-! ## Finite sums, products and combinatorial coefficients -/

def sumOneThrough {M : Type*} [AddCommMonoid M] (a : ℕ → M) (n : ℕ) : M :=
  ∑ i ∈ Finset.Icc 1 n, a i

def prodOneThrough {M : Type*} [CommMonoid M] (a : ℕ → M) (n : ℕ) : M :=
  ∏ i ∈ Finset.Icc 1 n, a i

theorem binomial_coefficient {m n : ℕ} (h : n ≤ m) :
    m.choose n = m.factorial / (n.factorial * (m-n).factorial) :=
  Nat.choose_eq_factorial_div_factorial h

theorem variations {m n : ℕ} (h : n ≤ m) :
    m.descFactorial n = m.factorial / (m-n).factorial := Nat.descFactorial_eq_div h

/-! ## Complex notation -/

theorem binomial_form (z : ℂ) :
    (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
  simpa [mul_comm] using Complex.re_add_im z

theorem conjugate_coordinates (z : ℂ) :
    (conj z).re = z.re ∧ (conj z).im = -z.im :=
  ⟨Complex.conj_re z, Complex.conj_im z⟩

theorem euler_formula (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, mul_comm Complex.I]

theorem exponential_form (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z :=
  Complex.norm_mul_exp_arg_mul_I z

end MathematicalLanguage.Chapter08
