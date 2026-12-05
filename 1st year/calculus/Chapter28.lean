import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spivak, Calculus, Chapter 28: Fields

The chapter's field and positive-cone axioms, concrete finite and ordered
examples, the least-upper-bound property, and exercises 1–11. The final
two exercises use a quadratic pair algebra and the real quaternions.
-/

section

namespace Spivak.Calculus.Chapter28

/-- The seven conditions in the definition of a field, using right identities
and existential inverse laws as in the text. -/
structure FieldLaws (F : Type*) [Zero F] [One F] [Add F] [Mul F] : Prop where
  add_assoc : ∀ a b c : F, (a + b) + c = a + (b + c)
  add_zero : ∀ a : F, a + 0 = a
  add_inverse : ∀ a : F, ∃ b : F, a + b = 0
  add_comm : ∀ a b : F, a + b = b + a
  mul_assoc : ∀ a b c : F, (a * b) * c = a * (b * c)
  one_ne_zero : (1 : F) ≠ 0
  mul_one : ∀ a : F, a * 1 = a
  mul_inverse : ∀ a : F, a ≠ 0 → ∃ b : F, a * b = 1
  mul_comm : ∀ a b : F, a * b = b * a
  left_distrib : ∀ a b c : F, a * (b + c) = a * b + a * c

theorem fieldLaws_of_field (F : Type*) [Field F] : FieldLaws F :=
  ⟨add_assoc, add_zero, fun a => ⟨-a, add_neg_cancel a⟩, add_comm, mul_assoc,
    one_ne_zero, mul_one, fun a ha => ⟨a⁻¹, mul_inv_cancel₀ ha⟩, mul_comm, mul_add⟩

theorem rational_fieldLaws : FieldLaws ℚ := fieldLaws_of_field ℚ
theorem real_fieldLaws : FieldLaws ℝ := fieldLaws_of_field ℝ
theorem complex_fieldLaws : FieldLaws ℂ := fieldLaws_of_field ℂ

/-- The chapter's ordered-field axioms on a subset of positive elements.
Excluding zero and excluding both signs makes the trichotomy exclusive. -/
structure PositiveCone (F : Type*) [Field F] (P : Set F) : Prop where
  zero_not_mem : (0 : F) ∉ P
  sign_total : ∀ a : F, a = 0 ∨ a ∈ P ∨ -a ∈ P
  add_mem : ∀ {a b : F}, a ∈ P → b ∈ P → a + b ∈ P
  mul_mem : ∀ {a b : F}, a ∈ P → b ∈ P → a * b ∈ P

theorem PositiveCone.not_neg_mem {F : Type*} [Field F] {P : Set F}
    (h : PositiveCone F P) {a : F} (ha : a ∈ P) : -a ∉ P := by
  intro hn
  exact h.zero_not_mem (by simpa using h.add_mem ha hn)

theorem PositiveCone.one_mem {F : Type*} [Field F] {P : Set F}
    (h : PositiveCone F P) : (1 : F) ∈ P := by
  rcases h.sign_total 1 with hz | hp | hn
  · exact (one_ne_zero hz).elim
  · exact hp
  · simpa using h.mul_mem hn hn

theorem PositiveCone.sq_mem {F : Type*} [Field F] {P : Set F}
    (h : PositiveCone F P) {a : F} (ha : a ≠ 0) : a ^ 2 ∈ P := by
  rcases h.sign_total a with hz | hp | hn
  · exact (ha hz).elim
  · simpa only [pow_two] using h.mul_mem hp hp
  · simpa only [neg_mul_neg, pow_two] using h.mul_mem hn hn

/-- A field containing a square root of minus one admits no positive cone. -/
theorem no_positiveCone_of_sq_eq_neg_one {F : Type*} [Field F] {i : F}
    (hi : i ^ 2 = -1) : ¬ ∃ P : Set F, PositiveCone F P := by
  rintro ⟨P, hP⟩
  have hn : i ≠ 0 := by
    rintro rfl
    simp at hi
  exact hP.not_neg_mem hP.one_mem (hi ▸ hP.sq_mem hn)

theorem complex_no_positiveCone : ¬ ∃ P : Set ℂ, PositiveCone ℂ P :=
  no_positiveCone_of_sq_eq_neg_one Complex.I_sq

/-- Every positive natural cast is positive in any cone. -/
theorem PositiveCone.natCast_mem {F : Type*} [Field F] {P : Set F}
    (h : PositiveCone F P) (n : ℕ) (hn : 0 < n) : (n : F) ∈ P := by
  induction n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simpa using h.one_mem
    · rw [Nat.cast_succ]
      exact h.add_mem (ih hn') h.one_mem

theorem no_positiveCone_of_natCast_eq_zero {F : Type*} [Field F] {n : ℕ}
    (hn : 0 < n) (hz : (n : F) = 0) : ¬ ∃ P : Set F, PositiveCone F P := by
  rintro ⟨P, hP⟩
  exact hP.zero_not_mem (hz ▸ hP.natCast_mem n hn)

theorem positiveCone_of_order (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    PositiveCone F {x | 0 < x} := by
  refine ⟨lt_irrefl _, ?_, fun ha hb => add_pos ha hb, fun ha hb => mul_pos ha hb⟩
  intro a
  rcases lt_trichotomy a 0 with ha | ha | ha
  · exact Or.inr (Or.inr (neg_pos.mpr ha))
  · exact Or.inl ha
  · exact Or.inr (Or.inl ha)

/-- The order obtained from the chapter's positive subset. -/
def ConeLT {F : Type*} [Field F] (P : Set F) (a b : F) : Prop := b - a ∈ P

theorem coneLT_iff_lt {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (a b : F) : ConeLT {x | 0 < x} a b ↔ a < b := sub_pos

/-- The chapter defines the non-strict order by adjoining equality. -/
def ConeLE {F : Type*} [Field F] (P : Set F) (a b : F) : Prop := ConeLT P a b ∨ a = b

theorem coneLE_iff_le {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (a b : F) : ConeLE {x | 0 < x} a b ↔ a ≤ b := by
  rw [ConeLE, coneLT_iff_lt]
  exact le_iff_lt_or_eq.symm

theorem coneLT_trans {F : Type*} [Field F] {P : Set F}
    (h : PositiveCone F P) {a b c : F} (hab : ConeLT P a b) (hbc : ConeLT P b c) :
    ConeLT P a c := by
  have hm : (b - a) + (c - b) = c - a := by ring
  change c - a ∈ P
  rw [← hm]
  exact h.add_mem hab hbc

/-- The complete ordered-field property P13, expressed using least upper bounds. -/
def HasLeastUpperBounds (F : Type*) [LE F] : Prop :=
  ∀ A : Set F, A.Nonempty → BddAbove A → ∃ x, IsLUB A x

theorem real_hasLeastUpperBounds : HasLeastUpperBounds ℝ :=
  fun A hA hb => ⟨sSup A, isLUB_csSup hA hb⟩

/-- The rational Archimedean property in the multiplicative form used in the chapter. -/
theorem rational_archimedean {x : ℚ} (hx : 0 < x) (y : ℚ) :
    ∃ n : ℕ, 0 < n ∧ y < (n : ℚ) * x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (y / x)
  refine ⟨n + 1, Nat.zero_lt_succ n, (div_lt_iff₀ hx).mp (hn.trans ?_)⟩
  exact_mod_cast Nat.lt_succ_self n

/-- The diagonal field whose elements are the real pairs `(a, a)`. -/
def RealDiagonal := {p : ℝ × ℝ // p.1 = p.2}

def realDiagonalEquiv : RealDiagonal ≃ ℝ where
  toFun p := p.val.1
  invFun a := ⟨(a, a), rfl⟩
  left_inv := by
    rintro ⟨⟨a,b⟩, h⟩
    change a = b at h
    subst b
    rfl
  right_inv := fun _ => rfl

noncomputable instance : Field RealDiagonal := realDiagonalEquiv.field

theorem realDiagonal_fieldLaws : FieldLaws RealDiagonal :=
  fieldLaws_of_field RealDiagonal

theorem realDiagonal_add (a b : ℝ) :
    realDiagonalEquiv.symm a + realDiagonalEquiv.symm b = realDiagonalEquiv.symm (a + b) := rfl

theorem realDiagonal_mul (a b : ℝ) :
    realDiagonalEquiv.symm a * realDiagonalEquiv.symm b = realDiagonalEquiv.symm (a * b) := rfl

theorem realDiagonal_positiveCone :
    PositiveCone RealDiagonal {x | 0 < realDiagonalEquiv x} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ¬ (0 : ℝ) < 0
    exact lt_irrefl _
  · intro a
    rcases lt_trichotomy (realDiagonalEquiv a) 0 with h | h | h
    · exact Or.inr (Or.inr (neg_pos.mpr h))
    · exact Or.inl (realDiagonalEquiv.injective h)
    · exact Or.inr (Or.inl h)
  · intro a b ha hb
    change 0 < realDiagonalEquiv a + realDiagonalEquiv b
    exact add_pos ha hb
  · intro a b ha hb
    change 0 < realDiagonalEquiv a * realDiagonalEquiv b
    exact mul_pos ha hb

end Spivak.Calculus.Chapter28

end

section

namespace Spivak.Calculus.Chapter28

/-- The book's two-element field, with both operation tables. -/
theorem twoElementField_tables :
    (0 : ZMod 2) + 0 = 0 ∧ 0 + (1 : ZMod 2) = 1 ∧
    (1 : ZMod 2) + 0 = 1 ∧ (1 : ZMod 2) + 1 = 0 ∧
    (0 : ZMod 2) * 0 = 0 ∧ 0 * (1 : ZMod 2) = 0 ∧
    (1 : ZMod 2) * 0 = 0 ∧ (1 : ZMod 2) * 1 = 1 := by
  decide

/-- Exercise 1: the operation tables are exactly reduction modulo three. -/
theorem threeElementField_tables (x y : ZMod 3) :
    (x + y).val = (x.val + y.val) % 3 ∧
    (x * y).val = (x.val * y.val) % 3 :=
  ⟨ZMod.val_add x y, ZMod.val_mul x y⟩

/-- A chapter-style positive cone cannot exist on the three-element field. -/
theorem threeElementField_noPositiveCone (P : Set (ZMod 3))
    (h₀ : (0 : ZMod 3) ∉ P)
    (hadd : ∀ x y, x ∈ P → y ∈ P → x + y ∈ P) :
    ¬ ((1 : ZMod 3) ∈ P ∨ (-(1 : ZMod 3)) ∈ P) := by
  rintro (h | h)
  · have hz : (1 : ZMod 3) + (1 + 1) = 0 := by decide
    exact h₀ (hz ▸ hadd 1 (1 + 1) h (hadd 1 1 h h))
  · have hz : (-(1 : ZMod 3)) + (-1 + -1) = 0 := by decide
    exact h₀ (hz ▸ hadd (-1) (-1 + -1) h (hadd (-1) (-1) h h))

/-- The same obstruction for the two-element field. -/
theorem twoElementField_noPositiveCone (P : Set (ZMod 2))
    (h₀ : (0 : ZMod 2) ∉ P)
    (hadd : ∀ x y, x ∈ P → y ∈ P → x + y ∈ P) :
    ¬ ((1 : ZMod 2) ∈ P ∨ (-(1 : ZMod 2)) ∈ P) := by
  rintro (h | h)
  · have hz : (1 : ZMod 2) + 1 = 0 := by decide
    exact h₀ (hz ▸ hadd 1 1 h h)
  · have hz : (-(1 : ZMod 2)) + -1 = 0 := by decide
    exact h₀ (hz ▸ hadd (-1) (-1) h h)

/-- Exercise 2: the residue two is nonzero and squares to zero modulo four. -/
theorem fourResidues_nonzero_square_zero :
    (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) * 2 = 0 := by
  decide

/-- In particular the nonzero residue two has no multiplicative inverse. -/
theorem fourResidues_two_no_inverse : ¬ ∃ x : ZMod 4, 2 * x = 1 := by
  rintro ⟨x, hx⟩
  have hz : (2 : ZMod 4) = 0 := by
    calc
      2 = 2 * (2 * x) := by rw [hx, mul_one]
      _ = (2 * 2) * x := (mul_assoc _ _ _).symm
      _ = 0 := by rw [fourResidues_nonzero_square_zero.2, zero_mul]
  exact fourResidues_nonzero_square_zero.1 hz

/-- The carrier in Exercise 3, with the two named nontrivial elements. -/
inductive FourElementField
  | zero
  | one
  | alpha
  | beta
  deriving DecidableEq

namespace FourElementField

instance : Zero FourElementField := ⟨zero⟩
instance : One FourElementField := ⟨one⟩

/-- The addition table in Exercise 3. -/
def addTable : FourElementField → FourElementField → FourElementField
  | zero, x | x, zero => x
  | one, alpha | alpha, one => beta
  | one, beta | beta, one => alpha
  | alpha, beta | beta, alpha => one
  | _, _ => zero

/-- The multiplication table in Exercise 3. -/
def mulTable : FourElementField → FourElementField → FourElementField
  | zero, _ | _, zero => zero
  | one, x | x, one => x
  | alpha, alpha => beta
  | beta, beta => alpha
  | alpha, beta | beta, alpha => one

instance : Add FourElementField := ⟨addTable⟩
instance : Mul FourElementField := ⟨mulTable⟩
instance : Neg FourElementField := ⟨id⟩
instance : Inv FourElementField := ⟨fun
  | alpha => beta
  | beta => alpha
  | x => x⟩

/-- Exercise 3: the two tables define a field. -/
instance : Field FourElementField := Field.ofMinimalAxioms FourElementField
  (by intro x y z; cases x <;> cases y <;> cases z <;> rfl)
  (by intro x; cases x <;> rfl)
  (by intro x; cases x <;> rfl)
  (by intro x y z; cases x <;> cases y <;> cases z <;> rfl)
  (by intro x y; cases x <;> cases y <;> rfl)
  (by intro x; cases x <;> rfl)
  (by
    intro x hx
    cases x
    · exact (hx rfl).elim
    all_goals rfl)
  rfl
  (by intro x y z; cases x <;> cases y <;> cases z <;> rfl)
  ⟨zero, one, by decide⟩

theorem add_eq_table (x y : FourElementField) : x + y = addTable x y := rfl

theorem mul_eq_table (x y : FourElementField) : x * y = mulTable x y := rfl

end FourElementField

end Spivak.Calculus.Chapter28

end

section

namespace Spivak.Calculus.Chapter28

section FieldExercises

variable {F : Type*} [Field F]

/-- Exercise 4(a). In characteristic two every element is its own additive inverse. -/
theorem add_self_zero_of_one_add_one_zero (h : (1 : F) + 1 = 0) (a : F) :
    a + a = 0 := by
  simpa [mul_add] using congrArg (a * ·) h

/-- Exercise 4(b). A single nonzero element with vanishing double forces characteristic two. -/
theorem one_add_one_zero_of_add_self_zero {a : F} (ha : a ≠ 0) (h : a + a = 0) :
    (1 : F) + 1 = 0 := by
  have hz : a * (1 + 1) = 0 := by simpa [mul_add] using h
  exact (mul_eq_zero.mp hz).resolve_left ha

/-- Exercise 5(a). Natural-number casts encode repeated addition of one. -/
theorem repeat_one_mul (m n : ℕ) : (m : F) * (n : F) = (↑(m * n) : F) :=
  (Nat.cast_mul m n).symm

/-- Exercise 5(b). If a positive natural casts to zero, the least such natural is prime. -/
theorem positive_characteristic_is_prime (h : ∃ m : ℕ, 0 < m ∧ (m : F) = 0) :
    (ringChar F).Prime ∧
      IsLeast {m : ℕ | 0 < m ∧ (m : F) = 0} (ringChar F) := by
  obtain ⟨m, hm, hz⟩ := h
  have hdiv := (CharP.cast_eq_zero_iff F (ringChar F) m).mp hz
  have hpos : 0 < ringChar F := Nat.pos_of_ne_zero (by
    intro he
    exact hm.ne' (Nat.zero_dvd.mp (he ▸ hdiv)))
  exact ⟨CharP.char_prime_of_ne_zero F hpos.ne', ⟨hpos, (ringChar.spec F _).mpr dvd_rfl⟩,
    fun n hn => Nat.le_of_dvd hn.1 ((CharP.cast_eq_zero_iff F (ringChar F) n).mp hn.2)⟩

/-- Exercise 6(a). Two different positive natural numbers have equal casts in a finite field. -/
theorem finite_field_natCast_collision [Finite F] :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m ≠ n ∧ (m : F) = (n : F) := by
  obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => ((k + 1 : ℕ) : F))
  exact ⟨m + 1, n + 1, Nat.succ_pos _, Nat.succ_pos _,
    fun h => hne (Nat.succ.inj h), heq⟩

/-- Exercise 6(b). A positive natural number casts to zero in any finite field. -/
theorem finite_field_positive_natCast_zero [Finite F] :
    ∃ k : ℕ, 0 < k ∧ (k : F) = 0 := by
  obtain ⟨m, n, _, _, hne, heq⟩ := finite_field_natCast_collision (F := F)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨n - m, Nat.sub_pos_of_lt hlt, by rw [Nat.cast_sub hlt.le, ← heq, sub_self]⟩
  · exact ⟨m - n, Nat.sub_pos_of_lt hlt, by rw [Nat.cast_sub hlt.le, heq, sub_self]⟩

/-- Exercise 7. Cramer's rule solves the two equations when the determinant is nonzero. -/
theorem solve_two_equations (a b c d α β : F) (h : a * d - b * c ≠ 0) :
    ∃ x y : F, a * x + b * y = α ∧ c * x + d * y = β := by
  refine ⟨(d * α - b * β) / (a * d - b * c),
    (a * β - c * α) / (a * d - b * c), ?_, ?_⟩
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    calc
      _ = (α * (a * d - b * c)) / (a * d - b * c) := by
        congr 1
        ring
      _ = α := mul_div_cancel_right₀ α h
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    calc
      _ = (β * (a * d - b * c)) / (a * d - b * c) := by
        congr 1
        ring
      _ = β := mul_div_cancel_right₀ β h

/-- Exercise 8(a). Zero has exactly one square root. -/
theorem square_roots_zero : {x : F | x ^ 2 = 0} = {0} := by
  ext x
  simp

/-- Exercise 8(b). The square roots are a chosen root and its negative. -/
theorem square_roots_eq_pair {a b : F} (hb : b ^ 2 = a) :
    {x : F | x ^ 2 = a} = {b, -b} := by
  ext x
  rw [Set.mem_setOf_eq, ← hb, sq_eq_sq_iff_eq_or_eq_neg]
  simp

/-- Exercise 8(b). For a nonzero square, the two displayed roots coincide exactly in
characteristic two. -/
theorem square_roots_pair_distinct_iff {a b : F} (ha : a ≠ 0) (hb : b ^ 2 = a) :
    b ≠ -b ↔ (1 : F) + 1 ≠ 0 := by
  have hb0 : b ≠ 0 := by rintro rfl; exact ha (by simpa using hb.symm)
  constructor
  · intro h htwo
    exact h (eq_neg_of_add_eq_zero_left (add_self_zero_of_one_add_one_zero htwo b))
  · intro h he
    exact h (one_add_one_zero_of_add_self_zero hb0 (by
      calc b + b = -b + b := congrArg (· + b) he
           _ = 0 := neg_add_cancel b))

/-- Exercise 9(a). The quadratic formula applies when two is invertible. -/
theorem quadratic_formula_of_discriminant (b c r : F) (h2 : (2 : F) ≠ 0)
    (hr : r ^ 2 = b ^ 2 - 4 * c) :
    ((-b + r) / 2) ^ 2 + b * ((-b + r) / 2) + c = 0 := by
  field_simp [h2]
  linear_combination hr

/-- Exercise 9(b). Over the two-element field every element is a square, but the
quadratic with coefficients one has no root. -/
theorem zmod_two_quadratic_counterexample :
    (2 : ZMod 2) = 0 ∧ (∀ a : ZMod 2, ∃ b : ZMod 2, b ^ 2 = a) ∧
      ¬ ∃ x : ZMod 2, x ^ 2 + x + 1 = 0 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro a
    refine ⟨a, ?_⟩
    fin_cases a <;> decide
  · rintro ⟨x, hx⟩
    fin_cases x <;> contradiction

end FieldExercises

end Spivak.Calculus.Chapter28

end

section

namespace Spivak.Calculus.Chapter28

/-- Exercise 10. The pair `(x, y)` represents `x + y ω` with `ω² = a`. -/
abbrev SquareRootExtension (F : Type*) (a : F) [Zero F] :=
  QuadraticAlgebra F a 0

/-- Exercise 10(a). The pair algebra is a field when the radicand has no square root. -/
def squareRootExtensionField {F : Type*} [Field F] (a : F)
    (ha : ∀ r : F, r ^ 2 ≠ a) : Field (SquareRootExtension F a) := by
  letI : Fact (∀ r : F, r ^ 2 ≠ a + 0 * r) := ⟨by simpa using ha⟩
  infer_instance

/-- Addition in the square-root extension is coordinatewise. -/
theorem squareRootExtension_add {F : Type*} [Field F] (a x y z w : F) :
    (⟨x, y⟩ : SquareRootExtension F a) + ⟨z, w⟩ = ⟨x + z, y + w⟩ := rfl

/-- Multiplication in the square-root extension uses the relation `ω² = a`. -/
theorem squareRootExtension_mul {F : Type*} [Field F] (a x y z w : F) :
    (⟨x, y⟩ : SquareRootExtension F a) * ⟨z, w⟩ = ⟨x * z + a * y * w, y * z + x * w⟩ := by
  simp [add_comm]

/-- Exercise 10(b). The field inclusion sends `x` to the pair `(x, 0)`. -/
def squareRootExtensionEmbedding {F : Type*} [Field F] (a : F) :
    F →+* SquareRootExtension F a :=
  algebraMap F _

theorem squareRootExtensionEmbedding_apply {F : Type*} [Field F] (a x : F) :
    squareRootExtensionEmbedding a x = ⟨x, 0⟩ := rfl

theorem squareRootExtensionEmbedding_injective {F : Type*} [Field F] (a : F) :
    Function.Injective (squareRootExtensionEmbedding a) := by
  intro x y h
  exact congrArg QuadraticAlgebra.re h

/-- Exercise 10(c). The new square root of `a` is the pair `(0, 1)`. -/
theorem squareRootExtension_root {F : Type*} [Field F] (a : F) :
    (⟨0, 1⟩ : SquareRootExtension F a) ^ 2 = squareRootExtensionEmbedding a a := by
  rw [pow_two, squareRootExtension_mul, squareRootExtensionEmbedding_apply]
  simp

private theorem rat_two_not_square (r : ℚ) : r ^ 2 ≠ 2 := by
  have h := (irrational_sqrt_ratCast_iff_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)).mp
    (by simpa using irrational_sqrt_two)
  intro hr
  exact h ⟨r, by simpa [pow_two] using hr.symm⟩

/-- Evaluate the rational pair algebra at the positive real square root of two. -/
noncomputable def sqrtTwoToReal : SquareRootExtension ℚ 2 →+* ℝ :=
  (QuadraticAlgebra.lift (R := ℚ) (a := 2) (b := 0) ⟨Real.sqrt 2, by
    norm_num [Rat.smul_def, ← pow_two]⟩).toRingHom

theorem sqrtTwoToReal_apply (x y : ℚ) :
    sqrtTwoToReal ⟨x, y⟩ = (x : ℝ) + (y : ℝ) * Real.sqrt 2 := by
  simp [sqrtTwoToReal, Rat.smul_def]

local instance : Fact (∀ r : ℚ, r ^ 2 ≠ 2 + 0 * r) :=
  ⟨fun r => by simpa using rat_two_not_square r⟩

/-- The example `F₁` as a subfield of the reals. -/
noncomputable def sqrtTwoSubfield : Subfield ℝ :=
  sqrtTwoToReal.fieldRange

theorem mem_sqrtTwoSubfield (u : ℝ) :
    u ∈ sqrtTwoSubfield ↔ ∃ x y : ℚ, u = (x : ℝ) + (y : ℝ) * Real.sqrt 2 := by
  change (∃ z, sqrtTwoToReal z = u) ↔ _
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact ⟨x, y, sqrtTwoToReal_apply x y⟩
  · rintro ⟨x, y, rfl⟩
    exact ⟨⟨x, y⟩, sqrtTwoToReal_apply x y⟩

theorem sqrtTwoToReal_injective : Function.Injective sqrtTwoToReal :=
  sqrtTwoToReal.injective

/-- The positive elements of `F₁` are those whose real values are positive. -/
def sqrtTwoPositive (u : sqrtTwoSubfield) : Prop := 0 < (u : ℝ)

theorem sqrtTwoPositive_trichotomy (u : sqrtTwoSubfield) :
    (u = 0 ∨ sqrtTwoPositive u ∨ sqrtTwoPositive (-u)) ∧
      (u = 0 → ¬ sqrtTwoPositive u ∧ ¬ sqrtTwoPositive (-u)) ∧
      (sqrtTwoPositive u → ¬ sqrtTwoPositive (-u)) := by
  have hz : (u : ℝ) = 0 ↔ u = 0 := by
    exact ⟨fun h => Subtype.ext h, fun h => by simp [h]⟩
  simp only [sqrtTwoPositive, Subfield.coe_neg, ← hz, Left.neg_pos_iff]
  constructor
  · rcases lt_trichotomy (u : ℝ) 0 with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  constructor
  · intro h
    simp [h]
  · intro h
    exact not_lt_of_ge h.le

theorem sqrtTwoPositive_add {u v : sqrtTwoSubfield} (hu : sqrtTwoPositive u)
    (hv : sqrtTwoPositive v) : sqrtTwoPositive (u + v) :=
  add_pos hu hv

theorem sqrtTwoPositive_mul {u v : sqrtTwoSubfield} (hu : sqrtTwoPositive u)
    (hv : sqrtTwoPositive v) : sqrtTwoPositive (u * v) :=
  mul_pos hu hv

/-- The denominator in the conjugate formula is nonzero for a nonzero pair. -/
theorem sqrtTwo_denominator_ne_zero {x y : ℚ}
    (h : (x : ℝ) + (y : ℝ) * Real.sqrt 2 ≠ 0) : x ^ 2 - 2 * y ^ 2 ≠ 0 := by
  have hn : (⟨x, y⟩ : SquareRootExtension ℚ 2) ≠ 0 := by
    intro hz
    apply h
    rw [← sqrtTwoToReal_apply, hz, map_zero]
  have hd := mt QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp hn
  simpa [QuadraticAlgebra.norm_def, pow_two, mul_assoc] using hd

/-- The rational-conjugate inverse formula for the chapter's field `F₁`. -/
theorem sqrtTwo_inverse {x y : ℚ}
    (h : (x : ℝ) + (y : ℝ) * Real.sqrt 2 ≠ 0) :
    ((x : ℝ) + (y : ℝ) * Real.sqrt 2)⁻¹ =
      ((x / (x ^ 2 - 2 * y ^ 2) : ℚ) : ℝ) +
        ((-y / (x ^ 2 - 2 * y ^ 2) : ℚ) : ℝ) * Real.sqrt 2 := by
  have hd : (x : ℝ) ^ 2 - 2 * (y : ℝ) ^ 2 ≠ 0 := by
    exact_mod_cast sqrtTwo_denominator_ne_zero h
  push_cast
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [div_mul_eq_mul_div, ← add_div, ← mul_div_assoc, div_eq_iff hd, one_mul]
  linear_combination -(y : ℝ) ^ 2 * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))

end Spivak.Calculus.Chapter28

end

section

open scoped Quaternion

namespace Spivak.Calculus.Chapter28

/-- The real quaternion operations in Exercise 11 form a division ring. -/
noncomputable def quaternionDivisionRing : DivisionRing ℍ[ℝ] := inferInstance

/-- Exercise 11(a): addition of the quadruples is coordinatewise. -/
theorem quaternion_add_coordinates (s t u v w x y z : ℝ) :
    (⟨s, t, u, v⟩ : ℍ[ℝ]) + ⟨w, x, y, z⟩ =
      ⟨s + w, t + x, u + y, v + z⟩ := rfl

/-- Exercise 11(a): the product on quadruples is the Hamilton product. -/
theorem quaternion_mul_coordinates (s t u v w x y z : ℝ) :
    (⟨s, t, u, v⟩ : ℍ[ℝ]) * ⟨w, x, y, z⟩ =
      ⟨s * w - t * x - u * y - v * z,
        s * x + t * w + u * z - v * y,
        s * y + u * w + v * x - t * z,
        s * z + v * w + t * y - u * x⟩ := by
  rw [QuaternionAlgebra.mk_mul_mk]
  congr 1 <;> ring

/-- Exercise 11(a): conjugation divided by the squared norm gives the inverse. -/
theorem quaternion_inverse_coordinates (w x y z : ℝ) :
    let d := w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2
    let q : ℍ[ℝ] := ⟨w, x, y, z⟩
    q⁻¹ = ⟨w / d, -x / d, -y / d, -z / d⟩ := by
  dsimp only
  rw [Quaternion.inv_def, Quaternion.normSq_def']
  ext <;> simp [div_eq_mul_inv, mul_comm]

def quaternionI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

def quaternionJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

def quaternionK : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- Exercise 11(b): the rows of the Hamilton multiplication table on its imaginary units. -/
theorem quaternion_imaginary_table :
    (quaternionI * quaternionI = -1 ∧ quaternionI * quaternionJ = quaternionK ∧
      quaternionI * quaternionK = -quaternionJ) ∧
    (quaternionJ * quaternionI = -quaternionK ∧ quaternionJ * quaternionJ = -1 ∧
      quaternionJ * quaternionK = quaternionI) ∧
    (quaternionK * quaternionI = quaternionJ ∧ quaternionK * quaternionJ = -quaternionI ∧
      quaternionK * quaternionK = -1) := by
  repeat' constructor
  all_goals
    ext <;> norm_num [quaternionI, quaternionJ, quaternionK]

/-- Exercise 11(b): the displayed units exhibit failure of multiplication commutativity. -/
theorem quaternion_imaginary_not_commute : quaternionI * quaternionJ ≠ quaternionJ * quaternionI := by
  intro h
  have hk := congrArg QuaternionAlgebra.imK h
  norm_num [quaternionI, quaternionJ] at hk

end Spivak.Calculus.Chapter28

end

section

namespace Spivak.Calculus.Chapter28

theorem twoElementField_fieldLaws : FieldLaws (ZMod 2) :=
  fieldLaws_of_field (ZMod 2)

theorem threeElementField_fieldLaws : FieldLaws (ZMod 3) :=
  fieldLaws_of_field (ZMod 3)

theorem fourElementField_fieldLaws : FieldLaws FourElementField :=
  fieldLaws_of_field FourElementField

theorem twoElementField_has_no_cone : ¬ ∃ P : Set (ZMod 2), PositiveCone (ZMod 2) P :=
  no_positiveCone_of_natCast_eq_zero (n := 2) (by decide) (by decide)

theorem threeElementField_has_no_cone : ¬ ∃ P : Set (ZMod 3), PositiveCone (ZMod 3) P :=
  no_positiveCone_of_natCast_eq_zero (n := 3) (by decide) (by decide)

theorem fourResidues_not_fieldLaws : ¬ FieldLaws (ZMod 4) := by
  intro h
  exact fourResidues_two_no_inverse (h.mul_inverse 2 fourResidues_nonzero_square_zero.1)

theorem sqrtTwoSubfield_positiveCone :
    PositiveCone sqrtTwoSubfield {u | sqrtTwoPositive u} := by
  refine ⟨?_, fun u => (sqrtTwoPositive_trichotomy u).1,
    sqrtTwoPositive_add, sqrtTwoPositive_mul⟩
  exact ((sqrtTwoPositive_trichotomy 0).2.1 rfl).1

end Spivak.Calculus.Chapter28

end
