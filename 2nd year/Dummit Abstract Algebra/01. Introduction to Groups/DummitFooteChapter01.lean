module
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-! # Dummit and Foote, Abstract Algebra, Chapter 1
Selected results from §§1.1–1.7.
-/

@[expose] public section

namespace DummitFoote.Chapter01

open Function

section Axioms

variable {G : Type*} [Group G]

/-- Proposition 1(1), uniqueness of an identity. -/
theorem identity_unique (e : G) (he : ∀ a : G, e * a = a) : e = 1 := by
  simpa using he 1

/-- Proposition 1(2), uniqueness of the inverse, even with a single equation. -/
theorem inverse_unique {a b : G} (h : a * b = 1) : b = a⁻¹ := by
  apply mul_left_cancel (a := a)
  simpa using h

/-- Proposition 1(3). -/
theorem inverse_involution (a : G) : (a⁻¹)⁻¹ = a := inv_inv a

/-- Proposition 1(4). -/
theorem product_inverse (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := mul_inv_rev a b

/-- A full bracketing of a nonempty word. -/
inductive Bracketing (G : Type*) where
  | atom : G → Bracketing G
  | join : Bracketing G → Bracketing G → Bracketing G

def Bracketing.word : Bracketing G → List G
  | .atom a => [a]
  | .join l r => l.word ++ r.word

def Bracketing.eval : Bracketing G → G
  | .atom a => a
  | .join l r => l.eval * r.eval

theorem Bracketing.eval_eq_prod (t : Bracketing G) : t.eval = t.word.prod := by
  induction t with
  | atom a => simp [eval, word]
  | join l r hl hr => simp [eval, word, List.prod_append, hl, hr]

/-- Proposition 1(5), generalized associativity for all bracketings of the same word. -/
theorem bracketing_independent {s t : Bracketing G} (h : s.word = t.word) :
    s.eval = t.eval := by
  rw [s.eval_eq_prod, t.eval_eq_prod, h]

/-- Proposition 2, unique solution to left multiplication. -/
theorem solve_left (a b : G) : ∃! x : G, a * x = b := by
  refine ⟨a⁻¹ * b, by simp, ?_⟩
  intro x hx
  apply mul_left_cancel (a := a)
  simpa using hx

/-- Proposition 2, unique solution to right multiplication. -/
theorem solve_right (a b : G) : ∃! x : G, x * a = b := by
  refine ⟨b * a⁻¹, by simp, ?_⟩
  intro x hx
  apply mul_right_cancel (b := a)
  simpa using hx

/-- An exponent is a multiple of the element order exactly when the power is one. -/
theorem power_eq_one_iff (a : G) (n : ℕ) : a ^ n = 1 ↔ orderOf a ∣ n :=
  orderOf_dvd_iff_pow_eq_one.symm

end Axioms

section Dihedral

open DihedralGroup
variable (n : ℕ)

/-- The two constructors give the two disjoint normal forms of §1.2.
Mathlib orders the reflected form as `s r^i`. -/
theorem dihedral_normal_form (g : DihedralGroup n) :
    (∃ i, g = r i) ∨ (∃ i, g = sr i) := by
  cases g with
  | r i => exact Or.inl ⟨i, rfl⟩
  | sr i => exact Or.inr ⟨i, rfl⟩

theorem dihedral_rotation_pow (k : ℕ) : (r 1 : DihedralGroup n) ^ k = r k :=
  r_one_pow k

theorem dihedral_reflection_sq (i : ZMod n) : (sr i : DihedralGroup n) ^ 2 = 1 := by
  rw [pow_two, sr_mul_self]

theorem dihedral_reflect_rotation (i : ZMod n) :
    sr 0 * r i * sr 0 = (r i : DihedralGroup n)⁻¹ := by
  rw [sr_mul_r, zero_add, sr_mul_sr, zero_sub, inv_r]

theorem dihedral_order [NeZero n] : Fintype.card (DihedralGroup n) = 2 * n :=
  card

theorem dihedral_rotation_order : orderOf (r 1 : DihedralGroup n) = n :=
  orderOf_r_one

end Dihedral

section Permutations

variable {α : Type*}

/-- Composition in the symmetric group acts from right to left. -/
theorem perm_mul_apply (σ τ : Equiv.Perm α) (x : α) : (σ * τ) x = σ (τ x) := rfl

theorem permutation_inverse_apply (σ : Equiv.Perm α) (x : α) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

theorem symmetric_group_order [Fintype α] [DecidableEq α] :
    Fintype.card (Equiv.Perm α) = (Fintype.card α).factorial :=
  Fintype.card_perm

end Permutations

section Matrices

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Membership in the general linear group at the level of the underlying matrix. -/
theorem matrix_invertible_iff (A : Matrix ι ι K) : IsUnit A ↔ A.det ≠ 0 :=
  (Matrix.isUnit_iff_isUnit_det A).trans isUnit_iff_ne_zero

theorem determinant_multiplicative (A B : Matrix ι ι K) :
    (A * B).det = A.det * B.det :=
  Matrix.det_mul A B

end Matrices

section Quaternions

open QuaternionGroup

abbrev Q8 := QuaternionGroup 2

theorem quaternion_order : Fintype.card Q8 = 8 := by
  exact QuaternionGroup.card

/-- The two standard generators have a common square, the central element −1. -/
theorem quaternion_generator_squares :
    (a 1 : Q8) ^ 2 = a 2 ∧ (xa 0 : Q8) ^ 2 = a 2 := by
  exact ⟨a_one_pow 2, xa_sq 0⟩

theorem quaternion_second_generator_order : orderOf (xa 0 : Q8) = 4 :=
  orderOf_xa 0

/-- The textbook's unsigned units are `i = a 1`, `j = xa 0`, and `k = xa 3`. -/
theorem quaternion_cyclic_products :
    (a 1 : Q8) * xa 0 = xa 3 ∧
    (xa 0 : Q8) * xa 3 = a 1 ∧
    (xa 3 : Q8) * a 1 = xa 0 := by
  constructor
  · rw [a_mul_xa]
    decide
  constructor
  · rw [xa_mul_xa]
    decide
  · rw [xa_mul_a]
    decide

theorem quaternion_generators_do_not_commute :
    (a 1 : Q8) * xa 0 ≠ xa 0 * a 1 := by
  rw [a_mul_xa, xa_mul_a]
  decide

end Quaternions

section Maps

variable {G H : Type*} [Group G] [Group H]

theorem hom_preserves_inverse (f : G →* H) (a : G) : f a⁻¹ = (f a)⁻¹ :=
  map_inv f a

theorem hom_preserves_integer_powers (f : G →* H) (a : G) (n : ℤ) :
    f (a ^ n) = f a ^ n :=
  map_zpow f a n

theorem iso_preserves_order (f : G ≃* H) (a : G) : orderOf (f a) = orderOf a :=
  orderOf_injective f.toMonoidHom f.injective a

end Maps

section Actions

variable {G X : Type*} [Group G] [MulAction G X]

/-- The permutation representation attached to a group action in §1.7. -/
theorem action_permutation (g : G) (x : X) :
    MulAction.toPermHom G X g x = g • x :=
  rfl

/-- The action law agrees with multiplication in the permutation group. -/
theorem action_permutation_product (g h : G) :
    MulAction.toPermHom G X (g * h) =
      MulAction.toPermHom G X g * MulAction.toPermHom G X h :=
  map_mul (MulAction.toPermHom G X) g h

theorem fixes_iff_stabilizer (g : G) (x : X) :
    g ∈ MulAction.stabilizer G x ↔ g • x = x :=
  MulAction.mem_stabilizer_iff

theorem orbit_membership (x y : X) : y ∈ MulAction.orbit G x ↔ ∃ g : G, g • x = y :=
  MulAction.mem_orbit_iff

end Actions

end DummitFoote.Chapter01
