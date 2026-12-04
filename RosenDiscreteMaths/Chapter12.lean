import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Tactic

/-!
# Rosen, Discrete Mathematics and Its Applications, Chapter 12 — Boolean Algebra

Truth-table semantics, canonical forms, universal gates, adders, and
two-level minimization. The existence proof considers every normalized cover.
-/

namespace Rosen.DiscreteMaths.Chapter12

open scoped BigOperators

abbrev Assignment (n : ℕ) := Fin n → Bool

/-- §12.1. The number of truth tables on n labelled inputs. -/
theorem boolean_function_count (n : ℕ) :
    Fintype.card (Assignment n → Bool) = 2 ^ (2 ^ n) := by
  simp [Assignment]

/-- §12.1. De Morgan's laws in an arbitrary Boolean algebra. -/
theorem de_morgan {α : Type*} [BooleanAlgebra α] (x y : α) :
    (x ⊓ y)ᶜ = xᶜ ⊔ yᶜ ∧ (x ⊔ y)ᶜ = xᶜ ⊓ yᶜ := by
  simp

/-- §12.1. The pair of absorption laws. -/
theorem absorption {α : Type*} [BooleanAlgebra α] (x y : α) :
    x ⊓ (x ⊔ y) = x ∧ x ⊔ (x ⊓ y) = x := by
  simp

inductive Expr (n : ℕ) where
  | constant (b : Bool) : Expr n
  | input (i : Fin n) : Expr n
  | complement (p : Expr n) : Expr n
  | product (p q : Expr n) : Expr n
  | sum (p q : Expr n) : Expr n

namespace Expr

variable {n : ℕ}

def eval (x : Assignment n) : Expr n → Bool
  | .constant b => b
  | .input i => x i
  | .complement p => !(p.eval x)
  | .product p q => p.eval x && q.eval x
  | .sum p q => p.eval x || q.eval x

/-- Interchange products with sums and zero with one. -/
def dual : Expr n → Expr n
  | .constant b => .constant (!b)
  | .input i => .input i
  | .complement p => .complement p.dual
  | .product p q => .sum p.dual q.dual
  | .sum p q => .product p.dual q.dual

theorem eval_dual (x : Assignment n) (p : Expr n) :
    p.dual.eval x = !(p.eval (fun i => !x i)) := by
  induction p <;> simp_all [dual, eval, Bool.not_and, Bool.not_or]

/-- §12.1. Valid identities remain valid after dualization. -/
theorem duality {p q : Expr n} (h : ∀ x, p.eval x = q.eval x) (x : Assignment n) :
    p.dual.eval x = q.dual.eval x := by
  rw [eval_dual, eval_dual, h]

def productList : List (Expr n) → Expr n
  | [] => .constant true
  | p :: ps => .product p (productList ps)

def sumList : List (Expr n) → Expr n
  | [] => .constant false
  | p :: ps => .sum p (sumList ps)

theorem eval_productList (x : Assignment n) (ps : List (Expr n)) :
    (productList ps).eval x = ps.all (eval x) := by
  induction ps <;> simp_all [productList, eval]

theorem eval_sumList (x : Assignment n) (ps : List (Expr n)) :
    (sumList ps).eval x = ps.any (eval x) := by
  induction ps <;> simp_all [sumList, eval]

def literal (i : Fin n) (b : Bool) : Expr n :=
  if b then .input i else .complement (.input i)

@[simp] theorem eval_literal (x : Assignment n) (i : Fin n) (b : Bool) :
    (literal i b).eval x = (x i == b) := by
  cases b <;> cases h : x i <;> simp [literal, eval, h]

def minterm (row : Assignment n) : Expr n :=
  productList (List.ofFn fun i => literal i (row i))

theorem eval_minterm (x row : Assignment n) :
    (minterm row).eval x = true ↔ x = row := by
  simp [minterm, eval_productList, List.all_eq_true, funext_iff]

/-- §12.2. Sum of the minterms belonging to the true rows. -/
noncomputable def sumOfProducts (f : Assignment n → Bool) : Expr n :=
  sumList ((Finset.univ.filter fun row => f row = true).toList.map minterm)

theorem eval_sumOfProducts (f : Assignment n → Bool) (x : Assignment n) :
    (sumOfProducts f).eval x = f x := by
  apply Bool.eq_iff_iff.mpr
  simp only [sumOfProducts, eval_sumList, List.any_eq_true, List.mem_map,
    Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨row, hr, rfl⟩, hm⟩
    exact (eval_minterm x row).mp hm ▸ hr
  · intro hx
    exact ⟨minterm x, ⟨x, hx, rfl⟩, (eval_minterm x x).mpr rfl⟩

/-- A product of maxterms, one for each false row. -/
noncomputable def productOfSums (f : Assignment n → Bool) : Expr n :=
  (sumOfProducts fun x => !(f (fun i => !x i))).dual

theorem eval_productOfSums (f : Assignment n → Bool) (x : Assignment n) :
    (productOfSums f).eval x = f x := by
  simp [productOfSums, eval_dual, eval_sumOfProducts]

end Expr

section Gates

/-- A circuit whose only operation is a fixed binary gate. -/
inductive GateExpr (n : ℕ) where
  | input (i : Fin n) : GateExpr n
  | gate (p q : GateExpr n) : GateExpr n

def GateExpr.eval {n : ℕ} (op : Bool → Bool → Bool) (x : Assignment n) :
    GateExpr n → Bool
  | .input i => x i
  | .gate p q => op (p.eval op x) (q.eval op x)

def nand (a b : Bool) : Bool := !(a && b)

def nor (a b : Bool) : Bool := !(a || b)

namespace Expr

variable {n : ℕ}

private def nandNot (a : GateExpr n) : GateExpr n := .gate a a

private def nandAnd (a b : GateExpr n) : GateExpr n := nandNot (.gate a b)

private def nandOr (a b : GateExpr n) : GateExpr n := .gate (nandNot a) (nandNot b)

private def norNot (a : GateExpr n) : GateExpr n := .gate a a

private def norOr (a b : GateExpr n) : GateExpr n := norNot (.gate a b)

private def norAnd (a b : GateExpr n) : GateExpr n := .gate (norNot a) (norNot b)

/-- The seed input generates constants without adding a constant gate. -/
def toNand (seed : Fin n) : Expr n → GateExpr n
  | .constant b =>
    let t := GateExpr.gate (.input seed) (nandNot (.input seed))
    if b then t else nandNot t
  | .input i => .input i
  | .complement p => nandNot (p.toNand seed)
  | .product p q => nandAnd (p.toNand seed) (q.toNand seed)
  | .sum p q => nandOr (p.toNand seed) (q.toNand seed)

def toNor (seed : Fin n) : Expr n → GateExpr n
  | .constant b =>
    let f := GateExpr.gate (.input seed) (norNot (.input seed))
    if b then norNot f else f
  | .input i => .input i
  | .complement p => norNot (p.toNor seed)
  | .product p q => norAnd (p.toNor seed) (q.toNor seed)
  | .sum p q => norOr (p.toNor seed) (q.toNor seed)

theorem eval_toNand (seed : Fin n) (p : Expr n) (x : Assignment n) :
    (p.toNand seed).eval nand x = p.eval x := by
  induction p with
  | constant b => cases b <;> cases h : x seed <;> simp [toNand, nandNot, nand, GateExpr.eval, eval, h]
  | input => rfl
  | complement p ih => simp [toNand, nandNot, nand, GateExpr.eval, eval, ih]
  | product p q hp hq => simp [toNand, nandAnd, nandNot, nand, GateExpr.eval, eval, hp, hq]
  | sum p q hp hq => simp [toNand, nandOr, nandNot, nand, GateExpr.eval, eval, hp, hq, Bool.not_and]

theorem eval_toNor (seed : Fin n) (p : Expr n) (x : Assignment n) :
    (p.toNor seed).eval nor x = p.eval x := by
  induction p with
  | constant b => cases b <;> cases h : x seed <;> simp [toNor, norNot, nor, GateExpr.eval, eval, h]
  | input => rfl
  | complement p ih => simp [toNor, norNot, nor, GateExpr.eval, eval, ih]
  | product p q hp hq => simp [toNor, norAnd, norNot, nor, GateExpr.eval, eval, hp, hq, Bool.not_or]
  | sum p q hp hq => simp [toNor, norOr, norNot, nor, GateExpr.eval, eval, hp, hq]

end Expr

/-- §12.2. NAND alone represents every positive-arity Boolean function. -/
theorem nand_complete {n : ℕ} (seed : Fin n) (f : Assignment n → Bool) :
    ∃ p : GateExpr n, ∀ x, p.eval nand x = f x :=
  ⟨(Expr.sumOfProducts f).toNand seed,
    fun x => (Expr.eval_toNand seed _ x).trans (Expr.eval_sumOfProducts f x)⟩

theorem nor_complete {n : ℕ} (seed : Fin n) (f : Assignment n → Bool) :
    ∃ p : GateExpr n, ∀ x, p.eval nor x = f x :=
  ⟨(Expr.sumOfProducts f).toNor seed,
    fun x => (Expr.eval_toNor seed _ x).trans (Expr.eval_sumOfProducts f x)⟩

def majority (x y z : Bool) : Bool :=
  (x && y) || (x && z) || (y && z)

theorem majority_correct (x y z : Bool) :
    majority x y z = true ↔ 2 ≤ x.toNat + y.toNat + z.toNat := by
  cases x <;> cases y <;> cases z <;> decide

/-- Two switches with the lamp on when both are closed. -/
def twoSwitches (x y : Bool) : Bool := !(xor x y)

theorem twoSwitches_flip (x y : Bool) :
    twoSwitches (!x) y = !(twoSwitches x y) ∧
    twoSwitches x (!y) = !(twoSwitches x y) := by
  cases x <;> cases y <;> decide

/-- §12.3. Outputs are (sum, carry) in that order. -/
def halfAdder (x y : Bool) : Bool × Bool :=
  (xor x y, x && y)

def fullAdder (x y carry : Bool) : Bool × Bool :=
  let (s, c₁) := halfAdder x y
  let (t, c₂) := halfAdder s carry
  (t, c₁ || c₂)

theorem halfAdder_correct (x y : Bool) :
    (halfAdder x y).1.toNat + 2 * (halfAdder x y).2.toNat = x.toNat + y.toNat := by
  cases x <;> cases y <;> decide

theorem fullAdder_correct (x y c : Bool) :
    (fullAdder x y c).1.toNat + 2 * (fullAdder x y c).2.toNat =
      x.toNat + y.toNat + c.toNat := by
  cases x <;> cases y <;> cases c <;> decide

/-- Little-endian bits, with the head representing the least significant bit. -/
def bitValue : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bitValue bs

/-- Ripple-carry addition, padding the shorter argument with zero bits. -/
def rippleAdd : List Bool → List Bool → Bool → List Bool
  | [], [], c => [c]
  | x :: xs, [], c =>
    (fullAdder x false c).1 :: rippleAdd xs [] (fullAdder x false c).2
  | [], y :: ys, c =>
    (fullAdder false y c).1 :: rippleAdd [] ys (fullAdder false y c).2
  | x :: xs, y :: ys, c =>
    (fullAdder x y c).1 :: rippleAdd xs ys (fullAdder x y c).2
termination_by xs ys _ => xs.length + ys.length

theorem rippleAdd_correct (xs ys : List Bool) (c : Bool) :
    bitValue (rippleAdd xs ys c) = bitValue xs + bitValue ys + c.toNat := by
  induction xs, ys, c using rippleAdd.induct with
  | case1 c => simp [rippleAdd, bitValue]
  | case2 x xs c ih =>
    have h := fullAdder_correct x false c
    simp only [rippleAdd, bitValue, ih, Bool.toNat_false] at *
    omega
  | case3 y ys c ih =>
    have h := fullAdder_correct false y c
    simp only [rippleAdd, bitValue, ih, Bool.toNat_false] at *
    omega
  | case4 x xs y ys c ih =>
    have h := fullAdder_correct x y c
    simp only [rippleAdd, bitValue, ih] at *
    omega

end Gates

section Minimization

variable {n : ℕ}

/-- A product of literals. A missing entry means that the variable is free. -/
abbrev Cube (n : ℕ) := Fin n → Option Bool

def Cube.Matches (p : Cube n) (x : Assignment n) : Prop :=
  ∀ i b, p i = some b → x i = b

def Cube.minterm (x : Assignment n) : Cube n := fun i => some (x i)

@[simp] theorem Cube.matches_minterm (x y : Assignment n) :
    (Cube.minterm x).Matches y ↔ y = x := by
  simp [Cube.minterm, Cube.Matches, funext_iff]

def Cube.fix (p : Cube n) (i : Fin n) (b : Bool) : Cube n :=
  fun j => if j = i then some b else p j

/-- The chart-order relation: every row of p also lies in q. -/
def Cube.SubsumedBy (p q : Cube n) : Prop :=
  ∀ x, p.Matches x → q.Matches x

def Cube.IsImplicant (f : Assignment n → Bool) (p : Cube n) : Prop :=
  ∀ x, p.Matches x → f x = true

def Cube.IsPrime (f : Assignment n → Bool) (p : Cube n) : Prop :=
  p.IsImplicant f ∧
    ∀ q, q.IsImplicant f → p.SubsumedBy q → q.SubsumedBy p

def Cube.IsEssential (f : Assignment n → Bool) (p : Cube n) : Prop :=
  p.IsPrime f ∧ ∃ x, p.Matches x ∧ ∀ q, q.IsPrime f → q.Matches x → q = p

/-- §12.4. One-bit combination, shared by K-maps and tabulation. -/
theorem Cube.matches_merge (p : Cube n) (i : Fin n) (hi : p i = none) (x : Assignment n) :
    p.Matches x ↔ (p.fix i false).Matches x ∨ (p.fix i true).Matches x := by
  constructor
  · intro hp
    have hfix : (p.fix i (x i)).Matches x := by
      intro j b hj
      by_cases hji : j = i
      · subst j
        simpa [Cube.fix] using hj
      · exact hp j b (by simpa [Cube.fix, hji] using hj)
    cases h : x i
    · exact Or.inl (h ▸ hfix)
    · exact Or.inr (h ▸ hfix)
  · have hsub (b : Bool) (hb : (p.fix i b).Matches x) : p.Matches x := by
      intro j c hj
      have hji : j ≠ i := by
        rintro rfl
        simp [hi] at hj
      exact hb j c (by simpa [Cube.fix, hji] using hj)
    exact fun h => h.elim (hsub false) (hsub true)

theorem Cube.implicant_merge (f : Assignment n → Bool) (p : Cube n) (i : Fin n)
    (hi : p i = none) (h₀ : (p.fix i false).IsImplicant f)
    (h₁ : (p.fix i true).IsImplicant f) : p.IsImplicant f := by
  intro x hx
  exact ((p.matches_merge i hi x).mp hx).elim (h₀ x) (h₁ x)

def Cube.literalCount (p : Cube n) : ℕ :=
  (Finset.univ.filter fun i => (p i).isSome).card

def Covers (ps : Finset (Cube n)) (x : Assignment n) : Prop :=
  ∃ p ∈ ps, p.Matches x

def Represents (ps : Finset (Cube n)) (f : Assignment n → Bool) : Prop :=
  ∀ x, Covers ps x ↔ f x = true

def literalCount (ps : Finset (Cube n)) : ℕ :=
  ∑ p ∈ ps, p.literalCount

/-- Canonical normalized cover from the true rows of the truth table. -/
def canonicalCover (f : Assignment n → Bool) : Finset (Cube n) :=
  (Finset.univ.filter fun x => f x = true).image Cube.minterm

theorem canonicalCover_represents (f : Assignment n → Bool) :
    Represents (canonicalCover f) f := by
  intro x
  constructor
  · rintro ⟨p, hp, hx⟩
    rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
    rw [(Cube.matches_minterm y x).mp hx]
    exact (Finset.mem_filter.mp hy).2
  · intro hx
    exact ⟨Cube.minterm x, Finset.mem_image.mpr ⟨x, by simp [hx], rfl⟩,
      (Cube.matches_minterm x x).mpr rfl⟩

/-- First minimize the number of products, then their total literal count. -/
def IsMinimumCover (ps : Finset (Cube n)) (f : Assignment n → Bool) : Prop :=
  Represents ps f ∧
    ∀ qs, Represents qs f →
      ps.card ≤ qs.card ∧ (ps.card = qs.card → literalCount ps ≤ literalCount qs)

/-- A global optimum among all normalized covers. Repeated literals and
repeated products can be dropped, and contradictory products contribute zero. -/
theorem exists_minimum_cover (f : Assignment n → Bool) :
    ∃ ps, IsMinimumCover ps f := by
  classical
  let all := (Finset.univ : Finset (Cube n)).powerset.filter (fun ps => Represents ps f)
  have mem_all (ps : Finset (Cube n)) : ps ∈ all ↔ Represents ps f := by simp [all]
  obtain ⟨first, hf, hcard⟩ := Finset.exists_min_image all Finset.card
    ⟨canonicalCover f, (mem_all _).mpr (canonicalCover_represents f)⟩
  let fewest := all.filter fun ps => ps.card = first.card
  obtain ⟨best, hb, hlit⟩ := Finset.exists_min_image fewest literalCount
    ⟨first, by simp [fewest, hf]⟩
  have hb' := Finset.mem_filter.mp hb
  refine ⟨best, (mem_all best).mp hb'.1, ?_⟩
  intro qs hq
  have hqa := (mem_all qs).mpr hq
  refine ⟨hb'.2.trans_le (hcard qs hqa), fun he => hlit qs ?_⟩
  exact Finset.mem_filter.mpr ⟨hqa, he.symm.trans hb'.2⟩

/-- A prime cover must include a prime that uniquely covers a true row. -/
theorem essential_mem_prime_cover {f : Assignment n → Bool} {p : Cube n}
    {ps : Finset (Cube n)} (hp : p.IsEssential f) (hs : Represents ps f)
    (hprime : ∀ q ∈ ps, q.IsPrime f) : p ∈ ps := by
  obtain ⟨hp, x, hx, huniq⟩ := hp
  obtain ⟨q, hq, hqx⟩ := (hs x).mpr (hp.1 x hx)
  rwa [huniq q (hprime q hq) hqx] at hq

/-- Gray order used on a four-column K-map. -/
def grayPair : Fin 4 → Bool × Bool := ![(false, false), (false, true),
  (true, true), (true, false)]

theorem grayPair_adjacent (i : Fin 4) :
    xor (xor (grayPair i).1 (grayPair (i + 1)).1)
      (xor (grayPair i).2 (grayPair (i + 1)).2) = true := by
  fin_cases i <;> decide

/-- §12.4, Example 9. The five true rows combine to z or (not x and not y). -/
theorem quine_mccluskey_example (x y z : Bool) :
    ((x && y && z) || (x && !y && z) || (!x && y && z) ||
      (!x && !y && z) || (!x && !y && !z)) = (z || (!x && !y)) := by
  cases x <;> cases y <;> cases z <;> decide

/-- §12.4, BCD example. The six non-digit inputs are don't-care rows. -/
theorem bcd_at_least_five (w x y z : Bool)
    (digit : 8 * w.toNat + 4 * x.toNat + 2 * y.toNat + z.toNat < 10) :
    ((w || (x && y) || (x && z)) = true) ↔
      5 ≤ 8 * w.toNat + 4 * x.toNat + 2 * y.toNat + z.toNat := by
  cases w <;> cases x <;> cases y <;> cases z <;> simp_all

end Minimization

end Rosen.DiscreteMaths.Chapter12
