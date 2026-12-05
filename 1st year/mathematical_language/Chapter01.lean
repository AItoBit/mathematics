import Std.Tactic

/-!
# Chapter 1. Nociones de lógica

Based on Miguel Delgado Pineda and María José Muñoz Bouzo,
*Lenguaje matemático, conjuntos y números* (2010), pp. 3–32.
Run with Lean 4.19.0 using `lean mathematical_language/Chapter01.lean`.
-/

namespace MathematicalLanguage.Chapter01

-- §1.1–1.3. Syntax, truth values, and the distinction between a connective and a law.
inductive Formula where
  | atom : Nat → Formula
  | bot
  | top
  | neg : Formula → Formula
  | conj : Formula → Formula → Formula
  | disj : Formula → Formula → Formula
  | impl : Formula → Formula → Formula
  | iff : Formula → Formula → Formula
  deriving DecidableEq, Repr

abbrev Valuation := Nat → Bool

def Formula.eval : Formula → Valuation → Bool
  | .atom i, v => v i
  | .bot, _ => false
  | .top, _ => true
  | .neg p, v => !(p.eval v)
  | .conj p q, v => p.eval v && q.eval v
  | .disj p q, v => p.eval v || q.eval v
  | .impl p q, v => !(p.eval v) || q.eval v
  | .iff p q, v => p.eval v == q.eval v

open Formula

local prefix:max "¬ₗ" => neg
local infixr:75 " ∧ₗ " => conj
local infixr:70 " ∨ₗ " => disj
local infixr:65 " →ₗ " => impl
local infix:60 " ↔ₗ " => iff

def Equivalent (p q : Formula) : Prop := ∀ v, p.eval v = q.eval v
def Entails (p q : Formula) : Prop := ∀ v, p.eval v = true → q.eval v = true
def Tautology (p : Formula) : Prop := Equivalent p top
def Contradiction (p : Formula) : Prop := Equivalent p bot
def Satisfiable (p : Formula) : Prop := ∃ v, p.eval v = true

def exclusiveOr (p q : Formula) : Formula := ¬ₗ(p ↔ₗ q)

theorem equivalent_iff_tautology (p q : Formula) :
    Equivalent p q ↔ Tautology (p ↔ₗ q) := by
  constructor <;> intro h v <;> specialize h v
  all_goals
    cases hp : p.eval v <;> cases hq : q.eval v <;>
      simp_all [Tautology, Equivalent, eval]

theorem entails_iff_tautology (p q : Formula) :
    Entails p q ↔ Tautology (p →ₗ q) := by
  constructor
  · intro h v
    specialize h v
    cases hp : p.eval v <;> cases hq : q.eval v <;> simp_all [eval]
  · intro h v hp
    specialize h v
    simpa [eval, hp] using h

/-- A unary truth function is determined by two truth values. -/
theorem unary_table (f : Bool → Bool) (p : Bool) :
    f p = (if p then f true else f false) := by cases p <;> rfl

/-- A binary truth function is determined by four truth values. -/
theorem binary_table (f : Bool → Bool → Bool) (p q : Bool) :
    f p q = (if p then (if q then f true true else f true false)
             else (if q then f false true else f false false)) := by
  cases p <;> cases q <;> rfl

-- §1.4. Equivalence and inference laws, checked on arbitrary subformulas.
macro "truth_cases " p:ident " at " v:ident : tactic =>
  `(tactic| cases _h : Formula.eval $p $v)

theorem one_input_laws (p : Formula) :
    Equivalent (¬ₗ¬ₗp) p ∧ Equivalent (p ∨ₗ p) p ∧ Equivalent (p ∧ₗ p) p ∧
    Tautology (p →ₗ p) ∧ Tautology (p ↔ₗ p) ∧
    Tautology (p ∨ₗ ¬ₗp) ∧ Contradiction (p ∧ₗ ¬ₗp) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro v <;>
    truth_cases p at v <;> simp [eval, *]

theorem simplification_laws (p : Formula) :
    Equivalent (p ∨ₗ bot) p ∧ Equivalent (p ∧ₗ top) p ∧ Equivalent (top →ₗ p) p := by
  refine ⟨?_, ?_, ?_⟩ <;> intro v <;> truth_cases p at v <;> simp [eval, *]

theorem commutative_laws (p q : Formula) :
    Equivalent (p ∨ₗ q) (q ∨ₗ p) ∧ Equivalent (p ∧ₗ q) (q ∧ₗ p) ∧
    Equivalent (p ↔ₗ q) (q ↔ₗ p) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro v <;>
    truth_cases p at v <;> truth_cases q at v <;> simp [eval, *]

theorem de_morgan_laws (p q : Formula) :
    Equivalent (¬ₗ(p ∨ₗ q)) (¬ₗp ∧ₗ ¬ₗq) ∧
    Equivalent (¬ₗ(p ∧ₗ q)) (¬ₗp ∨ₗ ¬ₗq) := by
  refine ⟨?_, ?_⟩ <;> intro v <;>
    truth_cases p at v <;> truth_cases q at v <;> simp [eval, *]

theorem conditional_laws (p q : Formula) :
    Equivalent (p →ₗ q) (¬ₗp ∨ₗ q) ∧ Equivalent (p →ₗ q) (¬ₗ(p ∧ₗ ¬ₗq)) ∧
    Equivalent (p →ₗ q) (p ↔ₗ (p ∧ₗ q)) ∧
    Equivalent (p →ₗ q) (q ↔ₗ (p ∨ₗ q)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro v <;>
    truth_cases p at v <;> truth_cases q at v <;> simp [eval, *]

theorem biconditional_law (p q : Formula) :
    Equivalent (p ↔ₗ q) ((p →ₗ q) ∧ₗ (q →ₗ p)) := by
  intro v
  truth_cases p at v <;> truth_cases q at v <;> simp [eval, *]

theorem reductio_law (p q : Formula) :
    Equivalent (¬ₗp →ₗ q ∧ₗ ¬ₗq) p := by
  intro v
  truth_cases p at v <;> truth_cases q at v <;> simp [eval, *]

theorem transposition_laws (p q : Formula) :
    Equivalent (p →ₗ q) (¬ₗq →ₗ ¬ₗp) ∧ Equivalent (p ↔ₗ q) (¬ₗp ↔ₗ ¬ₗq) := by
  refine ⟨?_, ?_⟩ <;> intro v <;>
    truth_cases p at v <;> truth_cases q at v <;> simp [eval, *]

theorem associative_laws (p q r : Formula) :
    Equivalent ((p ∨ₗ q) ∨ₗ r) (p ∨ₗ (q ∨ₗ r)) ∧
    Equivalent ((p ∧ₗ q) ∧ₗ r) (p ∧ₗ (q ∧ₗ r)) ∧
    Equivalent ((p ↔ₗ q) ↔ₗ r) (p ↔ₗ (q ↔ₗ r)) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro v <;>
    truth_cases p at v <;> truth_cases q at v <;> truth_cases r at v <;>
    simp [eval, *]

theorem distributive_laws (p q r : Formula) :
    Equivalent (p ∨ₗ (q ∧ₗ r)) ((p ∨ₗ q) ∧ₗ (p ∨ₗ r)) ∧
    Equivalent (p ∧ₗ (q ∨ₗ r)) ((p ∧ₗ q) ∨ₗ (p ∧ₗ r)) ∧
    Equivalent (p →ₗ q ∨ₗ r) ((p →ₗ q) ∨ₗ (p →ₗ r)) ∧
    Equivalent (p →ₗ q ∧ₗ r) ((p →ₗ q) ∧ₗ (p →ₗ r)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro v <;>
    truth_cases p at v <;> truth_cases q at v <;> truth_cases r at v <;>
    simp [eval, *]

theorem inference_laws (p q : Formula) :
    Entails (p ∧ₗ q) p ∧ Entails p (p ∨ₗ q) ∧
    Entails (¬ₗp ∧ₗ (p ∨ₗ q)) q ∧ Entails (p ∧ₗ (¬ₗp ∨ₗ ¬ₗq)) (¬ₗq) ∧
    Entails ((p →ₗ q) ∧ₗ p) q ∧ Entails ((p →ₗ q) ∧ₗ ¬ₗq) (¬ₗp) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro v h <;>
    truth_cases p at v <;> truth_cases q at v <;> simp_all [eval]

-- §1.5. Truth tables list assignments with false before true and atom 0 first.
def extend (b : Bool) (v : Valuation) : Valuation
  | 0 => b
  | i + 1 => v i

def valuations : Nat → List Valuation
  | 0 => [fun _ => false]
  | n + 1 => (valuations n).map (extend false) ++ (valuations n).map (extend true)

def truthColumn (n : Nat) (p : Formula) : List Bool :=
  (valuations n).map p.eval

-- Examples 1.5–1.8. Exclusive disjunction, grouping, and order.
theorem example_1_5 :
    truthColumn 2 (exclusiveOr (atom 0) (atom 1)) = [false, true, true, false] := rfl

theorem example_1_6 :
    ¬ Equivalent (¬ₗ(atom 0) ∧ₗ atom 1) (¬ₗ(atom 0 ∧ₗ atom 1)) := by
  intro h
  exact (by decide : false ≠ true) (h (fun _ => false))

theorem example_1_7 :
    ¬ Equivalent ((atom 0 ∧ₗ atom 1) ∨ₗ atom 2) (atom 0 ∧ₗ (atom 1 ∨ₗ atom 2)) := by
  intro h
  exact (by decide : true ≠ false) (h (fun i => i == 2))

theorem example_1_8 :
    ¬ Equivalent (atom 0 →ₗ atom 1) (atom 1 →ₗ atom 0) := by
  intro h
  exact (by decide : true ≠ false) (h (fun i => i == 1))

def Formula.atomBound : Formula → Nat
  | .atom i => i + 1
  | .bot | .top => 0
  | .neg p => p.atomBound
  | .conj p q | .disj p q | .impl p q | .iff p q => max p.atomBound q.atomBound

theorem eval_agrees (p : Formula) (v w : Valuation)
    (h : ∀ i, i < p.atomBound → v i = w i) : p.eval v = p.eval w := by
  induction p with
  | atom i => exact h i (Nat.lt_succ_self i)
  | bot | top => rfl
  | neg p ih => simp only [eval, ih h]
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq =>
    have hp := ihp (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)))
    have hq := ihq (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))
    simp only [eval, hp, hq]

theorem valuations_cover (n : Nat) (v : Valuation) :
    ∃ w ∈ valuations n, ∀ i, i < n → v i = w i := by
  induction n generalizing v with
  | zero => exact ⟨fun _ => false, by simp [valuations], fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨w, hw, hagree⟩ := ih (fun i => v (i + 1))
    refine ⟨extend (v 0) w, ?_, ?_⟩
    · cases hv : v 0
      · exact List.mem_append_left _ (List.mem_map_of_mem hw)
      · exact List.mem_append_right _ (List.mem_map_of_mem hw)
    · intro i hi
      cases i with
      | zero => rfl
      | succ i => exact hagree i (by omega)

theorem valuations_length (n : Nat) : (valuations n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [valuations, ih, Nat.pow_succ, Nat.mul_two]

/-- The possible output columns, ordered as binary words from zero upward. -/
def truthWords : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (truthWords n).map (false :: ·) ++ (truthWords n).map (true :: ·)

theorem truthWords_length (n : Nat) : (truthWords n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [truthWords, ih, Nat.pow_succ, Nat.mul_two]

theorem mem_truthWords_iff (n : Nat) (word : List Bool) :
    word ∈ truthWords n ↔ word.length = n := by
  induction n generalizing word with
  | zero => simp [truthWords]
  | succ n ih =>
    cases word with
    | nil => simp [truthWords]
    | cons b tail => cases b <;> simp [truthWords, ih]

theorem truthColumn_mem_truthWords (n : Nat) (p : Formula) :
    truthColumn n p ∈ truthWords (2 ^ n) := by
  rw [mem_truthWords_iff]
  simp [truthColumn, valuations_length]

-- One, two, and three atoms have 4, 16, and 256 possible output columns.
example : ((truthWords (2 ^ 1)).length, (truthWords (2 ^ 2)).length,
    (truthWords (2 ^ 3)).length) = (4, 16, 256) := by
  simp only [truthWords_length]

def checkTautology (p : Formula) : Bool := (truthColumn p.atomBound p).all id

theorem checkTautology_correct (p : Formula) :
    checkTautology p = true ↔ Tautology p := by
  simp only [checkTautology, truthColumn, List.all_map, Function.comp_apply, id_eq,
    List.all_eq_true]
  constructor
  · intro h v
    obtain ⟨w, hw, hmatch⟩ := valuations_cover p.atomBound v
    exact (eval_agrees p v w hmatch).trans (h w hw)
  · intro h v _
    exact h v

theorem tautology_iff_no_refutation (p : Formula) :
    Tautology p ↔ ¬ ∃ v, p.eval v = false := by
  constructor
  · intro h ⟨v, hv⟩
    have ht : p.eval v = true := h v
    simp [hv] at ht
  · intro h v
    cases hv : p.eval v
    · exact False.elim (h ⟨v, hv⟩)
    · rfl

theorem resolution_law (p q r : Formula) :
    Tautology (((¬ₗp ∨ₗ q) ∧ₗ (p ∨ₗ r)) →ₗ (q ∨ₗ r)) := by
  intro v
  truth_cases p at v <;> truth_cases q at v <;> truth_cases r at v <;>
    simp [eval, *]

theorem hypothetical_syllogism (p q r : Formula) :
    Tautology ((p →ₗ q) →ₗ ((q →ₗ r) →ₗ (p →ₗ r))) := by
  intro v
  truth_cases p at v <;> truth_cases q at v <;> truth_cases r at v <;>
    simp [eval, *]

-- §1.6. A clause is a disjunction of literals; a CNF is a conjunction of clauses.
inductive Literal where
  | pos : Nat → Literal
  | neg : Nat → Literal
  deriving DecidableEq, Repr

abbrev Clause := List Literal
abbrev CNF := List Clause

def Literal.eval (v : Valuation) : Literal → Bool
  | .pos i => v i
  | .neg i => !(v i)

def evalClause (v : Valuation) (clause : Clause) : Bool :=
  clause.any (Literal.eval v)

def evalCNF (v : Valuation) (cnf : CNF) : Bool :=
  cnf.all (evalClause v)

def orCNF (left right : CNF) : CNF :=
  left.flatMap fun c => right.map fun d => c ++ d

theorem evalCNF_append (v : Valuation) (left right : CNF) :
    evalCNF v (left ++ right) = (evalCNF v left && evalCNF v right) := by
  simp [evalCNF, List.all_append]

theorem evalClause_append (v : Valuation) (left right : Clause) :
    evalClause v (left ++ right) = (evalClause v left || evalClause v right) := by
  simp [evalClause, List.any_append]

private theorem evalCNF_prepend_clause (v : Valuation) (c : Clause) (cs : CNF) :
    evalCNF v (cs.map fun d => c ++ d) = (evalClause v c || evalCNF v cs) := by
  induction cs with
  | nil => cases evalClause v c <;> rfl
  | cons d ds ih =>
    change (evalClause v (c ++ d) && evalCNF v (ds.map fun x => c ++ x)) =
      (evalClause v c || (evalClause v d && evalCNF v ds))
    rw [evalClause_append, ih]
    cases evalClause v c <;> rfl

theorem eval_orCNF (v : Valuation) (left right : CNF) :
    evalCNF v (orCNF left right) = (evalCNF v left || evalCNF v right) := by
  induction left with
  | nil => rfl
  | cons c cs ih =>
    change evalCNF v ((right.map fun d => c ++ d) ++ orCNF cs right) =
      ((evalClause v c && evalCNF v cs) || evalCNF v right)
    rw [evalCNF_append, evalCNF_prepend_clause, ih]
    cases evalClause v c <;> cases evalCNF v cs <;> cases evalCNF v right <;> rfl

/-- Compute the CNFs for a formula and its negation in a single recursion. -/
def Formula.cnfPair : Formula → CNF × CNF
  | .atom i => ([[.pos i]], [[.neg i]])
  | .bot => ([[]], [])
  | .top => ([], [[]])
  | .neg p => (p.cnfPair.2, p.cnfPair.1)
  | .conj p q =>
    let (a, na) := p.cnfPair
    let (b, nb) := q.cnfPair
    (a ++ b, orCNF na nb)
  | .disj p q =>
    let (a, na) := p.cnfPair
    let (b, nb) := q.cnfPair
    (orCNF a b, na ++ nb)
  | .impl p q =>
    let (a, na) := p.cnfPair
    let (b, nb) := q.cnfPair
    (orCNF na b, a ++ nb)
  | .iff p q =>
    let (a, na) := p.cnfPair
    let (b, nb) := q.cnfPair
    (orCNF na b ++ orCNF nb a, orCNF (a ++ nb) (b ++ na))

theorem cnfPair_correct (p : Formula) (v : Valuation) :
    evalCNF v p.cnfPair.1 = p.eval v ∧ evalCNF v p.cnfPair.2 = !(p.eval v) := by
  induction p with
  | atom i => cases v i <;> simp_all [evalCNF, evalClause, Literal.eval, cnfPair, eval]
  | bot | top => exact ⟨rfl, rfl⟩
  | neg p ih =>
    obtain ⟨hp, hn⟩ := ih
    simp [cnfPair, eval, hp, hn]
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq =>
    obtain ⟨hp, hnp⟩ := ihp
    obtain ⟨hq, hnq⟩ := ihq
    simp only [cnfPair, eval, evalCNF_append, eval_orCNF, hp, hnp, hq, hnq]
    cases p.eval v <;> cases q.eval v <;> decide

def Formula.toCNF (p : Formula) : CNF := p.cnfPair.1

theorem toCNF_correct (p : Formula) (v : Valuation) :
    evalCNF v p.toCNF = p.eval v := (cnfPair_correct p v).1

theorem equivalent_of_same_cnf {p q : Formula} (h : p.toCNF = q.toCNF) :
    Equivalent p q := by
  intro v
  rw [← toCNF_correct p v, h, toCNF_correct]

theorem example_1_19 (p q : Formula) :
    Equivalent (p →ₗ p ∧ₗ q) (¬ₗp ∨ₗ q) :=
by
  intro v
  truth_cases p at v <;> truth_cases q at v <;> simp [eval, *]

theorem example_1_20 (p q r : Formula) :
    Tautology (((p →ₗ q) ∧ₗ (q →ₗ r)) →ₗ (p →ₗ r)) := by
  intro v
  truth_cases p at v <;> truth_cases q at v <;> truth_cases r at v <;>
    simp [eval, *]

theorem example_1_21 (p q r : Formula) :
    Equivalent (((p →ₗ q) ∧ₗ (¬ₗp →ₗ r)) →ₗ (q →ₗ r)) (¬ₗq ∨ₗ ¬ₗp ∨ₗ r) := by
  intro v
  truth_cases p at v <;> truth_cases q at v <;> truth_cases r at v <;>
    simp [eval, *]

-- Comments, pp. 27–28. Derivability in the ¬, ∨ fragment of Principia Mathematica.
namespace Principia

inductive Sentence where
  | atom : Nat → Sentence
  | neg : Sentence → Sentence
  | disj : Sentence → Sentence → Sentence

def Sentence.impl (p q : Sentence) : Sentence := .disj (.neg p) q

def Sentence.conj (p q : Sentence) : Sentence := .neg (.disj (.neg p) (.neg q))

-- The displayed definitions on p. 28 have misprinted variables in these expansions.
def Sentence.iff (p q : Sentence) : Sentence := (p.impl q).conj (q.impl p)

def Sentence.eval : Sentence → Valuation → Bool
  | .atom i, v => v i
  | .neg p, v => !(p.eval v)
  | .disj p q, v => p.eval v || q.eval v

theorem eval_conj (p q : Sentence) (v : Valuation) :
    (p.conj q).eval v = (p.eval v && q.eval v) := by
  cases hp : p.eval v <;> cases hq : q.eval v <;> simp [Sentence.conj, Sentence.eval, hp, hq]

theorem eval_iff (p q : Sentence) (v : Valuation) :
    (p.iff q).eval v = (p.eval v == q.eval v) := by
  rw [Sentence.iff, eval_conj]
  cases hp : p.eval v <;> cases hq : q.eval v <;> simp [Sentence.impl, Sentence.eval, hp, hq]

def Sentence.substitute (s : Nat → Sentence) : Sentence → Sentence
  | .atom i => s i
  | .neg p => .neg (p.substitute s)
  | .disj p q => .disj (p.substitute s) (q.substitute s)

theorem eval_substitute (s : Nat → Sentence) (p : Sentence) (v : Valuation) :
    (p.substitute s).eval v = p.eval (fun i => (s i).eval v) := by
  induction p <;> simp_all [Sentence.substitute, Sentence.eval]

inductive Derives : Sentence → Prop where
  | contraction (p) : Derives ((Sentence.disj p p).impl p)
  | weakening (p q : Sentence) : Derives (p.impl (.disj p q))
  | exchange (p q) : Derives ((Sentence.disj p q).impl (.disj q p))
  | monotonicity (p q r : Sentence) : Derives ((p.impl q).impl ((Sentence.disj r p).impl (.disj r q)))
  | substitution (s : Nat → Sentence) {p : Sentence} : Derives p → Derives (p.substitute s)
  | modusPonens {p q : Sentence} : Derives p → Derives (p.impl q) → Derives q

theorem sound {p : Sentence} (proof : Derives p) (v : Valuation) : p.eval v = true := by
  induction proof generalizing v with
  | contraction p => cases hp : p.eval v <;> simp [Sentence.impl, Sentence.eval, hp]
  | weakening p q => cases hp : p.eval v <;> simp [Sentence.impl, Sentence.eval, hp]
  | exchange p q =>
    cases hp : p.eval v <;> cases hq : q.eval v <;> simp [Sentence.impl, Sentence.eval, hp, hq]
  | monotonicity p q r =>
    cases hp : p.eval v <;> cases hq : q.eval v <;> cases hr : r.eval v <;>
      simp [Sentence.impl, Sentence.eval, hp, hq, hr]
  | substitution s _ ih => simpa only [eval_substitute] using ih (fun i => (s i).eval v)
  | modusPonens _ _ hp hi => simpa [Sentence.impl, Sentence.eval, hp v] using hi v

end Principia

-- Comments, p. 30. The same proof patterns for Lean propositions.
theorem direct_deduction {P Q R : Prop} (hp : P → R) (hq : R → Q) : P → Q :=
  fun h => hq (hp h)

theorem contrapositive {P Q : Prop} [Decidable Q] : (P → Q) ↔ (¬ Q → ¬ P) :=
  ⟨fun hp hn h => hn (hp h), fun hp h => by
    by_cases hq : Q
    · exact hq
    · exact False.elim (hp hq h)⟩

theorem contradiction_proof {P : Prop} [Decidable P] (h : ¬ P → False) : P := by
  by_cases hp : P
  · exact hp
  · exact False.elim (h hp)

-- §1.4. Applications of proof by contradiction and contraposition.
namespace Applications

private theorem even_of_square_even (a : Nat) (h : 2 ∣ a * a) : 2 ∣ a := by
  rw [Nat.dvd_iff_mod_eq_zero] at h ⊢
  rw [Nat.mul_mod] at h
  have ha : a % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases hz : a % 2 = 0
  · exact hz
  · have ho : a % 2 = 1 := by omega
    simp [ho] at h

/-- Example 1.9, expressed as the impossibility of a reduced fraction squaring to two. -/
theorem no_reduced_fraction_square_eq_two (a b : Nat) (coprime : a.gcd b = 1) :
    a * a ≠ 2 * (b * b) := by
  intro h
  have ha : 2 ∣ a := even_of_square_even a ⟨b * b, h⟩
  obtain ⟨k, hk⟩ := ha
  have hs : 2 * (2 * (k * k)) = 2 * (b * b) := by
    calc
      2 * (2 * (k * k)) = (2 * k) * (2 * k) := by ac_rfl
      _ = 2 * (b * b) := by simpa only [hk] using h
  have hb : 2 ∣ b := even_of_square_even b ⟨k * k, by
    have key : 2 * (k * k) = b * b := by omega
    exact key.symm⟩
  have hdiv : 2 ∣ a.gcd b := Nat.dvd_gcd ⟨k, hk⟩ hb
  rw [coprime] at hdiv
  exact (by decide : ¬ (2 ∣ (1 : Nat))) hdiv

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem exists_prime_divisor (n : Nat) (hn : 2 ≤ n) :
    ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    classical
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · have h : ¬ ∀ d, d ∣ n → d = 1 ∨ d = n := fun hd => hp ⟨hn, hd⟩
      simp only [Classical.not_forall, not_imp, not_or] at h
      obtain ⟨d, hd, h1, hne⟩ := h
      have hpos : 0 < d := by
        cases d with
        | zero => simp at hd; omega
        | succ d => omega
      have hdn := Nat.le_of_dvd (by omega : 0 < n) hd
      obtain ⟨p, hp, hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpd hd⟩

private def productTo : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * productTo n

private theorem productTo_pos (n : Nat) : 0 < productTo n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.zero_lt_succ n) ih

private theorem dvd_productTo {d n : Nat} (hd : 0 < d) (hle : d ≤ n) : d ∣ productTo n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : d = n + 1
    · subst d
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

/-- Exercise 1.10. A prime divisor of the product plus one exceeds the bound. -/
theorem primes_unbounded (bound : Nat) : ∃ p, IsPrime p ∧ bound < p := by
  obtain ⟨p, hp, hdiv⟩ := exists_prime_divisor (productTo bound + 1) (by
    have := productTo_pos bound
    omega)
  refine ⟨p, hp, ?_⟩
  by_cases h : bound < p
  · exact h
  · have hpdiv : p ∣ productTo bound := dvd_productTo (by have := hp.1; omega) (by omega)
    have hone : p ∣ 1 := by
      have hsub : productTo bound + 1 - productTo bound = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hdiv hpdiv
    have := Nat.le_of_dvd (by decide : 0 < (1 : Nat)) hone
    have := hp.1
    omega

/--
Example 1.11. Express convergence by eventual membership in balls, using disjoint
balls at a common radius for distinct centers. For real numbers the distance
halving argument supplies this separation property.
-/
def ConvergesInBalls {Point Radius : Type} (positive : Radius → Prop)
    (inBall : Radius → Point → Point → Prop) (a : Nat → Point) (l : Point) : Prop :=
  ∀ ε, positive ε → ∃ N, ∀ n, N < n → inBall ε l (a n)

theorem limit_unique {Point Radius : Type} [DecidableEq Point]
    {positive : Radius → Prop} {inBall : Radius → Point → Point → Prop}
    (separate : ∀ x y, x ≠ y → ∃ ε, positive ε ∧
      ∀ z, inBall ε x z → inBall ε y z → False)
    {a : Nat → Point} {l m : Point}
    (hl : ConvergesInBalls positive inBall a l) (hm : ConvergesInBalls positive inBall a m) :
    l = m := by
  apply contradiction_proof
  intro hne
  obtain ⟨ε, hε, disjoint⟩ := separate l m hne
  obtain ⟨N, hN⟩ := hl ε hε
  obtain ⟨M, hM⟩ := hm ε hε
  exact disjoint (a (max N M + 1)) (hN _ (by omega)) (hM _ (by omega))

end Applications

namespace Exercises

local notation "p" => Formula.atom 0
local notation "q" => Formula.atom 1
local notation "r" => Formula.atom 2
local notation "s" => Formula.atom 3

private def assignment (a b c d : Bool) : Nat → Bool
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => false

/-! ### 1. Negations and De Morgan's laws -/

theorem exercise1a (v : Nat → Bool) :
    (¬ₗ((p ∧ₗ q) ∨ₗ r)).eval v = ((¬ₗp ∨ₗ ¬ₗq) ∧ₗ ¬ₗr).eval v := by
  cases hp : v 0 <;> cases hq : v 1 <;> cases hr : v 2 <;>
    simp only [Formula.eval, hp, hq, hr] <;> rfl

theorem exercise1b (v : Nat → Bool) :
    (¬ₗ((p ∨ₗ q) ∧ₗ r)).eval v = ((¬ₗp ∧ₗ ¬ₗq) ∨ₗ ¬ₗr).eval v := by
  cases hp : v 0 <;> cases hq : v 1 <;> cases hr : v 2 <;>
    simp only [Formula.eval, hp, hq, hr] <;> rfl

theorem exercise1c (v : Nat → Bool) :
    (¬ₗ((p ∨ₗ q) ∧ₗ (p ∨ₗ r))).eval v = (¬ₗp ∧ₗ (¬ₗq ∨ₗ ¬ₗr)).eval v := by
  cases hp : v 0 <;> cases hq : v 1 <;> cases hr : v 2 <;>
    simp only [Formula.eval, hp, hq, hr] <;> rfl

/-! ### 2. Simplification -/

theorem exercise2a (v : Nat → Bool) :
    ((p ∨ₗ ¬ₗq) ∧ₗ ¬ₗp).eval v = (¬ₗp ∧ₗ ¬ₗq).eval v := by
  cases hp : v 0 <;> cases hq : v 1 <;> simp only [Formula.eval, hp, hq] <;> rfl

theorem exercise2b (v : Nat → Bool) :
    ((¬ₗp ∨ₗ ¬ₗq) ∧ₗ (p ∨ₗ q)).eval v = ((p ∧ₗ ¬ₗq) ∨ₗ (¬ₗp ∧ₗ q)).eval v := by
  cases hp : v 0 <;> cases hq : v 1 <;> simp only [Formula.eval, hp, hq] <;> rfl

theorem exercise2c (v : Nat → Bool) :
    ((¬ₗp ∧ₗ q) ∨ₗ (¬ₗp ∧ₗ ¬ₗr) ∨ₗ (p ∧ₗ q)).eval v = (q ∨ₗ (¬ₗp ∧ₗ ¬ₗr)).eval v := by
  cases hp : v 0 <;> cases hq : v 1 <;> cases hr : v 2 <;>
    simp only [Formula.eval, hp, hq, hr] <;> rfl

/-! ### 3. Evaluation at a given assignment -/

theorem exercise3a :
    (((p ∧ₗ r) →ₗ q).eval (assignment true true false false),
      (¬ₗ(p ∧ₗ ¬ₗq ∧ₗ r)).eval (assignment true true false false)) = (true, true) := rfl

theorem exercise3b :
    (((p ∧ₗ (r ∨ₗ q)) →ₗ q).eval (assignment true true false false),
      (¬ₗ(q →ₗ (¬ₗp ∨ₗ ¬ₗr))).eval (assignment true true false false)) = (true, false) := rfl

/-! ### 4. Truth tables -/

theorem exercise4a :
    truthColumn 3 ((p ∧ₗ q) →ₗ r) = [true, true, true, true, true, true, false, true] := rfl

theorem exercise4b :
    truthColumn 3 ((r →ₗ q) ∨ₗ r) = List.replicate 8 true := rfl

theorem exercise4c :
    truthColumn 3 ((¬ₗp ∨ₗ q) ∧ₗ (p ∨ₗ r)) = [false, true, false, true, false, false, true, true] := rfl

theorem exercise4d_implication :
    truthColumn 3 (((p →ₗ q) ∧ₗ (q →ₗ r)) →ₗ (p →ₗ r)) = List.replicate 8 true := rfl

theorem exercise4d_biconditional :
    truthColumn 3 (((p ↔ₗ q) ∧ₗ (q ↔ₗ r)) →ₗ (p ↔ₗ r)) = List.replicate 8 true := rfl

/-! ### 5. Symbolic translation

Each atom denotes the indicated assertion about the given situation. Parts (b)
and (c) translate the arguments; their conclusions use mathematical facts
about the specific sequence and parabola.
-/

/-- Atoms in order: jumped vertically, landed in the same spot, jumped. -/
def exercise5a : Formula := ((p →ₗ q) ∧ₗ (r ∧ₗ ¬ₗq)) →ₗ ¬ₗp

theorem exercise5a_valid (v : Nat → Bool) : exercise5a.eval v = true := by
  cases hp : v 0 <;> cases hq : v 1 <;> cases hr : v 2 <;>
    simp only [exercise5a, Formula.eval, hp, hq, hr] <;> rfl

/-- Atoms in order: 1/n is decreasing, bounded, convergent, and has limit zero. -/
def exercise5b : Formula := (p ∧ₗ q) →ₗ (r ∧ₗ s)

/--
The atoms assert that the graph of x² − 3x + 2 is a parabola, that it crosses the
x-axis at 1 and at 2, respectively, and that the vertex has x-coordinate 3/2.
-/
def exercise5c : Formula := (p ∧ₗ q ∧ₗ r) →ₗ s

/-! ### 6. Testing implication laws by truth tables -/

theorem exercise6a :
    truthColumn 3 ((p →ₗ (q →ₗ r)) →ₗ (q →ₗ (p →ₗ r))) = List.replicate 8 true := rfl

theorem exercise6b :
    truthColumn 3 ((p →ₗ q) →ₗ ((q →ₗ r) →ₗ (p →ₗ r))) = List.replicate 8 true := rfl

/-- The printed biconditional fails at p = 1, q = 0, r = 1. -/
theorem exercise6c_counterexample :
    ((p →ₗ q) ↔ₗ ((q →ₗ r) →ₗ (p →ₗ r))).eval (assignment true false true false) = false :=
  rfl

theorem exercise6c_column :
    truthColumn 3 ((p →ₗ q) ↔ₗ ((q →ₗ r) →ₗ (p →ₗ r))) =
      [true, true, true, true, true, false, true, true] := rfl

theorem exercise6d :
    truthColumn 3 (((p ∧ₗ q) →ₗ r) →ₗ (p →ₗ (q →ₗ r))) = List.replicate 8 true := rfl

theorem exercise6e :
    truthColumn 3 ((p →ₗ (q →ₗ r)) ↔ₗ (q →ₗ (p →ₗ r))) = List.replicate 8 true := rfl

/-! ### 7. Dilemmas by refutation -/

theorem exercise7a_first :
    ¬ ∃ v : Nat → Bool, ((p →ₗ r) ∧ₗ (q →ₗ r) ∧ₗ (p ∨ₗ q)).eval v = true ∧
      (r).eval v = false := by
  rintro ⟨v, premises, conclusion⟩
  change v 2 = false at conclusion
  cases hp : v 0 <;> cases hq : v 1 <;>
    simp only [Formula.eval, hp, hq, conclusion] at premises <;> contradiction

theorem exercise7a_second :
    ¬ ∃ v : Nat → Bool, ((p →ₗ r) ∧ₗ (q →ₗ s) ∧ₗ (p ∨ₗ q)).eval v = true ∧
      (r ∨ₗ s).eval v = false := by
  rintro ⟨v, premises, conclusion⟩
  cases hp : v 0 <;> cases hq : v 1 <;> cases hr : v 2 <;> cases hs : v 3 <;>
    simp only [Formula.eval, hp, hq, hr, hs] at premises conclusion <;> contradiction

theorem exercise7b :
    ¬ ∃ v : Nat → Bool, ((¬ₗp ∨ₗ ¬ₗq) ∧ₗ (r →ₗ p) ∧ₗ (s →ₗ q)).eval v = true ∧
      (¬ₗr ∨ₗ ¬ₗs).eval v = false := by
  rintro ⟨v, premises, conclusion⟩
  cases hp : v 0 <;> cases hq : v 1 <;> cases hr : v 2 <;> cases hs : v 3 <;>
    simp only [Formula.eval, hp, hq, hr, hs] at premises conclusion <;> contradiction

/-! ### 8. Clausal forms -/

theorem exercise8a (v : Nat → Bool) :
    ((p →ₗ q) ∨ₗ ¬ₗq).eval v = (q ∨ₗ ¬ₗq).eval v := by
  cases hp : v 0 <;> cases hq : v 1 <;> simp only [Formula.eval, hp, hq] <;> rfl

theorem exercise8b (v : Nat → Bool) :
    (¬ₗp ∧ₗ (r →ₗ ¬ₗq)).eval v = (¬ₗp ∧ₗ (¬ₗr ∨ₗ ¬ₗq)).eval v := rfl

theorem exercise8c (v : Nat → Bool) :
    (((¬ₗp →ₗ ¬ₗq) ∨ₗ ((r →ₗ p) ∧ₗ (s →ₗ q))) →ₗ (¬ₗr ∨ₗ ¬ₗs)).eval v =
      ((¬ₗr ∨ₗ ¬ₗs ∨ₗ ¬ₗp) ∧ₗ (¬ₗr ∨ₗ ¬ₗs ∨ₗ q)).eval v := by
  cases hp : v 0 <;> cases hq : v 1 <;> cases hr : v 2 <;> cases hs : v 3 <;>
    simp only [Formula.eval, hp, hq, hr, hs] <;> rfl

theorem exercise8d (v : Nat → Bool) :
    (((p →ₗ q) ∨ₗ p) →ₗ ¬ₗ(q ∧ₗ p)).eval v = (¬ₗq ∨ₗ ¬ₗp).eval v := by
  cases hp : v 0 <;> cases hq : v 1 <;> simp only [Formula.eval, hp, hq] <;> rfl

theorem exercise8e (v : Nat → Bool) :
    (((¬ₗp ∨ₗ q) ∧ₗ (p ∨ₗ r)) →ₗ (q ∨ₗ r)).eval v = (p ∨ₗ ¬ₗp).eval v := by
  cases hp : v 0 <;> cases hq : v 1 <;> cases hr : v 2 <;>
    simp only [Formula.eval, hp, hq, hr] <;> rfl

/-! ### 9. Equivalence of pairs -/

theorem exercise9a (v : Nat → Bool) :
    ((¬ₗp ∨ₗ ¬ₗq) ∧ₗ ¬ₗp).eval v = ((¬ₗp ∧ₗ ¬ₗq) ∨ₗ ¬ₗp).eval v := by
  cases hp : v 0 <;> cases hq : v 1 <;> simp only [Formula.eval, hp, hq] <;> rfl

theorem exercise9b (v : Nat → Bool) :
    (p ↔ₗ (p ∧ₗ q)).eval v = (¬ₗp ∨ₗ q).eval v := by
  cases hp : v 0 <;> cases hq : v 1 <;> simp only [Formula.eval, hp, hq] <;> rfl

/-! ### 10. Comparing clausal forms

The sheet repeats (a) in (c), and (b) in (d).
-/

theorem exercise10ac_left (v : Nat → Bool) :
    ((¬ₗp ∨ₗ ¬ₗq) ∧ₗ (r →ₗ p) ∧ₗ (s →ₗ q)).eval v =
      ((¬ₗp ∨ₗ ¬ₗq) ∧ₗ (¬ₗr ∨ₗ p) ∧ₗ (¬ₗs ∨ₗ q)).eval v := rfl

theorem exercise10ac_right (v : Nat → Bool) :
    (¬ₗ(r ∧ₗ s)).eval v = (¬ₗr ∨ₗ ¬ₗs).eval v := by
  cases hr : v 2 <;> cases hs : v 3 <;> simp only [Formula.eval, hr, hs] <;> rfl

theorem exercise10ac_counterexample :
    ((¬ₗp ∨ₗ ¬ₗq) ∧ₗ (r →ₗ p) ∧ₗ (s →ₗ q)).eval (assignment true true false false) ≠
      (¬ₗ(r ∧ₗ s)).eval (assignment true true false false) := by decide

theorem exercise10bd (v : Nat → Bool) :
    (p →ₗ (q →ₗ r)).eval v = (¬ₗp ∨ₗ ¬ₗq ∨ₗ r).eval v ∧
      ((p ∧ₗ q) →ₗ r).eval v = (¬ₗp ∨ₗ ¬ₗq ∨ₗ r).eval v := by
  refine ⟨rfl, ?_⟩
  cases hp : v 0 <;> cases hq : v 1 <;> cases hr : v 2 <;>
    simp only [Formula.eval, hp, hq, hr] <;> rfl

/-! ### 11. Distinct formulas with the same truth table -/

private theorem distinct_columns (n : Nat) (f : Formula) (values : List Bool)
    (first : truthColumn n f = values) (second : truthColumn n (¬ₗ(¬ₗf)) = values)
    (different : f ≠ ¬ₗ(¬ₗf)) :
    ∃ a b : Formula, a ≠ b ∧ truthColumn n a = values ∧ truthColumn n b = values :=
  ⟨f, ¬ₗ(¬ₗf), different, first, second⟩

theorem exercise11a :
    ∃ a b : Formula, a ≠ b ∧
      truthColumn 2 a = [true, true, false, false] ∧ truthColumn 2 b = [true, true, false, false] :=
  distinct_columns 2 (¬ₗp) _ rfl rfl (by decide)

theorem exercise11b :
    ∃ a b : Formula, a ≠ b ∧ truthColumn 3 a = [true, true, false, false, true, true, false, true] ∧
      truthColumn 3 b = [true, true, false, false, true, true, false, true] :=
  distinct_columns 3 (¬ₗq ∨ₗ (p ∧ₗ r)) _ rfl rfl (by decide)

theorem exercise11c :
    ∃ a b : Formula, a ≠ b ∧ truthColumn 3 a = [true, false, true, false, true, false, true, false] ∧
      truthColumn 3 b = [true, false, true, false, true, false, true, false] :=
  distinct_columns 3 (¬ₗr) _ rfl rfl (by decide)

theorem exercise11d :
    ∃ a b : Formula, a ≠ b ∧
      truthColumn 2 a = [false, true, true, false] ∧ truthColumn 2 b = [false, true, true, false] :=
  distinct_columns 2 (¬ₗ(p ↔ₗ q)) _ rfl rfl (by decide)

theorem exercise11e :
    ∃ a b : Formula, a ≠ b ∧ truthColumn 3 a = [true, true, true, false, false, false, true, true] ∧
      truthColumn 3 b = [true, true, true, false, false, false, true, true] :=
  distinct_columns 3 ((p ↔ₗ q) ∨ₗ (¬ₗp ∧ₗ ¬ₗr)) _ rfl rfl (by decide)

/-! ### 12. Distributivity and two non-equivalences -/

theorem exercise12a_counterexample :
    ((p ∨ₗ r) ∧ₗ (p ∨ₗ q)).eval (assignment true false false false) ≠
      (p ∧ₗ (q ∨ₗ r)).eval (assignment true false false false) := by decide

theorem exercise12b_counterexample :
    ((p ∨ₗ r) ∧ₗ (p ∨ₗ q)).eval (assignment false false false false) ≠
      ((p →ₗ ¬ₗr) ∧ₗ (p →ₗ ¬ₗq)).eval (assignment false false false false) := by decide

theorem exercise12c (v : Nat → Bool) :
    ((p ∨ₗ r) ∧ₗ (p ∨ₗ q)).eval v = (p ∨ₗ (q ∧ₗ r)).eval v := by
  cases hp : v 0 <;> cases hq : v 1 <;> cases hr : v 2 <;>
    simp only [Formula.eval, hp, hq, hr] <;> rfl

end Exercises

end MathematicalLanguage.Chapter01
