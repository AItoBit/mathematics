import Mathlib.Computability.NFA
import Mathlib.Computability.RegularExpressions
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Computability.Halting
import Mathlib.Tactic

/-!
# Rosen, Discrete Mathematics and Its Applications, Chapter 13 — Modeling Computation

The definitions allow arbitrary alphabet and state types. In the textbook
models these types are finite. Recognition theorems impose finiteness where needed.
-/

namespace Rosen.DiscreteMaths.Chapter13

universe u v w

section Grammars

/-- The sum type separates terminals from nonterminals. -/
abbrev Symbol (T : Type u) (N : Type v) := T ⊕ N

structure PhraseGrammar (T : Type u) (N : Type v) where
  start : N
  productions : List (List (Symbol T N) × List (Symbol T N))
  left_has_nonterminal : ∀ (l r), (l, r) ∈ productions → ∃ A, Sum.inr A ∈ l

namespace PhraseGrammar

variable {T : Type u} {N : Type v}

def Step (G : PhraseGrammar T N) (s t : List (Symbol T N)) : Prop :=
  ∃ p q l r, (l, r) ∈ G.productions ∧ s = p ++ l ++ q ∧ t = p ++ r ++ q

def Derives (G : PhraseGrammar T N) := Relation.ReflTransGen G.Step

def Generates (G : PhraseGrammar T N) (word : List T) : Prop :=
  G.Derives [.inr G.start] (word.map Sum.inl)

theorem step_in_context (G : PhraseGrammar T N) {s t : List (Symbol T N)}
    (h : G.Step s t) (left right : List (Symbol T N)) :
    G.Step (left ++ s ++ right) (left ++ t ++ right) := by
  obtain ⟨p, q, l, r, hr, rfl, rfl⟩ := h
  exact ⟨left ++ p, q ++ right, l, r, hr, by simp [List.append_assoc],
    by simp [List.append_assoc]⟩

theorem derives_in_context (G : PhraseGrammar T N) {s t : List (Symbol T N)}
    (h : G.Derives s t) (left right : List (Symbol T N)) :
    G.Derives (left ++ s ++ right) (left ++ t ++ right) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (G.step_in_context step left right)

def IsContextFree (G : PhraseGrammar T N) : Prop :=
  ∀ l r, (l, r) ∈ G.productions → ∃ A, l = [Sum.inr A]

def IsContextSensitive (G : PhraseGrammar T N) : Prop :=
  ∀ l r, (l, r) ∈ G.productions →
    (∃ p q A body, body ≠ [] ∧ l = p ++ [.inr A] ++ q ∧ r = p ++ body ++ q) ∨
      (l = [.inr G.start] ∧ r = [] ∧
        ∀ a b, (a, b) ∈ G.productions → Sum.inr G.start ∉ b)

def IsRightLinear (G : PhraseGrammar T N) : Prop :=
  ∀ l r, (l, r) ∈ G.productions →
    (∃ A a B, l = [.inr A] ∧ r = [.inl a, .inr B]) ∨
    (∃ A a, l = [.inr A] ∧ r = [.inl a]) ∨ (l = [.inr G.start] ∧ r = [])

theorem rightLinear_is_contextFree (G : PhraseGrammar T N) (h : G.IsRightLinear) :
    G.IsContextFree := by
  intro l r hr
  rcases h l r hr with ⟨A, _, _, hl, _⟩ | ⟨A, _, hl, _⟩ | ⟨hl, _⟩
  · exact ⟨A, hl⟩
  · exact ⟨A, hl⟩
  · exact ⟨G.start, hl⟩

end PhraseGrammar

/-- §13.1, Example 5: S → 0S1 and S → ε. -/
def equalBlockGrammar : PhraseGrammar Bool Unit where
  start := ()
  productions := [([.inr ()], [.inl false, .inr (), .inl true]), ([.inr ()], [])]
  left_has_nonterminal := by
    intro l r h
    simp at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨(), by simp⟩

theorem equalBlockGrammar_generates (n : ℕ) :
    equalBlockGrammar.Generates (List.replicate n false ++ List.replicate n true) := by
  induction n with
  | zero =>
    exact Relation.ReflTransGen.single ⟨[], [], [.inr ()], [], by simp [equalBlockGrammar], rfl, rfl⟩
  | succ n ih =>
    have expand : equalBlockGrammar.Step [.inr ()] [.inl false, .inr (), .inl true] :=
      ⟨[], [], [.inr ()], [.inl false, .inr (), .inl true], by simp [equalBlockGrammar], rfl, rfl⟩
    have h := equalBlockGrammar.derives_in_context ih [.inl false] [.inl true]
    have hw : (List.replicate (n + 1) false ++ List.replicate (n + 1) true) =
        [false] ++ (List.replicate n false ++ List.replicate n true) ++ [true] := by
      rw [List.replicate_succ, List.replicate_succ']
      simp [List.append_assoc]
    rw [PhraseGrammar.Generates, hw, List.map_append, List.map_append]
    exact Relation.ReflTransGen.head expand h

end Grammars

section Transducers

structure Mealy (I : Type u) (O : Type v) (Q : Type w) where
  initial : Q
  next : Q → I → Q
  output : Q → I → O

namespace Mealy

variable {I : Type u} {O : Type v} {Q : Type w}

def run (M : Mealy I O Q) (q : Q) : List I → Q × List O
  | [] => (q, [])
  | a :: xs =>
      let result := M.run (M.next q a) xs
      (result.1, M.output q a :: result.2)

theorem run_length (M : Mealy I O Q) (q : Q) (xs : List I) :
    (M.run q xs).2.length = xs.length := by
  induction xs generalizing q <;> simp_all [run]

theorem run_append (M : Mealy I O Q) (q : Q) (xs ys : List I) :
    M.run q (xs ++ ys) =
      let t := M.run q xs
      let s := M.run t.1 ys
      (s.1, t.2 ++ s.2) := by
  induction xs generalizing q <;> simp_all [run]

end Mealy

structure Moore (I : Type u) (O : Type v) (Q : Type w) where
  initial : Q
  next : Q → I → Q
  output : Q → O

variable {I : Type u} {O : Type v} {Q : Type w}

/-- Emit the destination state's output on each transition. -/
def Moore.toMealy (M : Moore I O Q) : Mealy I O Q :=
  ⟨M.initial, M.next, fun q a => M.output (M.next q a)⟩

/-- Moore output with the initial state's output included. -/
def Moore.trace (M : Moore I O Q) (xs : List I) : List O :=
  M.output M.initial :: (M.toMealy.run M.initial xs).2

theorem Moore.trace_length (M : Moore I O Q) (xs : List I) :
    (M.trace xs).length = xs.length + 1 := by
  simp [Moore.trace, Mealy.run_length]

/-- Store the last emitted symbol. The initial output is explicitly chosen. -/
def Mealy.toMoore (M : Mealy I O Q) (initialOutput : O) : Moore I O (Q × O) :=
  ⟨(M.initial, initialOutput), fun s a => (M.next s.1 a, M.output s.1 a), Prod.snd⟩

theorem Mealy.toMoore_run (M : Mealy I O Q) (initialOutput : O)
    (q : Q) (o : O) (xs : List I) :
    ((M.toMoore initialOutput).toMealy.run (q, o) xs).2 = (M.run q xs).2 := by
  induction xs generalizing q o <;> simp_all [Mealy.run, Mealy.toMoore, Moore.toMealy]

theorem Mealy.toMoore_trace (M : Mealy I O Q) (initialOutput : O) (xs : List I) :
    (M.toMoore initialOutput).trace xs =
      initialOutput :: (M.run M.initial xs).2 := by
  change initialOutput :: ((M.toMoore initialOutput).toMealy.run (M.initial, initialOutput) xs).2 = _
  rw [Mealy.toMoore_run]

/-- Carry state for binary addition, reading pairs from least significant to most significant. -/
def binaryAdder : Mealy (Bool × Bool) Bool Bool where
  initial := false
  next c a := (a.1 && a.2) || (c && xor a.1 a.2)
  output c a := xor (xor a.1 a.2) c

theorem binaryAdder_step (c x y : Bool) :
    (binaryAdder.output c (x, y)).toNat + 2 * (binaryAdder.next c (x, y)).toNat =
      c.toNat + x.toNat + y.toNat := by
  cases c <;> cases x <;> cases y <;> decide

end Transducers

section Recognition

variable {A : Type u} {Q : Type v}

/-- §13.3, Theorem 1. Subset construction preserves the accepted language. -/
theorem determinization (M : NFA A Q) : M.toDFA.accepts = M.accepts :=
  M.toDFA_correct

theorem subset_state_count [Fintype Q] :
    Fintype.card (Set Q) = 2 ^ Fintype.card Q := by simp

theorem regular_iff_finite_nfa (L : Language A) :
    L.IsRegular ↔ ∃ S : Type v, ∃ _ : Fintype S, ∃ M : NFA A S, M.accepts = L := by
  classical
  constructor
  · intro h
    obtain ⟨S, hS, M, hM⟩ := Language.isRegular_iff.mp h
    exact ⟨S, hS, M.toNFA, by simpa using hM⟩
  · rintro ⟨S, hS, M, hM⟩
    letI := hS
    exact Language.isRegular_iff.mpr ⟨Set S, inferInstance, M.toDFA, M.toDFA_correct.trans hM⟩

/-- A two-state automaton for words with an odd number of ones. -/
def oddOnes : DFA Bool Bool where
  start := false
  step := xor
  accept := {true}

theorem oddOnes_eval (xs : List Bool) (q : Bool) :
    oddOnes.evalFrom q xs = xor q (xs.foldl xor false) := by
  induction xs generalizing q with
  | nil => cases q <;> rfl
  | cons a xs ih =>
    change oddOnes.evalFrom (xor q a) xs = xor q (xs.foldl xor (xor false a))
    rw [ih]
    change xor (xor q a) (xs.foldl xor false) = xor q (oddOnes.evalFrom (xor false a) xs)
    rw [ih]
    cases q <;> cases a <;> cases xs.foldl xor false <;> rfl

/-- §13.4. Recognition of regular-expression syntax by the derivative matcher. -/
theorem expression_match_correct [DecidableEq A] (r : RegularExpression A) (xs : List A) :
    r.rmatch xs = true ↔ xs ∈ r.matches' :=
  RegularExpression.rmatch_iff_matches' r xs

/-- §13.4. Equal-length blocks of zeros and ones cannot be recognized by a DFA. -/
def equalBlocks : Language Bool :=
  {xs | ∃ n : ℕ, xs = List.replicate n false ++ List.replicate n true}

theorem equalBlocks_not_regular : ¬ equalBlocks.IsRegular := by
  intro h
  obtain ⟨Q, hQ, M, hM⟩ := h
  letI := hQ
  obtain ⟨i, j, hij, he⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => M.eval (List.replicate n false))
  have ha : List.replicate i false ++ List.replicate i true ∈ M.accepts := by
    rw [hM]
    exact ⟨i, rfl⟩
  have hb : List.replicate j false ++ List.replicate i true ∈ M.accepts := by
    simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at ha ⊢
    rw [show M.evalFrom M.start (List.replicate j false) =
        M.evalFrom M.start (List.replicate i false) from he.symm]
    exact ha
  rw [hM] at hb
  obtain ⟨n, heq⟩ := hb
  have hj : j = n := by
    simpa [List.count_replicate] using congrArg (List.count false) heq
  have hi : i = n := by
    simpa [List.count_replicate] using congrArg (List.count true) heq
  exact hij (hi.trans hj.symm)

end Recognition

section RegularGrammars

variable {A : Type u} {Q : Type v}

/-- §13.1 type-3 rules, indexed by their three allowed forms.
For finite alphabets and nonterminals, all rule tables are finite. -/
structure RightGrammar (A : Type u) (Q : Type v) where
  start : Q
  continues : Q → A → Q → Prop
  ends : Q → A → Prop
  empty : Prop

namespace RightGrammar

def Parse (G : RightGrammar A Q) (q : Q) : List A → Prop
  | [] => q = G.start ∧ G.empty
  | a :: xs => (xs = [] ∧ G.ends q a) ∨ ∃ s, G.continues q a s ∧ G.Parse s xs

def language (G : RightGrammar A Q) : Language A := {xs | G.Parse G.start xs}

def toNFA (G : RightGrammar A Q) : NFA A (Option Q) where
  start := {some G.start}
  accept := {q | q = none ∨ q = some G.start ∧ G.empty}
  step q a :=
    match q with
    | none => ∅
    | some s => {r | match r with
      | none => G.ends s a
      | some t => G.continues s a t}

private theorem acceptsFrom_step (M : NFA A (Option Q)) (S : Set (Option Q))
    (xs : List A) :
    xs ∈ M.acceptsFrom S ↔ ∃ t ∈ S, xs ∈ M.acceptsFrom {t} := by
  simp only [NFA.mem_acceptsFrom, NFA.mem_evalFrom_iff_exists (S := S)]
  tauto

theorem toNFA_correct (G : RightGrammar A Q) : G.toNFA.accepts = G.language := by
  have sink (xs : List A) :
      xs ∈ G.toNFA.acceptsFrom {none} ↔ xs = [] := by
    cases xs with
    | nil => simp [toNFA]
    | cons a xs =>
      rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton]
      change xs ∈ G.toNFA.acceptsFrom ∅ ↔ a :: xs = []
      rw [acceptsFrom_step]
      simp
  have parse (q : Q) (xs : List A) :
      xs ∈ G.toNFA.acceptsFrom {some q} ↔ G.Parse q xs := by
    induction xs generalizing q with
    | nil => simp [toNFA, Parse]
    | cons a xs ih =>
      rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton, acceptsFrom_step]
      rw [Option.exists]
      -- Keep the accepting-from language opaque when applying the induction hypothesis.
      change (G.ends q a ∧ xs ∈ G.toNFA.acceptsFrom {none} ∨
        ∃ s, G.continues q a s ∧ xs ∈ G.toNFA.acceptsFrom {some s}) ↔ _
      simp only [sink, ih, Parse, and_comm]
  ext xs
  exact parse G.start xs

/-- Clone the start state so that the empty production belongs only to the
initial entry. Ordinary accepting transitions can terminate with A → a. -/
def ofDFA (M : DFA A Q) : RightGrammar A (Option Q) where
  start := none
  continues q a t := t = some (M.step (q.getD M.start) a)
  ends q a := M.step (q.getD M.start) a ∈ M.accept
  empty := M.start ∈ M.accept

theorem ofDFA_correct (M : DFA A Q) : (ofDFA M).language = M.accepts := by
  have parse (q : Option Q) (xs : List A) (hne : xs ≠ []) :
      (ofDFA M).Parse q xs ↔ M.evalFrom (q.getD M.start) xs ∈ M.accept := by
    induction xs generalizing q with
    | nil => contradiction
    | cons a xs ih =>
      cases xs with
      | nil => simp [Parse, ofDFA, DFA.evalFrom]
      | cons b ys =>
        change ((b :: ys = [] ∧ _) ∨ ∃ s,
          s = some (M.step (q.getD M.start) a) ∧ (ofDFA M).Parse s (b :: ys)) ↔ _
        simp only [List.cons_ne_nil, false_and, false_or]
        rw [show (∃ s, s = some (M.step (q.getD M.start) a) ∧
            (ofDFA M).Parse s (b :: ys)) ↔
            (ofDFA M).Parse (some (M.step (q.getD M.start) a)) (b :: ys) from
          ⟨fun ⟨_, h, hp⟩ => h ▸ hp, fun h => ⟨_, rfl, h⟩⟩]
        exact ih _ (by simp)
  ext xs
  cases xs with
  | nil => change (none = (none : Option Q) ∧ M.start ∈ M.accept) ↔ _
           simp [DFA.mem_accepts, DFA.eval, DFA.evalFrom]
  | cons a xs => exact parse none (a :: xs) (by simp)

end RightGrammar

/-- Finite automata and Rosen-style right-linear grammars generate the same languages. -/
theorem regular_iff_right_grammar (L : Language A) :
    L.IsRegular ↔
      ∃ S : Type v, ∃ _ : Fintype S, ∃ G : RightGrammar A S, G.language = L := by
  constructor
  · intro h
    obtain ⟨S, hS, M, hM⟩ := Language.isRegular_iff.mp h
    letI := hS
    exact ⟨Option S, inferInstance, RightGrammar.ofDFA M,
      (RightGrammar.ofDFA_correct M).trans hM⟩
  · rintro ⟨S, hS, G, hG⟩
    letI := hS
    exact (regular_iff_finite_nfa L).mpr
      ⟨Option S, inferInstance, G.toNFA, G.toNFA_correct.trans hG⟩

end RegularGrammars

section TapeMachines

inductive Direction where
  | left
  | right
  deriving DecidableEq

/-- Finite representation of a two-way tape. Both omitted tails are blank. -/
structure Tape (A : Type u) where
  left : List A
  head : A
  right : List A
  deriving DecidableEq

def Tape.load {A : Type u} (blank : A) : List A → Tape A
  | [] => ⟨[], blank, []⟩
  | a :: xs => ⟨[], a, xs⟩

def Tape.writeMove {A : Type u} (blank : A) (t : Tape A) (write : A) :
    Direction → Tape A
  | .left => ⟨t.left.tail, t.left.headD blank, write :: t.right⟩
  | .right => ⟨write :: t.left, t.right.headD blank, t.right.tail⟩

structure Machine (Q : Type u) (A : Type v) where
  start : Q
  blank : A
  action : Q → A → Option (Q × A × Direction)

namespace Machine

variable {Q : Type u} {A : Type v}

def step (M : Machine Q A) (cfg : Q × Tape A) : Option (Q × Tape A) :=
  (M.action cfg.1 cfg.2.head).map fun (q, a, d) =>
    (q, cfg.2.writeMove M.blank a d)

/-- At most n transitions. A halted configuration is returned unchanged. -/
def run (M : Machine Q A) : ℕ → Q × Tape A → Q × Tape A
  | 0, cfg => cfg
  | n + 1, cfg =>
    match M.step cfg with
    | none => cfg
    | some c => M.run n c

def Halts (M : Machine Q A) (input : List A) : Prop :=
  ∃ n, M.step (M.run n (M.start, Tape.load M.blank input)) = none

/-- Recognition requires both halting and a final state. -/
def Accepts (M : Machine Q A) (final : Set Q) (input : List A) : Prop :=
  ∃ n, let cfg := M.run n (M.start, Tape.load M.blank input)
       M.step cfg = none ∧ cfg.1 ∈ final

theorem accepts_implies_halts (M : Machine Q A) (final : Set Q) {input : List A}
    (h : M.Accepts final input) : M.Halts input := by
  obtain ⟨n, hn, _⟩ := h
  exact ⟨n, hn⟩

theorem run_of_halted (M : Machine Q A) {cfg : Q × Tape A}
    (h : M.step cfg = none) (n : ℕ) : M.run n cfg = cfg := by
  cases n <;> simp [run, h]

end Machine

/-- Scan right, complement each bit, and halt on the first blank. -/
def complementMachine : Machine Unit (Option Bool) where
  start := ()
  blank := none
  action _ a := a.map fun b => ((), some (!b), Direction.right)

theorem complementMachine_run (written : List (Option Bool)) (xs : List Bool) :
    complementMachine.run xs.length
      ((), {Tape.load none (xs.map some) with left := written}) =
      ((), ⟨(xs.map fun b => some (!b)).reverse ++ written, none, []⟩) := by
  induction xs generalizing written with
  | nil => rfl
  | cons b xs ih =>
    cases xs with
    | nil => rfl
    | cons c cs =>
      simpa [Machine.run, Machine.step, Tape.load, Tape.writeMove, complementMachine,
        List.reverse_cons, List.append_assoc] using ih (some (!b) :: written)

theorem complementMachine_halts (xs : List Bool) :
    complementMachine.Halts (xs.map some) := by
  refine ⟨xs.length, ?_⟩
  have h := complementMachine_run [] xs
  have hload : {Tape.load none (xs.map some) with left := []} =
      Tape.load none (xs.map some) := by cases xs <;> rfl
  rw [hload] at h
  change complementMachine.step
    (complementMachine.run xs.length ((), Tape.load none (xs.map some))) = none
  rw [h]
  rfl

/-- §13.5. Encoded halting is undecidable even at a fixed input.
Here the program model is Mathlib's partial-recursive code. -/
theorem encoded_halting_undecidable (input : ℕ) :
    ¬ ComputablePred (fun c : Nat.Partrec.Code => (c.eval input).Dom) :=
  ComputablePred.halting_problem input

theorem encoded_halting_pair_undecidable :
    ¬ ComputablePred (fun p : Nat.Partrec.Code × ℕ => (p.1.eval p.2).Dom) := by
  intro h
  apply encoded_halting_undecidable 0
  obtain ⟨d, hd⟩ := h
  letI := d
  exact ⟨fun c => d (c, 0), hd.comp (Computable.id.pair (Computable.const 0))⟩

end TapeMachines

end Rosen.DiscreteMaths.Chapter13
