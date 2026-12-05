import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.NumberTheory.Real.Irrational

/-!
# Rosen, Discrete Mathematics and Its Applications (8th edition)
## Chapter 1: The Foundations: Logic and Proofs

Propositional semantics and complete finite truth tables, applications,
predicates and quantifiers, inference rules, and selected examples of
proof methods from Sections 1.1–1.8.
-/

section

namespace Rosen.DiscreteMaths.Chapter01

/-- Sections 1.1 and 1.3: the conditional is false exactly on the true-false row. -/
def implies (p q : Bool) : Bool := !p || q

/-- The biconditional is true exactly when both inputs have the same truth value. -/
def biconditional (p q : Bool) : Bool := p == q

def exclusiveOr (p q : Bool) : Bool := !(biconditional p q)

/-- The converse and inverse are equivalent to one another. -/
theorem converse_eq_inverse (p q : Bool) :
    implies q p = implies (!p) (!q) := by
  cases p <;> cases q <;> decide

/-- An implication need not agree with its converse. -/
theorem implication_can_differ_from_converse :
    ∃ p q : Bool, implies p q ≠ implies q p :=
  ⟨false, true, by decide⟩

/-- Syntax for compound propositions over an arbitrary type of propositional variables. -/
inductive Formula (V : Type u) where
  | atom (v : V)
  | truth
  | falsity
  | neg (p : Formula V)
  | conj (p q : Formula V)
  | disj (p q : Formula V)
  | xor (p q : Formula V)
  | impl (p q : Formula V)
  | iff (p q : Formula V)
  deriving Repr

namespace Formula

def eval (v : V → Bool) : Formula V → Bool
  | .atom x => v x
  | .truth => true
  | .falsity => false
  | .neg p => !eval v p
  | .conj p q => eval v p && eval v q
  | .disj p q => eval v p || eval v q
  | .xor p q => exclusiveOr (eval v p) (eval v q)
  | .impl p q => implies (eval v p) (eval v q)
  | .iff p q => biconditional (eval v p) (eval v q)

def Tautology (p : Formula V) : Prop := ∀ v, eval v p = true
def Contradiction (p : Formula V) : Prop := ∀ v, eval v p = false
def Satisfiable (p : Formula V) : Prop := ∃ v, eval v p = true
def Equivalent (p q : Formula V) : Prop := ∀ v, eval v p = eval v q

theorem equivalent_refl (p : Formula V) : Equivalent p p := fun _ => rfl

theorem equivalent_symm {p q : Formula V} (h : Equivalent p q) : Equivalent q p :=
  fun v => (h v).symm

theorem equivalent_trans {p q r : Formula V} (h₁ : Equivalent p q) (h₂ : Equivalent q r) :
    Equivalent p r := fun v => (h₁ v).trans (h₂ v)

theorem satisfying_negation_iff_not_tautology (p : Formula V) :
    Satisfiable (.neg p) ↔ ¬ Tautology p := by
  classical
  constructor
  · rintro ⟨v, hv⟩ ht
    change (!eval v p) = true at hv
    rw [ht v] at hv
    contradiction
  · intro h
    apply Classical.byContradiction
    intro hn
    apply h
    intro v
    cases hv : eval v p
    · exact (hn ⟨v, by simp [eval, hv]⟩).elim
    · rfl

theorem excludedMiddle (p : Formula V) : Tautology (.disj p (.neg p)) := by
  intro v
  cases h : eval v p <;> simp [eval, h]

theorem conflictingConjuncts (p : Formula V) : Contradiction (.conj p (.neg p)) := by
  intro v
  cases h : eval v p <;> simp [eval, h]

theorem deMorganConjunction (p q : Formula V) :
    Equivalent (.neg (.conj p q)) (.disj (.neg p) (.neg q)) := by
  intro v
  cases hp : eval v p <;> cases hq : eval v q <;> simp [eval, hp, hq]

theorem deMorganDisjunction (p q : Formula V) :
    Equivalent (.neg (.disj p q)) (.conj (.neg p) (.neg q)) := by
  intro v
  cases hp : eval v p <;> cases hq : eval v q <;> simp [eval, hp, hq]

/-- Enumerate the truth assignments for `n` variables, branching on the first variable. -/
def valuations : (n : Nat) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 =>
    (valuations n).map (fun tail i => Fin.cases false tail i) ++
      (valuations n).map (fun tail i => Fin.cases true tail i)

/-- A truth table for `n` variables has `2^n` rows. -/
theorem valuations_length (n : Nat) : (valuations n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [valuations, List.length_append, List.length_map, ih, Nat.pow_succ]
    rw [Nat.mul_two]

theorem valuations_complete (n : Nat) (v : Fin n → Bool) : v ∈ valuations n := by
  induction n with
  | zero =>
    have h : v = Fin.elim0 := funext fun i => i.elim0
    simp [valuations, h]
  | succ n ih =>
    let tail : Fin n → Bool := fun i => v i.succ
    have ht : tail ∈ valuations n := ih tail
    have hv : Fin.cases (v 0) tail = v := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [← hv, valuations, List.mem_append]
    cases h : v 0
    · exact Or.inl (List.mem_map.mpr ⟨tail, ht, rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨tail, ht, rfl⟩)

/-- Truth-table output traverses all valuations of the finite variable set. -/
def truthTable (p : Formula (Fin n)) : List Bool :=
  (valuations n).map fun v => eval v p

theorem truthTable_all_iff (p : Formula (Fin n)) :
    p.truthTable.all id = true ↔ Tautology p := by
  rw [truthTable, List.all_map, List.all_eq_true]
  exact ⟨fun h v => h v (valuations_complete n v), fun h v _ => h v⟩

theorem truthTable_any_iff (p : Formula (Fin n)) :
    p.truthTable.any id = true ↔ Satisfiable p := by
  rw [truthTable, List.any_map, List.any_eq_true]
  exact ⟨fun ⟨v, _, hv⟩ => ⟨v, hv⟩, fun ⟨v, hv⟩ => ⟨v, valuations_complete n v, hv⟩⟩

end Formula

/-- The basic Boolean equivalences in Section 1.3, Table 6. -/
theorem basic_equivalences (p q r : Bool) :
    ((p && true) = p) ∧ ((p || false) = p) ∧
    ((p || true) = true) ∧ ((p && false) = false) ∧
    ((p || p) = p) ∧ ((p && p) = p) ∧ ((!(!p)) = p) ∧
    ((p || q) = (q || p)) ∧ ((p && q) = (q && p)) ∧
    (((p || q) || r) = (p || (q || r))) ∧
    (((p && q) && r) = (p && (q && r))) ∧
    ((p || (q && r)) = ((p || q) && (p || r))) ∧
    ((p && (q || r)) = ((p && q) || (p && r))) ∧
    ((!(p && q)) = (!p || !q)) ∧ ((!(p || q)) = (!p && !q)) ∧
    ((p || (p && q)) = p) ∧ ((p && (p || q)) = p) ∧
    ((p || !p) = true) ∧ ((p && !p) = false) := by
  cases p <;> cases q <;> cases r <;> decide

/-- Conditional equivalences in Section 1.3, Table 7. -/
theorem conditional_equivalences (p q r : Bool) :
    (implies p q = (!p || q)) ∧
    (implies p q = implies (!q) (!p)) ∧
    ((p || q) = implies (!p) q) ∧
    ((p && q) = !implies p (!q)) ∧
    ((!implies p q) = (p && !q)) ∧
    ((implies p q && implies p r) = implies p (q && r)) ∧
    ((implies p r && implies q r) = implies (p || q) r) ∧
    ((implies p q || implies p r) = implies p (q || r)) ∧
    ((implies p r || implies q r) = implies (p && q) r) := by
  cases p <;> cases q <;> cases r <;> decide

/-- Biconditional equivalences in Section 1.3, Table 8. -/
theorem biconditional_equivalences (p q : Bool) :
    (biconditional p q = (implies p q && implies q p)) ∧
    (biconditional p q = biconditional (!p) (!q)) ∧
    (biconditional p q = ((p && q) || (!p && !q))) ∧
    ((!biconditional p q) = biconditional p (!q)) := by
  cases p <;> cases q <;> decide

end Rosen.DiscreteMaths.Chapter01

end

section

namespace Rosen.DiscreteMaths.Chapter01

section Applications

/-- Section 1.2, Example 1: access requires either the major or non-freshman status. -/
def campusAccessRule (access major freshman : Prop) : Prop :=
  access → major ∨ ¬ freshman

/-- Example 2: the age exception appears as a negated hypothesis. -/
def rollerCoasterRule (canRide underFourFeet olderThanSixteen : Prop) : Prop :=
  underFourFeet ∧ ¬ olderThanSixteen → ¬ canRide

/-- Example 3: a full file system precludes sending the reply. -/
def automatedReplyRule (canSend fileSystemFull : Prop) : Prop :=
  fileSystemFull → ¬ canSend

/-- Example 4: the three requirements on a diagnostic message. -/
def diagnosticSpec (stored retransmitted : Bool) : Prop :=
  (stored = true ∨ retransmitted = true) ∧
    stored = false ∧ (stored = true → retransmitted = true)

theorem diagnosticSpec_iff (stored retransmitted : Bool) :
    diagnosticSpec stored retransmitted ↔ stored = false ∧ retransmitted = true := by
  constructor
  · rintro ⟨h, hs, _⟩
    exact ⟨hs, h.resolve_left (by simp [hs])⟩
  · rintro ⟨hs, ht⟩
    exact ⟨Or.inr ht, hs, fun _ => ht⟩

theorem diagnosticSpec_consistent : ∃ stored retransmitted, diagnosticSpec stored retransmitted :=
  ⟨false, true, (diagnosticSpec_iff false true).2 ⟨rfl, rfl⟩⟩

/-- Example 5: requiring no retransmission makes the specifications inconsistent. -/
theorem diagnosticSpec_no_retransmission_inconsistent :
    ¬ ∃ stored : Bool, diagnosticSpec stored false := by
  rintro ⟨stored, h⟩
  cases ((diagnosticSpec_iff stored false).1 h).2

/-- Example 6: the search formula over term matches is applied to each record. -/
def searchSouthwesternUniversities (new mexico arizona universities : Bool) : Bool :=
  ((new && mexico) || arizona) && universities

theorem searchSouthwesternUniversities_matches (new mexico arizona universities : Bool) :
    searchSouthwesternUniversities new mexico arizona universities = true ↔
      ((new = true ∧ mexico = true) ∨ arizona = true) ∧ universities = true := by
  cases new <;> cases mexico <;> cases arizona <;> cases universities <;> decide

def searchMexicoExcludingNew (mexico universities new : Bool) : Bool :=
  mexico && universities && !new

theorem searchMexicoExcludingNew_matches (mexico universities new : Bool) :
    searchMexicoExcludingNew mexico universities new = true ↔
      mexico = true ∧ universities = true ∧ new = false := by
  cases mexico <;> cases universities <;> cases new <;> decide

/-- Exactly one of three input bits is true. -/
def exactlyOneBit (p q r : Bool) : Bool :=
  (p && !q && !r) || (!p && q && !r) || (!p && !q && r)

inductive TreasureTrunk where
  | first | second | third
  deriving DecidableEq

/-- Example 7: the inscriptions refer to emptiness of the first two trunks
and to the presence of the treasure in the second trunk. -/
def treasureInscriptions (trunk : TreasureTrunk) : Bool × Bool × Bool :=
  (decide (trunk ≠ .first), decide (trunk ≠ .second), decide (trunk = .second))

theorem treasureTrunk_solution (trunk : TreasureTrunk) :
    (let (p, q, r) := treasureInscriptions trunk
     exactlyOneBit p q r = true) ↔ trunk = .first := by
  cases trunk <;> decide

/-- Example 8: A asserts that B is a knight, and B asserts that their types differ. -/
def knightsPuzzle (aKnight bKnight : Bool) : Prop :=
  aKnight = bKnight ∧ bKnight = (aKnight != bKnight)

theorem knightsPuzzle_solution (aKnight bKnight : Bool) :
    knightsPuzzle aKnight bKnight ↔ aKnight = false ∧ bKnight = false := by
  unfold knightsPuzzle
  cases aKnight <;> cases bKnight <;> decide

/-- Example 9: a possible world records who is muddy. -/
structure MuddyWorld where
  son : Bool
  daughter : Bool
  deriving DecidableEq

inductive MuddyChild where
  | son | daughter

def ownMud (child : MuddyChild) (world : MuddyWorld) : Bool :=
  match child with
  | .son => world.son
  | .daughter => world.daughter

def seenMud (child : MuddyChild) (world : MuddyWorld) : Bool :=
  match child with
  | .son => world.daughter
  | .daughter => world.son

/-- The father has publicly excluded the world where neither child is muddy. -/
def firstRoundWorlds : List MuddyWorld :=
  [⟨true, false⟩, ⟨false, true⟩, ⟨true, true⟩]

theorem mem_firstRoundWorlds (world : MuddyWorld) :
    world ∈ firstRoundWorlds ↔ world.son = true ∨ world.daughter = true := by
  rcases world with ⟨s, d⟩
  cases s <;> cases d <;> decide

/-- Knowledge holds when each possible world with the same observation agrees on one's own mud. -/
def knowsOwnMud (worlds : List MuddyWorld) (child : MuddyChild) (actual : MuddyWorld) : Bool :=
  worlds.all fun possible =>
    seenMud child possible != seenMud child actual ||
      ownMud child possible == ownMud child actual

/-- The two first-round answers are public and simultaneous. -/
def updateMuddyWorlds (worlds : List MuddyWorld) (sonKnows daughterKnows : Bool) :
    List MuddyWorld :=
  worlds.filter fun w =>
    knowsOwnMud worlds .son w == sonKnows &&
      knowsOwnMud worlds .daughter w == daughterKnows

theorem muddyChildren_answers :
    let actual : MuddyWorld := ⟨true, true⟩
    let second := updateMuddyWorlds firstRoundWorlds false false
    knowsOwnMud firstRoundWorlds .son actual = false ∧
      knowsOwnMud firstRoundWorlds .daughter actual = false ∧
      second = [actual] ∧
      knowsOwnMud second .son actual = true ∧ knowsOwnMud second .daughter actual = true := by
  decide

/-- A digital circuit is assembled from inputs and the three basic gates of Section 1.2. -/
inductive LogicCircuit (Input : Type) where
  | input : Input → LogicCircuit Input
  | inverter : LogicCircuit Input → LogicCircuit Input
  | orGate : LogicCircuit Input → LogicCircuit Input → LogicCircuit Input
  | andGate : LogicCircuit Input → LogicCircuit Input → LogicCircuit Input

def LogicCircuit.output {Input : Type} (signal : Input → Bool) : LogicCircuit Input → Bool
  | .input i => signal i
  | .inverter c => !(output signal c)
  | .orGate c d => output signal c || output signal d
  | .andGate c d => output signal c && output signal d

/-- Example 10, Figure 2. Inputs 0, 1, 2 represent p, q, r. -/
def figureTwoCircuit : LogicCircuit (Fin 3) :=
  .orGate (.andGate (.input 0) (.inverter (.input 1))) (.inverter (.input 2))

theorem figureTwoCircuit_output (signal : Fin 3 → Bool) :
    figureTwoCircuit.output signal = ((signal 0 && !(signal 1)) || !(signal 2)) :=
  rfl

/-- Example 11, Figure 3. -/
def figureThreeCircuit : LogicCircuit (Fin 3) :=
  .andGate (.orGate (.input 0) (.inverter (.input 2)))
    (.orGate (.inverter (.input 0)) (.orGate (.input 1) (.inverter (.input 2))))

theorem figureThreeCircuit_output (signal : Fin 3 → Bool) :
    figureThreeCircuit.output signal =
      ((signal 0 || !(signal 2)) && (!(signal 0) || (signal 1 || !(signal 2)))) :=
  rfl

end Applications

end Rosen.DiscreteMaths.Chapter01

end

section

namespace Rosen.DiscreteMaths.Chapter01

section Quantifiers

variable {α β : Type*} (P Q : α → Prop) (R : α → β → Prop)

/-- Section 1.4. Universal quantification distributes over conjunction. -/
theorem forall_conjunction :
    (∀ x, P x ∧ Q x) ↔ (∀ x, P x) ∧ (∀ x, Q x) :=
  ⟨fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩, fun ⟨hp, hq⟩ x => ⟨hp x, hq x⟩⟩

theorem exists_disjunction :
    (∃ x, P x ∨ Q x) ↔ (∃ x, P x) ∨ (∃ x, Q x) := by
  constructor
  · rintro ⟨x, hp | hq⟩
    · exact Or.inl ⟨x, hp⟩
    · exact Or.inr ⟨x, hq⟩
  · rintro (⟨x, hp⟩ | ⟨x, hq⟩)
    · exact ⟨x, Or.inl hp⟩
    · exact ⟨x, Or.inr hq⟩

theorem negate_exists : (¬ ∃ x, P x) ↔ ∀ x, ¬ P x :=
  ⟨fun h x hp => h ⟨x, hp⟩, fun h ⟨x, hp⟩ => h x hp⟩

theorem negate_forall : (¬ ∀ x, P x) ↔ ∃ x, ¬ P x := by
  classical
  push_neg
  rfl

theorem counterexample_to_universal_implication :
    (¬ ∀ x, P x → Q x) ↔ ∃ x, P x ∧ ¬ Q x := by
  classical
  push_neg
  rfl

/-- Section 1.5. Quantifiers of the same kind commute. -/
theorem forall_swap : (∀ x y, R x y) ↔ ∀ y x, R x y :=
  ⟨fun h y x => h x y, fun h x y => h y x⟩

theorem exists_swap : (∃ x y, R x y) ↔ ∃ y x, R x y :=
  ⟨fun ⟨x, y, h⟩ => ⟨y, x, h⟩, fun ⟨y, x, h⟩ => ⟨x, y, h⟩⟩

theorem common_witness_implies_pointwise :
    (∃ y, ∀ x, R x y) → ∀ x, ∃ y, R x y :=
  fun ⟨y, h⟩ x => ⟨y, h x⟩

theorem negate_forall_exists : (¬ ∀ x, ∃ y, R x y) ↔ ∃ x, ∀ y, ¬ R x y := by
  classical
  push_neg
  rfl

theorem negate_exists_forall : (¬ ∃ x, ∀ y, R x y) ↔ ∀ x, ∃ y, ¬ R x y := by
  classical
  push_neg
  rfl

/-- A binary relation assigns exactly one witness to each input in this formulation. -/
theorem exactly_one_witness :
    (∀ x, ∃! y, R x y) ↔ ∀ x, ∃ y, R x y ∧ ∀ z, R x z → z = y :=
  Iff.rfl

end Quantifiers

section PredicateExamples

theorem real_successor_greater : ∀ x : ℝ, x + 1 > x := by
  intro x
  linarith

theorem not_all_reals_below_two : ¬ ∀ x : ℝ, x < 2 := by
  intro h
  exact lt_irrefl 2 (h 2)

theorem not_all_real_squares_positive : ¬ ∀ x : ℝ, 0 < x ^ 2 := by
  intro h
  simpa using h 0

theorem not_all_real_squares_ge_self : ¬ ∀ x : ℝ, x ≤ x ^ 2 := by
  intro h
  have h' := h (1 / 2)
  norm_num at h'

theorem integer_le_square : ∀ x : ℤ, x ≤ x ^ 2 := by
  intro x
  by_cases hx : x ≤ 0
  · exact hx.trans (sq_nonneg x)
  · have hx' : 0 ≤ x - 1 := by omega
    nlinarith [mul_nonneg (show 0 ≤ x by omega) hx']

theorem real_greater_than_three_exists : ∃ x : ℝ, x > 3 :=
  ⟨4, by norm_num⟩

theorem no_real_equals_successor : ¬ ∃ x : ℝ, x = x + 1 := by
  rintro ⟨x, hx⟩
  linarith

theorem not_all_finite_squares_below_ten :
    ¬ ∀ x : Fin 4, ((x : ℕ) + 1) ^ 2 < 10 := by decide

theorem some_finite_square_above_ten :
    ∃ x : Fin 4, 10 < ((x : ℕ) + 1) ^ 2 := by decide

theorem square_positive_under_negative_restriction :
    ∀ x : ℝ, x < 0 → 0 < x ^ 2 :=
  fun _ hx => sq_pos_of_ne_zero hx.ne

theorem cube_nonzero_under_nonzero_restriction :
    ∀ x : ℝ, x ≠ 0 → x ^ 3 ≠ 0 :=
  fun _ h => pow_ne_zero _ h

theorem positive_real_square_root_two : ∃ x : ℝ, 0 < x ∧ x ^ 2 = 2 :=
  ⟨Real.sqrt 2, Real.sqrt_pos.2 (by norm_num), Real.sq_sqrt (by norm_num)⟩

/-- Section 1.5 example: each real has an additive inverse. -/
theorem pointwise_additive_inverse : ∀ x : ℝ, ∃ y : ℝ, x + y = 0 :=
  fun x => ⟨-x, add_neg_cancel x⟩

/-- Reversing the quantifiers would require one additive inverse for all reals. -/
theorem no_shared_additive_inverse : ¬ ∃ y : ℝ, ∀ x : ℝ, x + y = 0 := by
  rintro ⟨y, h⟩
  have h₀ := h 0
  have h₁ := h 1
  linarith

theorem pointwise_sum_value : ∀ x y : ℝ, ∃ z : ℝ, x + y = z :=
  fun x y => ⟨x + y, rfl⟩

theorem no_shared_sum_value : ¬ ∃ z : ℝ, ∀ x y : ℝ, x + y = z := by
  rintro ⟨z, h⟩
  have h₀ := h 0 0
  have h₁ := h 1 0
  linarith

theorem positive_integer_sum (x y : ℤ) (hx : 0 < x) (hy : 0 < y) :
    0 < x + y :=
  add_pos hx hy

theorem nonzero_real_has_inverse : ∀ x : ℝ, x ≠ 0 → ∃ y : ℝ, x * y = 1 :=
  fun x hx => ⟨x⁻¹, mul_inv_cancel₀ hx⟩

/-- The punctured epsilon-delta definition in Section 1.5. -/
def PuncturedLimit (f : ℝ → ℝ) (a L : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, 0 < |x - a| → |x - a| < δ → |f x - L| < ε

theorem negate_puncturedLimit (f : ℝ → ℝ) (a L : ℝ) :
    (¬ PuncturedLimit f a L) ↔
      ∃ ε > 0, ∀ δ > 0, ∃ x, 0 < |x - a| ∧ |x - a| < δ ∧ ε ≤ |f x - L| := by
  classical
  unfold PuncturedLimit
  push_neg
  rfl

/-- Section 1.4, Example 26: the same witness is a lion and does not drink coffee. -/
theorem fierce_non_coffee_drinker {Creature : Type*} {Lion Fierce Coffee : Creature → Prop}
    (allFierce : ∀ x, Lion x → Fierce x) (someLion : ∃ x, Lion x ∧ ¬ Coffee x) :
    ∃ x, Fierce x ∧ ¬ Coffee x := by
  obtain ⟨x, hx, hc⟩ := someLion
  exact ⟨x, allFierce x hx, hc⟩

/-- Section 1.4, Example 27: being small means not being large in this model. -/
theorem hummingbirds_not_large {Bird : Type*} {Hummingbird Large Honey Rich : Bird → Prop}
    (richColor : ∀ x, Hummingbird x → Rich x)
    (noHoney : ∀ x, Large x → ¬ Honey x)
    (dull : ∀ x, ¬ Honey x → ¬ Rich x) :
    ∀ x, Hummingbird x → ¬ Large x :=
  fun x hb hl => dull x (noHoney x hl) (richColor x hb)

end PredicateExamples

section Inference

variable {p q r s : Prop} {α : Type*} {P Q : α → Prop}

/-- Section 1.6. Propositional rules of inference. -/
theorem modus_ponens (hp : p) (hpq : p → q) : q :=
  hpq hp

theorem modus_tollens (hnq : ¬ q) (hpq : p → q) : ¬ p :=
  fun hp => hnq (hpq hp)

theorem hypothetical_syllogism (hpq : p → q) (hqr : q → r) : p → r :=
  fun hp => hqr (hpq hp)

theorem disjunctive_syllogism (hpq : p ∨ q) (hnp : ¬ p) : q :=
  hpq.elim (fun hp => (hnp hp).elim) id

theorem addition_rule (hp : p) : p ∨ q := Or.inl hp

theorem simplification_rule (h : p ∧ q) : p := h.1

theorem conjunction_rule (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩

theorem resolution_rule (h₁ : p ∨ q) (h₂ : ¬ p ∨ r) : q ∨ r := by
  rcases h₁ with hp | hq
  · exact Or.inr (disjunctive_syllogism h₂ (fun hnp => hnp hp))
  · exact Or.inl hq

theorem resolution_example (h₁ : (p ∧ q) ∨ r) (h₂ : r → s) : p ∨ s :=
  h₁.elim (fun hpq => Or.inl hpq.1) (fun hr => Or.inr (h₂ hr))

/-- Choosing false and true refutes affirming the consequent. -/
theorem affirming_consequent_invalid :
    ¬ ∀ p q : Prop, (p → q) → q → p :=
  fun h => h False True (fun _ => True.intro) True.intro

/-- The same valuation refutes denying the antecedent. -/
theorem denying_antecedent_invalid :
    ¬ ∀ p q : Prop, (p → q) → ¬ p → ¬ q :=
  fun h => h False True (fun _ => True.intro) id True.intro

theorem universal_instantiation (h : ∀ x, P x) (a : α) : P a :=
  h a

theorem universal_generalization (h : (a : α) → P a) : ∀ x, P x :=
  h

theorem existential_instantiation {C : Prop}
    (h : ∃ x, P x) (use : ∀ x, P x → C) : C :=
  h.elim use

theorem existential_generalization (a : α) (h : P a) : ∃ x, P x :=
  ⟨a, h⟩

theorem universal_modus_ponens (h : ∀ x, P x → Q x) {a : α} (ha : P a) : Q a :=
  h a ha

theorem universal_modus_tollens (h : ∀ x, P x → Q x) {a : α} (ha : ¬ Q a) : ¬ P a :=
  fun hp => ha (h a hp)

theorem existential_implication_inference (h : ∀ x, P x → Q x) (hp : ∃ x, P x) :
    ∃ x, Q x :=
  hp.imp h

theorem existential_counterexample_inference (h : ∀ x, Q x → P x) (hnp : ∃ x, ¬ P x) :
    ∃ x, ¬ Q x :=
  hnp.imp (fun x hx hq => hx (h x hq))

/-- Section 1.6, Example 6: weather, swimming, and the canoe trip. -/
theorem home_by_sunset {sunny colder swim canoe home : Prop}
    (weather : ¬ sunny ∧ colder) (swimOnlyIfSunny : swim → sunny)
    (canoeIfNoSwim : ¬ swim → canoe) (homeIfCanoe : canoe → home) : home :=
  homeIfCanoe (canoeIfNoSwim (modus_tollens weather.1 swimOnlyIfSunny))

/-- Section 1.6, Example 7: failure to finish the program implies being refreshed. -/
theorem refreshed_if_program_unfinished {email finish early refreshed : Prop}
    (finishIfEmail : email → finish) (earlyIfNoEmail : ¬ email → early)
    (refreshedIfEarly : early → refreshed) : ¬ finish → refreshed :=
  fun h => refreshedIfEarly (earlyIfNoEmail (modus_tollens h finishIfEmail))

/-- Section 1.6, Example 14: an application of universal modus ponens. -/
theorem instantiate_square_lt_power_at_hundred
    (h : ∀ n : ℕ, 4 < n → n ^ 2 < 2 ^ n) : (100 : ℕ) ^ 2 < 2 ^ 100 :=
  universal_modus_ponens h (by decide)

end Inference

end Rosen.DiscreteMaths.Chapter01

end

section

namespace Rosen.DiscreteMaths.Chapter01

section ProofMethods

/-- §1.7, Example 1: a direct proof gives an explicit witness for oddness. -/
theorem odd_integer_square_direct {n : ℤ} (h : Odd n) : Odd (n ^ 2) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨2 * k ^ 2 + 2 * k, by ring⟩

/-- §1.7, Example 2: multiply the square-root witnesses. -/
theorem integer_square_product {m n : ℤ} (hm : IsSquare m) (hn : IsSquare n) :
    IsSquare (m * n) := by
  obtain ⟨a, rfl⟩ := hm
  obtain ⟨b, rfl⟩ := hn
  exact ⟨a * b, by ring⟩

/-- §1.7, Examples 3 and 12: a parity argument. -/
theorem odd_of_odd_three_mul_add_two {n : ℤ} (h : Odd (3 * n + 2)) : Odd n := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k - n - 1, ?_⟩
  omega

/-- §1.7, Example 4: one positive factor is at most the square root of the product. -/
theorem factor_le_sqrt_product (a b : ℕ) :
    (a : ℝ) ≤ Real.sqrt ((a : ℝ) * b) ∨ (b : ℝ) ≤ Real.sqrt ((a : ℝ) * b) := by
  have hp : (0 : ℝ) ≤ (a : ℝ) * b := by positivity
  rcases le_total (a : ℝ) (b : ℝ) with h | h
  · exact Or.inl <| (Real.le_sqrt (by positivity) hp).2 <| by
      simpa [pow_two] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg a)
  · exact Or.inr <| (Real.le_sqrt (by positivity) hp).2 <| by
      simpa [pow_two, mul_comm] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b)

/-- §1.7, Example 5: a false hypothesis gives a vacuous implication. -/
theorem zero_square_vacuous (h : (0 : ℤ) > 1) : (0 : ℤ) ^ 2 > 0 := by omega

/-- §1.7, Example 6: the premise of being a perfect square in this interval is impossible. -/
theorem no_integer_square_between_ten_and_fifteen (x : ℤ) :
    ¬ (10 ≤ x ^ 2 ∧ x ^ 2 ≤ 15) := by
  intro ⟨hl, hu⟩
  have h₁ : -4 < x := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ -4 - x by omega) (show 0 ≤ -4 - x by omega)]
  have h₂ : x < 4 := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ x - 4 by omega) (show 0 ≤ x - 4 by omega)]
  interval_cases x <;> norm_num at hl

/-- §1.7, Example 7: taking the zeroth power gives a trivial implication. -/
theorem zero_power_trivial {a b : ℕ} (_h : a ≥ b) : a ^ 0 ≥ b ^ 0 := by simp

/-- §1.7, Example 8: the sum of two rationals has a rational witness. -/
theorem rational_sum_witness (a b : ℚ) : ∃ c : ℚ, (c : ℝ) = (a : ℝ) + (b : ℝ) :=
  ⟨a + b, Rat.cast_add a b⟩

/-- §1.7, Examples 9 and 13: an integer is odd exactly when its square is odd. -/
theorem odd_integer_iff_odd_square (n : ℤ) : Odd n ↔ Odd (n ^ 2) := by
  refine ⟨odd_integer_square_direct, ?_⟩
  intro h
  rw [Int.odd_iff] at h ⊢
  rw [pow_two, Int.mul_emod] at h
  have h₀ : 0 ≤ n % 2 := Int.emod_nonneg n (by decide)
  have h₁ : n % 2 < 2 := Int.emod_lt_of_pos n (by decide)
  interval_cases hn : n % 2 <;> simp_all

/-- §1.7, Example 10: among 22 days, at least four have the same weekday. -/
theorem four_of_twenty_two_days_same_weekday (weekday : Fin 22 → Fin 7) :
    ∃ d : Fin 7, 4 ≤ Fintype.card {i : Fin 22 // weekday i = d} := by
  classical
  obtain ⟨d, hd⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card weekday
    (n := 3) (by simp)
  exact ⟨d, by simpa only [Fintype.card_subtype] using hd⟩

/-- §1.7, Example 11. -/
theorem irrational_square_root_of_two : Irrational (Real.sqrt 2) := irrational_sqrt_two

/-- §1.7, Example 14: two equivalent tests for an integer being even. -/
theorem integer_even_tests (n : ℤ) :
    (Even n ↔ Odd (n - 1)) ∧ (Even n ↔ Even (n ^ 2)) := by
  constructor
  · constructor
    · rintro ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
  · rw [← Int.not_odd_iff_even, ← Int.not_odd_iff_even, odd_integer_iff_odd_square]

private theorem square_emod_four (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rw [pow_two, Int.mul_emod]
  have h₀ : 0 ≤ x % 4 := Int.emod_nonneg x (by decide)
  have h₁ : x % 4 < 4 := Int.emod_lt_of_pos x (by decide)
  interval_cases h : x % 4 <;> decide

/-- §1.7, Example 15: three is a counterexample to a universal sum-of-two-squares claim. -/
theorem three_not_sum_of_two_squares (x y : ℤ) : x ^ 2 + y ^ 2 ≠ 3 := by
  intro h
  have hm := congrArg (fun z : ℤ => z % 4) h
  change (x ^ 2 + y ^ 2) % 4 = 3 % 4 at hm
  rw [Int.add_emod] at hm
  rcases square_emod_four x with hx | hx <;>
    rcases square_emod_four y with hy | hy <;> norm_num [hx, hy] at hm

/-- §1.8, Example 1: four exhaustive cases. -/
theorem cube_dominates_power_of_three_small (n : ℕ) (hn : 0 < n) (h₄ : n ≤ 4) :
    3 ^ n ≤ (n + 1) ^ 3 := by
  interval_cases n <;> decide

/-- §1.8, Example 3: use the sign of the integer. -/
theorem integer_le_its_square (n : ℤ) : n ≤ n ^ 2 := by
  by_cases h : n ≤ 0
  · exact h.trans (sq_nonneg n)
  · have h₁ : 1 ≤ n := by omega
    nlinarith [mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n - 1 by omega)]

/-- §1.8, Example 4: absolute value preserves multiplication. -/
theorem abs_product_by_cases (x y : ℝ) : |x * y| = |x| * |y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (mul_nonneg hx hy)]
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx hy),
      mul_neg]
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx hy),
      neg_mul]
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hx hy),
      neg_mul_neg]

/-- §1.8, Example 5: the last digit of any integer square is one of six possibilities. -/
theorem integer_square_last_digit (n : ℤ) : n ^ 2 % 10 ∈ ([0, 1, 4, 5, 6, 9] : List ℤ) := by
  rw [pow_two, Int.mul_emod]
  have h₀ : 0 ≤ n % 10 := Int.emod_nonneg n (by decide)
  have h₁ : n % 10 < 10 := Int.emod_lt_of_pos n (by decide)
  interval_cases h : n % 10 <;> decide

/-- §1.8, Example 6: a contradiction modulo three. -/
theorem square_add_three_square_ne_eight (x y : ℤ) : x ^ 2 + 3 * y ^ 2 ≠ 8 := by
  intro h
  have hr : x ^ 2 % 3 = 2 := by omega
  rw [pow_two, Int.mul_emod] at hr
  have h₀ : 0 ≤ x % 3 := Int.emod_nonneg x (by decide)
  have h₁ : x % 3 < 3 := Int.emod_lt_of_pos x (by decide)
  interval_cases hr' : x % 3 <;> norm_num at hr

/-- §1.8, Example 7: combined parity constraints force both factors to be even. -/
theorem both_even_of_product_and_sum_even (x y : ℤ) (hp : Even (x * y)) (hs : Even (x + y)) :
    Even x ∧ Even y := by
  simp only [Int.even_iff] at hp hs ⊢
  rw [Int.mul_emod] at hp
  rw [Int.add_emod] at hs
  have hx₀ : 0 ≤ x % 2 := Int.emod_nonneg x (by decide)
  have hx₁ : x % 2 < 2 := Int.emod_lt_of_pos x (by decide)
  have hy₀ : 0 ≤ y % 2 := Int.emod_nonneg y (by decide)
  have hy₁ : y % 2 < 2 := Int.emod_lt_of_pos y (by decide)
  interval_cases hx : x % 2 <;> interval_cases hy : y % 2 <;> norm_num [hx, hy] at *

/-- §1.8, Example 10: explicit witnesses for a sum of cubes in two ways. -/
theorem constructive_sum_of_cubes :
    ∃ n a b c d : ℕ, 0 < n ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      n = a ^ 3 + b ^ 3 ∧ n = c ^ 3 + d ^ 3 ∧ a ≠ c ∧ a ≠ d := by
  exact ⟨1729, 10, 9, 12, 1, by decide⟩

/-- §1.8, Example 11: split on whether the intermediate power is irrational. -/
theorem irrational_power_can_be_rational :
    ∃ x y : ℝ, Irrational x ∧ Irrational y ∧ ∃ q : ℚ, x ^ y = (q : ℝ) := by
  let s := Real.sqrt 2
  have hI : Irrational s := irrational_sqrt_two
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  by_cases h : Irrational (s ^ s)
  · refine ⟨s ^ s, s, h, hI, 2, ?_⟩
    rw [← Real.rpow_mul hs, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Real.rpow_two]
    exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  · obtain ⟨q, hq⟩ := not_not.mp h
    exact ⟨s, s, hI, hI, q, hq.symm⟩

/-- §1.8, Example 13: construction and uniqueness of the linear-equation solution. -/
theorem exists_unique_linear_solution {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∃! r : ℝ, a * r + b = 0 := by
  refine ⟨-b / a, ?_, ?_⟩
  · field_simp
    ring
  · intro y hy
    apply (eq_div_iff ha).2
    linarith

/-- §1.8, Example 14: strict arithmetic–geometric mean inequality for distinct positive reals. -/
theorem sqrt_mul_lt_arithmetic_mean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≠ y) :
    Real.sqrt (x * y) < (x + y) / 2 := by
  have h₀ := Real.sqrt_nonneg (x * y)
  have hs := Real.sq_sqrt (mul_pos hx hy).le
  have hd := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  have ha : 0 ≤ (x + y) / 2 := by positivity
  apply (sq_lt_sq₀ h₀ ha).mp
  nlinarith

/-- §1.8, Example 16: the corresponding irrational square root of three. -/
theorem irrational_square_root_of_three : Irrational (Real.sqrt 3) := by
  have h : Nat.Prime 3 := by decide
  exact_mod_cast h.irrational_sqrt

/-- §1.8, Example 17: seven is not a sum of three integer squares. -/
theorem seven_not_sum_of_three_squares (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 ≠ 7 := by
  intro h
  have sqRem (a : ℤ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
    rw [pow_two, Int.mul_emod]
    have h₀ : 0 ≤ a % 8 := Int.emod_nonneg a (by decide)
    have h₁ : a % 8 < 8 := Int.emod_lt_of_pos a (by decide)
    interval_cases ha : a % 8 <;> decide
  have hm := congrArg (fun n : ℤ => n % 8) h
  change (x ^ 2 + y ^ 2 + z ^ 2) % 8 = 7 % 8 at hm
  rw [Int.add_emod, Int.add_emod (x ^ 2)] at hm
  rcases sqRem x with hx | hx | hx <;>
    rcases sqRem y with hy | hy | hy <;>
    rcases sqRem z with hz | hz | hz <;> norm_num [hx, hy, hz] at hm

end ProofMethods

end Rosen.DiscreteMaths.Chapter01

end

section

namespace Rosen.DiscreteMaths.Chapter01

section TilingExamples

abbrev CheckerCell := Fin 8 × Fin 8

/-- A domino covers two horizontally or vertically adjacent cells. -/
def AdjacentCells (a b : CheckerCell) : Prop :=
  (a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
  (a.2 = b.2 ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val))

instance (a b : CheckerCell) : Decidable (AdjacentCells a b) := by
  unfold AdjacentCells
  infer_instance

/-- All 64 cells of the checkerboard, in row order. -/
def checkerboard : List CheckerCell :=
  (List.finRange 8).flatMap fun x => (List.finRange 8).map fun y => (x, y)

def dominoCells (p : CheckerCell × CheckerCell) : List CheckerCell := [p.1, p.2]

/-- Each domino is adjacent and its two cells occur exactly once, up to permutation
of the list of cells of the board. -/
def DominoTiled (board : List CheckerCell) : Prop :=
  ∃ tiles : List (CheckerCell × CheckerCell),
    (∀ t ∈ tiles, AdjacentCells t.1 t.2) ∧ (tiles.flatMap dominoCells).Perm board

private def horizontalTiles : List (CheckerCell × CheckerCell) :=
  (List.finRange 8).flatMap fun x =>
    [((x, 0), (x, 1)), ((x, 2), (x, 3)), ((x, 4), (x, 5)), ((x, 6), (x, 7))]

/-- §1.8, Example 18: horizontal pairs tile the full checkerboard. -/
theorem checkerboard_domino_tiling : DominoTiled checkerboard := by
  refine ⟨horizontalTiles, ?_, ?_⟩
  · have h : horizontalTiles.all (fun t => decide (AdjacentCells t.1 t.2)) = true := by
      decide
    exact fun t ht => of_decide_eq_true ((List.all_eq_true.mp h) t ht)
  · have h : horizontalTiles.flatMap dominoCells = checkerboard := by decide
    rw [h]

private theorem dominoCells_length (tiles : List (CheckerCell × CheckerCell)) :
    (tiles.flatMap dominoCells).length = 2 * tiles.length := by
  induction tiles with
  | nil => rfl
  | cons t ts ih =>
    simp [dominoCells, ih]
    omega

/-- A domino tiling requires an even number of cells. -/
theorem domino_tiling_even_size {board : List CheckerCell} (h : DominoTiled board) :
    Even board.length := by
  obtain ⟨tiles, _, hp⟩ := h
  refine ⟨tiles.length, ?_⟩
  rw [← hp.length_eq, dominoCells_length, two_mul]

/-- §1.8, Example 19: removing one corner leaves 63 cells. -/
theorem no_domino_tiling_corner_removed :
    ¬ DominoTiled (checkerboard.filter (· ≠ (0, 0))) := by
  intro h
  have hlen : (checkerboard.filter (· ≠ (0, 0))).length = 63 := by decide
  obtain ⟨k, hk⟩ := domino_tiling_even_size h
  rw [hlen] at hk
  omega

/-- Assign one color weight +1 and the other color weight −1. -/
def checkerColorWeight (a : CheckerCell) : ℤ :=
  if (a.1.val + a.2.val) % 2 = 0 then 1 else -1

private theorem adjacent_color_sum {a b : CheckerCell} (h : AdjacentCells a b) :
    checkerColorWeight a + checkerColorWeight b = 0 := by
  rcases h with ⟨h₁, h₂ | h₂⟩ | ⟨h₁, h₂ | h₂⟩
  all_goals
    have he := congrArg Fin.val h₁
    unfold checkerColorWeight
    split <;> split <;> omega

private theorem dominoCells_color_sum (tiles : List (CheckerCell × CheckerCell))
    (h : ∀ t ∈ tiles, AdjacentCells t.1 t.2) :
    ((tiles.flatMap dominoCells).map checkerColorWeight).sum = 0 := by
  induction tiles with
  | nil => rfl
  | cons a as ih =>
    have ha := adjacent_color_sum (h a (by simp))
    have hs := ih (fun t ht => h t (by simp [ht]))
    simpa [dominoCells, add_assoc, hs] using ha

/-- Dominoes cover equal numbers of the two colors. -/
theorem domino_tiling_color_balance {board : List CheckerCell} (h : DominoTiled board) :
    (board.map checkerColorWeight).sum = 0 := by
  obtain ⟨tiles, ht, hp⟩ := h
  rw [← (hp.map checkerColorWeight).sum_eq]
  exact dominoCells_color_sum tiles ht

/-- §1.8, Example 20: removing the two opposite corners of the same color
leaves different numbers of the two colors. -/
theorem no_domino_tiling_opposite_corners_removed :
    ¬ DominoTiled (checkerboard.filter (fun a => a ≠ (0, 0) ∧ a ≠ (7, 7))) := by
  intro h
  have hb := domino_tiling_color_balance h
  have hsum : ((checkerboard.filter (fun a => a ≠ (0, 0) ∧ a ≠ (7, 7))).map
      checkerColorWeight).sum = -2 := by decide
  rw [hsum] at hb
  norm_num at hb

end TilingExamples

end Rosen.DiscreteMaths.Chapter01

end
