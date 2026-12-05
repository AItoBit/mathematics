import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Setoid.Partition
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Real.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Bounds.Basic

/-!
# Rosen, Discrete Mathematics and Its Applications (8th edition)
## Chapter 9: Relations

Finite relations and their representations, closure and reachability,
equivalence relations and partitions, and partial orders.
This module formalizes selected results and examples from Sections 9.1–9.6.
-/

section

namespace Rosen.DiscreteMaths.Chapter09

section RelationBasics
variable {A B C D : Type*}

/-- Functional graphs supply exactly one output per input, whereas an arbitrary relation need not. -/
def graphRelation (f : A → B) : A → B → Prop := fun a b => f a = b

theorem graphRelation_unique (f : A → B) (a : A) : ∃! b, graphRelation f a b :=
  ⟨f a, rfl, fun _ h => h.symm⟩

/-- A relation from A to B followed by a relation from B to C. -/
def composeRelations (R : A → B → Prop) (S : B → C → Prop) : A → C → Prop :=
  fun a c => ∃ b, R a b ∧ S b c

theorem composeRelations_assoc (R : A → B → Prop) (S : B → C → Prop)
    (T : C → D → Prop) (a : A) (d : D) :
    composeRelations (composeRelations R S) T a d ↔
      composeRelations R (composeRelations S T) a d :=
  ⟨fun ⟨c, ⟨b, h₁, h₂⟩, h₃⟩ => ⟨b, h₁, c, h₂, h₃⟩,
   fun ⟨b, h₁, c, h₂, h₃⟩ => ⟨c, ⟨b, h₁, h₂⟩, h₃⟩⟩

/-- The chapter's power recursion with the identity as the zeroth power. -/
def binaryRelationPower (R : A → A → Prop) : ℕ → A → A → Prop
  | 0 => Eq
  | n + 1 => composeRelations R (binaryRelationPower R n)

theorem binaryRelationPower_one (R : A → A → Prop) (a b : A) :
    binaryRelationPower R 1 a b ↔ R a b := by
  change (∃ x, R a x ∧ x = b) ↔ R a b
  simp

/-- Section 9.1, Theorem 1. The restriction to positive powers is essential. -/
theorem transitive_iff_positive_powers_subrelation (R : A → A → Prop) :
    Transitive R ↔ ∀ n a b, binaryRelationPower R (n + 1) a b → R a b := by
  constructor
  · intro h n
    induction n with
    | zero => exact fun a b => (binaryRelationPower_one R a b).mp
    | succ n ih =>
      rintro a b ⟨x, hax, hxb⟩
      exact h hax (ih x b hxb)
  · intro h a b c hab hbc
    exact h 1 a c ⟨b, hab, (binaryRelationPower_one R b c).mpr hbc⟩

theorem divisibility_relation_properties :
    Reflexive (fun a b : ℕ => a ∣ b) ∧ (∀ a b : ℕ, a ∣ b → b ∣ a → a = b) ∧
      Transitive (fun a b : ℕ => a ∣ b) ∧ ¬ Symmetric (fun a b : ℕ => a ∣ b) := by
  refine ⟨fun a => dvd_refl a, fun a b => Nat.dvd_antisymm, (by intro a b c h₁ h₂; exact dvd_trans h₁ h₂), ?_⟩
  intro h
  exact (by decide : ¬ (2 : ℕ) ∣ 1) (h (by decide : (1 : ℕ) ∣ 2))

/-- Section 9.1, Example 6. Each ordered pair can independently be present or absent. -/
theorem binary_relation_count (n : ℕ) :
    Fintype.card ((Fin n × Fin n) → Bool) = 2 ^ (n * n) := by
  simp

/-- Only off-diagonal entries need be specified for a reflexive relation. -/
def reflexiveRelationBitsEquiv (n : ℕ) :
    {R : (Fin n × Fin n) → Bool // ∀ i, R (i, i) = true} ≃
      ({p : Fin n × Fin n // p.1 ≠ p.2} → Bool) where
  toFun R p := R.1 p.1
  invFun bits := ⟨fun p => if h : p.1 ≠ p.2 then bits ⟨p, h⟩ else true, by simp⟩
  left_inv R := by
    apply Subtype.ext
    funext p
    obtain ⟨i, j⟩ := p
    by_cases h : i = j
    · subst j
      simpa using (R.2 i).symm
    · simp [h]
  right_inv bits := by
    funext p
    simp [p.2]

theorem reflexive_relation_count (n : ℕ) :
    Fintype.card {R : (Fin n × Fin n) → Bool // ∀ i, R (i, i) = true} =
      2 ^ (n * n - n) := by
  rw [Fintype.card_congr (reflexiveRelationBitsEquiv n), Fintype.card_fun]
  have h : Fintype.card {p : Fin n × Fin n // p.1 ≠ p.2} = n * n - n := by
    rw [Fintype.card_subtype]
    have he : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)) =
        (Finset.univ : Finset (Fin n)).offDiag := by
      ext p
      simp [Finset.mem_offDiag]
    rw [he, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  rw [h, Fintype.card_bool]

end RelationBasics

section RelationalQueries
variable {Row Out L K R : Type*}

/-- An n-ary table is a set of tuples whose coordinate types may differ. -/
abbrev NAryRelation {n : ℕ} (Domain : Fin n → Type*) := Set ((i : Fin n) → Domain i)

/-- Keep the coordinates specified by an increasing sequence of column positions. -/
def projectColumns {m n : ℕ} {Domain : Fin n → Type*} (columns : Fin m ↪o Fin n)
    (rows : NAryRelation Domain) : NAryRelation (fun i => Domain (columns i)) :=
  (fun row i => row (columns i)) '' rows

/-- Selection restricts rows by a predicate. -/
def selectRows (wanted : Row → Prop) (rows : Set Row) : Set Row :=
  {row | row ∈ rows ∧ wanted row}

/-- Projection takes the image under the chosen coordinate map. -/
def projectRows (project : Row → Out) (rows : Set Row) : Set Out := project '' rows

theorem projection_selection_membership (wanted : Row → Prop) (project : Row → Out)
    (rows : Set Row) (x : Out) :
    x ∈ projectRows project (selectRows wanted rows) ↔
      ∃ row, row ∈ rows ∧ wanted row ∧ project row = x := by
  change (∃ row, (row ∈ rows ∧ wanted row) ∧ project row = x) ↔ _
  simp only [and_assoc]

/-- A natural join identifies the trailing keys of the first table with the
leading keys of the second, retaining only one copy of each shared key. -/
def joinRows (left : Set (L × K)) (right : Set (K × R)) : Set (L × K × R) :=
  {row | (row.1, row.2.1) ∈ left ∧ (row.2.1, row.2.2) ∈ right}

theorem join_projection_membership (left : Set (L × K)) (right : Set (K × R))
    (l : L) (r : R) :
    (l, r) ∈ projectRows (fun row : L × K × R => (row.1, row.2.2)) (joinRows left right) ↔
      ∃ k, (l, k) ∈ left ∧ (k, r) ∈ right := by
  constructor
  · rintro ⟨⟨l', k, r'⟩, hk, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨(l, k, r), hk, rfl⟩

/-- A (possibly composite) key identifies a row uniquely on the table. -/
def isTableKey (key : Row → K) (rows : Set Row) : Prop := Set.InjOn key rows

/-- The list keeps distinct transaction occurrences, even if they have identical contents. -/
def itemsetCount {I : Type*} [DecidableEq I] (transactions : List (Finset I))
    (items : Finset I) : ℕ :=
  (transactions.filter fun row => decide (items ⊆ row)).length

def itemsetSupport {I : Type*} [DecidableEq I] (transactions : List (Finset I))
    (items : Finset I) : ℚ :=
  (itemsetCount transactions items : ℚ) / transactions.length

def ruleConfidence {I : Type*} [DecidableEq I] (transactions : List (Finset I))
    (premise conclusion : Finset I) : ℚ :=
  (itemsetCount transactions (premise ∪ conclusion) : ℚ) / itemsetCount transactions premise

/-- Table 9 uses 0 for apples, 1 for pears, 2 for cider, 3 for donuts and 4 for mangos. -/
def marketTransactions : List (Finset (Fin 5)) :=
  [{0, 1, 4}, {1, 2}, {0, 2, 3, 4}, {0, 1, 2, 3}, {0, 2, 3}, {1, 2, 3}, {1, 3}, {0, 1, 2}]

theorem market_itemset_examples :
    itemsetCount marketTransactions {0} = 5 ∧
    itemsetSupport marketTransactions {0, 2} = 1 / 2 ∧
    itemsetSupport marketTransactions {0, 2, 3} = 3 / 8 ∧
    ruleConfidence marketTransactions {2, 3} {0} = 3 / 4 := by
  have ha : itemsetCount marketTransactions {0} = 5 := by decide
  have hb : itemsetCount marketTransactions {0, 2} = 4 := by decide
  have hc : itemsetCount marketTransactions {0, 2, 3} = 3 := by decide
  have hd : itemsetCount marketTransactions {2, 3} = 4 := by decide
  have he : (({2, 3} : Finset (Fin 5)) ∪ {0}) = {0, 2, 3} := by decide
  have ht : marketTransactions.length = 8 := by decide
  norm_num [itemsetSupport, ruleConfidence, he, ha, hb, hc, hd, ht]

end RelationalQueries

end Rosen.DiscreteMaths.Chapter09

end

section

namespace Rosen.DiscreteMaths.Chapter09

section Closure

variable {A B C : Type*}

/-- A Boolean matrix records a relation by placing a one at each related pair. -/
def MatrixRelation (M : A → B → Bool) (a : A) (b : B) : Prop := M a b = true

/-- Boolean multiplication is disjunction over the intermediate vertices. -/
def relationMatrixProduct [Fintype B] (M : A → B → Bool) (N : B → C → Bool)
    (a : A) (c : C) : Bool :=
  decide (∃ b, M a b = true ∧ N b c = true)

theorem relationMatrixProduct_iff [Fintype B] (M : A → B → Bool) (N : B → C → Bool)
    (a : A) (c : C) :
    MatrixRelation (relationMatrixProduct M N) a c ↔
      ∃ b, MatrixRelation M a b ∧ MatrixRelation N b c := by
  simp [MatrixRelation, relationMatrixProduct]

theorem relationMatrix_union_iff (M N : A → B → Bool) (a : A) (b : B) :
    MatrixRelation (fun i j => M i j || N i j) a b ↔
      MatrixRelation M a b ∨ MatrixRelation N a b := by
  simp [MatrixRelation]

theorem relationMatrix_inter_iff (M N : A → B → Bool) (a : A) (b : B) :
    MatrixRelation (fun i j => M i j && N i j) a b ↔
      MatrixRelation M a b ∧ MatrixRelation N a b := by
  simp [MatrixRelation]

theorem relationMatrix_reflexive_iff (M : A → A → Bool) :
    Reflexive (MatrixRelation M) ↔ ∀ a, M a a = true := Iff.rfl

theorem relationMatrix_symmetric_iff (M : A → A → Bool) :
    Symmetric (MatrixRelation M) ↔ ∀ a b, M a b = M b a := by
  constructor
  · intro h a b
    cases hab : M a b <;> cases hba : M b a
    · rfl
    · have he : M a b = true := h hba
      simp_all
    · have he : M b a = true := h hab
      simp_all
    · rfl
  · intro h a b hab
    exact (h b a).trans hab

theorem relationMatrix_antisymmetric_iff (M : A → A → Bool) :
    (∀ ⦃a b⦄, MatrixRelation M a b → MatrixRelation M b a → a = b) ↔
      ∀ a b, a ≠ b → M a b = false ∨ M b a = false := by
  constructor
  · intro h a b hne
    cases hab : M a b <;> cases hba : M b a <;> simp
    exact (hne (h hab hba)).elim
  · intro h a b ha hb
    by_contra hn
    have ha' : M a b = true := ha
    have hb' : M b a = true := hb
    rcases h a b hn with hf | hf <;> simp_all

/-- Powers of a relation start with the diagonal relation. -/
def relationPower (R : A → A → Prop) : ℕ → A → A → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ c, R a c ∧ relationPower R n c b

/-- Boolean powers encode relation powers, with the identity matrix at zero. -/
def relationMatrixPower [Fintype A] [DecidableEq A] (M : A → A → Bool) :
    ℕ → A → A → Bool
  | 0 => fun i j => decide (i = j)
  | n + 1 => relationMatrixProduct M (relationMatrixPower M n)

theorem relationMatrixPower_iff [Fintype A] [DecidableEq A] (M : A → A → Bool)
    (n : ℕ) (a b : A) :
    MatrixRelation (relationMatrixPower M n) a b ↔ relationPower (MatrixRelation M) n a b := by
  induction n generalizing a b with
  | zero => simp [relationMatrixPower, MatrixRelation, relationPower]
  | succ n ih =>
    simp only [relationMatrixPower, relationMatrixProduct_iff, relationPower]
    simp_rw [ih]

/-- Paths of a specified length, built by adjoining an edge at the start. -/
inductive EdgePath (R : A → A → Prop) : ℕ → A → A → Prop
  | nil (a : A) : EdgePath R 0 a a
  | cons {n a b c} : R a b → EdgePath R n b c → EdgePath R (n + 1) a c

/-- Section 9.4, Theorem 1, also valid for the length-zero convention. -/
theorem edgePath_iff_relationPower (R : A → A → Prop) (n : ℕ) (a b : A) :
    EdgePath R n a b ↔ relationPower R n a b := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons h _ ih => exact ⟨_, h, ih⟩
  · induction n generalizing a b with
    | zero =>
      intro h
      change a = b at h
      subst b
      exact .nil _
    | succ n ih =>
      rintro ⟨c, hc, h⟩
      exact .cons hc (ih c b h)

/-- Section 9.4, Theorem 2: the transitive closure consists of nonempty paths. -/
theorem transGen_iff_positive_path (R : A → A → Prop) (a b : A) :
    Relation.TransGen R a b ↔ ∃ n, EdgePath R (n + 1) a b := by
  constructor
  · intro h
    induction h using Relation.TransGen.head_induction_on with
    | single h => exact ⟨0, .cons h (.nil _)⟩
    | head h _ ih =>
      obtain ⟨n, hp⟩ := ih
      exact ⟨n + 1, .cons h hp⟩
  · rintro ⟨n, h⟩
    induction n generalizing a with
    | zero =>
      cases h with
      | cons hEdge hTail =>
        cases hTail
        exact .single hEdge
    | succ n ih =>
      cases h with
      | cons hEdge hTail => exact .head hEdge (ih _ hTail)

theorem transitiveClosure_least (R S : A → A → Prop)
    (hs : Transitive S) (h : ∀ a b, R a b → S a b) :
    ∀ a b, Relation.TransGen R a b → S a b := by
  intro a b hab
  induction hab with
  | single h₁ => exact h _ _ h₁
  | tail _ h₁ ih => exact hs ih (h _ _ h₁)

theorem reflexiveClosure_least (R S : A → A → Prop)
    (hs : Reflexive S) (h : ∀ a b, R a b → S a b) :
    ∀ a b, R a b ∨ a = b → S a b := by
  rintro a b (hab | rfl)
  · exact h _ _ hab
  · exact hs _

theorem symmetricClosure_least (R S : A → A → Prop)
    (hs : Symmetric S) (h : ∀ a b, R a b → S a b) :
    ∀ a b, R a b ∨ R b a → S a b := by
  rintro a b (hab | hba)
  · exact h _ _ hab
  · exact hs (h _ _ hba)

/-- A Warshall update uses a snapshot of the current Boolean matrix. -/
def warshallStep (M : A → A → Bool) (k : A) (i j : A) : Bool :=
  M i j || (M i k && M k j)

/-- Iterate the update in the supplied vertex order. -/
def warshall (vertices : List A) (M : A → A → Bool) : A → A → Bool :=
  vertices.foldl warshallStep M

private theorem warshallStep_extends (M : A → A → Bool) (k x y : A)
    (h : MatrixRelation M x y) : MatrixRelation (warshallStep M k) x y := by
  simp only [MatrixRelation, warshallStep, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  exact Or.inl h

private theorem warshallStep_keep_pivot (M : A → A → Bool) (k p : A)
    (h : ∀ x y, MatrixRelation M x p → MatrixRelation M p y → MatrixRelation M x y) :
    ∀ x y, MatrixRelation (warshallStep M k) x p →
      MatrixRelation (warshallStep M k) p y → MatrixRelation (warshallStep M k) x y := by
  intro x y hx hy
  simp only [MatrixRelation, warshallStep, Bool.or_eq_true, Bool.and_eq_true] at hx hy ⊢
  rcases hx with hxp | ⟨hxk, hkp⟩ <;> rcases hy with hpy | ⟨hpk, hky⟩
  · exact Or.inl (h x y hxp hpy)
  · exact Or.inr ⟨h x k hxp hpk, hky⟩
  · exact Or.inr ⟨hxk, h k y hkp hpy⟩
  · exact Or.inr ⟨hxk, hky⟩

private theorem warshallStep_new_pivot (M : A → A → Bool) (k x y : A)
    (hx : MatrixRelation (warshallStep M k) x k)
    (hy : MatrixRelation (warshallStep M k) k y) :
    MatrixRelation (warshallStep M k) x y := by
  simp only [MatrixRelation, warshallStep, Bool.or_eq_true, Bool.and_eq_true] at hx hy ⊢
  exact Or.inr ⟨hx.elim id And.left, hy.elim id And.right⟩

theorem warshall_contains (vs : List A) (M : A → A → Bool) (x y : A)
    (h : MatrixRelation M x y) : MatrixRelation (warshall vs M) x y := by
  induction vs generalizing M with
  | nil => exact h
  | cons k vs ih => exact ih _ (warshallStep_extends M k x y h)

private theorem warshall_preserves_pivot (vs : List A) (M : A → A → Bool) (p : A)
    (h : ∀ x y, MatrixRelation M x p → MatrixRelation M p y → MatrixRelation M x y) :
    ∀ x y, MatrixRelation (warshall vs M) x p →
      MatrixRelation (warshall vs M) p y → MatrixRelation (warshall vs M) x y := by
  induction vs generalizing M with
  | nil => exact h
  | cons k vs ih => exact ih _ (warshallStep_keep_pivot M k p h)

private theorem warshall_closes_at (vs : List A) (M : A → A → Bool)
    {p : A} (hp : p ∈ vs) :
    ∀ x y, MatrixRelation (warshall vs M) x p →
      MatrixRelation (warshall vs M) p y → MatrixRelation (warshall vs M) x y := by
  induction vs generalizing M with
  | nil => simp at hp
  | cons k vs ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact warshall_preserves_pivot vs (warshallStep M p) p (warshallStep_new_pivot M p)
    · exact ih _ hp

theorem warshall_sound (vs : List A) (M : A → A → Bool) (x y : A)
    (h : MatrixRelation (warshall vs M) x y) : Relation.TransGen (MatrixRelation M) x y := by
  induction vs generalizing M x y with
  | nil => exact .single h
  | cons k vs ih =>
    apply transitiveClosure_least _ _ Relation.transitive_transGen _ _ _ (ih _ _ _ h)
    intro a b hstep
    simp only [MatrixRelation, warshallStep, Bool.or_eq_true, Bool.and_eq_true] at hstep
    rcases hstep with hab | ⟨hak, hkb⟩
    · exact .single hab
    · exact (show Relation.TransGen (MatrixRelation M) a k from .single hak).tail hkb

/-- Warshall's algorithm returns the positive-length connectivity relation
when the list covers all vertices. No reflexive edges are added by default. -/
theorem warshall_correct (vs : List A) (M : A → A → Bool)
    (covers : ∀ v, v ∈ vs) (x y : A) :
    MatrixRelation (warshall vs M) x y ↔ Relation.TransGen (MatrixRelation M) x y := by
  constructor
  · exact warshall_sound vs M x y
  · apply transitiveClosure_least
    · intro a b c hab hbc
      exact warshall_closes_at vs M (covers b) a c hab hbc
    · exact warshall_contains vs M

/-- Section 9.4, Example 7, in row order. -/
theorem warshall_three_vertices_example (i j : Fin 3) :
    warshall [0, 1, 2] (fun a b : Fin 3 =>
      decide ((a = 0 ∧ b ≠ 1) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b ≠ 2))) i j =
      decide (i ≠ 1 ∨ j = 1) := by
  fin_cases i <;> fin_cases j <;> decide

end Closure

end Rosen.DiscreteMaths.Chapter09

end

section

namespace Rosen.DiscreteMaths.Chapter09

/-- The composition formulation from Section 9.1 and the edge formulation
from Section 9.4 define the same relation powers. -/
theorem binaryRelationPower_iff_relationPower {A : Type*}
    (R : A → A → Prop) (n : ℕ) (a b : A) :
    binaryRelationPower R n a b ↔ relationPower R n a b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [binaryRelationPower, composeRelations, relationPower]
    simp_rw [ih]

end Rosen.DiscreteMaths.Chapter09

end

section

namespace Rosen.DiscreteMaths.Chapter09

/-- A positive-length path records the source vertex of each edge. -/
private inductive SourcePath {A : Type*} (R : A → A → Prop) : A → List A → A → Prop
  | single {a b} : R a b → SourcePath R a [a] b
  | cons {a b c l} : R a b → SourcePath R b l c → SourcePath R a (a :: l) c

private theorem SourcePath.nonempty {A : Type*} {R : A → A → Prop} {a b l}
    (h : SourcePath R a l b) : l ≠ [] := by cases h <;> simp

private theorem SourcePath.suffix {A : Type*} {R : A → A → Prop} {a b l x}
    (h : SourcePath R a l b) (hx : x ∈ l) :
    ∃ t, t.Sublist l ∧ SourcePath R x t b := by
  induction h with
  | single hab =>
    simp only [List.mem_singleton] at hx
    subst x
    exact ⟨_, List.Sublist.refl _, .single hab⟩
  | cons hab hp ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.Sublist.refl _, .cons hab hp⟩
    · obtain ⟨t, ht, hpath⟩ := ih hx
      exact ⟨t, ht.cons _, hpath⟩

private theorem SourcePath.toEdgePath {A : Type*} {R : A → A → Prop} {a b l}
    (h : SourcePath R a l b) : EdgePath R l.length a b := by
  induction h with
  | single h => exact .cons h (.nil _)
  | cons h _ ih => exact .cons h ih

private theorem transGen_has_nodup_source_path {A : Type*} {R : A → A → Prop} {a b}
    (h : Relation.TransGen R a b) :
    ∃ l, l.Nodup ∧ SourcePath R a l b := by
  classical
  induction h using Relation.TransGen.head_induction_on with
  | single h => exact ⟨_, by simp, .single h⟩
  | @head a b h _ ih =>
    obtain ⟨l, hl, hp⟩ := ih
    by_cases ha : a ∈ l
    · obtain ⟨t, ht, hp'⟩ := hp.suffix ha
      exact ⟨t, ht.nodup hl, hp'⟩
    · exact ⟨a :: l, List.nodup_cons.mpr ⟨ha, hl⟩, .cons h hp⟩

/-- A reachable vertex can be reached by a positive path of length at most
the number of vertices. Its edge sources can all be taken distinct. -/
theorem transGen_iff_bounded_positive_power {A : Type*} [Fintype A]
    (R : A → A → Prop) (a b : A) :
    Relation.TransGen R a b ↔
      ∃ k, 0 < k ∧ k ≤ Fintype.card A ∧ relationPower R k a b := by
  classical
  constructor
  · intro h
    obtain ⟨l, hl, hp⟩ := transGen_has_nodup_source_path h
    refine ⟨l.length, List.length_pos_iff.mpr hp.nonempty, ?_,
      (edgePath_iff_relationPower _ _ _ _).mp hp.toEdgePath⟩
    rw [← List.toFinset_card_of_nodup hl]
    exact Finset.card_le_univ _
  · rintro ⟨k, hk, _, hp⟩
    cases k with
    | zero => exact (Nat.lt_irrefl _ hk).elim
    | succ k =>
      exact (transGen_iff_positive_path _ _ _).mpr
        ⟨k, (edgePath_iff_relationPower _ _ _ _).mpr hp⟩

/-- Section 9.4, Theorem 3: join the first positive Boolean
powers up to the number of vertices. -/
def closureByMatrixPowers {A : Type*} [Fintype A] [DecidableEq A]
    (M : A → A → Bool) (a b : A) : Bool :=
  (List.range (Fintype.card A)).any fun k => relationMatrixPower M (k + 1) a b

theorem closureByMatrixPowers_correct {A : Type*} [Fintype A] [DecidableEq A]
    (M : A → A → Bool) (a b : A) :
    MatrixRelation (closureByMatrixPowers M) a b ↔ Relation.TransGen (MatrixRelation M) a b := by
  rw [transGen_iff_bounded_positive_power]
  simp only [MatrixRelation, closureByMatrixPowers, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨k, hk, hp⟩
    exact ⟨k + 1, by omega, by omega, (relationMatrixPower_iff M _ a b).mp hp⟩
  · rintro ⟨k, hk, hk', hr⟩
    cases k with
    | zero => exact (Nat.lt_irrefl _ hk).elim
    | succ k => exact ⟨k, by omega, (relationMatrixPower_iff M _ a b).mpr hr⟩

end Rosen.DiscreteMaths.Chapter09

end

section

namespace Rosen.DiscreteMaths.Chapter09

section EquivalenceRelations

/-- The equivalence class of an element, with the same relation orientation as in the text. -/
def equivalenceClass {A : Type*} (R : Setoid A) (a : A) : Set A := {x | R a x}

theorem related_iff_class_eq {A : Type*} (R : Setoid A) (a b : A) :
    R a b ↔ equivalenceClass R a = equivalenceClass R b := by
  constructor
  · intro h
    ext x
    exact ⟨R.trans' (R.symm' h), R.trans' h⟩
  · intro he
    have ha : a ∈ equivalenceClass R a := R.refl' a
    rw [he] at ha
    exact R.symm' ha

theorem related_iff_classes_intersect {A : Type*} (R : Setoid A) (a b : A) :
    R a b ↔ (equivalenceClass R a ∩ equivalenceClass R b).Nonempty := by
  constructor
  · intro h
    exact ⟨b, h, R.refl' b⟩
  · rintro ⟨x, hx, hy⟩
    exact R.trans' hx (R.symm' hy)

theorem classes_equal_or_disjoint {A : Type*} (R : Setoid A) (a b : A) :
    equivalenceClass R a = equivalenceClass R b ∨
      Disjoint (equivalenceClass R a) (equivalenceClass R b) := by
  classical
  by_cases h : R a b
  · exact Or.inl ((related_iff_class_eq R a b).mp h)
  · exact Or.inr (Set.disjoint_left.mpr (fun x hx hy =>
      h ((related_iff_classes_intersect R a b).mpr ⟨x, hx, hy⟩)))

/-- Equivalence classes are nonempty blocks, are pairwise disjoint, and cover the type. -/
theorem equivalence_classes_partition {A : Type*} (R : Setoid A) :
    Setoid.IsPartition R.classes ∧ R.classes.PairwiseDisjoint id ∧
      ⋃₀ R.classes = Set.univ :=
  ⟨R.isPartition_classes, R.isPartition_classes.pairwiseDisjoint,
    R.isPartition_classes.sUnion_eq_univ⟩

/-- Conversely, every partition consists of exactly the classes of its
same-block equivalence relation. -/
theorem partition_induces_equivalence {A : Type*} {P : Set (Set A)}
    (h : Setoid.IsPartition P) :
    ∃ R : Setoid A, R.classes = P ∧
      ∀ a b, R a b ↔ ∃ B ∈ P, a ∈ B ∧ b ∈ B := by
  let R := Setoid.mkClasses P h.2
  have hP : R.classes = P := Setoid.classes_mkClasses P h
  refine ⟨R, hP, ?_⟩
  intro a b
  simpa only [hP] using (R.rel_iff_exists_classes (x := a) (y := b))

/-- The original partition determines the relation uniquely. -/
def equivalence_relations_equiv_partitions (A : Type*) :
    Setoid A ≃ {P : Set (Set A) // Setoid.IsPartition P} where
  toFun R := ⟨R.classes, R.isPartition_classes⟩
  invFun P := Setoid.mkClasses P.1 P.2.2
  left_inv R := Setoid.classes_inj.mpr (Setoid.classes_mkClasses R.classes R.isPartition_classes)
  right_inv P := Subtype.ext (Setoid.classes_mkClasses P.1 P.2)

/-- Example 1: integers are equivalent when their absolute magnitudes agree. -/
def signSetoid : Setoid ℤ := Setoid.ker Int.natAbs

theorem sign_equivalence_iff (a b : ℤ) : signSetoid a b ↔ a = b ∨ a = -b :=
  Int.natAbs_eq_natAbs_iff

theorem sign_equivalence_class (a : ℤ) : equivalenceClass signSetoid a = {a, -a} := by
  ext b
  change signSetoid a b ↔ b = a ∨ b = -a
  rw [sign_equivalence_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (by omega)
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (by omega)

/-- Example 2: real numbers whose difference is an integer. -/
def integerDifferenceSetoid : Setoid ℝ where
  r x y := ∃ k : ℤ, x - y = k
  iseqv := ⟨fun x => ⟨0, by simp⟩,
    fun ⟨k, hk⟩ => ⟨-k, by push_cast; linarith⟩,
    fun ⟨k, hk⟩ ⟨l, hl⟩ => ⟨k + l, by push_cast; linarith⟩⟩

/-- Example 3: modular congruence is equality of remainders. -/
def congruenceSetoid (m : ℤ) : Setoid ℤ := Setoid.ker (fun x => x % m)

theorem congruence_setoid_iff (m a b : ℤ) :
    congruenceSetoid m a b ↔ a ≡ b [ZMOD m] := Iff.rfl

/-- Every integer is equivalent to its unique least nonnegative residue. -/
theorem congruence_representative (m a : ℤ) (hm : 0 < m) :
    ∃! r : ℤ, 0 ≤ r ∧ r < m ∧ congruenceSetoid m a r := by
  refine ⟨a % m, ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm, ?_⟩, ?_⟩
  · change a % m = (a % m) % m
    exact (Int.emod_emod a m).symm
  · rintro r ⟨hr, hlt, he⟩
    change a % m = r % m at he
    rwa [Int.emod_eq_of_lt hr hlt, eq_comm] at he

def lengthSetoid (A : Type*) : Setoid (List A) := Setoid.ker List.length

/-- Example 5: strings are compared by the first n entries, or the whole
string when it is shorter than n. -/
def prefixSetoid (A : Type*) (n : ℕ) : Setoid (List A) :=
  Setoid.ker (List.take n)

theorem prefix_equivalence_iff {A : Type*} (n : ℕ) (xs ys : List A) :
    prefixSetoid A n xs ys ↔
      xs = ys ∨ (n ≤ xs.length ∧ n ≤ ys.length ∧ xs.take n = ys.take n) := by
  change xs.take n = ys.take n ↔ _
  constructor
  · intro h
    have hl := congrArg List.length h
    simp only [List.length_take] at hl
    by_cases hx : n ≤ xs.length
    · exact Or.inr ⟨hx, by omega, h⟩
    · have hy : ys.length < n := by omega
      exact Or.inl (by rwa [List.take_of_length_le (by omega : xs.length ≤ n),
        List.take_of_length_le hy.le] at h)
  · rintro (rfl | ⟨_, _, h⟩)
    · rfl
    · exact h

theorem short_prefix_class_singleton {A : Type*} (n : ℕ) (xs : List A) (h : xs.length < n) :
    equivalenceClass (prefixSetoid A n) xs = {xs} := by
  ext ys
  change prefixSetoid A n xs ys ↔ ys = xs
  rw [prefix_equivalence_iff, or_iff_left (fun hx => h.not_ge hx.1), eq_comm]

theorem divisibility_not_symmetric : ¬ Symmetric (fun a b : ℕ => a ∣ b) := by
  intro h
  exact (by decide : ¬ (2 : ℕ) ∣ 1) (h (by decide : (1 : ℕ) ∣ 2))

/-- Examples 12–13: labels 1 through 6 are represented by indices 0 through 5. -/
def threeBlockLabel (i : Fin 6) : Fin 3 :=
  if i.val < 3 then 0 else if i.val < 5 then 1 else 2

def threeBlockSetoid : Setoid (Fin 6) := Setoid.ker threeBlockLabel

theorem threeBlock_classes :
    equivalenceClass threeBlockSetoid 0 = {0, 1, 2} ∧
    equivalenceClass threeBlockSetoid 3 = {3, 4} ∧
    equivalenceClass threeBlockSetoid 5 = {5} := by
  have h₀ : ∀ x : Fin 6, threeBlockLabel 0 = threeBlockLabel x ↔ x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have h₃ : ∀ x : Fin 6, threeBlockLabel 3 = threeBlockLabel x ↔ x = 3 ∨ x = 4 := by decide
  have h₅ : ∀ x : Fin 6, threeBlockLabel 5 = threeBlockLabel x ↔ x = 5 := by decide
  exact ⟨Set.ext h₀, Set.ext h₃, Set.ext h₅⟩

end EquivalenceRelations

end Rosen.DiscreteMaths.Chapter09

end

section

namespace Rosen.DiscreteMaths.Chapter09

section PartialOrders

/-- The defining properties of a partial order, stated for a bare binary relation. -/
def IsPartialOrdering {α : Type*} (r : α → α → Prop) : Prop :=
  (∀ x, r x x) ∧ (∀ ⦃x y⦄, r x y → r y x → x = y) ∧
    (∀ ⦃x y z⦄, r x y → r y z → r x z)

theorem reverse_integer_order : IsPartialOrdering (fun a b : ℤ => b ≤ a) :=
  ⟨fun _ => le_rfl, by
    intro a b h₁ h₂
    exact le_antisymm h₂ h₁, by
    intro a b c h₁ h₂
    exact le_trans h₂ h₁⟩

theorem divisibility_partial_order : IsPartialOrdering (fun a b : ℕ => a ∣ b) :=
  ⟨fun _ => dvd_refl _, by
    intro a b h₁ h₂
    exact Nat.dvd_antisymm h₁ h₂, by
    intro a b c h₁ h₂
    exact dvd_trans h₁ h₂⟩

theorem inclusion_partial_order (α : Type*) : IsPartialOrdering (fun a b : Set α => a ⊆ b) :=
  ⟨fun _ => Set.Subset.rfl, by
    intro a b h₁ h₂
    exact h₁.antisymm h₂, by
    intro a b c h₁ h₂
    exact h₁.trans h₂⟩

theorem divisibility_comparability_examples :
    (3 ∣ (9 : ℕ) ∨ 9 ∣ 3) ∧ ¬ (5 ∣ (7 : ℕ) ∨ 7 ∣ 5) := by decide

theorem divisibility_not_total_on_positive :
    ¬ ∀ a b : ℕ, 0 < a → 0 < b → a ∣ b ∨ b ∣ a := by
  intro h
  exact (by decide : ¬ (5 ∣ (7 : ℕ) ∨ 7 ∣ 5)) (h 5 7 (by decide) (by decide))

theorem lexicographic_pair_examples :
    toLex ((3, 5) : ℕ × ℕ) < toLex (4, 8) ∧
    toLex ((3, 8) : ℕ × ℕ) < toLex (4, 5) ∧
    toLex ((4, 9) : ℕ × ℕ) < toLex (4, 11) := by decide

/-- Theorem 1: induction in a well-ordered set by taking the least counterexample. -/
theorem well_ordered_induction {α : Type*} [LinearOrder α]
    (hleast : ∀ A : Set α, A.Nonempty → ∃ m, IsLeast A m) (P : α → Prop)
    (hstep : ∀ x, (∀ y, y < x → P y) → P x) : ∀ x, P x := by
  classical
  by_contra! h
  obtain ⟨m, hm, hleast'⟩ := hleast {x | ¬ P x} h
  apply hm
  apply hstep
  intro y hy
  by_contra hny
  exact (not_le_of_gt hy) (hleast' hny)

variable {α : Type*} [PartialOrder α]

/-- The edges shown in a Hasse diagram are exactly the covers. -/
def hasseEdge (a b : α) : Prop := a < b ∧ ¬ ∃ c, a < c ∧ c < b

theorem hasse_edge_iff (a b : α) :
    hasseEdge a b ↔ a < b ∧ ∀ c, a < c → ¬ c < b := by
  simp [hasseEdge]

theorem greatest_is_maximal {s : Set α} {x : α} (h : IsGreatest s x) :
    Maximal (· ∈ s) x :=
  ⟨h.1, fun _ hy _ => h.2 hy⟩

theorem least_is_minimal {s : Set α} {x : α} (h : IsLeast s x) :
    Minimal (· ∈ s) x :=
  ⟨h.1, fun _ hy _ => h.2 hy⟩

theorem least_upper_bound_unique {s : Set α} {a b : α} (ha : IsLUB s a) (hb : IsLUB s b) :
    a = b :=
  le_antisymm (ha.2 hb.1) (hb.2 ha.1)

theorem greatest_lower_bound_unique {s : Set α} {a b : α}
    (ha : IsGLB s a) (hb : IsGLB s b) : a = b :=
  le_antisymm (hb.2 ha.1) (ha.2 hb.1)

theorem divisibility_gcd_is_glb_and_lcm_is_lub (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    0 < a.gcd b ∧ 0 < a.lcm b ∧
    (∀ d : ℕ, d ∣ a.gcd b ↔ d ∣ a ∧ d ∣ b) ∧
    (∀ d : ℕ, a.lcm b ∣ d ↔ a ∣ d ∧ b ∣ d) := by
  refine ⟨Nat.gcd_pos_of_pos_left _ ha, Nat.lcm_pos ha hb, ?_, ?_⟩
  · intro d
    exact ⟨fun h => ⟨h.trans (Nat.gcd_dvd_left _ _), h.trans (Nat.gcd_dvd_right _ _)⟩,
      fun h => Nat.dvd_gcd h.1 h.2⟩
  · intro d
    exact ⟨fun h => ⟨(Nat.dvd_lcm_left _ _).trans h, (Nat.dvd_lcm_right _ _).trans h⟩,
      fun h => Nat.lcm_dvd h.1 h.2⟩

omit [PartialOrder α] in
theorem powerset_lattice_pair (A B : Set α) :
    IsLUB ({A, B} : Set (Set α)) (A ∪ B) ∧
    IsGLB ({A, B} : Set (Set α)) (A ∩ B) := by
  constructor
  · refine ⟨?_, ?_⟩
    · intro C h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl
      · exact Set.subset_union_left
      · exact Set.subset_union_right
    · intro C h
      exact Set.union_subset (h (by simp)) (h (by simp))
  · refine ⟨?_, ?_⟩
    · intro C h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl
      · exact Set.inter_subset_left
      · exact Set.inter_subset_right
    · intro C h
      exact Set.subset_inter (h (by simp)) (h (by simp))

section TopologicalSorting

variable [DecidableEq α]

/-- Algorithm 1: choose a minimal element, remove it, and repeat on the remaining set.
The choice among several minimal elements is noncomputable. -/
noncomputable def topologicalSort (s : Finset α) : List α :=
  if h : s.Nonempty then
    let a := (s.exists_minimal h).choose
    a :: topologicalSort (s.erase a)
  else []
termination_by s.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (s.exists_minimal h).choose_spec.1

/-- The result lists the input exactly once, with no later element strictly below
an earlier element. This is a compatible total ordering of the input. -/
theorem topologicalSort_correct (s : Finset α) :
    (topologicalSort s).toFinset = s ∧ (topologicalSort s).Nodup ∧
      (topologicalSort s).Pairwise (fun x y => ¬ y < x) := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  rw [topologicalSort]
  split
  · rename_i hs
    let a := (s.exists_minimal hs).choose
    have ha : Minimal (· ∈ s) a := (s.exists_minimal hs).choose_spec
    have hsub : s.erase a ⊂ s := Finset.erase_ssubset ha.1
    obtain ⟨hset, hn, hp⟩ := ih _ hsub
    change (a :: topologicalSort (s.erase a)).toFinset = s ∧
      (a :: topologicalSort (s.erase a)).Nodup ∧
        (a :: topologicalSort (s.erase a)).Pairwise (fun x y => ¬ y < x)
    refine ⟨?_, List.nodup_cons.mpr ⟨?_, hn⟩, List.pairwise_cons.mpr ⟨?_, hp⟩⟩
    · rw [List.toFinset_cons, hset, Finset.insert_erase ha.1]
    · intro h
      have hm := List.mem_toFinset.mpr h
      rw [hset] at hm
      exact Finset.notMem_erase _ _ hm
    · intro y hy
      have hm := List.mem_toFinset.mpr hy
      rw [hset] at hm
      exact ha.not_lt (Finset.mem_of_mem_erase hm)
  · rename_i hs
    have h : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst s
    simp

end TopologicalSorting

end PartialOrders

end Rosen.DiscreteMaths.Chapter09

end

section

namespace Rosen.DiscreteMaths.Chapter09

/-- Example 26: the textbook's ordering lists exactly the input divisors,
with no repeated element and no strictly smaller divisor placed later. -/
theorem divisibility_ordering_example :
    ([1, 5, 2, 4, 20, 12] : List ℕ).toFinset = {1, 2, 4, 5, 12, 20} ∧
    ([1, 5, 2, 4, 20, 12] : List ℕ).Nodup ∧
    ([1, 5, 2, 4, 20, 12] : List ℕ).Pairwise (fun x y => ¬ (y ∣ x ∧ y ≠ x)) := by
  decide

end Rosen.DiscreteMaths.Chapter09

end
