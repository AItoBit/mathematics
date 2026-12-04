import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Rosen, Discrete Mathematics and Its Applications, Chapter 11 — Trees

Graph-theoretic trees are nonempty connected acyclic simple graphs.
The rooted data structures below encode trees inductively and retain child order.
-/

namespace Rosen.DiscreteMaths.Chapter11

open scoped BigOperators

universe u
variable {V : Type u}

section Introduction

/-- §11.1, Theorem 1. The nonempty hypothesis excludes the vacuous empty graph. -/
theorem tree_iff_unique_simple_path [Nonempty V] (G : SimpleGraph V) :
    G.IsTree ↔ ∀ v w : V, ∃! p : G.Walk v w, p.IsPath := by
  rw [SimpleGraph.isTree_iff_existsUnique_path]
  exact ⟨And.right, fun h => ⟨inferInstance, h⟩⟩

/-- §11.1, Theorem 2. -/
theorem tree_edge_count [Finite V] (G : SimpleGraph V) (h : G.IsTree) :
    Nat.card G.edgeSet = Nat.card V - 1 := by
  have hc := (SimpleGraph.isTree_iff_connected_and_card.mp h).2
  omega

/-- A rooted tree with either zero or exactly `m` children at each vertex.
Take `m > 0` when interpreting branches as internal vertices. -/
inductive FullTree (m : ℕ) where
  | leaf : FullTree m
  | branch (children : Fin m → FullTree m) : FullTree m

namespace FullTree

variable {m : ℕ}

def vertices : FullTree m → ℕ
  | .leaf => 1
  | .branch children => 1 + ∑ i, (children i).vertices

def internal : FullTree m → ℕ
  | .leaf => 0
  | .branch children => 1 + ∑ i, (children i).internal

def leaves : FullTree m → ℕ
  | .leaf => 1
  | .branch children => ∑ i, (children i).leaves

/-- §11.1, Theorem 3. -/
theorem vertices_eq (t : FullTree m) : t.vertices = m * t.internal + 1 := by
  induction t with
  | leaf => simp [vertices, internal]
  | branch children ih =>
    simp only [vertices, internal, ih, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Nat.mul_add, Nat.add_comm, Nat.add_left_comm]

theorem vertices_eq_internal_add_leaves (t : FullTree m) :
    t.vertices = t.internal + t.leaves := by
  induction t with
  | leaf => rfl
  | branch children ih =>
    simp only [vertices, internal, leaves, ih, Finset.sum_add_distrib, Nat.add_assoc]

/-- §11.1, Theorem 4(ii), in a form without truncated subtraction. -/
theorem leaves_add_internal (t : FullTree m) :
    t.leaves + t.internal = m * t.internal + 1 := by
  rw [Nat.add_comm, ← vertices_eq_internal_add_leaves, vertices_eq]

/-- §11.1, Theorem 4(ii), using the positive arity of a full tree. -/
theorem leaves_eq (hm : 0 < m) (t : FullTree m) :
    t.leaves = (m - 1) * t.internal + 1 := by
  have ha : m - 1 + 1 = m := by omega
  have h := t.leaves_add_internal
  have hmul := congrArg (fun k : ℕ => k * t.internal) ha
  simp only [Nat.add_mul, one_mul] at hmul
  omega

/-- The number of internal vertices determined by the number of vertices. -/
theorem internal_eq_of_vertices (hm : 0 < m) (t : FullTree m) :
    t.internal = (t.vertices - 1) / m := by
  rw [vertices_eq, Nat.add_sub_cancel, Nat.mul_comm, Nat.mul_div_cancel _ hm]

/-- For arity greater than one the leaves determine the internal count. -/
theorem internal_eq_of_leaves (hm : 1 < m) (t : FullTree m) :
    t.internal = (t.leaves - 1) / (m - 1) := by
  have hsub : 0 < m - 1 := by omega
  rw [leaves_eq (by omega), Nat.add_sub_cancel, Nat.mul_comm, Nat.mul_div_cancel _ hsub]

/-- §11.1, Example 9. A full 4-ary tree with 100 leaves has 133 vertices. -/
theorem chain_letter_example (t : FullTree 4) (h : t.leaves = 100) :
    t.internal = 33 ∧ t.vertices = 133 := by
  have hi : t.internal = 33 := by
    rw [internal_eq_of_leaves (by decide), h]
  exact ⟨hi, by rw [vertices_eq, hi]⟩

end FullTree

/-- An at-most-`m`-ary tree of height at most `h`. The branch cardinality
is explicit, so the encoding also covers nonfull trees. -/
inductive BoundedTree (m : ℕ) : ℕ → Type where
  | leaf {h : ℕ} : BoundedTree m h
  | branch {h k : ℕ} (positive : 0 < k) (bound : k ≤ m) (children : Fin k → BoundedTree m h) :
      BoundedTree m (h + 1)

namespace BoundedTree

variable {m h : ℕ}

def leaves : {h : ℕ} → BoundedTree m h → ℕ
  | _, .leaf => 1
  | _, .branch _ _ children => ∑ i, (children i).leaves

/-- §11.1, Theorem 5. Height counts edges and the arity bound is positive. -/
theorem leaves_le (hm : 0 < m) (t : BoundedTree m h) : t.leaves ≤ m ^ h := by
  induction t with
  | leaf => exact Nat.one_le_pow _ _ hm
  | @branch h k _ bound children ih =>
    calc
      _ ≤ ∑ _ : Fin k, m ^ h := Finset.sum_le_sum fun i _ => ih i
      _ = k * m ^ h := by simp
      _ ≤ m * m ^ h := Nat.mul_le_mul_right _ bound
      _ = m ^ (h + 1) := by rw [pow_succ, Nat.mul_comm]

end BoundedTree
end Introduction

section ApplicationsAndTraversal

/-- Ordered binary trees, used for search and traversal (§§11.2–11.3). -/
inductive BinaryTree (α : Type u) where
  | empty : BinaryTree α
  | node (left : BinaryTree α) (value : α) (right : BinaryTree α) : BinaryTree α

namespace BinaryTree

variable {α : Type u}

def size : BinaryTree α → ℕ
  | .empty => 0
  | .node l _ r => l.size + r.size + 1

def preorder : BinaryTree α → List α
  | .empty => []
  | .node l x r => x :: (l.preorder ++ r.preorder)

def inorder : BinaryTree α → List α
  | .empty => []
  | .node l x r => l.inorder ++ x :: r.inorder

def postorder : BinaryTree α → List α
  | .empty => []
  | .node l x r => l.postorder ++ r.postorder ++ [x]

theorem preorder_length (t : BinaryTree α) : t.preorder.length = t.size := by
  induction t <;> simp_all [preorder, size]

theorem inorder_length (t : BinaryTree α) : t.inorder.length = t.size := by
  induction t <;> simp_all [inorder, size, Nat.add_comm, Nat.add_left_comm]

theorem postorder_length (t : BinaryTree α) : t.postorder.length = t.size := by
  induction t <;> simp_all [postorder, size, Nat.add_assoc]

variable [LinearOrder α]

def IsSearchTree : BinaryTree α → Prop
  | .empty => True
  | .node l x r =>
    l.IsSearchTree ∧ r.IsSearchTree ∧
      (∀ y ∈ l.inorder, y < x) ∧ (∀ y ∈ r.inorder, x < y)

def search (key : α) : BinaryTree α → Bool
  | .empty => false
  | .node l x r =>
    if key < x then l.search key else if x < key then r.search key else true

def insert (key : α) : BinaryTree α → BinaryTree α
  | .empty => .node .empty key .empty
  | .node l x r =>
    if key < x then .node (l.insert key) x r
    else if x < key then .node l x (r.insert key)
    else .node l x r

theorem search_correct (key : α) (t : BinaryTree α) (h : t.IsSearchTree) :
    t.search key = true ↔ key ∈ t.inorder := by
  induction t with
  | empty => simp [search, inorder]
  | node l x r il ir =>
    obtain ⟨hl, hr, hleft, hright⟩ := h
    simp only [inorder, List.mem_append, List.mem_cons, search]
    rcases lt_trichotomy key x with hlt | heq | hgt
    · have hn : key ∉ r.inorder := fun hm => (not_lt_of_ge hlt.le) (hright key hm)
      simp [hlt, il hl, hn, ne_of_lt hlt]
    · subst x
      simp
    · have hn : key ∉ l.inorder := fun hm => (not_lt_of_ge hgt.le) (hleft key hm)
      simp [hgt, not_lt_of_ge hgt.le, ir hr, hn, ne_of_gt hgt]

theorem mem_inorder_insert (t : BinaryTree α) (key y : α) :
    y ∈ (t.insert key).inorder ↔ y = key ∨ y ∈ t.inorder := by
  induction t with
  | empty => simp [insert, inorder]
  | node l x r il ir =>
    rcases lt_trichotomy key x with hlt | heq | hgt
    · simp only [insert, if_pos hlt, inorder, List.mem_append, List.mem_cons, il]
      tauto
    · subst x
      simp only [insert, lt_irrefl, if_false, inorder, List.mem_append, List.mem_cons]
      tauto
    · simp only [insert, if_neg (not_lt_of_ge hgt.le), if_pos hgt, inorder,
        List.mem_append, List.mem_cons, ir]
      tauto

theorem insert_preserves_search_tree (t : BinaryTree α) (key : α)
    (h : t.IsSearchTree) : (t.insert key).IsSearchTree := by
  induction t with
  | empty => simp [insert, IsSearchTree, inorder]
  | node l x r il ir =>
    obtain ⟨hl, hr, hleft, hright⟩ := h
    rcases lt_trichotomy key x with hlt | heq | hgt
    · simp only [insert, if_pos hlt, IsSearchTree]
      refine ⟨il hl, hr, ?_, hright⟩
      intro y hy
      rcases (mem_inorder_insert l key y).mp hy with rfl | hy
      · exact hlt
      · exact hleft y hy
    · subst x
      simpa only [insert, lt_irrefl, if_false] using
        (show (.node l key r : BinaryTree α).IsSearchTree from ⟨hl, hr, hleft, hright⟩)
    · simp only [insert, if_neg (not_lt_of_ge hgt.le), if_pos hgt, IsSearchTree]
      refine ⟨hl, ir hr, hleft, ?_⟩
      intro y hy
      rcases (mem_inorder_insert r key y).mp hy with rfl | hy
      · exact hgt
      · exact hright y hy

end BinaryTree

/-- A decision tree of comparison outcomes. Each leaf represents one result. -/
inductive DecisionTree where
  | outcome : DecisionTree
  | compare (no yes : DecisionTree) : DecisionTree

namespace DecisionTree

def leaves : DecisionTree → ℕ
  | .outcome => 1
  | .compare l r => l.leaves + r.leaves

def height : DecisionTree → ℕ
  | .outcome => 0
  | .compare l r => max l.height r.height + 1

theorem leaves_le (t : DecisionTree) : t.leaves ≤ 2 ^ t.height := by
  induction t with
  | outcome => decide
  | compare l r hl hr =>
    simp only [leaves, height, pow_succ]
    have h₁ : l.leaves ≤ 2 ^ max l.height r.height :=
      hl.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have h₂ : r.leaves ≤ 2 ^ max l.height r.height :=
      hr.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    omega

/-- §11.2, Theorem 1. If each of the `n!` input orders has its own leaf,
the worst-case number of comparisons is at least the ceiling of log base two. -/
theorem comparison_sort_lower_bound (t : DecisionTree) (n : ℕ)
    (distinguishesOrders : n.factorial ≤ t.leaves) :
    Nat.clog 2 n.factorial ≤ t.height := by
  exact (Nat.clog_le_iff_le_pow (by decide)).mpr (distinguishesOrders.trans t.leaves_le)

end DecisionTree

end ApplicationsAndTraversal

section SpanningTrees

/-- §11.4, Theorem 1. Graphs on the same vertex type have the same vertex set. -/
theorem connected_iff_spanning_tree (G : SimpleGraph V) :
    G.Connected ↔ ∃ T ≤ G, T.IsTree := by
  refine ⟨SimpleGraph.Connected.exists_isTree_le, ?_⟩
  rintro ⟨T, hTG, hT⟩
  exact hT.isConnected.mono hTG

noncomputable def treeWeight (T : SimpleGraph V) [Finite V] (weight : Sym2 V → ℕ) : ℕ := by
  classical
  letI := Fintype.ofFinite T.edgeSet
  exact ∑ e ∈ T.edgeFinset, weight e

/-- §11.5. The cost is summed once for each undirected edge. -/
def IsMinimumSpanningTree [Finite V] (G T : SimpleGraph V) (weight : Sym2 V → ℕ) : Prop :=
  T ≤ G ∧ T.IsTree ∧
    ∀ S ≤ G, S.IsTree → treeWeight T weight ≤ treeWeight S weight

theorem exists_minimum_spanning_tree [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (weight : Sym2 V → ℕ) :
    ∃ T, IsMinimumSpanningTree G T weight := by
  classical
  let candidates := Finset.univ.filter (fun T : SimpleGraph V => T ≤ G ∧ T.IsTree)
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have hne : candidates.Nonempty := ⟨T, by simp [candidates, hTG, hT]⟩
  obtain ⟨best, hbest, hmin⟩ :=
    Finset.exists_min_image candidates (fun T => treeWeight T weight) hne
  have hb : best ≤ G ∧ best.IsTree := by simpa [candidates] using hbest
  exact ⟨best, hb.1, hb.2, fun S hSG hS => hmin S (by simp [candidates, hSG, hS])⟩

end SpanningTrees

section OrderedTraversal

mutual
  /-- §11.3 uses ordered rooted trees of arbitrary arity. -/
  inductive OrderedTree (α : Type u) where
    | node (label : α) (children : OrderedForest α) : OrderedTree α

  inductive OrderedForest (α : Type u) where
    | nil : OrderedForest α
    | cons (first : OrderedTree α) (rest : OrderedForest α) : OrderedForest α
end

variable {α : Type u}

mutual
  def OrderedTree.preorder : OrderedTree α → List α
    | .node x children => x :: children.preorder

  def OrderedForest.preorder : OrderedForest α → List α
    | .nil => []
    | .cons t rest => t.preorder ++ rest.preorder
end

mutual
  def OrderedTree.inorder : OrderedTree α → List α
    | .node x .nil => [x]
    | .node x (.cons first rest) => first.inorder ++ x :: rest.inorder

  def OrderedForest.inorder : OrderedForest α → List α
    | .nil => []
    | .cons t rest => t.inorder ++ rest.inorder
end

mutual
  def OrderedTree.postorder : OrderedTree α → List α
    | .node x children => children.postorder ++ [x]

  def OrderedForest.postorder : OrderedForest α → List α
    | .nil => []
    | .cons t rest => t.postorder ++ rest.postorder
end

end OrderedTraversal

private def insertByWeight {α : Type u} (weight : α → ℕ) (x : α) :
    List α → List α
  | [] => [x]
  | y :: rest =>
    if weight x ≤ weight y then x :: y :: rest else y :: insertByWeight weight x rest

private def sortByWeight {α : Type u} (weight : α → ℕ) (xs : List α) : List α :=
  xs.foldr (insertByWeight weight) []

section Huffman

inductive CodeTree (α : Type u) where
  | symbol (label : α) : CodeTree α
  | fork (left right : CodeTree α) : CodeTree α

def CodeTree.table {α : Type u} : CodeTree α → List (α × List Bool)
  | .symbol x => [(x, [])]
  | .fork l r =>
    (l.table.map fun (x, code) => (x, false :: code)) ++
    (r.table.map fun (x, code) => (x, true :: code))

/-- Distinct leaves give distinct codewords, and neither is a prefix of the other. -/
theorem CodeTree.table_prefix_free {α : Type u} (t : CodeTree α)
    {a b : α × List Bool} (ha : a ∈ t.table) (hb : b ∈ t.table)
    {suffix : List Bool} (h : a.2 ++ suffix = b.2) : a = b := by
  induction t generalizing a b with
  | symbol x =>
    simp [table] at ha hb
    exact ha.trans hb.symm
  | fork l r il ir =>
    simp only [table, List.mem_append, List.mem_map] at ha hb
    rcases ha with ⟨⟨x, p⟩, hp, rfl⟩ | ⟨⟨x, p⟩, hp, rfl⟩ <;>
      rcases hb with ⟨⟨y, q⟩, hq, rfl⟩ | ⟨⟨y, q⟩, hq, rfl⟩
    · exact congrArg (fun (z, code) => (z, false :: code))
        (il hp hq (by simpa using h))
    · simp at h
    · simp at h
    · exact congrArg (fun (z, code) => (z, true :: code))
        (ir hp hq (by simpa using h))

private def huffmanLoop {α : Type u} : ℕ → List (ℕ × CodeTree α) →
    Option (CodeTree α)
  | _, [] => none
  | _, [(_, t)] => some t
  | 0, _ => none
  | fuel + 1, first :: second :: rest =>
    match sortByWeight Prod.fst (first :: second :: rest) with
    | (light, r) :: (heavy, l) :: others =>
      huffmanLoop fuel ((heavy + light, .fork l r) :: others)
    | _ => none

/-- §11.2, Algorithm 2. The heavier of the two selected trees receives bit zero. -/
def huffman {α : Type u} (frequencies : List (α × ℕ)) : Option (CodeTree α) :=
  huffmanLoop frequencies.length (frequencies.map fun (x, w) => (w, .symbol x))

/-- §11.2, Example 5. Frequencies are scaled by 100, so the expected
number of bits is 245/100. -/
theorem huffman_example_weighted_length :
    let weights := [('A', 8), ('B', 10), ('C', 12), ('D', 15), ('E', 20), ('F', 35)]
    ((huffman weights).map fun t =>
      (t.table.map fun (x, code) =>
        ((weights.lookup x).getD 0) * code.length).sum) = some 245 := by decide

end Huffman

section Games

/-- Binary games with known integer terminal payoffs for the first player. -/
inductive GameTree where
  | terminal (payoff : ℤ) : GameTree
  | move (left right : GameTree) : GameTree

def GameTree.value : Bool → GameTree → ℤ
  | _, .terminal p => p
  | turn, .move l r =>
    if turn then max (l.value false) (r.value false)
    else min (l.value true) (r.value true)

/-- The first player can force a payoff of at least the given threshold. -/
def GameTree.CanGuarantee (threshold : ℤ) : Bool → GameTree → Prop
  | _, .terminal p => threshold ≤ p
  | turn, .move l r =>
    if turn then l.CanGuarantee threshold false ∨ r.CanGuarantee threshold false
    else l.CanGuarantee threshold true ∧ r.CanGuarantee threshold true

/-- The second player can force a payoff no larger than the given threshold. -/
def GameTree.CanCap (threshold : ℤ) : Bool → GameTree → Prop
  | _, .terminal p => p ≤ threshold
  | turn, .move l r =>
    if turn then l.CanCap threshold false ∧ r.CanCap threshold false
    else l.CanCap threshold true ∨ r.CanCap threshold true

/-- §11.2, Theorem 3, for binary games. The two guarantees characterize minimax. -/
theorem GameTree.minimax (t : GameTree) (turn : Bool) (threshold : ℤ) :
    (t.CanGuarantee threshold turn ↔ threshold ≤ t.value turn) ∧
      (t.CanCap threshold turn ↔ t.value turn ≤ threshold) := by
  induction t generalizing turn with
  | terminal => simp [GameTree.CanGuarantee, GameTree.CanCap, GameTree.value]
  | move l r il ir =>
    cases turn <;> simp [GameTree.CanGuarantee, GameTree.CanCap, GameTree.value,
      (il false).1, (il false).2, (il true).1, (il true).2,
      (ir false).1, (ir false).2, (ir true).1, (ir true).2]

end Games

section GraphSearch

variable {α : Type u} [DecidableEq α]

/-- Each pending entry stores a vertex and the vertex from which it was reached.
The root has no parent. Entries for already visited vertices are discarded. -/
private def searchLoop (breadthFirst : Bool) (adjacent : α → List α) :
    ℕ → List (Option α × α) → List α → List (α × α)
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | fuel + 1, (parent, v) :: pending, visited =>
    if v ∈ visited then searchLoop breadthFirst adjacent fuel pending visited
    else
      let next := (adjacent v).map fun w => (some v, w)
      let pending' := if breadthFirst then pending ++ next else next ++ pending
      let edges := searchLoop breadthFirst adjacent fuel pending' (v :: visited)
      match parent with
      | none => edges
      | some p => (p, v) :: edges

/-- §11.4. The caller supplies all vertices, including the root and every
listed neighbor. One iteration per possible queued entry suffices. -/
def searchTree (breadthFirst : Bool) (vertices : List α)
    (adjacent : α → List α) (root : α) : List (α × α) :=
  searchLoop breadthFirst adjacent
    (1 + (vertices.map fun v => (adjacent v).length).sum) [(none, root)] []

def depthFirstTree := @searchTree α _ false

def breadthFirstTree := @searchTree α _ true

private def triangleNeighbors (v : Fin 3) : List (Fin 3) :=
  if v = 0 then [1, 2] else if v = 1 then [0, 2] else [0, 1]

theorem depth_first_triangle :
    depthFirstTree [0, 1, 2] triangleNeighbors 0 = [(0, 1), (1, 2)] := by decide

theorem breadth_first_triangle :
    breadthFirstTree [0, 1, 2] triangleNeighbors 0 = [(0, 1), (0, 2)] := by decide

end GraphSearch

section WeightedAlgorithms

/-- The input lists each undirected edge once, with two distinct endpoints. -/
structure WeightedEdge (α : Type u) where
  source : α
  target : α
  weight : ℕ
  deriving DecidableEq, Repr

variable {α : Type u} [DecidableEq α]

private def byWeight (edges : List (WeightedEdge α)) : List (WeightedEdge α) :=
  sortByWeight WeightedEdge.weight edges

private def primLoop (edges : List (WeightedEdge α)) :
    ℕ → List α → List (WeightedEdge α)
  | 0, _ => []
  | fuel + 1, visited =>
    match edges.find? (fun e => visited.contains e.source != visited.contains e.target) with
    | none => []
    | some e => e :: primLoop edges fuel (e.source :: e.target :: visited)

/-- §11.5, Algorithm 1. Start with a globally lightest edge, and then
choose the first edge in weight order with exactly one endpoint in the tree.
The vertex list enumerates the vertices of the input graph without repetitions. -/
def prim (vertices : List α) (edges : List (WeightedEdge α)) : List (WeightedEdge α) :=
  match byWeight edges with
  | [] => []
  | first :: rest =>
    first :: primLoop rest (vertices.length - 2) [first.source, first.target]

/-- §11.5, Algorithm 2. Component labels implement the cycle test. -/
def kruskal (edges : List (WeightedEdge α)) : List (WeightedEdge α) :=
  let step (state : (α → α) × List (WeightedEdge α)) (e : WeightedEdge α) :=
    let (component, selected) := state
    let a := component e.source
    let b := component e.target
    if a = b then state
    else (fun v => if component v = b then a else component v, e :: selected)
  ((byWeight edges).foldl step (id, [])).2.reverse

private def weightedTriangle : List (WeightedEdge (Fin 3)) :=
  [⟨0, 2, 5⟩, ⟨0, 1, 2⟩, ⟨1, 2, 3⟩]

theorem prim_triangle : prim [0, 1, 2] weightedTriangle = [⟨0, 1, 2⟩, ⟨1, 2, 3⟩] := by
  decide

theorem kruskal_triangle : kruskal weightedTriangle = [⟨0, 1, 2⟩, ⟨1, 2, 3⟩] := by
  decide

end WeightedAlgorithms

end Rosen.DiscreteMaths.Chapter11
