import Mathlib.Combinatorics.SimpleGraph.Hall
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.IncMatrix
import Mathlib.Data.Fintype.Sigma
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Combinatorics.SimpleGraph.ConcreteColorings
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Rosen, Discrete Mathematics and Its Applications (8th edition)
## Chapter 10: Graphs

Graph models, degrees and matchings, adjacency matrices, connectivity,
Euler and Hamilton walks, shortest-path algorithms, planarity and coloring.
This module formalizes selected results and examples from Sections 10.1–10.8.
-/

section

open scoped BigOperators

namespace Rosen.DiscreteMaths.Chapter10

section GraphModels

/-- In the incidence model edges have their own identities. Thus equal endpoint
pairs are allowed for distinct edges, and equal source and target give a loop. -/
structure EdgeIncidence (V E : Type*) where
  source : E → V
  target : E → V

/-- The endpoints of a loop each contribute to the undirected degree. -/
def EdgeIncidence.outDegree {V E : Type*} [Fintype E] [DecidableEq V]
    (G : EdgeIncidence V E) (v : V) : ℕ :=
  (Finset.univ.filter fun e => G.source e = v).card

def EdgeIncidence.inDegree {V E : Type*} [Fintype E] [DecidableEq V]
    (G : EdgeIncidence V E) (v : V) : ℕ :=
  (Finset.univ.filter fun e => G.target e = v).card

def EdgeIncidence.undirectedDegree {V E : Type*} [Fintype E] [DecidableEq V]
    (G : EdgeIncidence V E) (v : V) : ℕ :=
  G.outDegree v + G.inDegree v

/-- Section 10.2, Theorem 3. Parallel edges and loops are counted. -/
theorem directed_degree_sums {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : EdgeIncidence V E) :
    (∑ v, G.inDegree v) = Fintype.card E ∧
      (∑ v, G.outDegree v) = Fintype.card E := by
  constructor
  · exact (Finset.card_eq_sum_card_fiberwise (f := G.target)
      (s := Finset.univ) (t := Finset.univ) (by simp)).symm
  · exact (Finset.card_eq_sum_card_fiberwise (f := G.source)
      (s := Finset.univ) (t := Finset.univ) (by simp)).symm

/-- Section 10.2, Theorem 1 in an incidence model that allows multiple edges and loops. -/
theorem incidence_handshaking {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : EdgeIncidence V E) :
    (∑ v, G.undirectedDegree v) = 2 * Fintype.card E := by
  simp only [EdgeIncidence.undirectedDegree, Finset.sum_add_distrib,
    (directed_degree_sums G).1, (directed_degree_sums G).2, two_mul]

section SimpleExamples

variable (V : Type*)

/-- The complete graph joins exactly the distinct vertices. -/
theorem complete_graph_adjacency (u v : V) :
    (⊤ : SimpleGraph V).Adj u v ↔ u ≠ v := Iff.rfl

/-- The complete bipartite graph joins a vertex on one side to every vertex
on the other side. -/
theorem complete_bipartite_cross_adjacency {L R : Type*} (l : L) (r : R) :
    (completeBipartiteGraph L R).Adj (Sum.inl l) (Sum.inr r) := by
  simp [completeBipartiteGraph]

end SimpleExamples

/-- The n-cube joins two bit strings that differ in exactly one coordinate. -/
def cubeGraph (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := ∃ i : Fin n, x i ≠ y i ∧ ∀ j ≠ i, x j = y j
  symm := by
    rintro x y ⟨i, hi, h⟩
    exact ⟨i, Ne.symm hi, fun j hj => (h j hj).symm⟩
  loopless := ⟨by
    rintro x ⟨i, hi, _⟩
    exact hi rfl⟩

end GraphModels

section Terminology

variable {V : Type*}

/-- The degree-sum identity in the simple graph representation. -/
theorem simple_graph_handshaking (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    (∑ v, G.degree v) = 2 * G.edgeFinset.card :=
  G.sum_degrees_eq_twice_card_edges

/-- Section 10.2, Theorem 2 for finite simple graphs. -/
theorem even_number_of_odd_degrees (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    Even (Finset.univ.filter fun v => Odd (G.degree v)).card :=
  G.even_card_odd_degree_vertices

/-- Section 10.2, Theorem 4. The bipartition covers isolated vertices as well. -/
theorem bipartite_iff_two_colorable (G : SimpleGraph V) :
    (∃ s t : Set V, s ∪ t = Set.univ ∧ G.IsBipartiteWith s t) ↔ G.Colorable 2 := by
  constructor
  · rintro ⟨s, t, _, h⟩
    exact h.isBipartite
  · intro h
    obtain ⟨s, t, hst⟩ := SimpleGraph.IsBipartite.exists_isBipartiteWith h
    refine ⟨s, sᶜ, Set.union_compl_self s, disjoint_compl_right, ?_⟩
    intro x y hxy
    rcases hst.mem_of_adj hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨hx, hst.disjoint.subset_compl_left hy⟩
    · exact Or.inr ⟨hst.disjoint.subset_compl_left hx, hy⟩

/-- Section 10.2, Theorem 5. For a bipartite graph, view the two sides as types,
and let `neighbors x` list precisely the neighbors of `x` on the other side.
A complete matching of the left side is an injective adjacent assignment. -/
theorem hall_complete_matching {L R : Type*} [DecidableEq R] (neighbors : L → Finset R) :
    (∃ f : L → R, Function.Injective f ∧ ∀ x, f x ∈ neighbors x) ↔
      ∀ S : Finset L, S.card ≤ (S.biUnion neighbors).card :=
  (Finset.all_card_le_biUnion_card_iff_exists_injective neighbors).symm

end Terminology

end Rosen.DiscreteMaths.Chapter10

end

section

open scoped Matrix BigOperators

namespace Rosen.DiscreteMaths.Chapter10

section Representations

variable {V W : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A one in the adjacency matrix means that the corresponding vertices are adjacent. -/
theorem adjacency_entry_eq_one_iff (u v : V) :
    G.adjMatrix ℕ u v = 1 ↔ G.Adj u v := by
  rw [SimpleGraph.adjMatrix_apply]
  split <;> simp_all

/-- The adjacency matrix of an undirected simple graph is symmetric. -/
theorem adjacency_matrix_symmetric : (G.adjMatrix ℕ).IsSymm :=
  G.isSymm_adjMatrix

/-- Relabeling by an isomorphism preserves all entries of the adjacency matrix. -/
theorem adjacency_entry_of_iso {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) (u v : V) :
    H.adjMatrix ℕ (e u) (e v) = G.adjMatrix ℕ u v := by
  simp only [SimpleGraph.adjMatrix_apply, e.map_rel_iff]

/-- The incidence matrix is indexed by unordered pairs, with zeros on pairs
that are not edges. Its columns on edges give the textbook incidence matrix. -/
theorem incidence_entry_eq_one_iff [DecidableEq V] (v : V) (e : Sym2 V) :
    G.incMatrix ℕ v e = 1 ↔ e ∈ G.incidenceSet v :=
  G.incMatrix_apply_eq_one_iff

end Representations

section Connectivity

variable {V W : Type*} (G : SimpleGraph V)

/-- Section 10.4, Theorem 1: connected vertices admit a simple path. -/
theorem connected_has_simple_path (h : G.Connected) (u v : V) :
    ∃ p : G.Walk u v, p.IsPath :=
  h.exists_isPath u v

/-- Reachability is exactly equality of connected components. -/
theorem component_eq_iff_reachable (u v : V) :
    G.connectedComponentMk u = G.connectedComponentMk v ↔ G.Reachable u v :=
  SimpleGraph.ConnectedComponent.eq

/-- A graph isomorphism preserves whether the graph is connected. -/
theorem connected_iff_of_iso {H : SimpleGraph W} (e : G ≃g H) :
    G.Connected ↔ H.Connected := e.connected_iff

/-- For a simple graph, the adjacency power counts walks of the specified length. -/
theorem adjacency_power_counts_simple_walks [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (r : ℕ) (u v : V) :
    (G.adjMatrix ℕ ^ r) u v = Fintype.card {p : G.Walk u v // p.length = r} :=
  G.adjMatrix_pow_apply_eq_card_walk r u v

end Connectivity

section WalkCounting

universe a b

variable {V : Type a} (E : V → V → Type b)

/-- A fixed-length walk in a graph with a type of edges for each ordered pair.
The chosen edge is retained, so loops and parallel edges are counted separately. -/
def edgeWalk : ℕ → V → V → Type (max a b)
  | 0, u, v => { _x : PUnit.{max a b + 1} // u = v }
  | r + 1, u, v => Σ w : V, E u w × edgeWalk r w v

variable [Fintype V] [DecidableEq V] [∀ u v, Fintype (E u v)]

instance edgeWalkFintype : ∀ r u v, Fintype (edgeWalk E r u v)
  | 0, u, v => by rw [edgeWalk]; infer_instance
  | r + 1, u, v => by
    rw [edgeWalk]
    letI (w : V) : Fintype (edgeWalk E r w v) := edgeWalkFintype r w v
    infer_instance

/-- The natural-valued adjacency matrix counts directed edges, including loops. -/
def edgeMultiplicityMatrix : Matrix V V ℕ :=
  fun u v => Fintype.card (E u v)

/-- Section 10.4, Theorem 2, including directed edges, loops, and multiple edges. -/
theorem adjacency_power_counts_multigraph_walks (r : ℕ) (u v : V) :
    (edgeMultiplicityMatrix E ^ r) u v = Fintype.card (edgeWalk E r u v) := by
  induction r generalizing u v with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases h : u = v <;> simp [edgeWalk, h]
  | succ r ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [edgeMultiplicityMatrix, ih]
    change _ = Fintype.card (Σ w : V, E u w × edgeWalk E r w v)
    simp [Fintype.card_sigma]

end WalkCounting

end Rosen.DiscreteMaths.Chapter10

end

section

namespace Rosen.DiscreteMaths.Chapter10

/-! ### §10.5 Euler and Hamilton paths -/

/-- An undirected multigraph with individually labeled edges and no loops. -/
structure EulerMultigraph (V E : Type*) where
  src : E → V
  dst : E → V
  loopless : ∀ e, src e ≠ dst e

namespace EulerMultigraph

variable {V E : Type*} (G : EulerMultigraph V E)

/-- The label `e` joins `u` and `v` in either orientation. -/
def Joins (e : E) (u v : V) : Prop :=
  (G.src e = u ∧ G.dst e = v) ∨ (G.dst e = u ∧ G.src e = v)

/-- The list records the successive edge labels in the walk. -/
inductive EdgeWalk : V → V → List E → Prop
  | nil (u : V) : EdgeWalk u u []
  | cons {u v w : V} {e : E} {es : List E} :
      G.Joins e u v → EdgeWalk v w es → EdgeWalk u w (e :: es)

/-- Any two vertices can be joined by a walk. -/
def Connected : Prop := ∀ u v, ∃ es, G.EdgeWalk u v es

/-- The labels used by an Euler trail are a permutation of all the labels. -/
def EulerTrail [Fintype E] (u v : V) : Prop :=
  ∃ es, G.EdgeWalk u v es ∧ es.Perm (Finset.univ : Finset E).toList

def HasEulerCircuit [Fintype E] : Prop := ∃ u, G.EulerTrail u u

def HasEulerPath [Fintype E] : Prop := ∃ u v, G.EulerTrail u v

section Degrees

variable [DecidableEq V] [Fintype E]

/-- Parallel edges contribute separately to degree. -/
def incident (x : V) (e : E) : Bool := decide (G.src e = x ∨ G.dst e = x)

noncomputable def degree (x : V) : ℕ := ((Finset.univ : Finset E).toList).countP (G.incident x)

omit [Fintype E] in
theorem edgeWalk_degree_parity {u v : V} {es : List E} (h : G.EdgeWalk u v es) (x : V) :
    (es.countP (G.incident x) + (if x = u then 1 else 0) +
      (if x = v then 1 else 0)) % 2 = 0 := by
  induction h with
  | nil u =>
      by_cases h : x = u <;> simp [h]
  | @cons u v w e es hEdge _ ih =>
      have huv : u ≠ v := by
        rcases hEdge with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · simpa [hs, ht] using G.loopless e
        · simpa [hs, ht, ne_comm] using G.loopless e
      have hIncident : G.incident x e = decide (x = u ∨ x = v) := by
        rcases hEdge with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · simp [incident, hs, ht, eq_comm]
        · simp [incident, hs, ht, eq_comm, or_comm]
      simp only [List.countP_cons, hIncident]
      by_cases hxu : x = u <;> by_cases hxv : x = v
      · exact (huv (hxu.symm.trans hxv)).elim
      · simp [hxu, huv] at ih ⊢
        omega
      · simp [hxv, Ne.symm huv] at ih ⊢
        omega
      · simp [hxu, hxv] at ih ⊢
        omega

theorem eulerTrail_degree_parity {u v : V} (h : G.EulerTrail u v) (x : V) :
    (G.degree x + (if x = u then 1 else 0) + (if x = v then 1 else 0)) % 2 = 0 := by
  obtain ⟨es, hWalk, hPerm⟩ := h
  unfold degree
  rw [← hPerm.countP_eq (G.incident x)]
  exact G.edgeWalk_degree_parity hWalk x

theorem eulerCircuit_even_degree (h : G.HasEulerCircuit) (x : V) : Even (G.degree x) := by
  obtain ⟨u, hu⟩ := h
  have hParity := G.eulerTrail_degree_parity hu x
  rw [Nat.even_iff]
  by_cases hx : x = u <;> simp [hx] at hParity ⊢ <;> omega

theorem openEulerTrail_odd_degree_iff {u v : V} (huv : u ≠ v) (h : G.EulerTrail u v)
    (x : V) : Odd (G.degree x) ↔ x = u ∨ x = v := by
  have hParity := G.eulerTrail_degree_parity h x
  by_cases hxu : x = u <;> by_cases hxv : x = v
  · exact (huv (hxu.symm.trans hxv)).elim
  · simp [hxu, huv, Nat.odd_iff] at hParity ⊢
    omega
  · simp [hxv, Ne.symm huv, Nat.odd_iff] at hParity ⊢
    omega
  · simp [hxu, hxv, Nat.odd_iff] at hParity ⊢
    omega

/-- The remaining implication of Theorem 1. -/
def EulerCircuitSufficiency [Fintype V] : Prop :=
  2 ≤ Fintype.card V → G.Connected → (∀ x, Even (G.degree x)) → G.HasEulerCircuit

theorem eulerCircuit_criterion [Fintype V] (h : G.EulerCircuitSufficiency)
    (hsize : 2 ≤ Fintype.card V) (hconn : G.Connected) :
    G.HasEulerCircuit ↔ ∀ x, Even (G.degree x) :=
  ⟨G.eulerCircuit_even_degree, h hsize hconn⟩

/-- The existence direction of Theorem 2, expressed by specifying the odd vertices. -/
def EulerPathSufficiency : Prop :=
  G.Connected → ∀ u v, u ≠ v → (∀ x, Odd (G.degree x) ↔ x = u ∨ x = v) →
    G.EulerTrail u v

theorem eulerPath_criterion (h : G.EulerPathSufficiency) (hconn : G.Connected) :
    (G.HasEulerPath ∧ ¬G.HasEulerCircuit) ↔
      ∃ u v, u ≠ v ∧ ∀ x, Odd (G.degree x) ↔ x = u ∨ x = v := by
  constructor
  · rintro ⟨⟨u, v, hTrail⟩, hNoCircuit⟩
    have huv : u ≠ v := by
      rintro rfl
      exact hNoCircuit ⟨u, hTrail⟩
    exact ⟨u, v, huv, G.openEulerTrail_odd_degree_iff huv hTrail⟩
  · rintro ⟨u, v, huv, hOdd⟩
    refine ⟨⟨u, v, h hconn u v huv hOdd⟩, ?_⟩
    intro hCircuit
    have hEven := G.eulerCircuit_even_degree hCircuit u
    have hOddU := (hOdd u).2 (Or.inl rfl)
    exact (Nat.not_even_iff_odd.mpr hOddU) hEven

end Degrees
end EulerMultigraph

section Hamilton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Theorem 3. The doubled-degree inequality expresses the bound `n / 2` without rounding. -/
def DiracStatement : Prop :=
  3 ≤ Fintype.card V → (∀ v, Fintype.card V ≤ 2 * G.degree v) → G.IsHamiltonian

/-- Theorem 4. Only distinct, nonadjacent vertices enter the degree-sum test. -/
def OreStatement : Prop :=
  3 ≤ Fintype.card V →
    (∀ u v, u ≠ v → ¬G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) →
    G.IsHamiltonian

theorem dirac_of_ore (hOre : OreStatement G) : DiracStatement G := by
  intro hsize hDegree
  apply hOre hsize
  intro u v _ _
  have hu := hDegree u
  have hv := hDegree v
  omega

omit [DecidableRel G.Adj] in
theorem hamiltonian_cycle_length {v : V} {p : G.Walk v v}
    (hp : p.IsHamiltonianCycle) : p.length = Fintype.card V :=
  hp.length_eq

end Hamilton

end Rosen.DiscreteMaths.Chapter10

end

section

namespace Rosen.DiscreteMaths.Chapter10

section ShortestPaths

/-- A walk with its length. Infinite weights encode missing edges. -/
inductive WeightedWalk {V : Type*} (w : V → V → WithTop ℕ) :
    V → V → ℕ → Prop
  | nil (v : V) : WeightedWalk w v v 0
  | snoc {s u v : V} {d e : ℕ} :
      WeightedWalk w s u d → w u v = (e : WithTop ℕ) → WeightedWalk w s v (d + e)

def IsShortestLength {V : Type*} (w : V → V → WithTop ℕ) (s t : V) (d : ℕ) : Prop :=
  WeightedWalk w s t d ∧ ∀ k, WeightedWalk w s t k → d ≤ k

/-- A label function whose increase across each edge is at most its weight
gives a lower bound on all walks from a zero-labeled source. -/
theorem shortest_path_lower_bound {V : Type*} {w : V → V → WithTop ℕ}
    (label : V → ℕ) {s t : V} {d : ℕ} (h₀ : label s = 0)
    (hstep : ∀ u v (e : ℕ), w u v = (e : WithTop ℕ) → label v ≤ label u + e)
    (hw : WeightedWalk w s t d) : label t ≤ d := by
  induction hw with
  | nil => simp [h₀]
  | @snoc u v d e _ he ih =>
    exact (hstep u v e he).trans (Nat.add_le_add_right ih e)

theorem shortest_path_of_labels {V : Type*} {w : V → V → WithTop ℕ}
    (label : V → ℕ) {s t : V} (h₀ : label s = 0)
    (hstep : ∀ u v (e : ℕ), w u v = (e : WithTop ℕ) → label v ≤ label u + e)
    (hw : WeightedWalk w s t (label t)) : IsShortestLength w s t (label t) :=
  ⟨hw, fun _ => shortest_path_lower_bound label h₀ hstep⟩

/-- Choose a least-labeled candidate, keeping the earlier one in a tie. -/
def leastLabelVertex {V : Type*} (label : V → WithTop ℕ) (first : V) (others : List V) : V :=
  others.foldl (fun u v => if label v < label u then v else u) first

/-- Dijkstra's relaxation applies only to vertices still unsettled. -/
def relaxUnsettled {V : Type*} [DecidableEq V] (w : V → V → WithTop ℕ)
    (label : V → WithTop ℕ) (u : V) (remaining : List V) (v : V) : WithTop ℕ :=
  if v ∈ remaining then min (label v) (label u + w u v) else label v

/-- Execute up to the given number of Dijkstra selections. -/
def dijkstraLoop {V : Type*} [DecidableEq V] (w : V → V → WithTop ℕ) :
    ℕ → List V → (V → WithTop ℕ) → V → WithTop ℕ
  | 0, _, label => label
  | _, [], label => label
  | fuel + 1, first :: others, label =>
    let u := leastLabelVertex label first others
    let remaining := (first :: others).erase u
    dijkstraLoop w fuel remaining (relaxUnsettled w label u remaining)

/-- Algorithm 1, continued to all vertices of the supplied enumeration. -/
def dijkstraDistances {V : Type*} [DecidableEq V] (w : V → V → WithTop ℕ)
    (vertices : List V) (source : V) : V → WithTop ℕ :=
  dijkstraLoop w vertices.length vertices (fun v => if v = source then 0 else ⊤)

/-- Every finite label describes a walk already discovered by the algorithm. -/
def LabelsRealized {V : Type*} (w : V → V → WithTop ℕ) (source : V)
    (label : V → WithTop ℕ) : Prop :=
  ∀ v (d : ℕ), label v = (d : WithTop ℕ) → WeightedWalk w source v d

theorem relaxUnsettled_realized {V : Type*} [DecidableEq V] (w : V → V → WithTop ℕ)
    (s u : V) (label : V → WithTop ℕ) (remaining : List V)
    (h : LabelsRealized w s label) : LabelsRealized w s (relaxUnsettled w label u remaining) := by
  intro v d hv
  by_cases hm : v ∈ remaining
  · rw [relaxUnsettled, if_pos hm] at hv
    by_cases hle : label v ≤ label u + w u v
    · exact h v d ((min_eq_left hle).symm.trans hv)
    · rw [min_eq_right (le_of_not_ge hle)] at hv
      cases hu : label u using WithTop.recTopCoe with
      | top => simp [hu] at hv
      | coe a =>
        cases he : w u v using WithTop.recTopCoe with
        | top => simp [he] at hv
        | coe b =>
          have hsum : a + b = d := by apply WithTop.coe_injective; simpa only [hu, he, WithTop.coe_add] using hv
          exact hsum ▸ WeightedWalk.snoc (h u a hu) he
  · rw [relaxUnsettled, if_neg hm] at hv
    exact h v d hv

theorem dijkstraLoop_realized {V : Type*} [DecidableEq V] (w : V → V → WithTop ℕ)
    (s : V) (fuel : ℕ) (vertices : List V) (label : V → WithTop ℕ)
    (h : LabelsRealized w s label) : LabelsRealized w s (dijkstraLoop w fuel vertices label) := by
  induction fuel generalizing vertices label with
  | zero => exact h
  | succ fuel ih =>
    cases vertices with
    | nil => exact h
    | cons first others =>
      rw [dijkstraLoop]
      exact ih _ _ (relaxUnsettled_realized _ _ _ _ _ h)

/-- Every finite output distance is witnessed by an actual walk. -/
theorem dijkstraDistances_realized {V : Type*} [DecidableEq V] (w : V → V → WithTop ℕ)
    (vertices : List V) (source : V) : LabelsRealized w source (dijkstraDistances w vertices source) := by
  apply dijkstraLoop_realized
  intro v d hv
  by_cases he : v = source
  · subst v
    have hd : d = 0 := by simpa using hv.symm
    subst d
    exact .nil source
  · simp [he] at hv

/-- Figure 4 uses the vertex order a, b, c, d, e, z. -/
def textbookWeight (u v : Fin 6) : WithTop ℕ :=
  let i := min u.val v.val
  let j := max u.val v.val
  match i, j with
  | 0, 1 => 4
  | 0, 2 => 2
  | 1, 2 => 1
  | 1, 3 => 5
  | 2, 3 => 8
  | 2, 4 => 10
  | 3, 4 => 2
  | 3, 5 => 6
  | 4, 5 => 3
  | _, _ => ⊤

theorem dijkstra_textbook_example :
    dijkstraDistances textbookWeight [0, 1, 2, 3, 4, 5] 0 5 = 13 := by decide

-- The labels certify the minimum independently of the algorithm trace.
private def textbookLabels : Fin 6 → ℕ := ![0, 3, 2, 8, 10, 13]

private theorem textbookLabels_feasible (u v : Fin 6) (e : ℕ)
    (he : textbookWeight u v = (e : WithTop ℕ)) :
    textbookLabels v ≤ textbookLabels u + e := by
  have h : ∀ i j : Fin 6, (textbookLabels j : WithTop ℕ) ≤
      (textbookLabels i : WithTop ℕ) + textbookWeight i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have huv := h u v
  rw [he] at huv
  exact_mod_cast huv

theorem textbook_shortest_length : IsShortestLength textbookWeight 0 5 13 := by
  change IsShortestLength textbookWeight 0 5 (textbookLabels 5)
  refine shortest_path_of_labels textbookLabels rfl textbookLabels_feasible ?_
  exact .snoc (.snoc (.snoc (.snoc (.snoc (.nil 0)
    (show textbookWeight 0 2 = (2 : WithTop ℕ) by decide))
    (show textbookWeight 2 1 = (1 : WithTop ℕ) by decide))
    (show textbookWeight 1 3 = (5 : WithTop ℕ) by decide))
    (show textbookWeight 3 4 = (2 : WithTop ℕ) by decide))
    (show textbookWeight 4 5 = (3 : WithTop ℕ) by decide)

/-- Floyd's update allows one more intermediate vertex. Diagonal zero
represents the empty walk. -/
def floydDistances {V : Type*} [DecidableEq V] (w : V → V → WithTop ℕ) (vertices : List V) :
    V → V → WithTop ℕ :=
  vertices.foldl
    (fun label k i j => min (label i j) (label i k + label k j))
    (fun i j => if i = j then 0 else w i j)

theorem floyd_textbook_example :
    floydDistances textbookWeight [0, 1, 2, 3, 4, 5] 0 5 = 13 := by decide

/-- With at most n selections and at most three scans of n entries' worth of
comparisons/additions per selection, the dense implementation has a quadratic budget. -/
theorem dijkstra_scan_budget (n : ℕ) :
    (∑ _i ∈ Finset.range n, 3 * n) = 3 * n ^ 2 := by
  simp [pow_two]
  ring

end ShortestPaths

end Rosen.DiscreteMaths.Chapter10

end

section

namespace Rosen.DiscreteMaths.Chapter10

universe u v

/-- Choose one orientation per undirected edge by ordering the endpoints. -/
def OrderedEdge {V : Type u} [LinearOrder V] (G : SimpleGraph V) :=
  { e : V × V // e.1 < e.2 ∧ G.Adj e.1 e.2 }

abbrev RosenPlane := ℝ × ℝ
abbrev RosenInterval := Set.Icc (0 : ℝ) 1

private def arcStart : RosenInterval := ⟨0, le_rfl, zero_le_one⟩
private def arcEnd : RosenInterval := ⟨1, zero_le_one, le_rfl⟩

/-- Vertices have distinct positions. Each edge is an arc avoiding all other vertices,
and distinct arcs can intersect only at a common endpoint. -/
structure PlaneDrawing {V : Type u} [LinearOrder V] (G : SimpleGraph V) where
  position : V ↪ RosenPlane
  arc : OrderedEdge G → RosenInterval → RosenPlane
  arcContinuous : ∀ e, Continuous (arc e)
  arcInjective : ∀ e, Function.Injective (arc e)
  startsAt : ∀ e, arc e arcStart = position e.val.1
  endsAt : ∀ e, arc e arcEnd = position e.val.2
  vertexOnArc : ∀ e w, position w ∈ Set.range (arc e) →
    w = e.val.1 ∨ w = e.val.2
  arcIntersection : ∀ e f, e ≠ f → ∀ p ∈ Set.range (arc e), p ∈ Set.range (arc f) →
    ∃ w, p = position w ∧ (w = e.val.1 ∨ w = e.val.2) ∧ (w = f.val.1 ∨ w = f.val.2)

def PlaneDrawable {V : Type u} [LinearOrder V] (G : SimpleGraph V) : Prop :=
  Nonempty (PlaneDrawing G)

def drawingImage {V : Type u} [LinearOrder V] {G : SimpleGraph V}
    (D : PlaneDrawing G) : Set RosenPlane :=
  Set.range D.position ∪ ⋃ e, Set.range (D.arc e)

/-- Includes the unbounded connected component, which is also a region. -/
def DrawingRegions {V : Type u} [LinearOrder V] {G : SimpleGraph V} (D : PlaneDrawing G) :=
  ConnectedComponents ↥((drawingImage D)ᶜ)

/-- Statement of Euler's planar formula. The geometric theorem is left as a proposition. -/
def EulerPlanarFormulaStatement {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) : Prop :=
  G.Connected → ∀ D : PlaneDrawing G, Finite (DrawingRegions D) ∧
    Nat.card G.edgeSet + 2 = Fintype.card V + Nat.card (DrawingRegions D)

/-- The arithmetic in Corollary 1, given Euler's formula and the face-degree bound. -/
theorem planar_edge_bound_of_face_count {vertices edges regions : ℕ}
    (euler : edges + 2 = vertices + regions) (faceBound : 3 * regions ≤ 2 * edges) :
    edges ≤ 3 * vertices - 6 := by omega

/-- The arithmetic in Corollary 3, given Euler's formula and the stronger face-degree bound. -/
theorem triangle_free_edge_bound_of_face_count {vertices edges regions : ℕ}
    (euler : edges + 2 = vertices + regions) (faceBound : 4 * regions ≤ 2 * edges) :
    edges ≤ 2 * vertices - 4 := by omega

/-- Branch vertices and internally disjoint paths model a subdivision of one graph in another. -/
structure SubdivisionIn {W : Type u} {V : Type v} [LinearOrder W]
    (H : SimpleGraph W) (G : SimpleGraph V) where
  branch : W ↪ V
  path : ∀ e : OrderedEdge H, G.Walk (branch e.val.1) (branch e.val.2)
  simplePath : ∀ e, (path e).IsPath
  branchOnPath : ∀ e w, branch w ∈ (path e).support → w = e.val.1 ∨ w = e.val.2
  pathIntersection : ∀ e f, e ≠ f → ∀ x ∈ (path e).support, x ∈ (path f).support →
    ∃ w, x = branch w ∧ (w = e.val.1 ∨ w = e.val.2) ∧ (w = f.val.1 ∨ w = f.val.2)

/-- The complete bipartite graph with two parts of size three, relabeled on `Fin 6`. -/
def rosenK33 : SimpleGraph (Fin 6) :=
  (completeBipartiteGraph (Fin 3) (Fin 3)).comap (finSumFinEquiv (m := 3) (n := 3)).symm

/-- Statement of Kuratowski's theorem, expressed through subdivisions. -/
def KuratowskiStatement {V : Type u} [Finite V] [LinearOrder V] (G : SimpleGraph V) : Prop :=
  ¬ PlaneDrawable G ↔
    Nonempty (SubdivisionIn (⊤ : SimpleGraph (Fin 5)) G) ∨
    Nonempty (SubdivisionIn rosenK33 G)

/-- Statement of the four-color theorem for finite graphs drawn in the plane. -/
def FourColorStatement {V : Type u} [Finite V] [LinearOrder V] (G : SimpleGraph V) : Prop :=
  PlaneDrawable G → G.Colorable 4

theorem rosen_chromatic_complete {V : Type u} [Fintype V] :
    (⊤ : SimpleGraph V).chromaticNumber = Fintype.card V :=
  SimpleGraph.chromaticNumber_top

theorem rosen_chromatic_complete_bipartite {V : Type u} {W : Type v} [Nonempty V] [Nonempty W] :
    (completeBipartiteGraph V W).chromaticNumber = 2 :=
  SimpleGraph.CompleteBipartiteGraph.chromaticNumber

theorem rosen_chromatic_le_two_iff_bipartite {V : Type u} (G : SimpleGraph V) :
    G.chromaticNumber ≤ 2 ↔ G.IsBipartite :=
  SimpleGraph.chromaticNumber_le_two_iff_isBipartite

theorem rosen_chromatic_even_cycle (n : ℕ) (hn : 3 ≤ n) (heven : Even n) :
    (SimpleGraph.cycleGraph n).chromaticNumber = 2 :=
  SimpleGraph.chromaticNumber_cycleGraph_of_even n (by omega) heven

theorem rosen_chromatic_odd_cycle (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    (SimpleGraph.cycleGraph n).chromaticNumber = 3 :=
  SimpleGraph.chromaticNumber_cycleGraph_of_odd n (by omega) hodd

end Rosen.DiscreteMaths.Chapter10

end
