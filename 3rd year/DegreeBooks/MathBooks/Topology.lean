-- Adapted and extended proofs from AItoBit/mathematics, third year, general topology.
-- Source revision 18864285e68a6fa27bd9a294659cf79518f14324 (Apache-2.0).
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Sequences

open Filter Function Set TopologicalSpace Topology

namespace MathBooks.Topology

/-!
# General Topology

How much of a space can we recover from the answers to local questions? A test
for closure asks whether a set meets each neighborhood of one point. A test
for compactness asks whether a whole family of conditions can be satisfied
at once. The bridge between them is the choice of which sets count as open.

Reading routes. For a first course, read Chapters 1 to 4, then study the
product theorem in Chapter 5. For an analysis seminar, follow Chapters 2,
4, 7 and 8, looking for the exact places where a sequence suffices. For a
course on covers, compare the finite choices in Chapter 3, the countable
choices in Chapter 4 and the locally finite choices in Chapter 6.

Conventions. A set of points of X is a predicate on X. A point of a subspace A
is a point of X together with evidence of membership in A. The empty set is
compact. Connected sets must be nonempty. We use classical logic and choice,
including the maximal principle that a partially ordered set in which each
chain has an upper bound has a maximal element. Lean's short proofs sometimes
invoke general library results. The accompanying arguments explain the
mathematical steps, including the hypotheses that make those calls work.
-/

/-!
## 1. Sets, witnesses and diagonal arguments

For sets A and B, inclusion means that every member of A belongs to B.
Equality amounts to both inclusions. Membership in an intersection requires
both conditions, membership in a union requires at least one, and membership
in a complement denies the original condition. For an indexed union a witness
is an index. For an indexed intersection every index has to work.

Lemma. The complement of a union is the intersection of the complements,
even for an empty family.

Proof. A point fails to belong to the union exactly when there is no index
at which it belongs. This says that for every index it belongs to the
complement. With no indices both descriptions include every point.
-/

theorem complementOfUnion {X ι : Type*} (A : ι → Set X) :
    (⋃ i, A i)ᶜ = ⋂ i, (A i)ᶜ := by
  ext x
  simp

/-!
For a function f from X to Y, the inverse image of B consists of points x
such that f(x) belongs to B. The image of A consists of values f(x) with
x in A. Its membership test therefore asks for a witness in X. The range
consists of all values taken by f.

Lemma. Taking the image of the inverse image of B recovers exactly the part
of B in the range.

Proof. A witness on the left gives both membership in B and a preimage.
Conversely take a witness for range membership. Its value lies in B, so the
same witness belongs to the inverse image.
-/

theorem reachablePart {X Y : Type*} (f : X → Y) (B : Set Y) :
    f '' (f ⁻¹' B) = B ∩ range f := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, mem_range_self x⟩
  · rintro ⟨hy, x, rfl⟩
    exact ⟨x, hy, rfl⟩

/-!
Example. A constant function on the two truth values with value false
loses the entire singleton containing true in this round trip.

Proof. A preimage would have to send some input to true. Both inputs go
to false. The inverse image is empty, hence so is its image.
-/

theorem missedSingleton :
    let f : Bool → Bool := fun _ ↦ false
    f '' (f ⁻¹' {true}) = ∅ := by
  ext x
  simp

/-!
Theorem. A function is injective, meaning equal outputs force equal inputs,
exactly when taking the inverse image of the image recovers every subset
of its domain.

Proof. If x lands in the image of A, choose a point a in A with f(a) = f(x).
Injectivity forces x = a. The reverse inclusion always holds by using the
point itself. Conversely test the identity on the singleton containing y.
Every x with f(x) = f(y) must belong to this singleton, giving x = y.
-/

theorem recoverInputs {X Y : Type*} (f : X → Y) :
    Injective f ↔ ∀ A : Set X, f ⁻¹' (f '' A) = A := by
  constructor
  · intro hf A
    ext x
    constructor
    · rintro ⟨a, ha, he⟩
      exact hf he ▸ ha
    · exact fun hx ↦ ⟨x, hx, rfl⟩
  · intro h x y he
    have hx : x ∈ f ⁻¹' (f '' {y}) := ⟨y, mem_singleton y, he.symm⟩
    rw [h] at hx
    exact hx

/-!
Exercise. An equivalence relation is reflexive, symmetric and transitive.
Its class at a consists of all x related to a. Prove that any two classes
are equal or disjoint.

Hint. If c lies in both classes, traverse the relation from a to c and then
back to b.

Solution. If a and b are related, compose that relation or its reverse with
each class membership to obtain both inclusions. If they are unrelated,
a shared point c would make them related by the route in the hint. There
can be no shared point.
-/

theorem classesPartition {X : Type*} {r : X → X → Prop}
    (hr : Equivalence r) (a b : X) :
    {x | r a x} = {x | r b x} ∨ Disjoint {x | r a x} {x | r b x} := by
  by_cases hab : r a b
  · left
    ext x
    exact ⟨fun hx ↦ hr.trans (hr.symm hab) hx, fun hx ↦ hr.trans hab hx⟩
  · right
    exact Set.disjoint_left.mpr fun _ ha hb ↦ hab (hr.trans ha (hr.symm hb))

/-!
Workshop. A surjection reaches every point of its target. Can a function
from X onto the set of all subsets of X exist, even when X is infinite?

Hint. Think of one row per x in a table whose entry in column y records
whether y belongs to the subset listed in row x. Reverse the diagonal.

Solution. Given any proposed list F, form D by including x exactly when
x is absent from F(x). If F hits D at d, then d belongs to D exactly when
it does not. Either membership decision gives a contradiction. No such
list is onto, and in particular no sequence lists all subsets of the
natural numbers.

Scope. These are arguments about arbitrary sets and functions. We count
the natural numbers starting at zero. Countable means admitting an
injection into the natural numbers, allowing finite and empty sets.
-/

theorem diagonalObstruction {X : Type*} (F : X → Set X) : ¬ Surjective F := by
  intro onto
  obtain ⟨d, hd⟩ := onto {x | x ∉ F x}
  have flip : d ∈ F d ↔ d ∉ F d := by
    conv => lhs; rw [hd]
    rfl
  have hn : d ∉ F d := fun h ↦ flip.mp h h
  exact hn (flip.mpr hn)

/-!
## 2. Open sets, closure and continuity

A topology on X specifies open subsets including the empty set and X,
closed under arbitrary unions and finite intersections. Complements of
opens are closed. A neighborhood of x contains an open set containing x.
A basis is a family of open sets from which every open set can be made
by taking unions.

Lemma. A set U is open exactly when each of its points lies in a basic
set contained in U.

Proof. In a union of basic sets, any point comes with a choice of one
member containing it. In reverse, take the union of all basic sets
contained in U. It lies inside U and the proposed test puts every point
of U in this union. Openness follows from the union rule.
-/

theorem localBasisTest {X : Type*} [TopologicalSpace X] {B : Set (Set X)}
    (hb : IsTopologicalBasis B) (U : Set X) :
    IsOpen U ↔ ∀ x ∈ U, ∃ V ∈ B, x ∈ V ∧ V ⊆ U :=
  hb.isOpen_iff

/-!
The closure of A is the intersection of all closed sets containing A.
It is closed since complements turn intersections into unions.

Theorem. A point belongs to the closure of A exactly when every basic
open neighborhood of that point meets A.

Proof. An open neighborhood disjoint from A has closed complement
containing A and missing the point. Conversely a point outside the
closure has the open complement of the closure as a neighborhood
disjoint from A. This proves the test with all open neighborhoods.
For the smaller test, choose a basic neighborhood inside any proposed
open one by the previous lemma. A witness of intersection for the
smaller neighborhood works for the larger.
-/

theorem closureByBasis {X : Type*} [TopologicalSpace X] {B : Set (Set X)}
    (hb : IsTopologicalBasis B) (A : Set X) (x : X) :
    x ∈ closure A ↔ ∀ U ∈ B, x ∈ U → (U ∩ A).Nonempty := by
  rw [mem_closure_iff]
  refine ⟨fun h U hU hx ↦ h U (hb.isOpen hU) hx, ?_⟩
  intro h U ho hx
  obtain ⟨V, hV, hxV, hVU⟩ := (localBasisTest hb U).mp ho x hx
  obtain ⟨a, ha, haA⟩ := h V hV hxV
  exact ⟨a, hVU ha, haA⟩

/-!
Example. In a discrete space every subset is open. The closure operation
fixes every set.

Proof. The complement of a given set is open, so the set itself is closed.
It already occurs among its closed supersets. Their intersection contains
the set and cannot go beyond it.
-/

theorem discreteClosure {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    (A : Set X) : closure A = A :=
  (isClosed_discrete A).closure_eq

/-!
A function is continuous when inverse images of open sets are open.
Inverse images commute with complements, so one may equivalently test
closed sets.

Theorem. Continuity is equivalent to sending the closure of each A into
the closure of its image.

Proof. Under continuity the inverse image of the closure of the image is
a closed set containing A. It therefore contains the closure of A.
Conversely, let F be closed and take A to be its inverse image. The image
of A lies in F, and so does its closure. By the proposed condition the
closure of A maps into F. Thus A contains its own closure and is closed.
-/

theorem closureContinuity {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Continuous f ↔ ∀ A, f '' closure A ⊆ closure (f '' A) :=
  continuous_iff_image_closure_subset_closure_image

/-!
Exercise. Suppose a continuous map carries A into a closed set F. Show
that the same conclusion holds on the closure of A.

Hint. Pull F back before taking a closure.

Solution. The inverse image is closed by continuity. The assumption says
it contains A. The least closed superset of A lies inside this inverse
image, so each point of the closure maps into F.
-/

theorem closedConstraint {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {A : Set X} {F : Set Y} (hf : Continuous f) (hF : IsClosed F)
    (h : MapsTo f A F) : MapsTo f (closure A) F :=
  closure_minimal (show A ⊆ f ⁻¹' F from h) (hF.preimage hf)

/-!
Workshop. The subspace topology on A consists of intersections of A
with ambient opens. Continuity on A means continuity for this restricted
domain. Suppose closed sets A and B cover X. Show that a function
continuous on each is continuous on X.

Hint. Track the inverse image of one closed set through both pieces.

Solution. On each piece this inverse image is closed in the subspace,
hence the intersection of that piece with an ambient closed set. Since
each piece is itself closed, each of the two intersections is closed in
X. Their union is closed and equals the full inverse image by the cover.
Agreement on the overlap is automatic because we started with one function.

Scope. Closure and continuity here require no metric or separation
hypothesis. The pasting argument uses two closed pieces, so the union
of the inverse images is finite.
-/

theorem pasteClosedPieces {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hcov : A ∪ B = univ) {f : X → Y} (ha : ContinuousOn f A)
    (hb : ContinuousOn f B) : Continuous f := by
  rw [← continuousOn_univ, ← hcov]
  exact ha.union_of_isClosed hb hA hB


/-!
## 3. Connected sets and compact sets

A separation divides a set into two disjoint nonempty relatively open
pieces. A preconnected set has no separation. Connected means preconnected
and nonempty. For instance, a singleton is connected because both pieces
of a proposed separation would have to contain its only point.

Example. The singleton at any point is connected, in any topology.

Proof. The sole point witnesses nonemptiness. The preceding argument
rules out a separation.
-/

theorem onePointConnected {X : Type*} [TopologicalSpace X] (x : X) :
    IsConnected ({x} : Set X) :=
  isConnected_singleton

/-!
Theorem. The union of a nonempty family of connected sets sharing a point
is connected.

Proof. The shared point belongs to the union since there is some index.
If the union were separated, label the side containing this point first.
Each member meets that side. Meeting the other side would separate the
member by restriction. Every member therefore lies on the first side,
leaving the second empty.
-/

section Connected

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem connectedStar {ι : Type*} [Nonempty ι]
    {A : ι → Set X} {x : X} (hx : ∀ i, x ∈ A i) (hA : ∀ i, IsConnected (A i)) :
    IsConnected (⋃ i, A i) := by
  refine ⟨⟨x, mem_iUnion.mpr ⟨Classical.choice inferInstance, hx _⟩⟩, ?_⟩
  exact isPreconnected_iUnion ⟨x, mem_iInter.mpr hx⟩ (fun i ↦ (hA i).isPreconnected)

/-!
Lemma. Any set between a connected set A and its closure is connected.

Proof. The intermediate set B contains a point of A. Both sides of a
separation of B would meet A. Indeed each side contains a point of
the closure and is the intersection of B with an ambient open neighborhood
of that point. The closure test supplies a member of A there. Restricting
the separation to A now contradicts its connectedness.
-/

theorem fillBoundary {A B : Set X} (hA : IsConnected A)
    (hAB : A ⊆ B) (hBA : B ⊆ closure A) : IsConnected B :=
  ⟨hA.nonempty.mono hAB, hA.isPreconnected.subset_closure hAB hBA⟩

/-!
Theorem. A continuous image of a connected set is connected.

Proof. An image point is obtained from any point of the original set.
A separation of the image would pull back to disjoint relatively open
pieces covering the original set. Each piece would be nonempty since
each image point has a preimage. This contradicts connectedness.
-/

theorem connectedImage {A : Set X} {f : X → Y}
    (hA : IsConnected A) (hf : ContinuousOn f A) : IsConnected (f '' A) :=
  hA.image f hf

/-!
A cover of K is a family whose union contains K. Compactness means that
every open cover has a finite subcover, with the original sets retained.
Hausdorff means that any two distinct points have disjoint open
neighborhoods.

Lemma. In a Hausdorff space a compact set is closed.

Proof. Fix a point outside the compact set. For each member of the set
choose disjoint neighborhoods of the member and the fixed point. Finitely
many of the first neighborhoods cover the set. Intersect the corresponding
second neighborhoods. This open neighborhood of the fixed point misses
the set. The complement is thus open, even when the subcover is empty.
-/

theorem compactClosed [T2Space X] {K : Set X} (hK : IsCompact K) :
    IsClosed K :=
  hK.isClosed

/-!
Exercise. Prove that a continuous image of a compact set is compact and
deduce that it is closed whenever the target is Hausdorff.

Hint. Draw the cover on the target but choose the finite list on the source.

Solution. Pull the cover back by the restriction of the map to the compact
set. Each preimage is relatively open, so it is cut out by an ambient open
set. Choose finitely many of the latter covering the compact set. Every
image point has a preimage covered by one of these choices. Its value lies
in the corresponding original open set. Apply the previous lemma in the
target for the second conclusion.
-/

theorem compactImage {K : Set X} {f : X → Y}
    (hK : IsCompact K) (hf : ContinuousOn f K) : IsCompact (f '' K) :=
  hK.image_of_continuousOn hf

theorem closedImage [T2Space Y] {K : Set X} {f : X → Y}
    (hk : IsCompact K) (hf : ContinuousOn f K) : IsClosed (f '' K) :=
  compactClosed (compactImage hk hf)

/-!
Workshop. In the product topology, open rectangles form a basis. Suppose
an open set W contains the vertical slice over x with compact fiber K.
Prove the tube lemma. There is one open neighborhood U of x with the
entire rectangle U times K in W.

Hint. The neighborhoods of x may first depend on the point in K. Use
compactness to reduce the number of dependencies.

Solution. For every y in K fit an open rectangle about (x,y) in W.
Finitely many of its second factors suffice to cover K. Intersect the
corresponding first factors to obtain U. Given a pair in U times K,
select a retained second factor containing its second coordinate.
Its first coordinate lies in every retained first factor, so the pair
lies in the selected rectangle. If K is empty take U to be the whole space.

Scope. Compactness here does not presume Hausdorff separation. The
closedness conclusions state that extra assumption precisely where used.
-/

theorem openTube {K : Set Y} {W : Set (X × Y)} {x : X}
    (hK : IsCompact K) (hW : IsOpen W) (ht : {x} ×ˢ K ⊆ W) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ×ˢ K ⊆ W := by
  obtain ⟨U, V, hU, _, hx, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hW ht
  exact ⟨U, hU, hx (mem_singleton x), (prod_mono_right hV).trans hUV⟩

end Connected

/-!
## 4. Countability and separation

A space is first countable if each point has a countable neighborhood
basis. This means every neighborhood contains one from the list. A space
is second countable if it has one countable basis of opens for the whole
space. A sequence converges to x if every neighborhood of x contains all
terms beyond some index. Lean writes this with the filter of tails atTop
and the neighborhood filter 𝓝 x.

Lemma. Second countability implies first countability.

Proof. Keep just the members of a countable basis that contain the
given point. Every neighborhood contains an open neighborhood, which
in turn contains such a member by the local basis test.
-/

section Countability

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem pointwiseBasis [SecondCountableTopology X] :
    FirstCountableTopology X :=
  inferInstance

/-!
Theorem. In a first countable space a point is in the closure of A
exactly when a sequence in A converges to that point.

Proof. List a neighborhood basis at the point, repeating entries if
necessary. There is at least one entry because the whole space is a
neighborhood. For the nth term choose a point of A in the intersection
of the first n + 1 neighborhoods. The intersection is a neighborhood so
the closure test applies. Every fixed basic neighborhood contains a
tail. Conversely each open neighborhood of a limit meets the sequence,
which supplies a point in A.
-/

theorem sequentialClosure [FirstCountableTopology X] {A : Set X} {x : X} :
    x ∈ closure A ↔ ∃ u : ℕ → X, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 x) :=
  mem_closure_iff_seq_limit

/-!
Example. A sequence in a Hausdorff space cannot converge to two
distinct points.

Proof. Disjoint neighborhoods of the proposed distinct limits must
both contain a tail. Any index beyond both thresholds would give a
point in their empty intersection.
-/

theorem oneLimit [T2Space X] {u : ℕ → X} {x y : X}
    (hx : Tendsto u atTop (𝓝 x)) (hy : Tendsto u atTop (𝓝 y)) : x = y :=
  tendsto_nhds_unique hx hy

/-!
A subset is dense when its closure is the whole space. Equivalently it
meets every nonempty open set, by the neighborhood test.

Theorem. Every second countable space contains a countable dense subset.

Proof. Choose one point from each nonempty basic open set. The collection
of choices is countable as an image of part of the basis. Every nonempty
open contains a nonempty basic set and hence one chosen point. If the
space is empty the family of choices is empty too.
-/

theorem countableSample [SecondCountableTopology X] :
    ∃ D : Set X, D.Countable ∧ Dense D :=
  exists_countable_dense X

/-!
Exercise. Extract a countable subcover from any open cover of a second
countable space. This conclusion is the Lindelöf property.

Hint. Count the basic sets that fit inside some cover member.

Solution. For each such basic set retain one cover index whose member
contains it. The set of retained indices is countable. Given a point,
first take an original cover member containing it, then a smaller basic
set around it. The retained index for this basic set still covers the
point, even if it differs from the original index.
-/

theorem countableSubcover [SecondCountableTopology X] {ι : Type*}
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ) :
    ∃ J : Set ι, J.Countable ∧ ⋃ i ∈ J, U i = univ := by
  rw [← hc]
  exact isOpen_iUnion_countable U hU

/-!
A T₁ space has closed singletons. A regular space separates a point
from any closed set missing it by disjoint open neighborhoods. We use
T₃ for regular with T₁, and T₄ for T₁ with disjoint open neighborhoods
for every disjoint pair of closed sets.

Lemma. In a T₃ space an open neighborhood U of x contains the closure
of a smaller open neighborhood of x.

Proof. Separate x from the complement of U. The neighborhood V of x
lies in the closed complement of the other neighborhood. That closed
complement contains the closure of V and lies inside U.
-/

theorem shrinkAtPoint [T3Space X] {x : X} {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U := by
  obtain ⟨V, hV, hxV, hVU⟩ :=
    (isTopologicalBasis_opens (α := X)).exists_closure_subset (hU.mem_nhds hx)
  exact ⟨V, hV, hxV, hVU⟩

/-!
Workshop. In a T₄ space, let U be open and let A be a closed subset
of U. Find an open set containing A whose closure still lies inside U.

Hint. Replace the point by the entire closed subset before separating.

Solution. The subset and the complement of U are disjoint closed sets.
Choose disjoint open neighborhoods V and W of them respectively. The
closure of V lies in the closed complement of W, hence inside U.
The neighborhood V contains the entire prescribed subset.

Scope. Sequence tests use first countability only in constructing a
sequence from a closure point. The two shrinking lemmas impose no
countability assumptions.
-/

theorem shrinkClosedSet [T4Space X] {A U : Set X} (hA : IsClosed A)
    (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧ closure V ⊆ U :=
  normal_exists_closure_subset hA hU hAU

end Countability

/-!
## 5. Compactness in arbitrary products

A point of a product chooses one point in each factor. A basic open set
specifies open conditions on finitely many coordinates, leaving all the
others free. Such sets are finite intersections of inverse images of opens
under coordinate projections.

Lemma. A map into the product is continuous exactly when each coordinate
map is continuous.

Proof. Projections are continuous because their inverse images of opens
are basic open cylinders. Composing with a continuous map proves necessity.
For sufficiency pull back a basic set. The result is a finite intersection
of opens by the coordinate hypotheses. Pullback commutes with arbitrary
unions, so this also handles all opens.
-/

section Products

variable {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]

theorem coordinateTest {T : Type*} [TopologicalSpace T] (f : T → (∀ i, Z i)) :
    Continuous f ↔ ∀ i, Continuous (fun x ↦ f x i) :=
  continuous_pi_iff

/-!
A proper filter is a family containing the whole space, excluding the empty
set, closed under finite intersections and passage to larger sets. An
ultrafilter is a maximal proper filter. For any set it contains that set
or its complement. Indeed, if the set met every member one could adjoin
it and all supersets of the resulting finite intersections. Maximality
then puts it in the filter. Otherwise the complement contains a member.

Lemma. If a set meets every member of an ultrafilter then it belongs to
the ultrafilter.

Proof. If the complement belonged, a point where the set meets its
complement would satisfy contradictory membership conditions. The
ultrafilter alternative leaves only the set itself.
-/

theorem ultrafilterTest {X : Type*} (u : Ultrafilter X) (A : Set X)
    (h : ∀ B ∈ u, (A ∩ B).Nonempty) : A ∈ u := by
  rcases u.mem_or_compl_mem A with ha | hn
  · exact ha
  · obtain ⟨x, hx, hxc⟩ := h _ hn
    exact (hxc hx).elim

/-!
A filter converges to a point if it contains every neighborhood of that
point. Compactness is equivalent to convergence of every ultrafilter.
In a compact space, if no point were a limit we could choose one open
neighborhood at each point absent from the filter. Finitely many cover.
Their complements would belong to the filter with empty intersection.
Conversely an open cover with no finite subcover gives a family of
complements whose finite intersections are nonempty. The supersets of
those intersections form a proper filter. Extend it to a maximal one by
the maximal principle, since the union of a nonempty chain of extending
filters is again such a filter. A limit would belong to some cover
member, forcing that member and its complement into the filter.

Theorem. An arbitrary product of compact spaces is compact.

Proof. Project an ultrafilter to each factor by accepting a subset
precisely when its inverse image belongs to the original ultrafilter.
Inverse images preserve complements and intersections, so these too are
ultrafilters. Choose a limit in each compact factor. The resulting point
is a limit in the product because every basic neighborhood imposes just
finitely many coordinate conditions. Their inverse images belong to the
original filter, and so does their finite intersection. Apply the
ultrafilter criterion. If the product is empty there is no proper filter
on it and the same criterion applies vacuously.
-/

theorem compactProduct [∀ i, CompactSpace (Z i)] : CompactSpace (∀ i, Z i) := by
  classical
  refine isCompact_univ_iff.mp (isCompact_iff_ultrafilter_le_nhds'.mpr ?_)
  intro u hu0
  have hcoord (i : ι) : ∃ x : Z i, Tendsto (Function.eval i) u (𝓝 x) := by
    obtain ⟨x, _, hx⟩ := isCompact_univ.ultrafilter_le_nhds' (u.map (Function.eval i)) (by simpa using hu0)
    exact ⟨x, hx⟩
  choose x hx using hcoord
  exact ⟨x, mem_univ _, tendsto_pi_nhds.mpr hx⟩

/-!
Example. In a product of compact spaces, the set of points satisfying
a prescribed closed condition in every coordinate is compact.

Proof. For each coordinate the corresponding inverse image is closed
by continuity of the projection. Intersecting these closed sets gives the
desired subset. A closed subset of a compact space is compact because
one may add its open complement to any open cover, extract finitely
many members and discard that complement.
-/

theorem closedCoordinates [∀ i, CompactSpace (Z i)]
    (F : ∀ i, Set (Z i)) (hc : ∀ i, IsClosed (F i)) :
    IsCompact (⋂ i, (Function.eval i : (∀ j, Z j) → Z i) ⁻¹' F i) := by
  let _ : CompactSpace (∀ i, Z i) := compactProduct
  exact (isClosed_iInter fun i ↦ (hc i).preimage (continuous_apply i)).isCompact

/-!
Exercise. Suppose a family of closed constraints on this compact product
can be satisfied simultaneously for each finite subfamily. Prove the
existence of a point satisfying all constraints.

Hint. Pass to the open sets on which individual constraints fail.

Solution. If no point satisfies all constraints, these open sets cover
the product. A finite subcover would rule out a simultaneous solution
even for the corresponding finite subfamily, a contradiction. Including
the empty subfamily in the test protects against an empty product space.
-/

theorem simultaneousConstraints [∀ i, CompactSpace (Z i)]
    {A : Set (Set (∀ i, Z i))} (hc : ∀ s ∈ A, IsClosed s)
    (hA : ∀ B ⊆ A, B.Finite → (⋂₀ B).Nonempty) : (⋂₀ A).Nonempty := by
  let _ : CompactSpace (∀ i, Z i) := compactProduct
  exact CompactSpace.nonempty_sInter hc hA

end Products

/-!
Workshop. A compactification puts a space inside a compact Hausdorff
space as a dense subspace. Show that any continuous extension to such
a space with Hausdorff target is unique. In fact dense range of the
original map into the larger domain suffices.

Hint. Study the set of points where two extensions agree.

Solution. Where the values differ, disjoint target neighborhoods pull
back to neighborhoods whose intersection still gives different values.
Hence the agreement set is closed. It contains the dense range, so it
contains its closure, which is the entire larger domain.

Scope. Compactness of products uses the product topology and choice.
Uniqueness of an extension does not imply existence.
-/

theorem uniqueContinuation {X Y W : Type*} [TopologicalSpace Y]
    [TopologicalSpace W] [T2Space W] {j : X → Y} (hd : DenseRange j)
    {f g : Y → W} (hf : Continuous f) (hg : Continuous g) (h : f ∘ j = g ∘ j) :
    f = g := by
  apply hf.ext_on hd hg
  rintro _ ⟨x, rfl⟩
  exact congrFun h x


/-!
## 6. Metrization and locally finite covers

A metric assigns a nonnegative real distance to each pair of points,
symmetric in the pair, zero exactly on the diagonal, and bounded above
by the sum of the distances through any third point. A ball consists of
points at distance strictly below a specified positive radius from its
center. A space is metrizable if some metric has the open balls as a basis.

Lemma. In a T₄ space, disjoint closed sets A and B can be distinguished
by a continuous function with values between zero and one, taking value
zero on A and one on B.

Proof. Take the complement of B as the open set at level one and use
closed-set shrinking to fit an open set at level zero around A with
closure inside it. Insert a set at the midpoint of each successive pair
of levels by shrinking around the closure of the lower set inside the
upper. This gives opens at every dyadic level from zero to one. The
closure at a lower level lies in the open at every higher level.

At each point take the infimum of levels whose open contains it, with
value one for an empty list. This gives the prescribed endpoint values.
For a threshold strictly above zero and at most one, the strict sublevel
set is the union of opens at lower levels. For a threshold at least zero
and below one, the strict superlevel set is the union of complements
of closures at higher levels. Indeed a point above the threshold has
two dyadic levels strictly between the threshold and its value. It is
outside the upper open and thus outside the lower closure. Conversely
being outside a closure excludes membership at every lower level.
The remaining rays pull back to the empty or whole space. These tests
give continuity.
-/

section Covers

variable {X : Type*} [TopologicalSpace X]

theorem separateByFunction [T4Space X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) :
    ∃ f : C(X, ℝ), EqOn f 0 A ∧ EqOn f 1 B ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 :=
  exists_continuous_zero_one_of_isClosed hA hB hd

/-!
Theorem. A second countable T₃ space is metrizable.

Proof. First it is T₄. For two disjoint closed sets A and B cover A
by open sets with closures missing B, using pointwise shrinking. Retain
a countable list by adjoining the complement of A to the cover of A
and applying the countable subcover result. Do the same for B.
If either set is empty the separation is immediate. Otherwise repeat
terms as needed to form sequences. From each open in either list delete
the closures in the other list through the same index. The resulting
unions still cover A and B respectively and are disjoint, since the
later member of any pair avoids the earlier one.

List all pairs of basic opens U,V with closure of U inside V. For each
pair choose a continuous function as above, zero on the closure of U
and one outside V. Number these functions by distinct natural numbers.
Use as distance the supremum of their absolute differences weighted
by two to the power minus the index, including zero among the candidates.
The triangle inequality holds coordinate by coordinate. For any point
and any open neighborhood, take a basic V inside it and a basic U around
the point with closure in V by shrinking. A ball of radius the corresponding
weight stays inside V. Taking the neighborhood to exclude another point
shows that distinct points have positive distance. Conversely any ball
about a point contains an original neighborhood. Beyond a finite cutoff
all weights are below half the radius, and continuity controls the
remaining finitely many functions simultaneously. The topologies agree.
-/

theorem countableMetrization [T3Space X] [SecondCountableTopology X] : MetrizableSpace X :=
  inferInstance

/-!
A family is locally finite if every point has a neighborhood meeting
only finitely many members, counted by index. The neighborhood can be
taken open by passing to a smaller one.

Example. Any subfamily selected by distinct indices from a locally
finite family remains locally finite.

Proof. Reuse the neighborhood at a point. Every index of the new family
that meets it maps injectively into the finite list of old indices meeting
it. Thus the new list is finite.
-/

theorem thinFamily {ι κ : Type*} {A : ι → Set X}
    (hA : LocallyFinite A) {j : κ → ι} (hj : Function.Injective j) :
    LocallyFinite (A ∘ j) :=
  hA.comp_injective hj

/-!
Lemma. Taking the closure of each member preserves local finiteness.

Proof. Select an open neighborhood meeting only finitely many members.
If it met another member's closure, the closure test at the meeting
point would force it to meet that member already.
-/

theorem closeFamily {ι : Type*} {A : ι → Set X}
    (hA : LocallyFinite A) : LocallyFinite (fun i ↦ closure (A i)) :=
  hA.closure

/-!
Exercise. Prove that closure commutes with the union of a locally finite
family.

Hint. At a point outside every individual closure, only finitely many
members need further attention.

Solution. Pick an open neighborhood meeting only finitely many members.
Remove the closures of those finitely many. This still gives an open
neighborhood and now misses the whole union. Thus a point outside the
union of closures lies outside the closure of the union. Conversely every
individual closure is contained in the closure of the union by inclusion.
-/

theorem closeUnion {ι : Type*} {A : ι → Set X}
    (hA : LocallyFinite A) : closure (⋃ i, A i) = ⋃ i, closure (A i) :=
  hA.closure_iUnion

/-!
A refinement is a cover in which each member is contained in some
member of the original cover. Paracompactness asks that every open cover
have a locally finite open refinement.

Workshop. Prove that every metrizable space is paracompact.

Hint. Work in a compatible metric. At each scale introduce balls only
around centers that earlier scales have missed. Group them by the first
cover member containing the center.

Solution. Well-order the cover, obtainable by applying the maximal
principle to well-orders of subsets ordered by end extension. A chain
has a union well-order since any nonempty collection has a point in some
stage, and all later additions come after that stage. A maximal order
must include all indices since one more could otherwise be appended.

At stage n let r be two to the power minus n, starting at n equal to zero.
Use a ball of radius r about each still uncovered center whose ball of
radius 3r fits in its first cover member. Union the balls of this stage
having the same first member. These unions refine the cover and cover
every point eventually because the first member is open.

At a fixed stage a ball of radius r divided by two meets at most one
group. Two contributing centers would be less than 3r apart, putting
each in the other's first member. Minimality forces those indices to be
equal. Finally any point has a ball of some radius δ in one group at a
fixed stage. After that stage centers avoid this ball. Once r is below
δ divided by two, later groups miss the concentric ball of half that
radius. Shrink once more for the finitely many earlier scales using the
fixed-stage bound. This proves local finiteness.

Scope. The metrization criterion is sufficient. The cover argument
allows an arbitrary number of members and uses classical choice to order
them.
-/

theorem metricRefinements [MetrizableSpace X] : ParacompactSpace X := by
  let _ := metrizableSpaceMetric X
  infer_instance

end Covers

/-!
## 7. Completeness and spaces of functions

A sequence is Cauchy when for every positive tolerance all sufficiently
late terms lie within that tolerance of one another. A metric space is
complete if every such sequence converges in the space.

Lemma. A closed subspace of a complete metric space is complete.

Proof. Its Cauchy sequence is Cauchy with the very same distances in
the ambient space. Take an ambient limit. Every neighborhood of the
limit meets the sequence, so the limit lies in the closure of the
subspace and hence in the subspace. The subspace balls are intersections
with ambient balls, giving convergence there too.
-/

section Complete

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem closedComplete [CompleteSpace X] {A : Set X} (hA : IsClosed A) :
    CompleteSpace A :=
  hA.completeSpace_coe

/-!
A set is totally bounded if for every positive radius it can be covered
by finitely many balls of that radius. A set is complete if it is complete
with its inherited metric.

Theorem. Compactness of a metric subset is equivalent to total boundedness
and completeness.

Proof. Compactness gives a finite subcover of each cover by balls.
For a Cauchy sequence in the set the relative closures of the tails
are nested and have the finite intersection property. Compactness
gives a common point, since otherwise the complements would have a
finite subcover. At each tolerance take a tail of diameter at most half
that tolerance and a term in the tail within half the tolerance of
the common point. The triangle inequality gives convergence.

Conversely, an ultrafilter on a totally bounded subset must contain
one member of each finite ball cover restricted to the subset. Otherwise
it would contain every complement. Take these balls at radii tending to
zero. Choose one point from each successive finite intersection. Later
points lie in every earlier chosen ball, so the sequence is Cauchy and
has a limit by completeness. Given any neighborhood of the limit, take
a small ball around the limit inside the neighborhood. A sufficiently
late selected ball has diameter below half this radius and contains a
chosen point within half this radius of the limit. The entire selected
ball in the subset is therefore in the neighborhood. The ultrafilter
converges, proving compactness.
-/

theorem compactCriterion {A : Set X} :
    IsCompact A ↔ TotallyBounded A ∧ IsComplete A :=
  isCompact_iff_totallyBounded_isComplete

/-!
Example. A closed totally bounded subset of a complete metric space
is compact.

Proof. Closedness gives completeness by the first lemma. Combine this
with the assumed finite ball covers in the reverse implication of the
criterion.
-/

theorem compactFromNets [CompleteSpace X] {A : Set X} (hc : IsClosed A)
    (ht : TotallyBounded A) : IsCompact A :=
  compactCriterion.mpr ⟨ht, hc.isComplete⟩

/-!
A completion is a complete metric space containing a distance-preserving
copy of the given space with dense range.

Theorem. Every metric space has a completion. In particular its canonical
map preserves distances and has dense range.

Proof. Represent a new point by a Cauchy sequence, identifying two when
the distances between corresponding terms tend to zero. The triangle
inequality makes this an equivalence relation. Define distance by the
limit of the distances between corresponding terms. These real distances
are Cauchy since their changes are bounded by the sum of the two changes
in the inputs, so real completeness gives a limit. The same estimate
proves independence of representatives. Symmetry and the triangle
inequality pass to limits, and distance zero is the chosen identification.

Constant sequences preserve distances. The terms of a representing
sequence, viewed as constants, converge to its class by the Cauchy test.
Thus the copy is dense. For a Cauchy sequence of classes choose a constant
within one divided by n + 1 of the nth class. These constants form a
Cauchy sequence by the triangle inequality. The class they represent
is their limit, and the vanishing errors give the same limit for the
original sequence.
-/

theorem completionProperties :
    CompleteSpace (UniformSpace.Completion X) ∧
      Isometry ((↑) : X → UniformSpace.Completion X) ∧
      DenseRange ((↑) : X → UniformSpace.Completion X) :=
  ⟨inferInstance, UniformSpace.Completion.coe_isometry, UniformSpace.Completion.denseRange_coe⟩

/-!
Exercise. Uniform continuity uses one positive input tolerance for
every pair of points at a given positive output tolerance. Extend a
uniformly continuous function uniquely to the completion when its
target is complete, keeping uniform continuity.

Hint. Map the terms of a representative and take a limit. Check that the
construction survives a change of representative.

Solution. Uniform continuity sends Cauchy sequences to Cauchy sequences
and sends pairs with vanishing distance to pairs with vanishing distance.
Thus the limits exist and agree on equivalent representatives. Constant
sequences give the original values. For a desired tolerance take an input
bound for half that tolerance. If two classes are closer than this input
bound, corresponding terms eventually satisfy it. Their image limits
are at distance at most half the desired tolerance. This proves uniform
continuity. Uniqueness follows from agreement on the dense copy and the
Hausdorff property of metric spaces.
-/

theorem extendToCompletion [CompleteSpace Y] {f : X → Y}
    (hf : UniformContinuous f) :
    ∃! g : UniformSpace.Completion X → Y, UniformContinuous g ∧
      ∀ x : X, g x = f x := by
  refine ⟨UniformSpace.Completion.extension f,
    ⟨UniformSpace.Completion.uniformContinuous_extension, UniformSpace.Completion.extension_coe hf⟩, ?_⟩
  intro g hg
  apply hg.1.continuous.ext_on UniformSpace.Completion.denseRange_coe
    UniformSpace.Completion.uniformContinuous_extension.continuous
  rintro _ ⟨x, rfl⟩
  exact (hg.2 x).trans (UniformSpace.Completion.extension_coe hf x).symm

end Complete

/-!
For functions with metric target, uniform convergence requires that for
each tolerance a single tail works at all inputs. Pointwise convergence
allows the tail to depend on the input.

Workshop. Show that the uniform limit of a sequence of continuous
functions is continuous.

Hint. At a fixed point use one approximating function to compare the
limit at two inputs.

Solution. Given ε positive, choose one continuous approximant within
ε divided by three of the limit at every input. By its continuity at
the chosen point it varies by less than ε divided by three on some
neighborhood of that point. The two approximation errors and the
variation sum to less than ε. This gives continuity of the limit.

Scope. The domain in the workshop needs only a topology. Completeness
is needed for existence of the limits in the extension exercise. In
the workshop a uniform limit is given.
-/

theorem uniformLimit {S Y : Type*} [TopologicalSpace S] [MetricSpace Y]
    {F : ℕ → S → Y} {f : S → Y} (h : TendstoUniformly F f atTop)
    (hc : ∀ n, Continuous (F n)) : Continuous f :=
  h.continuous (Eventually.of_forall hc).frequently

/-!
## 8. Baire category and dimension zero

A space is Baire when every countable intersection of dense open sets
is dense. A set is nowhere dense when its closure contains no nonempty
open set. In particular, a closed set with empty interior is nowhere
dense. The interior of a set is the union of all opens inside it.

Theorem. Every complete metric space is Baire.

Proof. Start with a nonempty open set W and a sequence of dense opens.
The first dense open meets W. Inside their intersection choose a closed
ball of positive radius at most one, by taking a smaller radius than
an available open ball. In its open ball intersect the next dense open
and repeat, requiring at stage n a radius at most two to the power
minus n. The closed balls are nested. The centers form a Cauchy sequence
because all later centers lie in each earlier ball. Completeness supplies
a limit, which lies in every closed ball since the tail lies there.
This point belongs to W and every prescribed open. This proves density.
-/

theorem completeBaire (Y : Type*) [MetricSpace Y] [CompleteSpace Y] :
    BaireSpace Y :=
  inferInstance

/-!
Lemma. In a Baire space, a countable closed cover has dense union of
interiors.

Proof. For each closed set remove its interior. The remainder is closed
and contains no nonempty open set since any such open would belong to
the interior. The complements of the remainders are dense open, and
so their intersection is dense. Any point of this intersection must lie
in some cover member, and having avoided that member's remainder must
lie in its interior.
-/

section Baire

variable {X : Type*} [TopologicalSpace X]

theorem denseInteriors [BaireSpace X] (F : ℕ → Set X)
    (hF : ∀ n, IsClosed (F n)) (hc : ⋃ n, F n = univ) :
    Dense (⋃ n, interior (F n)) :=
  dense_iUnion_interior_of_closed hF hc

/-!
Exercise. Prove that a nonempty T₁ Baire space without isolated points
is uncountable. A point is isolated if its singleton is open.

Hint. Remove one point at a time.

Solution. Suppose the space is countable. Each singleton has open
complement by T₁ and that complement is dense since the singleton
contains no nonempty open. Baire gives a dense intersection of all
these complements. This intersection must have a point since the space
is nonempty. That point would have to belong to the complement of its
own singleton.
-/

theorem noCountablePerfectSpace [BaireSpace X] [T1Space X] [Nonempty X]
    (h : ∀ x : X, ¬ IsOpen ({x} : Set X)) : ¬ Countable X := by
  intro hc
  let _ := hc
  have hd : Dense (⋂ x : X, ({x} : Set X)ᶜ) :=
    dense_iInter_of_isOpen (fun _ ↦ isOpen_compl_singleton)
      (fun x ↦ dense_compl_singleton_iff_not_open.mpr (h x))
  obtain ⟨x, hx⟩ := hd.nonempty
  exact (mem_iInter.mp hx x) (mem_singleton x)

end Baire

/-!
We say the covering dimension is at most zero if every finite open
cover has a finite open refinement in which each point belongs to at
most one member. The covering condition then puts each point in exactly
one member. We index finite families by the first k natural numbers,
allowing k equal to zero.
-/

def DimensionAtMostZero (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ k : ℕ, ∀ U : Fin k → Set X, (∀ i, IsOpen (U i)) → (⋃ i, U i = univ) →
    ∃ m : ℕ, ∃ V : Fin m → Set X,
      (∀ j, IsOpen (V j)) ∧ (⋃ j, V j = univ) ∧ (∀ j, ∃ i, V j ⊆ U i) ∧
        ∀ x, ∀ a b, x ∈ V a → x ∈ V b → a = b

/-!
Example. Every finite discrete space has covering dimension at most zero.

Proof. Enumerate the points without repetitions and take their singletons.
These are open, cover the space, and each lies in an original cover
member containing its point. Distinct indices give disjoint singletons.
-/

theorem discreteDimension {X : Type*} [TopologicalSpace X] [Finite X]
    [DiscreteTopology X] : DimensionAtMostZero X := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let e := (Fintype.equivFin X).symm
  intro k U _ hc
  refine ⟨Fintype.card X, fun j ↦ {e j}, fun _ ↦ isOpen_discrete _, ?_, ?_, ?_⟩
  · exact iUnion_eq_univ_iff.mpr fun x ↦ ⟨e.symm x, by simp⟩
  · intro j
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hc (e j)
    exact ⟨i, singleton_subset_iff.mpr hi⟩
  · intro x a b ha hb
    exact e.injective ((mem_singleton_iff.mp ha).symm.trans (mem_singleton_iff.mp hb))

/-!
Workshop. A clopen set is both closed and open. Prove that a T₁ space
of covering dimension at most zero has a basis of clopen sets.

Hint. Given x in an open U, make a two-member cover for which only U
can contain x.

Solution. Use U and the complement of the singleton at x. The second
member is open by T₁. In a disjoint open refinement, the member V
containing x must refine U. Its complement equals the union of the
remaining refinement members by disjointness and the cover condition.
Hence V is closed as well as open. This constructs a clopen neighborhood
inside any prescribed open neighborhood, which is the basis test.

Scope. The dimension argument establishes a bound of zero through
finite open covers. It makes no assertion about the dimensions of
higher-dimensional spaces.
-/

theorem clopenBasis {X : Type*} [TopologicalSpace X] [T1Space X]
    (h : DimensionAtMostZero X) : IsTopologicalBasis {U : Set X | IsClopen U} := by
  classical
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hU ↦ hU.isOpen) ?_
  intro x U hx ho
  let A : Fin 2 → Set X := fun i ↦ if i = 0 then U else {x}ᶜ
  have ha (i : Fin 2) : IsOpen (A i) := by
    by_cases hi : i = 0
    · simpa [A, hi] using ho
    · simp [A, hi]
  have hc : ⋃ i, A i = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro y
    by_cases hy : y = x
    · exact ⟨0, by simpa [A, hy] using hx⟩
    · exact ⟨1, by simpa [A] using hy⟩
  obtain ⟨l, V, hVo, hVc, hr, hV⟩ := h 2 A ha hc
  obtain ⟨j, hxj⟩ := iUnion_eq_univ_iff.mp hVc x
  have hcompl : (V j)ᶜ = ⋃ i : {i // i ≠ j}, V i := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hVc y
      refine mem_iUnion.mpr ⟨⟨i, ?_⟩, hi⟩
      rintro rfl
      exact hy hi
    · intro hy hji
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact i.property (hV y i j hi hji)
  refine ⟨V j, ⟨?_, hVo j⟩, hxj, ?_⟩
  · apply isOpen_compl_iff.mp
    rw [hcompl]
    exact isOpen_iUnion fun i ↦ hVo i
  · obtain ⟨i, hi⟩ := hr j
    by_cases h0 : i = 0
    · simpa [A, h0] using hi
    · exact False.elim (by simpa [A, h0] using hi hxj)

end MathBooks.Topology
