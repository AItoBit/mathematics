-- Adapted and extended proofs from AItoBit/mathematics, third year, chapters 9–14.
-- Source revision 18864285e68a6fa27bd9a294659cf79518f14324 (Apache-2.0).
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.PushoutI
import Mathlib.Topology.Covering.Deck
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Order.IntermediateValue

import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.Schreier
import Mathlib.Topology.Homotopy.Product
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace MathBooks.Loops

open Set Topology unitInterval

/-!
# Topology II · Loops, surfaces and coverings

Wrap the real line around a circle. A pencil travelling on the circle can finish
where it began while its shadow on the line ends several units away. Can two
different journeys be deformed into each other? The first answer is an integer.
Later we replace that integer with a subgroup and then with a count of edges.

Reading routes. Follow 1, 2 and 5 for the geometry of a loop, its obstacles and
its lifts. Follow 3, 4 and 6 for calculations with generators and relations.
Read in order to see how agreement on a common part controls both constructions.

Conventions. A continuous map pulls open sets back to open sets. A path is a
continuous map from the closed unit interval I. An endpoint-preserving homotopy
is a continuous family of paths with the same two endpoints, parametrized by I.
We write π₁(X,x) for the group of homotopy classes of loops based at x. The
identity is the constant loop and inversion runs a loop backwards. In Lean the
product ab runs b first and then a. Group homomorphisms preserve multiplication
and identity. A homeomorphism is a continuous bijection with continuous inverse.
-/

/-!
## 1. Counting full turns

For p positive the additive circle identifies real coordinates differing by an
integer multiple of p. A lift of a loop γ is a continuous real function L on I
whose residue modulo p is γ. Each arc shorter than a period has disjoint copies
on the line. Starting at a chosen copy, follow successive small arcs of γ to
choose L continuously. Compactness of I gives a finite subdivision into such
arcs. Two lifts differ by a continuous multiple of p with integer coefficient,
hence by a constant.

Lemma. The winding number is the displacement of any lift divided by p.

Proof. The ends of a lift have the same residue. Subtract their coordinates
to get np for a unique integer n. Changing the first copy translates both
ends equally. During a based homotopy the lifted endpoint varies continuously
in a discrete fiber, so n is unchanged. This is precisely the integer attached
to the loop class by the covering construction in Mathlib.
-/

section Turns

variable {p : ℝ} [Fact (0 < p)] {x : AddCircle p}

theorem turns_from_lift (γ : Path x x) (L : C(I, ℝ)) (h : (↑) ∘ L = γ) :
    (AddCircle.windingNumber (FundamentalGroup.fromPath (.mk γ)) : ℝ) =
      (L 1 - L 0) / p :=
  AddCircle.windingNumber_eq_div γ L h

/-!
Theorem. Winding number classifies based loops on the circle.

Proof. Homotopic loops have equal winding by the preceding argument. Conversely,
choose lifts with the same starting point. Equal winding gives the same endpoint.
At each time linearly interpolate between the two lifted positions. The resulting
continuous square keeps both endpoints fixed. Project it to the circle. In Lean
the injectivity step uses the winding number isomorphism. The final quotient
equality is exactly endpoint-preserving homotopy.
-/

theorem turns_classify (γ δ : Path x x) :
    γ.Homotopic δ ↔ AddCircle.windingNumber (FundamentalGroup.fromPath (.mk γ)) =
      AddCircle.windingNumber (FundamentalGroup.fromPath (.mk δ)) := by
  rw [← Path.Homotopic.Quotient.eq]
  constructor
  · intro h
    rw [h]
  · intro h
    have he : FundamentalGroup.fromPath (.mk γ) = FundamentalGroup.fromPath (.mk δ) :=
      (AddCircle.windingNumberIso x).injective (congrArg Multiplicative.ofAdd h)
    exact congrArg FundamentalGroup.toPath he

/-!
Lemma. Winding is additive on products of loop classes.

Proof. Translate the lift of the second journey so it starts at the end of
the first. The two displacements telescope. Division by p gives addition,
which is also the multiplication law of the integers written multiplicatively.
-/

theorem turns_product (a b : FundamentalGroup (AddCircle p) x) :
    AddCircle.windingNumber (a * b) = AddCircle.windingNumber a + AddCircle.windingNumber b :=
  congrArg Multiplicative.toAdd (map_mul (AddCircle.windingNumberIso x) a b)

/-!
Example. The projection of the affine motion from u to u + np winds n times.

Proof. Its real coordinate at time t is u + ntp. At the two endpoints subtract
u from u + np, then cancel the positive period.
-/

theorem affine_turns (p : ℝ) [Fact (0 < p)] (u : ℝ) (n : ℤ) :
    AddCircle.windingNumber (FundamentalGroup.fromPath
      (.mk (AddCircle.zsmulLoop p u n))) = n :=
  AddCircle.windingNumber_zsmulLoop u n

/-!
Exercise. When are two affine motions with the same initial coordinate homotopic?

Hint. Record signed turns. Reversing the direction changes the sign.

Solution. The classification theorem compares winding numbers. Substitute the
two affine formulas, leaving equality of their integer parameters.
-/

theorem affine_homotopy (p : ℝ) [Fact (0 < p)] (u : ℝ) (m n : ℤ) :
    (AddCircle.zsmulLoop p u m).Homotopic (AddCircle.zsmulLoop p u n) ↔ m = n := by
  rw [turns_classify, affine_turns, affine_turns]

/-!
Workshop. Find a straight representative of any loop based at the residue of u.

Hint. Choose the number of turns before choosing the parametrization.

Solution. Read off its winding n and take the affine motion of n turns. Any
other candidate must have that same winding. This gives existence and uniqueness
of the integer even though many different paths have that winding.

Scope. Classification here concerns based loops on a circle of positive period.
The lift and its displacement formula use Mathlib's covering theory.
-/

theorem unique_affine_representative (p : ℝ) [Fact (0 < p)] (u : ℝ)
    (γ : Path (u : AddCircle p) u) :
    ∃! n : ℤ, γ.Homotopic (AddCircle.zsmulLoop p u n) := by
  refine ⟨AddCircle.windingNumber (FundamentalGroup.fromPath (.mk γ)), ?_, ?_⟩
  · exact (turns_classify _ _).mpr (affine_turns p u _).symm
  · intro n hn
    rw [turns_classify, affine_turns] at hn
    exact hn.symm

end Turns

/-!
## 2. Two sides of a round circle

Represent the plane by the complex numbers. The radius of z is its norm.
A set is preconnected when it cannot be split into two disjoint nonempty
relatively open parts. A component in a set S is a maximal preconnected
subset of S containing the specified point. A path-connected set is nonempty
and joins any two of its points by a path in the set.

Lemma. A preconnected set avoiding radius r cannot contain both a point of
smaller radius and a point of larger or equal radius.

Proof. The norm is continuous. If the set met both sides, the intermediate
value theorem would give a point of radius r in it. That is the excluded value.
-/

section Separation

variable {r : ℝ}

theorem radius_barrier {S : Set ℂ} (hS : IsPreconnected S)
    (avoid : S ⊆ {z : ℂ | ‖z‖ ≠ r}) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S)
    (hin : ‖a‖ < r) : ‖b‖ < r := by
  by_contra! h
  obtain ⟨c, hc, he⟩ := hS.intermediate_value ha hb continuous_norm.continuousOn ⟨hin.le, h⟩
  exact avoid hc he

/-!
Theorem. For r positive, the component of any inside point in the complement
of the round circle is the whole open disk.

Proof. Apply the radius barrier inside the component. Conversely the open disk
is convex, since the norm of an interpolated point is bounded by the same
interpolation of the two norms. Segments therefore connect its points. It
contains the chosen point and misses the circle, so maximality gives inclusion.
-/

theorem inside_component (hr : 0 < r) {a : ℂ} (ha : ‖a‖ < r) :
    connectedComponentIn {z : ℂ | ‖z‖ ≠ r} a = {z : ℂ | ‖z‖ < r} := by
  apply Subset.antisymm
  · intro b hb
    exact radius_barrier isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn ha.ne) hb ha
  · have h : IsConnected {z : ℂ | ‖z‖ < r} := by
      simpa only [Metric.ball, dist_zero_right] using (Metric.isConnected_ball (x := (0 : ℂ)) hr)
    exact h.isPreconnected.subset_connectedComponentIn ha (fun _ hz ↦ LT.lt.ne hz)

/-!
Lemma. When r is nonnegative, the region of radii greater than r is path connected.

Proof. Use pairs consisting of a unit direction and a radius in the open ray
above r. Directions can be joined by an arc, by interpolating between arguments.
Radii can be joined by segments. Multiplication sends these paths continuously
to the exterior. It reaches every exterior point z because z divided by its
strictly positive norm is a unit direction.
-/

theorem outside_paths (hr : 0 ≤ r) : IsPathConnected {z : ℂ | r < ‖z‖} := by
  let F : Circle × ℝ → ℂ := fun v ↦ (v.2 : ℂ) * (v.1 : ℂ)
  have hF : Continuous F :=
    (Complex.continuous_ofReal.comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst)
  have hS : IsPathConnected ((univ : Set Circle) ×ˢ Ioi r) :=
    isPathConnected_univ.prod ((convex_Ioi r).isPathConnected nonempty_Ioi)
  have he : F '' ((univ : Set Circle) ×ˢ Ioi r) = {z : ℂ | r < ‖z‖} := by
    ext z
    constructor
    · rintro ⟨⟨u, t⟩, ht, rfl⟩
      have h : r < t := ht.2
      change r < ‖(t : ℂ) * (u : ℂ)‖
      simpa [norm_mul, abs_of_nonneg (hr.trans h.le)] using h
    · intro hz
      have hn : ‖z‖ ≠ 0 := (hr.trans_lt hz).ne'
      let u : Circle := ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by simp [hn])⟩
      refine ⟨(u, ‖z‖), ⟨mem_univ _, hz⟩, ?_⟩
      change (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) = z
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn)
  rw [← he]
  exact hS.image hF

/-!
Exercise. Identify the component of an exterior point, allowing r to be zero.

Hint. If a smaller radius occurs, interchange the two points in the barrier lemma.

Solution. Equality with r is already excluded. A smaller radius would force
the original exterior point inside as well. Conversely exterior paths put all
larger radii in that component.
-/

theorem outside_component (hr : 0 ≤ r) {a : ℂ} (ha : r < ‖a‖) :
    connectedComponentIn {z : ℂ | ‖z‖ ≠ r} a = {z : ℂ | r < ‖z‖} := by
  apply Subset.antisymm
  · intro b hb
    have hm : ‖b‖ ≠ r := connectedComponentIn_subset _ _ hb
    rcases hm.lt_or_gt with h | h
    · exact False.elim (ha.not_gt (radius_barrier isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) hb (mem_connectedComponentIn ha.ne') h))
    · exact h
  · exact (outside_paths hr).isConnected.isPreconnected.subset_connectedComponentIn
      ha (fun _ hz ↦ LT.lt.ne' hz)

/-!
Workshop. What remains of the two regions if the circle shrinks to a point?

Hint. Set the radius to zero in the description of the exterior and check whether
an interior point can exist.

Solution. Every nonzero point has positive norm. The exterior for r equal to
zero therefore coincides with the punctured plane and is path connected.

Scope. The argument computes components for round circles. An arbitrary simple
closed curve need not be a level set of distance from a point.
-/

theorem punctured_plane_paths : IsPathConnected {z : ℂ | z ≠ 0} := by
  simpa only [norm_pos_iff] using outside_paths (r := 0) le_rfl

end Separation

/-!
## 3. Gluing groups along a common part

To compare loops computed in different pieces of a space, record the group H
of a common part, the piece groups Gᵢ and the induced maps φᵢ from H into Gᵢ.
The algebraic construction in the Seifert–van Kampen method is a pushout P.
Take words in letters from the pieces and from H. Allow multiplication within
each group and identify the letter φᵢ(x) with the base letter x. Write jᵢ
and b for the maps to P. The relation makes sense even for a noninjective φᵢ.

Lemma. Letters that come from one common element agree in any two pieces.

Proof. Replace each letter with the same base letter using the defining relation.
-/

section Gluing

open Monoid.PushoutI

variable {ι H K : Type*} {G : ι → Type*} [Group H] [Group K] [∀ i, Group (G i)]

theorem overlap_agrees (φ : ∀ i, H →* G i) (i j : ι) (x : H) :
    (of i (φ i x) : Monoid.PushoutI φ) = of j (φ j x) := by
  rw [of_apply_eq_base, of_apply_eq_base]

/-!
Theorem. Suppose the family is nonempty. Homomorphisms fᵢ from the pieces
to a target group K that agree on H via a map k extend uniquely to P.

Proof. Replace each letter of a word by its assigned image and multiply in K.
The multiplication relations hold because the assignments are homomorphisms.
The overlap relations hold by the compatibility condition. Evaluation therefore
descends to P. Each base letter also comes from a piece since the index type is
nonempty. Thus every letter has a forced image, which proves uniqueness.
-/

theorem glue_hom [Nonempty ι] (φ : ∀ i, H →* G i)
    (f : ∀ i, G i →* K) (k : H →* K) (h : ∀ i, (f i).comp (φ i) = k) :
    ∃! F : Monoid.PushoutI φ →* K, ∀ i, F.comp (of i) = f i := by
  have he : ∀ i, (lift f k h).comp (of i) = f i := by
    intro i
    exact MonoidHom.ext fun x ↦ lift_of f k h x
  exact ⟨lift f k h, he, fun _ hg ↦ hom_ext_nonempty fun i ↦ (hg i).trans (he i).symm⟩

/-!
Example. If a single piece kills a common element, every piece kills its
image in the pushout.

Proof. Move the letter into the piece where it becomes the identity, then
use preservation of the identity. This is how filling a loop contributes
a relation to a group calculation.
-/

theorem killed_on_one_side (φ : ∀ i, H →* G i) (i j : ι) {x : H}
    (hx : φ i x = 1) : (of j (φ j x) : Monoid.PushoutI φ) = 1 := by
  rw [overlap_agrees φ j i, hx, map_one]

/-!
Exercise. Prove that disagreement at one common element obstructs every extension.

Hint. Apply the proposed extension to the overlap lemma.

Solution. The two letters agree in P, so their images agree. The two required
restrictions identify those images with the incompatible values.
-/

theorem obstruct_gluing (φ : ∀ i, H →* G i) (f : ∀ i, G i →* K)
    (i j : ι) (x : H) (h : f i (φ i x) ≠ f j (φ j x)) :
    ¬ ∃ F : Monoid.PushoutI φ →* K, ∀ i, F.comp (of i) = f i := by
  rintro ⟨F, hF⟩
  apply h
  rw [← hF i, ← hF j, MonoidHom.comp_apply, MonoidHom.comp_apply, overlap_agrees φ i j]

/-!
Workshop. If every piece retracts onto the base group, can gluing collapse
two distinct base elements?

Hint. Try to extend all retractions to a single left inverse for the glued map.

Solution. Assign the identity on H to the base letters. All retractions agree
with that assignment. The word construction gives an extension even for an
empty family, since we have fixed the base map explicitly. This extension is
a left inverse to b, because it evaluates the base letter x to x. Apply that
left inverse to any proposed equality of base letters.

Scope. This chapter proves the algebraic universal property and its consequences.
Identifying P with the fundamental group of an open cover requires a separate
topological subdivision argument.
-/

theorem common_part_survives (φ : ∀ i, H →* G i) (r : ∀ i, G i →* H)
    (h : ∀ i, (r i).comp (φ i) = MonoidHom.id H) : Function.Injective (base φ) := by
  have hl : Function.LeftInverse (lift r (MonoidHom.id H) h) (base φ) :=
    fun x ↦ lift_base r (MonoidHom.id H) h x
  exact hl.injective

end Gluing

/-!
## 4. A square with paired edges

Build the square model of a torus by identifying opposite sides in the same
coordinate direction. Write q for projection. The quotient topology declares
a set open precisely when its inverse image under q is open. Lean's quotient
automatically closes the two generating identifications under reflexivity,
symmetry and transitivity.
-/

inductive Seam : I × I → I × I → Prop
  | horizontal (t : I) : Seam (t, 0) (t, 1)
  | vertical (t : I) : Seam (0, t) (1, t)

abbrev GluedSquare := Quot Seam

def sew : I × I → GluedSquare := Quot.mk Seam

/-!
Lemma. Both pairs of opposite edges have the same image point by point.

Proof. A generating identification gives equality of quotient classes.
Apply it once with fixed first coordinate and once with fixed second coordinate.
-/

theorem opposite_edges (t : I) :
    sew (t, 0) = sew (t, 1) ∧ sew (0, t) = sew (1, t) :=
  ⟨Quot.sound (.horizontal t), Quot.sound (.vertical t)⟩

/-!
Example. The two diagonal corners represent a single point.

Proof. Move from the lower left to the upper left using the horizontal
pairing. The vertical pairing there reaches the upper right.
-/

theorem corner_diagonal : sew (0, 0) = sew (1, 1) :=
  (opposite_edges 0).1.trans (opposite_edges 1).2

/-!
Theorem. A continuous function on the square descends uniquely to a continuous
function on the sewn surface if and only if it agrees on both pairs of edges.

Proof. A function on classes must assign equal values to equal classes. For the
converse, evaluate on any representative. The two compatibilities make this
well-defined on generators, hence on chains of identifications. Pulling an open
set back to the square gives an open set by continuity of the original function.
The quotient topology gives continuity on the surface. Every class has a
representative, so no second function with these values can differ.
-/

theorem descends_exactly {Y : Type*} [TopologicalSpace Y] {f : I × I → Y}
    (hf : Continuous f) :
    (∃! g : GluedSquare → Y, Continuous g ∧ g ∘ sew = f) ↔
      ∀ t : I, f (t, 0) = f (t, 1) ∧ f (0, t) = f (1, t) := by
  constructor
  · rintro ⟨g, ⟨_, rfl⟩, _⟩ t
    exact ⟨congrArg g (opposite_edges t).1, congrArg g (opposite_edges t).2⟩
  · intro h
    let g : GluedSquare → Y := Quot.lift f (by
      intro a b hab
      cases hab with
      | horizontal t => exact (h t).1
      | vertical t => exact (h t).2)
    have hq : IsQuotientMap sew := isQuotientMap_quot_mk
    refine ⟨g, ⟨hq.continuous_iff.mpr hf, rfl⟩, ?_⟩
    intro k hk
    funext y
    obtain ⟨x, rfl⟩ := hq.surjective y
    exact congrFun hk.2 x

/-!
Exercise. Does the first coordinate alone give a function to I on the quotient?

Hint. Test the bottom corners.

Solution. A descended function would assign both zero and one to the sewn
bottom corner. These endpoints are distinct in I.
-/

theorem first_coordinate_obstructed :
    ¬ ∃ g : GluedSquare → I, g ∘ sew = Prod.fst := by
  rintro ⟨g, h⟩
  have he : (0 : I) = 1 :=
    (congrFun h (0, 0)).symm.trans ((congrArg g (opposite_edges 0).2).trans (congrFun h (1, 0)))
  exact zero_ne_one he

/-!
Workshop. Show that the surface is compact and path connected.

Hint. Start with the closed square. Which two properties survive a continuous
surjection?

Solution. The closed interval is compact and path connected. Its square is
compact by the finite product theorem and paths can be taken coordinatewise.
Projection is continuous and onto. Pull an open cover back to find a finite
subcover, and project paths between representatives to join their images.

Scope. This gives a specific polygon quotient and a criterion for maps out of
it. A classification of all compact surfaces would also require reduction of
general polygons and invariants distinguishing the resulting forms.
-/

theorem square_surface_properties : CompactSpace GluedSquare ∧ PathConnectedSpace GluedSquare := by
  have hq : IsQuotientMap sew := isQuotientMap_quot_mk
  letI : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  exact ⟨hq.surjective.compactSpace hq.continuous,
    hq.surjective.pathConnectedSpace hq.continuous⟩

/-!
## 5. Which coverings are the same?

A covering p from E to X has a neighborhood of each base point whose inverse
image splits into open sheets mapped homeomorphically to the neighborhood.
Empty fibers are allowed. A lift of f through p is a continuous F satisfying
p ∘ F = f. The induced map on π₁ projects each loop. Its range at a chosen
point is called the covering subgroup. Specifying an equality of base points
allows us to compare two such subgroups in exactly the same group.

Lemma. Lifts from a preconnected space agreeing at one point are equal.

Proof. Near any point, use an evenly covered neighborhood. By continuity each
lift stays locally in the sheet containing its value. If the sheets agree,
injectivity there forces equality. Distinct sheets give inequality nearby.
The equality set and its complement are both open. The former contains our
point, so the latter must be empty.
-/

section Covers

open FundamentalGroup

variable {X A E D : Type*} [TopologicalSpace X] [TopologicalSpace A]
  [TopologicalSpace E] [TopologicalSpace D] {p : E → X} {q : D → X}

theorem agree_at_one_point [PreconnectedSpace A] (hp : IsCoveringMap p) (f g : C(A, E))
    (h : p ∘ f = p ∘ g) (a : A) (ha : f a = g a) : f = g :=
  DFunLike.coe_injective (hp.eq_of_comp_eq f.continuous g.continuous h a ha)

/-!
Example. A deck transformation is a homeomorphism of E commuting with p.
On a preconnected covering space, a deck transformation fixing a point is
the identity.

Proof. Compare it with the identity as two lifts of p. They agree at the
fixed point. The lemma gives equality everywhere.
-/

theorem deck_fixed_point [PreconnectedSpace E] (hp : IsCoveringMap p)
    (g : deck p) (e : E) (he : g.val e = e) : g = 1 := by
  have h : (⇑g.val : E → E) = id :=
    hp.eq_of_comp_eq g.val.continuous continuous_id g.property e he
  exact Subtype.ext (Homeomorph.ext (fun x ↦ congrFun h x))

/-!
Lemma. A pointed map from E to D over X implies inclusion of the corresponding
covering subgroups.

Proof. Choose a loop representing an element of the first image. Apply the
pointed map to that loop. It is now based at the chosen point in D, and
projecting it gives the original projected loop because the diagram commutes.
-/

theorem subgroup_inclusion (P : C(E, X)) (Q : C(D, X)) {x : X} {a : E} {b : D}
    (ha : P a = x) (hb : Q b = x) (F : C(E, D)) (hF : F a = b) (hc : Q.comp F = P) :
    (mapOfEq P ha).range ≤ (mapOfEq Q hb).range := by
  subst P
  subst b
  rintro _ ⟨γ, rfl⟩
  refine ⟨map F a γ, ?_⟩
  rw [mapOfEq_apply, mapOfEq_apply]
  apply CategoryTheory.End.ext
  exact congrArg (fun l : Path.Homotopic.Quotient (Q (F a)) (Q (F a)) ↦
    l.cast hb.symm hb.symm) Path.Homotopic.Quotient.map_comp.symm

/-!
Theorem. Conversely, if E is path connected and locally path connected,
subgroup inclusion gives a unique pointed map over X.

Proof. For a point of E choose a path to it from a. Project and lift to D
starting at b. Take the endpoint. Another choice differs by a loop at a.
The subgroup condition means that its projection is homotopic to a projected
loop based at b. Homotopy lifting therefore returns to b, so the endpoint is
independent of the choice. Near a point take a path-connected neighborhood
projecting into an evenly covered neighborhood. The formula there is projection
followed by a single inverse sheet, hence continuous. Apply uniqueness of
lifts. Lean invokes the path-lifting criterion after aligning the base points.
-/

theorem map_of_inclusion [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {x : X} {a : E} {b : D} (ha : p a = x) (hb : q b = x)
    (h : (mapOfEq ⟨p, hp.continuous⟩ ha).range ≤ (mapOfEq ⟨q, hq.continuous⟩ hb).range) :
    ∃! f : C(E, D), f a = b ∧ q ∘ f = p := by
  subst x
  apply hq.existsUnique_continuousMap_lifts_of_range_le (f := ⟨p, hp.continuous⟩) hb
  refine le_trans ?_ h
  rintro _ ⟨γ, rfl⟩
  refine ⟨γ, ?_⟩
  rw [mapOfEq_apply]
  apply CategoryTheory.End.ext
  exact Path.Homotopic.Quotient.cast_rfl_rfl _

/-!
Exercise. Suppose pointed maps exist in both directions between path-connected
covering spaces and commute with the projections to X. Show that they give a
homeomorphism over the base.

Hint. Compare each composite with the identity as lifts of one projection.

Solution. Both composites preserve the marked point and project just as the
identity does. Uniqueness forces the composite in each order to equal the
appropriate identity. The two original maps are continuous, hence inverse
homeomorphisms.
-/

theorem inverse_lifts [PathConnectedSpace E] [PathConnectedSpace D]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (a : E) (b : D)
    (f : C(E, D)) (g : C(D, E))
    (hf : f a = b ∧ q ∘ f = p) (hg : g b = a ∧ p ∘ g = q) :
    ∃ h : E ≃ₜ D, h a = b ∧ q ∘ h = p := by
  have hl : g.comp f = ContinuousMap.id E :=
    agree_at_one_point hp _ _
      (funext fun x ↦ (congrFun hg.2 (f x)).trans (congrFun hf.2 x)) a
      (by change g (f a) = a; rw [hf.1, hg.1])
  have hr : f.comp g = ContinuousMap.id D :=
    agree_at_one_point hq _ _
      (funext fun x ↦ (congrFun hf.2 (g x)).trans (congrFun hg.2 x)) b
      (by change f (g b) = b; rw [hg.1, hf.1])
  exact ⟨⟨⟨f, g, DFunLike.congr_fun hl, DFunLike.congr_fun hr⟩, f.continuous, g.continuous⟩, hf⟩

/-!
Workshop. Classify two given pointed coverings whose total spaces are path
connected and locally path connected. They are equivalent over the base
exactly when their covering subgroups coincide.

Hint. Translate equality of subgroups into two inclusions. Use each inclusion to
build a lift.

Solution. A homeomorphism and its inverse give opposite inclusions by the
subgroup lemma. Conversely, use equality as two inclusions, construct lifts
both ways and apply the exercise. The chosen points matter in both directions.

Scope. This is an equivalence test for given coverings. It leaves out the
existence problem of constructing a covering for an arbitrary subgroup.
-/

theorem pointed_classification [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    [PathConnectedSpace D] [LocallyPathConnectedSpace D]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {x : X} {a : E} {b : D} (ha : p a = x) (hb : q b = x) :
    (∃ h : E ≃ₜ D, h a = b ∧ q ∘ h = p) ↔
      (mapOfEq ⟨p, hp.continuous⟩ ha).range = (mapOfEq ⟨q, hq.continuous⟩ hb).range := by
  constructor
  · rintro ⟨h, hab, hqf⟩
    refine le_antisymm
      (subgroup_inclusion ⟨p, hp.continuous⟩ ⟨q, hq.continuous⟩ ha hb ⟨h, h.continuous⟩ hab
        (DFunLike.coe_injective hqf)) ?_
    refine subgroup_inclusion ⟨q, hq.continuous⟩ ⟨p, hp.continuous⟩ hb ha
      ⟨h.symm, h.symm.continuous⟩ (h.symm_apply_eq.mpr hab.symm) ?_
    ext y
    simpa using (congrFun hqf (h.symm y)).symm
  · intro h
    obtain ⟨f, hf, _⟩ := map_of_inclusion hp hq ha hb h.le
    obtain ⟨g, hg, _⟩ := map_of_inclusion hq hp hb ha h.ge
    exact inverse_lifts hp hq a b f g hf hg

end Covers

/-!
## 6. Trees and the count of independent loops

A simple graph joins distinct vertices by undirected edges, at most one per
pair. A walk is a sequence of adjacent vertices. A path has no repeated
vertices. A tree is connected and has no cycle. A spanning tree T uses all
vertices of G and only edges of G. In Lean this last condition is T ≤ G for
graphs on the same type.

Theorem. Any acyclic collection of edges in a connected graph extends to a
spanning tree.

Proof. Partially order all acyclic extensions in G by edge inclusion. Every
nonempty chain has an acyclic union, since a cycle would use finitely many
edges and hence already occur in a member. The original collection handles
the empty chain. Zorn's lemma gives a maximal extension. If disconnected, a
walk in G between components supplies a first edge between components. Adding
it creates no cycle, contradicting maximality.
-/

section Trees

variable {V : Type*} {G T S : SimpleGraph V}

theorem extend_forest (hG : G.Connected) (hS : S.IsAcyclic) (h : S ≤ G) :
    ∃ T : SimpleGraph V, S ≤ T ∧ T ≤ G ∧ T.IsTree :=
  hG.exists_isTree_le_of_le_of_isAcyclic h hS

/-!
Lemma. Each pair of vertices in a tree determines a unique path.

Proof. Shorten a connecting walk by removing portions between repeated
vertices. Two distinct resulting paths would diverge at some vertex.
Follow one until its first subsequent meeting with the other. The two
internally disjoint portions make a forbidden cycle.
-/

theorem unique_tree_path (hT : T.IsTree) (a b : V) :
    ∃! w : T.Walk a b, w.IsPath :=
  (SimpleGraph.isTree_iff_existsUnique_path.mp hT).2 a b

/-!
Lemma. A finite tree has one fewer edge than vertex.

Proof. A one-vertex tree has no edges. Otherwise the endpoint of a longest
path has only one neighbor. Another neighbor would extend the path or close
a cycle. Delete this leaf and its edge. The remaining graph is a tree because
no path between surviving vertices needs the leaf. Induction removes one
edge and one vertex at a time.
-/

theorem tree_balance [Finite V] (hT : T.IsTree) :
    T.edgeSet.ncard + 1 = Nat.card V :=
  hT.ncard_edgeSet_add_one

/-!
Theorem. The number of edges outside a spanning tree plus the number of
vertices equals the total number of edges plus one.

Proof. Partition the edges into tree edges and the rest. Substitute the
tree balance in the resulting sum. Each remaining edge closes a loop with
the unique tree path between its endpoints.
-/

theorem chord_balance [Finite V] (h : T ≤ G) (ht : T.IsTree) :
    (G.edgeSet \ T.edgeSet).ncard + Nat.card V = G.edgeSet.ncard + 1 := by
  have he := ncard_sdiff_add_ncard_of_subset (SimpleGraph.edgeSet_mono h)
  rw [← tree_balance ht, ← Nat.add_assoc, he]

/-!
Exercise. In a finite graph could choosing a different spanning tree leave
fewer edges outside it?

Hint. Add the vertex count on both sides.

Solution. Both sums equal the edge count plus one. Cancel the common summand.
-/

theorem choice_independent [Finite V] (h : T ≤ G) (ht : T.IsTree)
    (k : S ≤ G) (hs : S.IsTree) :
    (G.edgeSet \ T.edgeSet).ncard = (G.edgeSet \ S.edgeSet).ncard :=
  Nat.add_right_cancel ((chord_balance h ht).trans (chord_balance k hs).symm)

/-!
Workshop. Suppose a second finite graph has k times as many vertices and k
times as many edges. Both graphs have spanning trees. If the first graph
has n + 1 edges outside its tree, find the number for the second.

Hint. Write the edge count as the size of a spanning tree plus the number of
unused edges, then multiply by k.

Solution. The first balance says that the total edge count is the vertex
count plus n. Multiply by k. In the second balance the two copies of k times
the vertex count cancel, leaving kn + 1. Keeping the last one separate is
essential when the first graph has just one edge outside the tree.

Scope. This proves the counting step used for finite graph coverings. The
two scaling laws are explicit hypotheses. The geometric realization of a
graph and the identification of its fundamental group require further work.
-/

theorem scaled_chords [Finite V] {W : Type*} [Finite W] {G' T' : SimpleGraph W}
    (h : T ≤ G) (ht : T.IsTree) (h' : T' ≤ G') (ht' : T'.IsTree) {k n : ℕ}
    (hv : Nat.card W = k * Nat.card V) (he : G'.edgeSet.ncard = k * G.edgeSet.ncard)
    (hn : (G.edgeSet \ T.edgeSet).ncard = n + 1) :
    (G'.edgeSet \ T'.edgeSet).ncard = k * n + 1 := by
  have hb := chord_balance h ht
  rw [hn] at hb
  have hd : G.edgeSet.ncard = Nat.card V + n := by omega
  have hc := chord_balance h' ht'
  rw [hv, he, hd, Nat.mul_add] at hc
  omega

end Trees

/-!
## 7. Deforming an entire family of maps

Two maps from X to Y are homotopic when a continuous function of time and
input traces the first at time zero and the second at time one. The notation
H(X,Y) below refers to the set of homotopy classes. Showing this set has
one member requires existence as well as equality of every pair.

Lemma. Homotopy of maps and endpoint-preserving homotopy of paths are
equivalence relations.

Proof. Keeping the map still gives reflexivity. Replacing t by 1 − t
reverses a homotopy. For transitivity run two deformations on consecutive
half intervals. At the common time they agree on every input, so the closed
pasting rule proves continuity. The same operations preserve fixed endpoints.
-/

section Deforming

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem deformation_relations (x y : X) :
    Equivalence (@ContinuousMap.Homotopic X Y _ _) ∧ Equivalence (@Path.Homotopic X _ x y) :=
  ⟨ContinuousMap.Homotopic.equivalence, Path.Homotopic.equivalence⟩

/-!
Lemma. Concatenation respects path homotopy in both arguments.

Proof. At each deformation time concatenate the current two paths. On the
first half use the first homotopy at twice the path parameter. On the second
use the second at twice the parameter minus one. Their common endpoint stays
fixed throughout, so pasting gives a continuous square.
-/

theorem path_homotopy_respects_composition {x y z : X}
    {p p' : Path x y} {q q' : Path y z} (hp : p.Homotopic p') (hq : q.Homotopic q') :
    (p.trans q).Homotopic (p'.trans q') :=
  hp.hcomp hq

/-!
Theorem. Concatenating three paths in either order of association gives
homotopic paths. Constant paths act as units on both sides. A path followed
by its reverse, in either order, contracts to the appropriate constant.

Proof. The two associations spend different amounts of time on each path.
Interpolate between their increasing piecewise linear clocks. The breakpoints
stay ordered, so evaluation gives an endpoint-preserving homotopy. For a
constant path at one end, shrink the waiting interval to length zero. For
a trip out and back, replace the furthest parameter reached by 1 − t at
deformation time t and keep the two halves equally long. Start with the
reversed path to obtain the other contraction.
-/

theorem path_associativity {w x y z : X} (p : Path w x) (q : Path x y) (r : Path y z) :
    ((p.trans q).trans r).Homotopic (p.trans (q.trans r)) :=
  Path.Homotopic.trans_assoc p q r

theorem path_unit_inverse {x y : X} (p : Path x y) :
    ((Path.refl x).trans p).Homotopic p ∧ (p.trans (Path.refl y)).Homotopic p ∧
      (p.trans p.symm).Homotopic (Path.refl x) ∧ (p.symm.trans p).Homotopic (Path.refl y) :=
  ⟨Path.Homotopic.refl_trans p, Path.Homotopic.trans_refl p,
    Path.Homotopic.trans_symm p, Path.Homotopic.symm_trans p⟩

/-!
Exercise. Given homotopic maps f and f′ from X to Y and homotopic maps
g and g′ from Y to Z, deform g after f into g′ after f′.

Hint. Use the same time variable in the two deformations.

Solution. Send (t,x) to (t,F(t,x)), then apply the second homotopy G.
Both maps are continuous. Substitution at zero gives g after f, and at
one gives g′ after f′.
-/

theorem simultaneous_deformation {f f' : C(X, Y)} {g g' : C(Y, Z)}
    (hf : f.Homotopic f') (hg : g.Homotopic g') :
    (g.comp f).Homotopic (g'.comp f') :=
  hg.comp hf

/-!
A space is contractible when the identity deforms to a constant map. We
write SingleClass X Y when H(X,Y) has exactly one member. The definition
exhibits a representative and requires all maps to be homotopic to it.
-/

def SingleClass (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∃ g : C(X, Y), ∀ f : C(X, Y), f.Homotopic g

/-!
Workshop. Prove that the interval and line are contractible. Show that
every contractible space is path connected. Then find H(X,Y) when the
target is contractible, and when the source is contractible and the
target is path connected.

Hint. Move all inputs to the same point. Distinguish composition on the
source side from composition on the target side.

Solution. In the interval or the line, multiply every coordinate by 1 − t.
The interval is convex, so this stays in the space. In general a contraction
moves each point to the contraction center. Follow one such path, then the
reverse of a second, to join any two points. For a contractible target,
postcompose any map with the contraction, arriving at one fixed constant
map. For a contractible source, precompose with its contraction, arriving
at a constant depending on the map. A path from that value to one chosen
target point gives the remaining deformation, independent of the input.
This also explains why the path-connected target must be nonempty.
-/

theorem interval_line_contract : ContractibleSpace I ∧ ContractibleSpace ℝ :=
  ⟨(convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩, inferInstance⟩

theorem contraction_connects [ContractibleSpace X] : PathConnectedSpace X :=
  inferInstance

theorem into_contractible (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace Y] : SingleClass X Y := by
  obtain ⟨y, hy⟩ := id_nullhomotopic Y
  exact ⟨ContinuousMap.const X y, fun f ↦ hy.comp (.refl f)⟩

theorem from_contractible (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace X] [PathConnectedSpace Y] : SingleClass X Y := by
  obtain ⟨x, hx⟩ := id_nullhomotopic X
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  refine ⟨ContinuousMap.const X y, fun f ↦ ?_⟩
  have hc : f.Homotopic (ContinuousMap.const X (f x)) :=
    (ContinuousMap.Homotopic.refl f).comp hx
  let p := PathConnectedSpace.somePath (f x) y
  exact hc.trans ⟨⟨⟨fun z ↦ p z.1, p.continuous.comp continuous_fst⟩,
    fun _ ↦ p.source, fun _ ↦ p.target⟩⟩

/-!
Exercise. Compute H(X,I) for an arbitrary X and H(I,Y) for path-connected Y.

Hint. The interval can occur on either side of the mapping problem.

Solution. In the first case move every output to zero along an interval
segment. In the second shrink the time interval to its left endpoint, then
move the resulting constant value to a chosen point of Y. Each calculation
produces one class, with a constant representative.

Scope. Homotopies of maps in these exercises are free to move endpoints.
Requiring endpoints to stay fixed can change the answer, as the winding
calculation in Chapter 1 demonstrates.
-/

theorem interval_classes (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace Y] : SingleClass X I ∧ SingleClass I Y := by
  letI : ContractibleSpace I := interval_line_contract.1
  exact ⟨into_contractible X I, from_contractible I Y⟩

end Deforming

/-!
## 8. Changing the base point and the space

The fundamental group is built out of paths whose two endpoints agree.
A simply connected space is path connected and every loop contracts with
its base point fixed. A star-shaped set contains a point c such that all
segments joining c to its other points lie in the set. Convexity would
require every pair of points to have that property.

Lemma. Any two paths between the same endpoints in a simply connected
space are homotopic.

Proof. Follow the first path and then return along the second. Contract
that loop. Append the second path on the right, and cancel the return
trip with the outward trip using Chapter 7. This identifies the two paths.
-/

section Based

open CategoryTheory

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem paths_in_simple_space [SimplyConnectedSpace X] {x y : X} (p q : Path x y) :
    p.Homotopic q :=
  SimplyConnectedSpace.paths_homotopic p q

/-!
Example. A plane-valued continuous map can be deformed into any other.
Plane paths with common endpoints can even be deformed fixing those
endpoints. The path assertion extends to every nonempty convex subset
of a real normed vector space.

Proof. Interpolate the two values at each input. Continuity follows from
addition and scalar multiplication. Every common value stays fixed and
convexity keeps the interpolation in the prescribed set. Equivalently,
contract to a chosen point along the same segments and apply the lemma.
-/

theorem plane_maps (f g : C(X, ℝ × ℝ)) : f.Homotopic g := by
  obtain ⟨_, h⟩ := into_contractible X (ℝ × ℝ)
  exact (h f).trans (h g).symm

theorem paths_in_convex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Set V} (ha : Convex ℝ A) {x y : A} (p q : Path x y) : p.Homotopic q := by
  letI : ContractibleSpace A := ha.contractibleSpace ⟨x, x.property⟩
  exact paths_in_simple_space p q

/-!
Exercise. Exhibit a star-shaped set that fails to be convex. Prove that
every star-shaped subset of Euclidean space is simply connected.

Hint. Cross two straight lines and examine a midpoint.

Solution. The coordinate axes in the plane are star-shaped at zero.
Any segment from zero to an axis point has a zero coordinate throughout.
The midpoint of (1,0) and (0,1) lies on neither axis. In any star-shaped
set the contraction moving all points toward c stays in the set, so the
space is path connected. It is also simply connected by contraction.
Indeed a contraction of a loop can preserve its base point by attaching
the track of that point at the beginning and the reverse track at the
end, leaving a retracing path at the last stage.
-/

theorem crossed_axes :
    ∃ S : Set (ℝ × ℝ), (0 : ℝ × ℝ) ∈ S ∧ StarConvex ℝ 0 S ∧ ¬ Convex ℝ S := by
  let S := {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0}
  refine ⟨S, Or.inl rfl, ?_, ?_⟩
  · intro y hy a b _ _ _
    rcases hy with h | h <;> simp [S, h]
  · intro h
    have hc := h (show ((1, 0) : ℝ × ℝ) ∈ S from Or.inr rfl)
      (show ((0, 1) : ℝ × ℝ) ∈ S from Or.inl rfl)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    norm_num [S] at hc

theorem star_simple {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Set V} {c : V} (hc : c ∈ A) (ha : StarConvex ℝ c A) :
    SimplyConnectedSpace A := by
  letI : ContractibleSpace A := ha.contractibleSpace ⟨c, hc⟩
  infer_instance

/-!
Theorem. A path p from x to y gives an isomorphism between the two
fundamental groups. Consequently the groups at any two points of a
path-connected space are isomorphic.

Proof. A loop at x becomes a loop at y by travelling backwards to x along
p, running the loop, then returning along p. For two loops the intermediate
trip cancels, so multiplication is preserved. Transport along the reverse
path undoes the construction on either side. Path connectedness provides
the required comparison path.
-/

noncomputable def change_basepoint {x y : X} (p : Path x y) :
    FundamentalGroup X x ≃* FundamentalGroup X y :=
  FundamentalGroup.fundamentalGroupMulEquivOfPath p

theorem fundamental_group_independent_of_basepoint [PathConnectedSpace X] (x y : X) :
    Nonempty (FundamentalGroup X x ≃* FundamentalGroup X y) :=
  ⟨FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y⟩

/-!
Theorem. The induced map on fundamental groups sends the identity function
to the identity and respects composition.

Proof. Choose a representative loop. Applying the identity leaves all
its values unchanged. Applying a composite gives exactly the loop obtained
by applying the two maps successively. These equalities descend to classes.
-/

theorem induced_identity (x : X) (a : FundamentalGroup X x) :
    FundamentalGroup.map (ContinuousMap.id X) x a = a := by
  change End.of ((FundamentalGroupoid.map (ContinuousMap.id X)).map a.asHom) = a
  apply End.ext
  change a.toPath.map (ContinuousMap.id X) = a.toPath
  induction a.toPath using Path.Homotopic.Quotient.ind with
  | mk p =>
    rw [← Path.Homotopic.Quotient.mk_map]
    congr 1

theorem induced_composition (f : C(X, Y)) (g : C(Y, Z)) (x : X) (a : FundamentalGroup X x) :
    FundamentalGroup.map (g.comp f) x a =
      FundamentalGroup.map g (f x) (FundamentalGroup.map f x a) := by
  apply End.ext
  exact Path.Homotopic.Quotient.map_comp

/-!
Workshop. Suppose i includes a space as a retract and r takes the larger
space back, with r after i equal to the identity. Prove that i induces
an injection and r induces a surjection on the corresponding groups.

Hint. Keep the point i(x) as the base point in the larger space.

Solution. The induced composite is the identity by the theorem. If two
classes have equal images under i, applying r recovers their equality.
Conversely a class in the smaller space has an explicit preimage under
r, namely its image under i. The equality r(i(x)) = x transports the
base point in the final group.

Scope. The equalities use the chosen points. Isomorphism of groups at
different points does not select a unique connecting path.
-/

theorem retract_induced_injective (i : C(X, Y)) (r : C(Y, X))
    (h : r.comp i = ContinuousMap.id X) (x : X) :
    Function.Injective (FundamentalGroup.map i x) := by
  have hi : Function.Injective (FundamentalGroup.map (r.comp i) x) := by
    rw [h]
    intro a b hab
    exact (induced_identity x a).symm.trans (hab.trans (induced_identity x b))
  intro a b hab
  apply hi
  rw [induced_composition, induced_composition, hab]

theorem retract_induced_surjective (i : C(X, Y)) (r : C(Y, X))
    (h : r.comp i = ContinuousMap.id X) (x : X) :
    Function.Surjective (FundamentalGroup.map r (i x)) := by
  have hs : Function.Surjective (FundamentalGroup.map (r.comp i) x) := by
    rw [h]
    exact fun a ↦ ⟨a, induced_identity x a⟩
  intro b
  obtain ⟨a, ha⟩ := hs b
  exact ⟨FundamentalGroup.map i x a, (induced_composition i r x a).symm.trans ha⟩

end Based

/-!
## 9. From local sheets to lifted paths

A sheet over an open set U maps homeomorphically to U under the covering
projection. The fiber at x is the set of all points mapping to x. When
we want a nonempty fiber over every point we include surjectivity explicitly.

Lemma. A covering projection is continuous and open. Its fibers are discrete.

Proof. Each point has a sheet neighborhood on which projection is a
homeomorphism to an open set. This proves continuity locally. Intersect
an open set with the sheets, take its open images, and unite them. Each
sheet meets a fiber in at most one point, isolating that point in the fiber.
-/

section LiftingLab

variable {E X A D : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace A] [TopologicalSpace D]

theorem covering_is_open_and_continuous {p : E → X} (hp : IsCoveringMap p) :
    IsOpenMap p ∧ Continuous p :=
  ⟨hp.isOpenMap, hp.continuous⟩

theorem covering_fiber_discrete {p : E → X} (hp : IsCoveringMap p) (x : X) :
    DiscreteTopology (p ⁻¹' {x}) :=
  (hp x).discreteTopology_fiber

/-!
Theorem. Restricting a covering projection to the full preimage of a
subspace again gives a covering projection.

Proof. Intersect each evenly covered open set with the subspace and
each sheet with its inverse image. The original homeomorphisms restrict
to homeomorphisms between these relatively open pieces. If the original
projection was onto, every point of the subspace still has a preimage.
-/

theorem covering_restriction {p : E → X} (hp : IsCoveringMap p) (S : Set X) :
    IsCoveringMap (S.restrictPreimage p) :=
  hp.restrictPreimage S

omit [TopologicalSpace E] [TopologicalSpace X] in
theorem onto_restriction {p : E → X} (hs : Function.Surjective p) (S : Set X) :
    Function.Surjective (S.restrictPreimage p) := by
  intro x
  obtain ⟨e, he⟩ := hs x.val
  exact ⟨⟨e, show p e ∈ S from he.symm ▸ x.property⟩, Subtype.ext he⟩

/-!
Example. The angle map from the line to the unit circle is an onto covering.

Proof. An open arc of angular width less than one turn admits a continuous
angle coordinate. Its inverse image is the union of copies of that interval,
translated by integer multiples of 2π. They are disjoint sheets. Every
unit complex number has an argument, proving surjectivity.
-/

theorem angle_cover : IsCoveringMap Circle.exp ∧ Function.Surjective Circle.exp :=
  ⟨Circle.isCoveringMap_exp, Circle.exp_surjective⟩

/-!
Exercise. Prove that squaring on the unit circle is a covering. Generalize
to every positive integer power.

Hint. Divide angular coordinates by the exponent.

Solution. Over a sufficiently short arc choose a continuous argument θ.
The inverse branches for exponent n have angles (θ + 2πj) divided by n
for j from zero to n − 1. Distinct indices give disjoint sheets, and
any solution must be on one of them because equal angles modulo a turn
differ by an integer multiple of 2π. Each branch is continuous and inverts
the power map on its sheet. This proves surjectivity as well. At n equal
to two the sheets are related by a half turn.
-/

theorem power_cover (n : ℕ) [NeZero n] :
    IsCoveringMap (fun z : Circle ↦ z ^ n) ∧ Function.Surjective (fun z : Circle ↦ z ^ n) :=
  ⟨(Circle.isQuotientCoveringMap_npow n).isCoveringMap,
    (Circle.isQuotientCoveringMap_npow n).surjective⟩

theorem square_cover :
    IsCoveringMap (fun z : Circle ↦ z ^ 2) ∧ Function.Surjective (fun z : Circle ↦ z ^ 2) :=
  power_cover 2

/-!
Lemma. A path has a unique lift once a point over its starting value is chosen.

Proof. The preimages of evenly covered neighborhoods cover the interval.
A Lebesgue number for this open cover gives a finite subdivision whose
pieces map into single such neighborhoods. On the first piece invert the
sheet containing the chosen point. At each subsequent breakpoint the
previous endpoint selects the next sheet. Pasting gives continuity and
the agreement lemma of Chapter 5 proves uniqueness.
-/

theorem unique_path_lift {p : E → X} (hp : IsCoveringMap p)
    (γ : C(I, X)) (e : E) (h : γ 0 = p e) :
    ∃! Γ : C(I, E), p ∘ Γ = γ ∧ Γ 0 = e :=
  ⟨hp.liftPath γ e h, ⟨hp.liftPath_lifts γ e h, hp.liftPath_zero γ e h⟩,
    fun _ hΓ ↦ (hp.eq_liftPath_iff' h).mpr hΓ⟩

/-!
Theorem. A continuously parametrized family of paths lifts uniquely from
a continuous family of initial points.

Proof. Lift each path separately. Near one fixed parameter use a finite
subdivision as above. Each closed time segment is compact. By the tube
lemma the entire segment continues to map into the same evenly covered
neighborhood for nearby parameters. Continuity of the initial data lets
us restrict to parameters that start on the chosen sheet. On this first
piece the lift is a continuous inverse sheet applied to the family. Its
endpoint varies continuously, so repeat this restriction finitely often
and paste. Uniqueness holds path by path.
-/

theorem unique_homotopy_lift {p : E → X} (hp : IsCoveringMap p)
    (H : C(I × A, X)) (f : C(A, E)) (h : ∀ a, H (0, a) = p (f a)) :
    ∃! G : C(I × A, E), p ∘ G = H ∧ ∀ a, G (0, a) = f a :=
  ⟨hp.liftHomotopy H f h, ⟨hp.liftHomotopy_lifts H f h, hp.liftHomotopy_zero H f h⟩,
    fun G hG ↦ (hp.eq_liftHomotopy_iff' h G).mpr hG⟩

/-!
Theorem. Paths homotopic relative to their endpoints have lifts that
end together and are themselves homotopic relative to the endpoints,
provided their initial points coincide.

Proof. Lift the homotopy from one lifted path. Its two endpoint tracks
are continuous maps of an interval into discrete fibers and hence
constant. The final lifted path therefore has the prescribed starting
point. Uniqueness identifies it with the other lift.
-/

theorem lift_deformation {p : E → X} (hp : IsCoveringMap p)
    {a b : C(I, X)} (h : a.HomotopicRel b {0, 1}) (e : E)
    (ha : a 0 = p e) (hb : b 0 = p e) :
    hp.liftPath a e ha 1 = hp.liftPath b e hb 1 ∧
      (hp.liftPath a e ha).HomotopicRel (hp.liftPath b e hb) {0, 1} :=
  ⟨hp.liftPath_apply_one_eq_of_homotopicRel h e ha hb,
    hp.homotopicRel_liftPath h e ha hb⟩

/-!
Exercise. Show that following two compatible lifted paths in succession
lifts the concatenation of their projections.

Hint. The covering map acts on the output of the path. The clock changes
only its input.

Solution. At each time in the first half, projection of the concatenation
evaluates the first projected path at twice that time. In the second half
the same argument uses the second path at twice the time minus one.
The common endpoint makes these formulas agree at the join.
-/

theorem concatenate_lifts {p : E → X} (hp : IsCoveringMap p) {a b c : E}
    (α : Path a b) (β : Path b c) :
    (α.trans β).map hp.continuous = (α.map hp.continuous).trans (β.map hp.continuous) := by
  exact Path.map_trans α β hp.continuous

/-!
Workshop. Prove that the covering projection induces an injection of
fundamental groups. Then show that any path class transports its entire
initial fiber bijectively to the final fiber.

Hint. Lift a homotopy for the first assertion. Reverse a path for the second.

Solution. If projected loops are homotopic, lift their deformation from
the common starting point. The endpoint argument makes the original
loops homotopic. For transport, lifting the return path after the outward
path retraces the original lift by uniqueness. Reversing the argument
gives the other inverse law. Thus every path gives a bijection of fibers.

Scope. Transport along a chosen path requires no connectedness assumption.
To compare arbitrary fibers this way one needs paths between their base points.
-/

open CategoryTheory

theorem covering_injective_on_loops {p : E → X} (hp : IsCoveringMap p) (e : E) :
    Function.Injective (FundamentalGroup.map ⟨p, hp.continuous⟩ e) := by
  intro a b h
  apply End.ext
  exact hp.injective_path_homotopic_map e e (congrArg End.asHom h)

theorem covering_endpoint_bijection {p : E → X} (hp : IsCoveringMap p) {x y : X}
    (γ : Path.Homotopic.Quotient x y) : Function.Bijective (hp.monodromy γ) :=
  hp.monodromy_bijective γ

end LiftingLab

/-!
## 10. Detecting holes and comparing covers

A loop downstairs acts on the fiber by endpoint transport, called monodromy.
Now hold one starting point fixed and vary the loop. The set of possible
endpoints measures how much of the covering space can be reached.

Theorem. If the total space is path connected, endpoint transport from a
fixed starting point reaches every point of the target fiber. This also
works for distinct base endpoints.

Proof. Join the initial point upstairs to the requested point. Project
that path. Its unique lift from the selected start is the original path,
so the projected class has the desired endpoint.
-/

section Holes

open CategoryTheory FundamentalGroup Function

variable {X Y E D A : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace A]

theorem covering_endpoint_surjective {p : E → X} (hp : IsCoveringMap p) [PathConnectedSpace E]
    {x y : X} (e : p ⁻¹' {x}) :
    Function.Surjective (fun γ : Path.Homotopic.Quotient x y ↦ hp.monodromy γ e) := by
  intro z
  let Γ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e.val z.val)
  let γ := (Γ.map ⟨p, hp.continuous⟩).cast e.property.symm z.property.symm
  refine ⟨γ, hp.monodromy_eq_of_map_eq Γ ?_⟩
  exact ((Path.Homotopic.Quotient.cast_cast (Γ.map ⟨p, hp.continuous⟩)
    e.property.symm z.property.symm e.property z.property).trans
      (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm

/-!
Lemma. A loop class fixes a point of the fiber exactly when the class
belongs to the image of the fundamental group based at that point.

Proof. A lift that ends where it starts represents a loop upstairs.
Its projection recovers the original class. Conversely choose a loop
representing a preimage class. By uniqueness its projection lifts back
to that loop. The endpoint is unchanged by a based homotopy.
-/

set_option backward.isDefEq.respectTransparency.types false in
theorem monodromy_fixed_iff_induced_range {p : E → X} (hp : IsCoveringMap p)
    {x : X} (e : p ⁻¹' {x}) (γ : FundamentalGroup X x) :
    hp.monodromy γ.toPath e = e ↔ γ ∈ (mapOfEq ⟨p, hp.continuous⟩ e.property).range := by
  constructor
  · intro h
    refine ⟨.of ((hp.liftPathQuotient γ.toPath e).cast rfl (congrArg Subtype.val h.symm)), ?_⟩
    rw [mapOfEq_apply, Path.Homotopic.Quotient.map_cast, IsCoveringMap.map_liftPathQuotient]
    aesop
  · rintro ⟨a, rfl⟩
    refine hp.monodromy_eq_of_map_eq a.toPath ?_
    rw [mapOfEq_apply]
    change a.toPath.map ⟨p, hp.continuous⟩ =
      ((a.toPath.map ⟨p, hp.continuous⟩).cast e.property.symm e.property.symm).cast
        e.property e.property
    exact ((Path.Homotopic.Quotient.cast_cast _ e.property.symm e.property.symm
      e.property e.property).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm

/-!
Theorem. For a path-connected, locally path-connected domain A, a pointed
map f into the base lifts uniquely to a prescribed point e if and only if
its induced subgroup lies in the covering subgroup at e.

Proof. Projecting each loop of a lift gives the original image, which
proves necessity. For sufficiency, join the marked domain point to the
argument by a path, lift its image and take the endpoint. Another choice
gives a loop by reversal and concatenation. Its image lies in the subgroup,
so the endpoint lemma makes the two choices agree. On a small path-connected
neighborhood mapping inside an evenly covered set this formula is given by
one inverse sheet. Thus it is continuous. Chapter 5 gives uniqueness.
-/

theorem induced_range_le_of_lift {p : E → X} (hp : IsCoveringMap p)
    {f : C(A, X)} {a : A} {e : E} (he : p e = f a)
    (F : C(A, E)) (hFa : F a = e) (hF : p ∘ F = f) :
    (map f a).range ≤ (mapOfEq ⟨p, hp.continuous⟩ he).range := by
  have hcomp : (⟨p, hp.continuous⟩ : C(E, X)).comp F = f := DFunLike.coe_injective hF
  subst e
  subst f
  rintro _ ⟨γ, rfl⟩
  refine ⟨map F a γ, ?_⟩
  apply CategoryTheory.End.ext
  rw [mapOfEq_apply]
  change ((γ.toPath.map F).map ⟨p, hp.continuous⟩).cast rfl rfl =
    γ.toPath.map ((⟨p, hp.continuous⟩ : C(E, X)).comp F)
  rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.map_comp]

theorem lifting_criterion [PathConnectedSpace A] [LocallyPathConnectedSpace A]
    {p : E → X} (hp : IsCoveringMap p) {f : C(A, X)} {a : A} {e : E} (he : p e = f a) :
    (∃! F : C(A, E), F a = e ∧ p ∘ F = f) ↔
      (map f a).range ≤ (mapOfEq ⟨p, hp.continuous⟩ he).range := by
  refine ⟨fun ⟨F, hF, _⟩ ↦ induced_range_le_of_lift hp he F hF.1 hF.2, ?_⟩
  exact hp.existsUnique_continuousMap_lifts_of_range_le he

/-!
Example. For a simply connected, locally path-connected source every
choice of compatible marked points works.

Proof. Every source loop contracts, so its image is the identity class,
which lies in every subgroup. Apply the lifting criterion.
-/

theorem simply_connected_lift [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    {p : E → X} (hp : IsCoveringMap p) (f : C(A, X)) (a : A) (e : E)
    (he : p e = f a) : ∃! F : C(A, E), F a = e ∧ p ∘ F = f :=
  hp.existsUnique_continuousMap_lifts f a e he

/-!
Exercise. Let the total space be path connected and the base simply
connected. Show that the covering projection itself is a homeomorphism.

Hint. Compare the endpoints of paths starting at the same point upstairs.

Solution. Choose a point upstairs. To reach any base point lift a path to
it from the chosen projection. For injectivity, take two points of one
fiber and connect them upstairs. The projected loop contracts and therefore
its lift has the same endpoint as the constant lift. Thus the original
two points coincide. An open continuous bijection has continuous inverse.
-/

theorem simple_base_homeomorphism [PathConnectedSpace E] [SimplyConnectedSpace X]
    {p : E → X} (hp : IsCoveringMap p) : IsHomeomorph p := by
  have hs : Function.Surjective p := by
    obtain ⟨a⟩ := (inferInstance : Nonempty E)
    intro x
    let γ := PathConnectedSpace.somePath (p a) x
    exact ⟨hp.liftPath γ a γ.source 1, (congrFun (hp.liftPath_lifts γ a γ.source) 1).trans γ.target⟩
  have hi : Function.Injective p := by
    intro a b hab
    let u : p ⁻¹' {p a} := ⟨a, rfl⟩
    let v : p ⁻¹' {p a} := ⟨b, hab.symm⟩
    obtain ⟨γ, hγ⟩ := covering_endpoint_surjective hp u v
    have hr : γ = Path.Homotopic.Quotient.refl (p a) := Subsingleton.elim _ _
    change hp.monodromy γ u = v at hγ
    rw [hr, hp.monodromy_refl] at hγ
    exact congrArg Subtype.val hγ
  exact ⟨hp.continuous, hp.isOpenMap, hi, hs⟩

/-!
Theorem. Two simply connected, locally path-connected covering spaces of
the same base are equivalent over that base once compatible points have
been chosen.

Proof. Lift each projection through the other, prescribing the corresponding
marked point. Each composite is a lift of the same projection as the identity,
with the same value at its marked point. Uniqueness proves both inverse laws.
-/

theorem universal_pair [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    [SimplyConnectedSpace D] [LocallyPathConnectedSpace D] {p : E → X} {q : D → X}
    (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (a : E) (b : D) (h : q b = p a) :
    ∃ F : E ≃ₜ D, F a = b ∧ q ∘ F = p := by
  obtain ⟨f, hf, _⟩ := simply_connected_lift hq ⟨p, hp.continuous⟩ a b h
  obtain ⟨g, hg, _⟩ := simply_connected_lift hp ⟨q, hq.continuous⟩ b a h.symm
  exact inverse_lifts hp hq a b f g hf hg

/-!
Workshop. In a path-connected cover show that evaluating a deck transformation
at a single point determines it. For a simply connected, locally path-connected
cover show that the evaluation reaches every point of that fiber.

Hint. Interpret the desired transformation as a comparison of the covering
with itself, using different marked points.

Solution. Every deck transformation projects to the same map. Agreement at
one point therefore implies agreement everywhere. For existence prescribe
the given point and any proposed image in the same fiber as the two
marked points in the preceding theorem. The resulting equivalence is a
deck transformation sending the first to the second.

Scope. A simply connected total space suffices for the transitivity argument
with local path connectedness. No claim is made that every cover has this
transitivity property.
-/

variable {p : E → X}

def deckEvaluation {x : X} (a : p ⁻¹' {x}) (g : deck p) : p ⁻¹' {x} :=
  ⟨g • a.val, (deck.proj_smul g a.val).trans a.property⟩

theorem deck_evaluation_injective [PathConnectedSpace E] (hp : IsCoveringMap p)
    {x : X} (a : p ⁻¹' {x}) : Injective (deckEvaluation a) := by
  intro g h he
  apply Subtype.ext
  apply Homeomorph.ext
  exact congrFun (hp.eq_of_comp_eq g.val.continuous h.val.continuous
    (g.property.trans h.property.symm) a.val (congrArg Subtype.val he))

theorem universal_deck_evaluation_surjective [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) {x : X} (a : p ⁻¹' {x}) :
    Surjective (deckEvaluation a) := by
  intro b
  obtain ⟨g, hgab, hg⟩ := universal_pair hp hp a.val b.val
    (b.property.trans a.property.symm)
  exact ⟨⟨g, hg⟩, Subtype.ext hgab⟩

theorem universal_deck_evaluation_bijective [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) {x : X} (a : p ⁻¹' {x}) : Bijective (deckEvaluation a) :=
  ⟨deck_evaluation_injective hp a, universal_deck_evaluation_surjective hp a⟩

end Holes

/-!
## 11. The disk and the torus

The unit circle can be viewed as real angles modulo one full turn. Its
fundamental group detects a hole in a space by ruling out certain retractions.

Theorem. At any base point the fundamental group of the complex unit
circle is isomorphic to the additive integers.

Proof. Lift a loop to a real angle starting at an argument of the base
point. The final angle differs from the initial one by an integer multiple
of 2π. Chapter 1 gives classification and addition of these integers.
Equivalently the deck translations are the multiples of 2π. Sending that
multiple to its coefficient gives the isomorphism. The multiplicative
notation on the target encodes ordinary integer addition.
-/

section Shapes

open CategoryTheory

variable {Y : Type*} [TopologicalSpace Y]

noncomputable def circle_fundamental_group (x : Circle) :
    FundamentalGroup Circle x ≃* Multiplicative ℤ :=
  (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv
    ⟨Complex.arg (x : ℂ), Circle.exp_arg x⟩).trans
    (MulOpposite.opMulEquiv.symm.trans
      (AddSubgroup.zmultiplesEquivInt (by positivity : 2 * Real.pi ≠ 0)).toMultiplicative)

/-!
Lemma. The circle cannot be a retract of a simply connected space.

Proof. An inclusion with a left inverse induces an injection by Chapter 8.
The target group has one element. But the circle has distinct elements
corresponding to zero and one, so no such injection exists.
-/

theorem circle_not_retract_of_simply_connected [SimplyConnectedSpace Y]
    (i : C(Circle, Y)) (r : C(Y, Circle)) :
    r.comp i ≠ ContinuousMap.id Circle := by
  intro h
  let e := circle_fundamental_group (1 : Circle)
  have hi := retract_induced_injective i r h (1 : Circle)
  have he : e.symm (Multiplicative.ofAdd (0 : ℤ)) =
      e.symm (Multiplicative.ofAdd (1 : ℤ)) :=
    hi (Subsingleton.elim _ _)
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (by simpa using congrArg (fun z ↦ (e z).toAdd) he)

/-!
Exercise. Can we continuously send the closed unit disk to its boundary
while fixing every boundary point?

Hint. The disk contains every segment between its points.

Solution. The inclusion is continuous because it preserves the underlying
complex coordinate. Contract the disk along segments to its center.
Contractibility implies simple connectedness, so the lemma rules out a
continuous map back with identity composite.
-/

noncomputable abbrev Disk := Metric.closedBall (0 : ℂ) 1

noncomputable def circle_inclusion : C(Circle, Disk) where
  toFun x := ⟨x, Metric.mem_closedBall.mpr (by simp)⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

theorem disk_no_retraction (r : C(Disk, Circle)) :
    r.comp circle_inclusion ≠ ContinuousMap.id Circle := by
  let _ : ContractibleSpace Disk := Metric.contractibleSpace_closedBall (by norm_num)
  exact circle_not_retract_of_simply_connected circle_inclusion r

/-!
Theorem. The fundamental group of a product is the direct product of
the two fundamental groups, using the corresponding base points.

Proof. Project any loop to the two factors. This respects multiplication
since projection commutes with the two halves of concatenation. In reverse
pair two representative loops at each time. Pairing homotopies gives a
homotopy in the product, making this operation independent of representatives.
Projection and pairing undo one another on both sides.
-/

variable {X : Type*} [TopologicalSpace X]

noncomputable def product_fundamental_group (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃* FundamentalGroup X x × FundamentalGroup Y y where
  toFun a := (FundamentalGroup.map ContinuousMap.fst (x, y) a,
    FundamentalGroup.map ContinuousMap.snd (x, y) a)
  invFun a := FundamentalGroup.fromPath (Path.Homotopic.prod a.1.toPath a.2.toPath)
  left_inv a := by
    apply End.ext
    exact Path.Homotopic.prod_projLeft_projRight a.toPath
  right_inv a := by
    apply Prod.ext
    · apply End.ext
      exact Path.Homotopic.projLeft_prod a.1.toPath a.2.toPath
    · apply End.ext
      exact Path.Homotopic.projRight_prod a.1.toPath a.2.toPath
  map_mul' a b := Prod.ext (map_mul _ _ _) (map_mul _ _ _)

/-!
Workshop. Determine the fundamental group of the torus presented as a
product of circles. Prove that the two winding numbers classify its loops.

Hint. Which two winding numbers can be measured independently?

Solution. Project onto the two coordinates, apply the circle isomorphism
to each and obtain an ordered pair of integers. Every pair occurs by taking
the product of the two affine loops. The inverse in the product theorem
shows the pair determines the original class. Thus two classes agree
exactly when their images under the resulting isomorphism agree.

Scope. Here the torus is the product of two circles. Chapter 4 constructed
a polygon quotient independently. This calculation uses the product model.
-/

noncomputable def torus_fundamental_group (x y : Circle) :
    FundamentalGroup (Circle × Circle) (x, y) ≃* Multiplicative ℤ × Multiplicative ℤ :=
  (product_fundamental_group x y).trans
    (MulEquiv.prodCongr (circle_fundamental_group x) (circle_fundamental_group y))

theorem torus_winding_classification (x y : Circle)
    (γ δ : FundamentalGroup (Circle × Circle) (x, y)) :
    torus_fundamental_group x y γ = torus_fundamental_group x y δ ↔ γ = δ :=
  (torus_fundamental_group x y).injective.eq_iff

end Shapes

/-!
## 12. Free groups and the index of a subgroup

A free group on a set of letters consists of reduced words in letters and
their inverses. Multiplication concatenates and cancels neighboring inverse
pairs. Any choice of images for the letters determines a unique homomorphism.
A free basis is a choice of letters giving this description of a group.
A right coset of H is the set of all products hg for fixed g and h in H.
The index counts these cosets. Lean's natural-valued index is zero if there
are infinitely many.

Theorem. Every subgroup H of a free group is free. In particular a free
basis exists even when the generating alphabet is infinite.

Proof. Form a graph with one vertex per right coset. Each letter gives an
oriented edge from a coset to the coset obtained by multiplying by the
letter on the right. A word traces a walk. At the vertex H a walk closes
exactly when its word lies in H. Reducing a word cancels consecutive
oppositely traversed copies of an edge. Choose a spanning tree rooted at H.
For each oriented letter edge outside the tree, go from the root to its
start along the tree, cross it and return along the tree. Every closed
walk is a product of these loops and their inverses, by inserting a tree
return and its reverse at each intermediate vertex. Tree edges contribute
nothing. Conversely reading only the traversals of edges outside the tree
respects cancellation and recovers each generator. This gives a free basis.
The formal proof invokes Mathlib's corresponding theorem for free groupoids.
-/

section Free

universe u

variable {G : Type u} [Group G]

theorem subgroup_of_free_is_free [IsFreeGroup G] (H : Subgroup G) : IsFreeGroup H :=
  H.isFreeGroupOfIsFreeGroup

theorem subgroup_has_free_basis [IsFreeGroup G] (H : Subgroup G) :
    ∃ ι : Type u, Nonempty (FreeGroupBasis ι H) :=
  (subgroup_of_free_is_free H).nonempty_basis

/-!
Lemma. A subgroup of finite index k in a group generated by d elements
has a finite generating set of at most kd elements. In particular its
rank, the smallest size of a finite generating set, has this bound when
d is the ambient rank.

Proof. Pick a representative r for each right coset, choosing one for
H itself to be the identity. For every generator a and representative r
form ra times the inverse of the representative of Hra. This belongs to
H. For a word representing an element of H, insert the inverse of the
representative of each successive prefix followed by that representative.
Each resulting factor is one of the proposed elements or the inverse of
one from the reverse step. The first and last representatives are the
identity. There are at most kd choices.
-/

theorem finite_index_subgroup_is_finitely_generated (H : Subgroup G)
    [Group.FG G] [H.FiniteIndex] : Group.FG H :=
  H.fg_of_index_ne_zero

theorem finite_index_subgroup_rank_bound (H : Subgroup G)
    [Group.FG G] [H.FiniteIndex] : Group.rank H ≤ H.index * Group.rank G :=
  H.rank_le_index_mul_rank

/-!
Workshop. In the free group on two letters, construct a quotient that
erases the first letter and detects every power of the second. Verify
that the quotient has a section.

Hint. Use the universal property with a one-letter target.

Solution. Send the first letter to the identity and the second to the
unique generator of the one-letter free group. Map this generator back
to the second letter. The composite fixes the unique generator and hence
every reduced word. In particular the projection is onto.
-/

theorem erase_first_letter :
    ∃ π : FreeGroup Bool →* FreeGroup Unit, π (FreeGroup.of false) = 1 ∧
      π (FreeGroup.of true) = FreeGroup.of () ∧
      ∃ s : FreeGroup Unit →* FreeGroup Bool, π.comp s = MonoidHom.id _ := by
  let π : FreeGroup Bool →* FreeGroup Unit :=
    FreeGroup.lift fun b ↦ if b then FreeGroup.of () else 1
  let s : FreeGroup Unit →* FreeGroup Bool := FreeGroup.lift fun _ ↦ FreeGroup.of true
  refine ⟨π, by simp [π], by simp [π], s, ?_⟩
  apply FreeGroup.ext_hom
  intro a
  cases a
  simp [π, s]

/-!
Exercise. In this two-letter group prove that the subgroup generated by
the first letter has infinite index.

Hint. Compare the images of representatives of a single right coset
under the projection just constructed.

Solution. The subgroup maps to the identity, so each right coset has
only one image. The projection is onto an infinite cyclic group, forcing
infinitely many distinct cosets. Lean expresses this through divisibility
of indices under a surjection. The image subgroup has index zero in the
natural-valued convention, and only zero is divisible by zero.

Scope. Freeness holds without an index restriction. The numerical bound
uses finite index and finite generation. It is an upper bound and does
not assert the exact finite-index rank formula.
-/

theorem first_generator_has_infinite_index :
    (Subgroup.closure {FreeGroup.of false}).index = 0 := by
  obtain ⟨π, hπ, _, s, hs⟩ := erase_first_letter
  have hsurj : Function.Surjective π := fun x ↦ ⟨s x, DFunLike.congr_fun hs x⟩
  let H : Subgroup (FreeGroup Bool) := Subgroup.closure {FreeGroup.of false}
  have hmap : H.map π = ⊥ := by
    apply le_antisymm _ bot_le
    rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    simp [hπ]
  have : Infinite (FreeGroup Unit) :=
    Infinite.of_injective _ FreeGroup.mulEquivIntOfUnique.symm.injective
  have hd := H.index_map_dvd hsurj
  rw [hmap, Subgroup.index_bot, Nat.card_eq_zero_of_infinite, zero_dvd_iff] at hd
  exact hd

end Free

end MathBooks.Loops
