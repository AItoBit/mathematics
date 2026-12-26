-- Adapted and extended proofs from AItoBit/mathematics, third year, chapters 9–14.
-- Source revision 18864285e68a6fa27bd9a294659cf79518f14324 (Apache-2.0).
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.PushoutI
import Mathlib.Topology.Covering.Deck
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Order.IntermediateValue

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

Solution. The retractions agree on the identity map of H. Their extension is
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

end MathBooks.Loops
