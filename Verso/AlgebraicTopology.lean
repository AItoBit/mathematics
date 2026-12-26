import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

set_option doc.verso true

noncomputable section
open scoped unitInterval
namespace Atlas


/-!
# Algebraic Topology

Read each statement first. For a problem, pause at the hint and try to construct the argument. Each solution is followed by its formal proof.

*1.* Spaces and continuous maps. *2.* Paths and components. *3.* Homotopies of maps and paths. *4.* Inverses up to homotopy. *5.* Retractions and contractions. *6.* The groupoid of paths. *7.* The fundamental group. *8.* Simple connectivity. *9.* Lifts and winding on a cycle. *10.* Oriented chains. *11.* Cycles and boundaries. *12.* A triangle with one vertex. *13.* Exact sequences. *14.* Maps on homology. *15.* Singular homology and retractions. *16.* Dual maps and cochains. *17.* Potentials and path integrals. *18.* Splitting a coefficient sequence. *19.* A periodic resolution. *20.* Cup products on ordered simplices. *21.* Cubes as iterated loops. *22.* Why higher groups commute. *23.* Maps between homotopy classes.
-/

/-!
## 1. Spaces and continuous maps

Imagine observing a point in the plane through a sensor that reports just its first coordinate. An open interval of readings corresponds to an entire strip of possible positions. Pulling a region back from the readings to the positions is the basic test of continuity.

A topology on a set $`X` is a collection of subsets called open sets. Both $`\varnothing` and $`X` must be open. Arbitrary unions and finite intersections of open sets must be open. A closed set is a complement of an open set. On the real line we use the usual topology, where every point of an open set lies inside an open interval contained in that set.

A map $`f:X\to Y` is continuous when $`f^{-1}(U)=\{x\mid f(x)\in U\}` is open in $`X` whenever $`U` is open in $`Y`. This preimage makes sense even for maps that have no inverse. We write $`C(X,Y)` for continuous maps.

*Scope.* General topological spaces. Products and subspaces carry their usual topologies.
-/

/-!
### Lemma 1.1 — Continuity survives composition

Let $`f:X\to Y` and $`g:Y\to Z` be continuous. Show that their composite $`g\circ f`, defined by $`x\mapsto g(f(x))`, is continuous.

*Proof.* Start with an open set $`U` in the last space $`Z`. Because $`g` is continuous, $`g^{-1}(U)` is open in $`Y`. It is now legitimate to use the continuity of $`f`. This makes $`f^{-1}(g^{-1}(U))` open in $`X`.

$$`(g\circ f)^{-1}(U)=f^{-1}(g^{-1}(U)).`

To see the equality, test any $`x`. Membership on either side says precisely that $`g(f(x))\in U`. We have shown that every open set in $`Z` has open preimage under the composite.

*Reading note.* Preimages travel back through the maps. The order in which you check openness is consequently determined by the target.
-/

section
variable {X Y Z : Type*}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

lemma openComposite {f : X → Y} {g : Y → Z}
    (hf : Continuous f) (hg : Continuous g) : Continuous (g ∘ f) := by
  apply continuous_def.mpr
  intro U hU
  exact (hU.preimage hg).preimage hf

/-!
### Theorem 1.2 — Testing with closed sets

Prove that $`f:X\to Y` is continuous if and only if $`f^{-1}(F)` is closed in $`X` for every closed $`F` in $`Y`.

*Proof.* Preimages commute with complements. Indeed $`x` maps outside a set exactly when it fails to belong to its preimage. Thus $`f^{-1}(Y\setminus F)=X\setminus f^{-1}(F)`.

If $`f` is continuous and $`F` is closed, the left side is open, so the preimage of $`F` is closed. Conversely, suppose closed sets have closed preimages. For an open set $`U`, apply the hypothesis to the closed complement of $`U`. Its preimage is closed and equals the complement of $`f^{-1}(U)`. Hence $`f^{-1}(U)` is open.

*Reading note.* The first direction in Lean uses the library result for closed preimages. The second explicitly supplies the complement to the hypothesis.
-/

theorem closedCriterion {f : X → Y} :
    Continuous f ↔ ∀ F : Set Y, IsClosed F → IsClosed (f ⁻¹' F) := by
  constructor
  · intro hf F hF
    exact hF.preimage hf
  · intro h
    apply continuous_def.mpr
    intro U hU
    exact isClosed_compl_iff.mp (h Uᶜ hU.isClosed_compl)

/-!
### Example 1.3 — A sensor that forgets a coordinate

Give $`X\times Y` the product topology, in which open sets are unions of rectangles $`U\times V` with both factors open. For an open $`U` in $`X`, prove that the strip of pairs whose first coordinate lies in $`U` is open.

*Solution.* The test on the first coordinate imposes no condition on the second coordinate. The entire set of acceptable inputs is therefore $`U\times Y`. Since $`Y` itself is open, this strip is one of the open rectangles generating the product topology.

Equivalently, the strip is the preimage of $`U` under the first projection $`(x,y)\mapsto x`. The rectangle argument proves this projection is continuous, which is the form used in the code.

*Reading note.* Swapping the roles of the coordinates gives the corresponding test on the second coordinate.
-/

theorem openStrip {U : Set X} (h : IsOpen U) :
    IsOpen {p : X × Y | p.1 ∈ U} :=
  h.preimage continuous_fst

/-!
### Theorem 1.4 — Building a two-coordinate map

For functions $`f:X\to Y` and $`g:X\to Z`, prove that $`x\mapsto(f(x),g(x))` is continuous exactly when $`f` and $`g` are both continuous.

*Proof.* If the paired map is continuous, compose with the two coordinate projections. Each projection is continuous by the strip argument, so both resulting maps are continuous. These two composites recover $`f` and $`g`.

Conversely, take a basic open rectangle $`U\times V` in the target. Its preimage is $`f^{-1}(U)\cap g^{-1}(V)`, a finite intersection of open subsets of $`X`. An arbitrary open set of the product is a union of such rectangles. Preimages commute with unions, so its preimage is open as well.

*Reading note.* This criterion will let us construct motions depending on a time and a point by checking their coordinates separately.
-/

theorem pairedContinuous (f : X → Y) (g : X → Z) :
    Continuous (fun x => (f x, g x)) ↔ Continuous f ∧ Continuous g := by
  constructor
  · intro h
    exact ⟨continuous_fst.comp h, continuous_snd.comp h⟩
  · rintro ⟨hf, hg⟩
    exact hf.prodMk hg

/-!
### Theorem 1.5 — Restricting the target

A subset $`A\subseteq Y` has the subspace topology, whose open sets are $`A\cap U` for $`U` open in $`Y`. Suppose $`f:X\to Y` lands in $`A`. Show that the same rule defines a continuous map $`X\to A` precisely when $`f` is continuous into $`Y`.

*Proof.* Write $`r:X\to A` for the restricted map and $`i:A\to Y` for inclusion. The inclusion is continuous because the preimage of $`U` is $`A\cap U`. Thus continuity of $`r` implies continuity of $`i\circ r=f`.

Conversely, if $`f` is continuous, the preimage under $`r` of $`A\cap U` equals $`f^{-1}(U)` because $`f(x)\in A` already. This is open, proving continuity of $`r`.

*Reading note.* The Lean pair inside the map stores a value and evidence of its membership in $`A`.
-/

theorem subspaceLift {A : Set Y} {f : X → Y} (h : ∀ x, f x ∈ A) :
    Continuous (fun x => (⟨f x, h x⟩ : A)) ↔ Continuous f := by
  constructor
  · intro hf
    exact continuous_subtype_val.comp hf
  · intro hf
    exact hf.subtype_mk h

/-!
### Exercise 1.6 — When every map works

In the discrete topology every subset is open. If $`X` is discrete, prove that every function $`f:X\to Y` is continuous for every topology on $`Y`.

*Hint.* Where does the preimage of an open set live?

*Solution.* Choose any open $`U` in $`Y`. The set of all $`x` with $`f(x)\in U` is a subset of $`X`, regardless of how the function was defined. The discrete topology makes that subset open. Since this works for each open $`U`, the map passes the continuity test.

The Lean proof keeps the open set as an argument and discards the proof of its openness. The source hypothesis already tells us everything needed about its preimage.

*Reading note.* The direction matters. If the target is discrete, preimages of individual points would have to be open in the source.
-/

theorem discreteSource [DiscreteTopology X] (f : X → Y) :
    Continuous f :=
  continuous_def.mpr fun U _ => isOpen_discrete (f ⁻¹' U)

/-!
### Exercise 1.7 — Closed solution sets

Let $`f:X\to Y` be continuous and suppose $`\{y\}` is closed in $`Y`. Prove that the fiber over $`y`, namely the solution set of $`f(x)=y`, is closed.

*Hint.* Express the equation as membership in a subset of the target.

*Solution.* A point $`x` solves the equation precisely when $`f(x)` belongs to the singleton $`\{y\}`. This identifies the solution set as $`f^{-1}(\{y\})`. The closed-set criterion for continuity now applies directly to the given closed singleton.

This reasoning does not involve choosing a solution. The argument still goes through when the fiber is empty. Nor is there any reason to expect the solution to be unique.

*Reading note.* In an arbitrary topological space, closedness of singletons is an extra property. The hypothesis singles out the only singleton needed.
-/

theorem fiberClosed {f : X → Y} (hf : Continuous f) {y : Y}
    (hy : IsClosed ({y} : Set Y)) :
    IsClosed {x | f x = y} :=
  hy.preimage hf

/-!
### Workshop 1.8 — Certifying a homeomorphism

A homeomorphism is a continuous bijection with continuous inverse. A map is open if it sends every open set to an open set. Prove that a continuous open bijection $`e:X\to Y` defines a homeomorphism with forward map $`e`.

*Hint.* For open $`U\subseteq X`, relate the preimage of $`U` under the inverse to the image of $`U` under $`e`.

*Solution.* Write $`r=e^{-1}` for the inverse function. If $`r(y)\in U`, then $`y=e(r(y))` belongs to $`e(U)`. Conversely, if $`y=e(x)` for $`x\in U`, then $`r(y)=x\in U`. Thus $`r^{-1}(U)=e(U)`.

The right side is open by the open-map hypothesis. Consequently the inverse is continuous. Together with the given forward continuity and bijection this supplies the homeomorphism.

*Reading note.* The two inverse identities enter in opposite directions of the set equality.
-/

theorem openBijection (e : X ≃ Y) (he : Continuous e) (h : IsOpenMap e) :
    ∃ k : X ≃ₜ Y, ∀ x, k x = e x := by
  have inv : Continuous e.symm := by
    apply continuous_def.mpr
    intro U hu
    have H : e.symm ⁻¹' U = e '' U := by
      ext y
      constructor
      · intro hy
        exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
    rw [H]
    exact h U hu
  exact ⟨⟨e, he, inv⟩, fun _ => rfl⟩
end

/-!
## 2. Paths and components

Can a moving point get from $`x` to $`z` without leaving a given region? A single formula for the trip may be hard to find. It can be enough to reach a meeting point $`y` and have a second route ready from there.

Write $`I=[0,1]` with its usual subspace topology. A path $`p` from $`x` to $`y` in $`X` is a continuous map $`p:I\to X` satisfying $`p(0)=x` and $`p(1)=y`. A loop has equal endpoints. We say $`x` and $`y` are joined if such a path exists. The path component $`C_x` is the set of points joined to $`x`.

A path-connected space is nonempty and every two points in it are joined. For a subset $`A` we require all paths to stay in $`A`. This is precisely path connectedness using the subspace topology. Lean writes the endpoints in the type of the path, so using a route in the wrong direction gives a type mismatch.

*Scope.* Paths have domain $`[0,1]`. Path-connected spaces are required to be nonempty.
-/

/-!
### Lemma 2.1 — Running a path backward

If $`p` runs from $`x` to $`y`, define $`\bar p(t)=p(1-t)`. Verify that $`\bar p` runs from $`y` to $`x` and that $`\bar{\bar p}=p` as parametrized paths.

*Proof.* The function $`t\mapsto 1-t` is continuous on $`I` and lands in $`I`. Composing with $`p` therefore gives a continuous path. At time zero we read $`p(1)=y`, and at time one we read $`p(0)=x`.

Repeating the reversal evaluates $`p` at $`1-(1-t)=t`. Thus the twice reversed path takes the same value at every time as the original. The Lean path carries its endpoint identities, so we can obtain both of them from the reversed path itself.

*Reading note.* The notation $`\bar p` reverses travel time. It does not require the path to be a bijection.
-/

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {x y z : X}

lemma reverseEnds (p : Path x y) :
    p.symm 0 = y ∧ p.symm 1 = x ∧ p.symm.symm = p :=
  ⟨p.symm.source, p.symm.target, p.symm_symm⟩

/-!
### Theorem 2.2 — Meeting at half time

For paths $`p:x\to y` and $`q:y\to z`, traverse $`p` at double speed on the first half of $`I`, then $`q` at double speed on the second. Show that this concatenated path $`p*q` takes the value $`y` at $`1/2`.

*Proof.* The rule on the first half is $`p(2t)` and the rule on the second half is $`q(2t-1)`. At the shared endpoint the two formulas give $`p(1)` and $`q(0)`, both equal to $`y`. This is the compatibility that makes gluing possible.

Lean's concatenation uses the first formula when $`t\leq1/2`. Substitute $`t=1/2` and identify the resulting point of $`I` with $`1` by equality of the underlying real numbers. The target equation for $`p` finishes the proof.

*Reading note.* Here and below a continuous map on each of two closed pieces agreeing on their overlap is continuous on the union. A closed preimage is a union of two relatively closed pieces, each closed in the union.
-/

theorem seamValue (p : Path x y) (q : Path y z) :
    (p.trans q) (⟨1/2, by constructor <;> norm_num⟩ : I) = y := by
  rw [Path.trans_apply, dif_pos le_rfl]
  convert p.target using 2
  apply Subtype.ext
  change 2 * (1/2 : ℝ) = 1
  norm_num

/-!
### Theorem 2.3 — Reachability is an equivalence

Prove that being joined by a path is an equivalence relation on any space $`X`.

*Proof.* Reflexivity comes from the constant path at $`x`. To see its continuity, the preimage of any open set is either $`I` or the empty set, and both are open in $`I`. For symmetry, reverse any path witnessing that $`x` is joined to $`y`.

For transitivity choose paths from $`x` to $`y` and from $`y` to $`z`. The half-time construction gives continuous pieces that agree at the join and takes values $`x` and $`z` at the two ends of the full interval. This produces a path from $`x` to $`z`.

*Reading note.* The path components are the equivalence classes of this relation. Membership records existence, with no particular route singled out.
-/

theorem reachEquivalence : Equivalence (Joined (X := X)) :=
  ⟨Joined.refl, fun h => h.symm, fun h k => h.trans k⟩

/-!
### Example 2.4 — A path inside its own clock

Treat the interval $`I` as a space in its own right. Exhibit a path joining its two endpoints.

*Solution.* The path is the identity $`p(t)=t`. Its values belong to $`I` because its inputs do. The preimage of any open subset of $`I` is that very subset, so the identity is continuous for the subspace topology. At time zero its value is zero and at time one its value is one.

The code first bundles the identity and its continuity proof. It then supplies the two endpoint equations and packages the resulting path as a witness to reachability.

*Reading note.* The time interval and the target interval coincide here. More generally a path can have values in a space with no numerical coordinates at all.
-/

theorem intervalRoute : Joined (0 : I) (1 : I) :=
  ⟨⟨⟨id, continuous_id⟩, rfl, rfl⟩⟩

/-!
### Theorem 2.5 — Two components with a common stop

Suppose $`z\in C_x` and $`z\in C_y`. Prove $`C_x=C_y`.

*Proof.* A path from $`x` to $`z` followed by the reverse of a path from $`y` to $`z` joins $`x` to $`y`. If $`w\in C_y`, append a path from $`y` to $`w`. The resulting route shows $`w\in C_x`. Thus $`C_y\subseteq C_x`.

Reverse the route between $`x` and $`y` to obtain the opposite inclusion. The Lean proof packages these two inclusions in the fact that joined points have equal components. It identifies each component with $`C_z`.

*Reading note.* To show two path components are disjoint, it therefore suffices to show they are distinct.
-/

theorem commonStop (hx : z ∈ pathComponent x)
    (hy : z ∈ pathComponent y) : pathComponent x = pathComponent y :=
  (pathComponent_congr hx).symm.trans (pathComponent_congr hy)

/-!
### Exercise 2.6 — Mapping a whole component

For a continuous $`f:X\to Y`, prove $`f(C_x)\subseteq C_{f(x)}`.

*Hint.* A point of the left side has the form $`f(y)` for some $`y` joined to $`x`. What is the path in $`Y`?

*Solution.* Take a path $`p` from $`x` to $`y`. The composite $`f\circ p` is continuous by the composition lemma. Its endpoints are $`f(p(0))=f(x)` and $`f(p(1))=f(y)`. Thus $`f(y)` belongs to the path component of $`f(x)`.

Every member of $`f(C_x)` has at least one such representative $`y`. Choosing a representative for each membership proof gives the stated inclusion.

*Reading note.* The codomain may have paths that are unavailable in the domain. The argument needs no claim that every target path lifts.
-/

theorem mapComponent {f : X → Y} (hf : Continuous f) :
    f '' pathComponent x ⊆ pathComponent (f x) := by
  rintro _ ⟨y, ⟨p⟩, rfl⟩
  exact ⟨p.map hf⟩

/-!
### Exercise 2.7 — Mapping a return trip

Let $`p:x\to y` and $`q:y\to z` be paths and $`f:X\to Y` continuous. Prove that mapping the reversal of $`p*q` gives the reversal of $`(f\circ p)*(f\circ q)`.

*Hint.* First move $`f` through the reversal, then through the concatenation.

*Solution.* At time $`t`, applying $`f` to the reversal of any path $`r` gives $`f(r(1-t))`. This is exactly the reversal of $`f\circ r`. Apply this observation to $`r=p*q`.

The path $`f\circ(p*q)` has value $`f(p(2t))` for $`t\leq1/2` and $`f(q(2t-1))` afterward. These are precisely the two formulas for the concatenation of the mapped paths. Reversing this equality gives the desired result.

*Reading note.* The two parameter rules agree at every time, so we obtain an equality of actual paths.
-/

theorem reverseAfterMap (p : Path x y) (q : Path y z)
    {f : X → Y} (hf : Continuous f) :
    (p.trans q).symm.map hf = ((p.map hf).trans (q.map hf)).symm := by
  rw [← Path.map_symm, Path.map_trans]

/-!
### Theorem 2.8 — A continuous surjection carries paths

If $`X` is path connected and $`f:X\to Y` is continuous and onto, show that $`Y` is path connected.

*Proof.* First transport a point of $`X` through $`f` to establish that $`Y` is nonempty. Now take arbitrary $`a,b\in Y`. Surjectivity supplies $`u,v\in X` with $`f(u)=a` and $`f(v)=b`.

Path connectedness gives a path in $`X` from $`u` to $`v`. Composing this path with $`f` gives a path from $`a` to $`b`. We have checked precisely the two requirements, nonemptiness and a path for every pair.

*Reading note.* Only the endpoints were lifted to $`X`. We were free to choose a new path between their lifts.
-/

theorem imageConnected [PathConnectedSpace X] {f : X → Y}
    (hf : Continuous f) (onto : Function.Surjective f) :
    PathConnectedSpace Y := by
  apply (pathConnectedSpace_iff Y).mpr
  refine ⟨Nonempty.map f inferInstance, ?_⟩
  intro a b
  obtain ⟨u, rfl⟩ := onto a
  obtain ⟨v, rfl⟩ := onto b
  exact ⟨(PathConnectedSpace.somePath u v).map hf⟩

/-!
### Workshop 2.9 — Joining two accessible regions

Let $`A,B\subseteq X` be path-connected subsets with a point in common. Show that $`A\cup B` is path connected.

*Hint.* Choose one meeting point in advance. Route each trip through that point.

*Solution.* Fix $`w\in A\cap B`. It already witnesses nonemptiness of the union. For any starting point $`u\in A\cup B`, choose one of the two regions containing it. Within that region choose a path from $`u` to $`w`, which is possible because $`w` belongs to both regions.

For the destination $`v` do the same, then reverse its path. Joining the first leg to the reversed second leg gives a continuous path from $`u` to $`v`. Every point of each leg lies in the union. The library union lemma uses precisely these hypotheses.

*Reading note.* The two regions need not be open or closed. The gluing occurs on closed halves of the time interval.
-/

theorem glueRoutes {A B : Set X} (hA : IsPathConnected A)
    (hB : IsPathConnected B) (h : (A ∩ B).Nonempty) :
    IsPathConnected (A ∪ B) :=
  hA.union hB h
end

/-!
## 3. Homotopies of maps and paths

Think of bending a wire while its two ends remain attached to pins. At each instant the wire traces a path. Following one painted point on the wire describes a second path, now in the direction of deformation. The two time variables have different jobs.

For continuous $`f,g:X\to Y`, a homotopy from $`f` to $`g` is a continuous map $`H:I\times X\to Y` satisfying $`H(0,x)=f(x)` and $`H(1,x)=g(x)`. Write $`f\simeq g` when such a motion exists. Continuity in the pair of variables is required. The order of the arguments puts deformation time first.

For two paths $`p,q:x\to y`, a path homotopy is a homotopy $`F:I\times I\to X` with $`F(s,0)=x` and $`F(s,1)=y` at every $`s`. These two sides of the square remain fixed. A path class consists of all paths related by this stricter condition.

*Scope.* Ordinary map homotopies and path homotopies relative to both endpoints.
-/

/-!
### Theorem 3.1 — Homotopy is an equivalence relation

Prove that homotopy is an equivalence relation on $`C(X,Y)`.

*Proof.* To keep a map $`f` fixed throughout, use $`H(t,x)=f(x)`. This is continuous by projection and composition. To move in the opposite direction along $`H`, use $`(t,x)\mapsto H(1-t,x)`. These constructions give reflexivity and symmetry.

For transitivity suppose $`H` deforms $`f` to $`g` and $`K` deforms $`g` to $`h`. On the first closed half of $`I\times X` use $`H(2t,x)`. On the second use $`K(2t-1,x)`. At the common time $`1/2` both give $`g(x)`. The gluing argument gives a continuous map from the whole product with end maps $`f` and $`h`.

*Reading note.* A homotopy is a witness. The proposition that two maps are homotopic remembers only that a witness exists.
-/

section
open ContinuousMap
variable {X Y Z : Type*}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem homotopic_equivalence :
    Equivalence (ContinuousMap.Homotopic (X := X) (Y := Y)) :=
  ⟨Homotopic.refl, fun h => h.symm, fun h k => h.trans k⟩

/-!
### Lemma 3.2 — Following one point

Suppose $`f,g:X\to Y` are homotopic. For every $`x\in X`, prove that $`f(x)` and $`g(x)` lie in the same path component.

*Proof.* Choose a homotopy $`H`. Hold $`x` fixed and consider $`t\mapsto(t,x)`. Its first coordinate is the identity and its second is constant. The pairing criterion makes this a continuous map $`I\to I\times X`.

Composing with $`H` gives a path $`t\mapsto H(t,x)` with endpoints $`f(x)` and $`g(x)`. In Lean, evaluation of a homotopy at $`x` already packages these endpoint checks. Providing this path proves the two values are joined.

*Reading note.* One incompatible pair of point values is enough to rule out a proposed homotopy. The argument works even if the source is disconnected.
-/

theorem trackPoint {f g : C(X, Y)} (h : f.Homotopic g) (x : X) :
    Joined (f x) (g x) := by
  obtain ⟨H⟩ := h
  exact ⟨H.evalAt x⟩

/-!
### Example 3.3 — Moving constant maps

Given a path $`p` in $`Y` from $`a` to $`b`, show for every space $`X` that the two constant maps $`X\to Y` with values $`a` and $`b` are homotopic.

*Solution.* Move all source points in synchrony. At deformation time $`t` send every $`x` to $`p(t)`. In symbols the homotopy is

$$`H(t,x)=p(t).`

Projection to the first coordinate is continuous, and $`p` is continuous. Their composition therefore gives a continuous map on the product. At time zero every point goes to $`a` and at time one every point goes to $`b`.

*Reading note.* The construction needs no point chosen in the domain, so it remains valid even when $`X` is empty.
-/

theorem moveConstants {a b : Y} (p : Path a b) :
    (ContinuousMap.const X a).Homotopic (ContinuousMap.const X b) := by
  refine ⟨⟨⟨fun z => p z.1, p.continuous.comp continuous_fst⟩,
    fun _ => p.source, fun _ => p.target⟩⟩

/-!
### Example 3.4 — A straight-line deformation

For arbitrary continuous $`f,g:X\to\mathbb R`, construct a homotopy from $`f` to $`g`.

*Solution.* Fix a point $`x` and connect its two target values by a straight segment. Use the same time parameter for all the segments.

$$`H(t,x)=(1-t)f(x)+t g(x).`

Each factor is continuous on $`I\times X` by projection and composition. Real multiplication and addition preserve continuity, so the formula is jointly continuous. At $`t=0` only $`f(x)` remains, while at $`t=1` only $`g(x)` remains. Thus the formula meets both boundary conditions.

*Reading note.* The real line contains each segment between its points. With a restricted target one must check that every intermediate value stays inside it.
-/

theorem interpolateReal (f g : C(X, ℝ)) : f.Homotopic g := by
  let F : I × X → ℝ :=
    fun p => (1 - (p.1 : ℝ)) * f p.2 + (p.1 : ℝ) * g p.2
  have ht : Continuous (fun p : I × X => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hc : Continuous F :=
    ((continuous_const.sub ht).mul
      (f.continuous.comp continuous_snd)).add
        (ht.mul (g.continuous.comp continuous_snd))
  exact ⟨⟨⟨F, hc⟩, fun x => by simp [F], fun x => by simp [F]⟩⟩

/-!
### Theorem 3.5 — Varying both maps in a composite

Suppose $`f,g:X\to Y` are homotopic and $`u,v:Y\to Z` are homotopic. Prove $`u\circ f\simeq v\circ g`.

*Proof.* Choose motions $`H` from $`f` to $`g` and $`K` from $`u` to $`v`. Feed the value of the first motion into the second at the same clock reading.

$$`L(t,x)=K(t,H(t,x)).`

The pairing of the time projection with $`H` is continuous. Composing with $`K` proves continuity of $`L`. At time zero we obtain $`K(0,f(x))=u(f(x))`. At time one the same calculation gives $`v(g(x))`.

*Reading note.* Either motion can be stationary. In this way the result also allows composition on just one side of a homotopy.
-/

theorem twoDeformations {f g : C(X, Y)} {u v : C(Y, Z)}
    (h : f.Homotopic g) (k : u.Homotopic v) :
    (u.comp f).Homotopic (v.comp g) :=
  k.comp h

/-!
### Theorem 3.6 — Keeping the pins fixed

For fixed $`x,y\in X`, prove that homotopy relative to the endpoints is an equivalence relation on paths from $`x` to $`y`.

*Proof.* The stationary homotopy $`F(s,t)=p(t)` keeps the endpoints fixed because $`p(0)=x` and $`p(1)=y`. Reversing the deformation coordinate $`s` preserves the equations at $`t=0,1`. This gives reflexivity and symmetry.

To concatenate successive deformations, rescale $`s` on the two closed halves, leaving $`t` alone. The deformations agree along the seam, namely the intermediate path. On each half the equations on the two fixed sides still hold. Gluing gives a homotopy relative to the same endpoints and proves transitivity.

*Reading note.* The endpoint restriction ensures that a whole path class has a well-defined starting point and destination.
-/

theorem endpointEquivalence (x y : X) :
    Equivalence (fun p q : Path x y => p.Homotopic q) :=
  Path.Homotopic.equivalence

/-!
### Exercise 3.7 — Reversing every path in a motion

If paths $`p,q:x\to y` are homotopic relative to their endpoints, prove the reversed paths are homotopic relative to the reversed endpoints.

*Hint.* Which of the two coordinates parametrizes travel along the path itself?

*Solution.* Let $`F` be the given path homotopy and define $`G(s,t)=F(s,1-t)`. This precomposition by a continuous coordinate reflection preserves continuity. At deformation times zero and one the resulting paths are $`\bar p` and $`\bar q`.

At travel time zero we have $`G(s,0)=F(s,1)=y`. At travel time one we have $`G(s,1)=F(s,0)=x`. Both equalities hold throughout the deformation, which proves the relative condition.

*Reading note.* Reflecting the first coordinate instead would reverse the deformation and exchange its two end paths.
-/

theorem pathsReversed {x y : X} {p q : Path x y} (h : p.Homotopic q) :
    p.symm.Homotopic q.symm :=
  h.symm₂

/-!
### Exercise 3.8 — Transport through a continuous map

Suppose $`p,q:x\to y` in $`X` are homotopic relative to their endpoints. Show that $`f\circ p` and $`f\circ q` are homotopic relative to their endpoints for every continuous $`f:X\to Y`.

*Hint.* Apply $`f` to every value of the original motion and inspect the four sides of its square.

*Solution.* With $`F` a witness, take $`G(s,t)=f(F(s,t))`. Composition gives continuity. At $`s=0` the new path is $`f\circ p` and at $`s=1` it is $`f\circ q`. At $`t=0` the value throughout the motion is $`f(x)`, since $`F(s,0)=x`. At $`t=1` the value is likewise constantly $`f(y)`.

Hence $`G` is a path homotopy in the target with the required fixed endpoints.

*Reading note.* This is the compatibility needed to send an entire path class to a well-defined class in another space.
-/

theorem pathsMapped {x y : X} {p q : Path x y} (h : p.Homotopic q)
    (f : C(X, Y)) :
    (p.map f.continuous).Homotopic (q.map f.continuous) :=
  h.map f

/-!
### Workshop 3.9 — Joining two moving paths

Suppose $`p,p':x\to y` are homotopic relative to endpoints and so are $`q,q':y\to z`. Show that $`p*q` and $`p'*q'` represent the same path class.

*Hint.* Fix deformation time $`s`. Rescale travel time $`t` on each of its two halves. Check the common edge for every $`s`.

*Solution.* Let $`F,G` witness the two homotopies. Define $`L(s,t)` as $`F(s,2t)` for $`t\leq1/2` and $`G(s,2t-1)` for $`t\geq1/2`. Both formulas give $`y` on the seam by the relative endpoint conditions. Closed gluing therefore gives a continuous square.

Its paths at $`s=0` and $`s=1` are exactly the two concatenations. Its values at $`t=0` and $`t=1` stay fixed at $`x` and $`z`. This proves that changing either representative preserves the resulting class.

*Reading note.* The shared point must agree throughout the deformation. Agreement only at its start and finish would leave a possible gap along the seam.
-/

theorem gluePathClasses {x y z : X} {p p' : Path x y} {q q' : Path y z}
    (h : p.Homotopic p') (k : q.Homotopic q') :
    (p.trans q).Homotopic (p'.trans q') :=
  h.hcomp k
end

/-!
## 4. Inverses up to homotopy

Project a strip $`X\times[0,1]` onto $`X`, then lift every point to height zero. Information about height disappears, yet each original point can slide vertically to its new location. On $`X` the round trip is exact. On the strip the round trip can be continuously deformed to the identity.

A homotopy equivalence between $`X` and $`Y` consists of continuous maps $`f:X\to Y` and $`g:Y\to X` with $`g\circ f\simeq\mathrm{id}_X` and $`f\circ g\simeq\mathrm{id}_Y`. We call $`g` a homotopy inverse of $`f`. A map is a homotopy equivalence if it can serve as the forward map of such a pair.

We will often abbreviate $`f\circ g` to $`fg`, applying the rightmost map first. Keep track of which space each round trip acts on. That information will determine where we can insert an identity map and which homotopy can replace it.

*Scope.* Continuous maps with two inverse laws up to homotopy.
-/

/-!
### Theorem 4.1 — From exact inverses to homotopy inverses

Let $`e:X\to Y` be a homeomorphism. Show that there exists a homotopy equivalence whose forward map sends each $`x` to $`e(x)`.

*Proof.* Take the forward map to be $`e` and the return map to be its continuous inverse $`d`. For every $`x` we have $`d(e(x))=x`, so the projection $`(t,x)\mapsto x` defines a homotopy from $`de` to the identity on $`X`. Both boundary maps are exactly the same.

On $`Y` use the projection $`(t,y)\mapsto y`, which has the prescribed starting value because $`e(d(y))=y`. Each projection is continuous in the product topology. Thus the original pair of functions carries both required homotopies.

*Reading note.* A stationary homotopy turns equality into a usable deformation. This gives a direct way to reuse any known homeomorphism.
-/

section
open ContinuousMap
variable {X Y Z : Type*}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem homeoWitness (e : X ≃ₜ Y) :
    ∃ k : X ≃ₕ Y, ∀ x, k x = e x :=
  ⟨e.toHomotopyEquiv, fun _ => rfl⟩

/-!
### Example 4.2 — Swapping two coordinates

For arbitrary spaces $`X,Y`, construct a homotopy equivalence from $`X\times Y` to $`Y\times X` whose forward map is $`(x,y)\mapsto(y,x)`.

*Solution.* Write $`s(x,y)=(y,x)` and $`r(y,x)=(x,y)`. Each coordinate of each map is a projection. The product criterion for continuity therefore proves continuity in both directions.

The composite $`rs` sends $`(x,y)` to $`(x,y)` and the composite $`sr` sends $`(y,x)` to $`(y,x)`. These two equations exhibit a homeomorphism. Giving its two inverse equations stationary homotopies produces the required equivalence with the specified coordinate formula.

*Reading note.* Even though both functions use the same swapping rule, their domains differ. Writing out the ordered pairs avoids accidentally composing two copies of the forward map.
-/

theorem swapCoordinates :
    ∃ k : (X × Y) ≃ₕ (Y × X), ∀ p : X × Y, k p = (p.2, p.1) :=
  homeoWitness (Homeomorph.prodComm X Y)

/-!
### Exercise 4.3 — Reversing an equivalence

A homotopy equivalence $`X\to Y` has forward map $`f` and inverse $`g`. Construct an equivalence $`Y\to X` whose forward map is exactly $`g` and whose chosen inverse is exactly $`f`.

*Hint.* Put $`g` in the forward position. Which of the two old homotopies now verifies the first inverse law?

*Solution.* The new round trip on the starting space $`Y` is $`y\mapsto f(g(y))`. The original equivalence supplies $`fg\simeq\mathrm{id}_Y`. This is precisely the first law for the new pair.

On $`X` the new round trip is $`gf`, for which the other original homotopy supplies $`gf\simeq\mathrm{id}_X`. The two maps are already continuous. Exchanging their roles and the order of the two homotopies completes the construction.

*Reading note.* There is no need to reverse the time parameter. Each homotopy still runs from a composite to the corresponding identity.
-/

theorem reverseWitness (e : X ≃ₕ Y) :
    ∃ k : Y ≃ₕ X, k.toFun = e.invFun ∧ k.invFun = e.toFun :=
  ⟨e.symm, rfl, rfl⟩

/-!
### Theorem 4.4 — Composing equivalences

Let equivalences $`X\to Y` and $`Y\to Z` have respective map pairs $`(f,g)` and $`(u,v)`, with the forward map first. Construct an equivalence $`X\to Z` with maps $`(uf,gv)`.

*Proof.* Both maps are continuous by composition. The round trip on $`X` crosses $`Y` twice. First deform the middle composite $`vu` to the identity on $`Y`, holding the two outside maps fixed. Then use the original homotopy for $`gf`.

$$`(gv)(uf)=g(vu)f\simeq gf\simeq\mathrm{id}_X.`

For the round trip on $`Z` it is $`fg` that occurs in the middle. Contract this detour using its given homotopy and finish with the one for $`uv`.

$$`(uf)(gv)=u(fg)v\simeq uv\simeq\mathrm{id}_Z.`

Concatenation gives the two inverse laws.

*Reading note.* The inverse visits the intermediate space in the reverse order of travel. The middle factors in each computation make that order visible.
-/

theorem composeWitness (e : X ≃ₕ Y) (d : Y ≃ₕ Z) :
    ∃ k : X ≃ₕ Z, k.toFun = d.toFun.comp e.toFun ∧
      k.invFun = e.invFun.comp d.invFun :=
  ⟨e.trans d, rfl, rfl⟩

/-!
### Theorem 4.5 — Changing the forward map

Suppose $`(u,g)` is a homotopy equivalence between $`X` and $`Y`, with $`u` forward. If a continuous $`f:X\to Y` satisfies $`f\simeq u`, show that $`(f,g)` is a homotopy equivalence.

*Proof.* Take a motion from $`f` to $`u`. Applying $`g` to its output produces a motion from $`gf` to $`gu` on $`X`. Following this by the original homotopy from $`gu` to the identity verifies the first law.

For the other law feed $`g(y)` into the same motion. This time one obtains $`fg\simeq ug` on $`Y`. Concatenating with $`ug\simeq\mathrm{id}_Y` verifies the second law. Both constructions leave the continuous return map $`g` unchanged.

*Reading note.* The result singles out a specific inverse for $`f`. It can be useful to choose a simpler representative of a homotopy class while retaining a previously computed return map.
-/

theorem replaceByHomotopic (e : X ≃ₕ Y) {f : C(X, Y)}
    (h : f.Homotopic e.toFun) :
    ∃ k : X ≃ₕ Y, k.toFun = f ∧ k.invFun = e.invFun := by
  have l := ((Homotopic.refl e.invFun).comp h).trans e.left_inv
  have r := (h.comp (Homotopic.refl e.invFun)).trans e.right_inv
  exact ⟨⟨f, e.invFun, l, r⟩, rfl, rfl⟩

/-!
### Lemma 4.6 — Comparing two returns

Let $`f:X\to Y` and $`g,h:Y\to X` be continuous. If $`fg\simeq\mathrm{id}_Y` and $`hf\simeq\mathrm{id}_X`, show that $`g\simeq h`.

*Proof.* Both maps under comparison start at $`Y` and end at $`X`. Insert the identity of $`X` after $`g`. The reverse of the homotopy from $`hf` to that identity moves $`g` to $`(hf)g`. Associativity of composition lets us regroup the three maps.

$$`g=\mathrm{id}_X g\simeq(hf)g=h(fg)\simeq h\mathrm{id}_Y=h.`

In the second motion the input travels under the homotopy from $`fg` to the identity of $`Y`, and $`h` is applied to its output. Both motions agree at their meeting point, so they concatenate.

*Reading note.* Uniqueness here means membership in one homotopy class. The argument does not force the two return maps to agree at every point.
-/

lemma returnsAgree (f : C(X, Y)) (g h : C(Y, X))
    (hr : (f.comp g).Homotopic (ContinuousMap.id Y))
    (hl : (h.comp f).Homotopic (ContinuousMap.id X)) :
    g.Homotopic h :=
  (hl.comp (Homotopic.refl g)).symm.trans ((Homotopic.refl h).comp hr)

/-!
### Theorem 4.7 — Combining one-sided inverses

Let continuous maps $`f:X\to Y` and $`g,h:Y\to X` satisfy $`fg\simeq\mathrm{id}_Y` and $`hf\simeq\mathrm{id}_X`. Prove there is a homotopy equivalence with forward map $`f` and inverse $`g`.

*Proof.* We already know the required law on $`Y`. On $`X` the available law uses $`h` where we need $`g`. The comparison lemma gives $`g\simeq h`. Precompose that motion with $`f` to change the return half of a round trip, then concatenate with the given law on $`X`.

$$`gf\simeq hf\simeq\mathrm{id}_X.`

This supplies the missing homotopy. The pair $`(f,g)` now satisfies both laws and has the prescribed underlying maps.

*Reading note.* Having one return map for each side is sufficient. The key step is proving that the two choices can replace each other in a composite.
-/

theorem equivOfTwoInverses (f : C(X, Y)) (g h : C(Y, X))
    (hr : (f.comp g).Homotopic (ContinuousMap.id Y))
    (hl : (h.comp f).Homotopic (ContinuousMap.id X)) :
    ∃ e : X ≃ₕ Y, e.toFun = f ∧ e.invFun = g := by
  have t := returnsAgree f g h hr hl
  have l := (t.comp (Homotopic.refl f)).trans hl
  exact ⟨⟨f, g, l, hr⟩, rfl, rfl⟩

/-!
### Exercise 4.8 — Carrying an extra coordinate

A homotopy equivalence $`X\to Y` has maps $`(f,g)`. For any space $`Z`, construct a homotopy equivalence $`X\times Z\to Y\times Z` sending $`(x,z)` to $`(f(x),z)`.

*Hint.* Use the same auxiliary coordinate throughout each homotopy.

*Solution.* Take $`(y,z)\mapsto(g(y),z)` for the inverse. Each map is continuous by checking the two coordinates separately. A round trip from $`(x,z)` ends at $`(g(f(x)),z)`.

Choose $`H` from $`gf` to $`\mathrm{id}_X` and $`K` from $`fg` to $`\mathrm{id}_Y`. The first composite deforms to the identity by $`(t,(x,z))\mapsto(H(t,x),z)`. The second deforms by $`(t,(y,z))\mapsto(K(t,y),z)`. Both motions are continuous by pairing and have the desired boundary values.

*Reading note.* Nothing depends on choosing a point in $`Z`. This construction works even if $`Z` is empty.
-/

theorem productWitness (e : X ≃ₕ Y) :
    ∃ k : (X × Z) ≃ₕ (Y × Z), ∀ p : X × Z, k p = (e p.1, p.2) :=
  ⟨e.prodCongr (ContinuousMap.HomotopyEquiv.refl Z), fun _ => rfl⟩

/-!
### Workshop 4.9 — Repairing round trips

Let $`f:X\to Y` and $`g,h:Y\to X` be continuous. Suppose $`R=fg` and $`L=hf` are homotopy equivalences with chosen homotopy inverses $`r` and $`\ell`. Show that $`f` is a homotopy equivalence with inverse $`gr`.

*Hint.* Find a right inverse using $`Rr` and a left inverse using $`\ell L`. Keep the corrections on the outside.

*Solution.* Since $`r` is a homotopy inverse of $`R`, associativity gives $`f(gr)=(fg)r=Rr\simeq\mathrm{id}_Y`. Thus $`gr` has the required right inverse property.

Similarly $`(\ell h)f=\ell(hf)=\ell L\simeq\mathrm{id}_X`. This supplies the left inverse property for $`\ell h`. Combining these one-sided inverses gives an equivalence with forward map $`f` and the specified return $`gr`.

*Reading note.* Choosing the corrections on the wrong side may even make the composites ill-typed. The domain of $`r` is $`Y`, while $`\ell` acts on $`X`.
-/

theorem equivOfEquivComposites (f : C(X, Y)) (g h : C(Y, X))
    (eR : Y ≃ₕ Y) (eL : X ≃ₕ X)
    (hr : eR.toFun = f.comp g) (hl : eL.toFun = h.comp f) :
    ∃ e : X ≃ₕ Y, e.toFun = f ∧ e.invFun = g.comp eR.invFun :=
  equivOfTwoInverses f (g.comp eR.invFun) (eL.invFun.comp h)
    (by simpa only [hr, ContinuousMap.comp_assoc] using eR.right_inv)
    (by simpa only [hl, ContinuousMap.comp_assoc] using eL.left_inv)
end

/-!
## 5. Retractions and contractions

An annulus can be pushed onto a middle circle by moving each point radially. The final position records the angular coordinate. What information about the original space can be recovered when a motion ends inside a smaller space? The simplest case is when only a single point survives.

Write $`I=[0,1]`. A continuous map is nullhomotopic if it is homotopic to a constant map at some point of its target. A space is contractible if it is homotopy equivalent to a one-point space. We will recognize this condition using one map, the identity.

A retract of $`X` is a space $`Y` with continuous maps $`i:Y\to X` and $`r:X\to Y` satisfying $`ri=\mathrm{id}_Y`. For a subspace we typically take $`i` to be inclusion. We also consider a weaker situation in which points of the subspace may move while remaining inside it. In that case the round trip can carry a homotopy to the identity even when it moves individual points.

*Scope.* Nullhomotopies, strict retractions and motions preserving a subspace.
-/

/-!
### Lemma 5.1 — A stationary contraction

For any spaces $`X,Y` and point $`y\in Y`, prove that the constant map $`c_y:X\to Y` with value $`y` is nullhomotopic.

*Proof.* The definition asks for a point of the target and a homotopy ending at the corresponding constant map. Choose the given point $`y`. For all $`t\in I` and $`x\in X` put $`H(t,x)=y`.

A constant map is continuous because the preimage of any open set is either the whole domain or the empty set. At both ends of the interval the map $`x\mapsto H(t,x)` is precisely $`c_y`. The motion therefore supplies the required homotopy.

*Reading note.* The choice of $`y` is part of the proof. Even if $`X` is empty, the definition of nullhomotopy still requires a point of the target.
-/

section
open ContinuousMap
universe u v
variable {X : Type u} {Y : Type v}
variable [TopologicalSpace X] [TopologicalSpace Y]

theorem constantNull (y : Y) :
    (ContinuousMap.const X y).Nullhomotopic :=
  ⟨y, Homotopic.refl _⟩

/-!
### Theorem 5.2 — Recognizing a contractible space

A space $`X` is contractible if and only if $`\mathrm{id}_X` is nullhomotopic.

*Proof.* Let $`u:X\to\{*\}` and $`v:\{*\}\to X` be homotopy inverses. The composite $`vu` is constant with value $`p=v(*)`. Reversing the given motion from $`vu` to the identity gives a homotopy from $`\mathrm{id}_X` to $`c_p`.

Conversely, suppose such a point $`p` and a motion to $`c_p` are given. Take $`u` to be the unique map to the point and let $`v(*)=p`. Both are continuous. We have $`uv=\mathrm{id}_{\{*\}}` exactly. Also $`vu=c_p\simeq\mathrm{id}_X` by reversing the motion. These are the two inverse laws.

*Reading note.* The criterion incorporates nonemptiness. The empty space has an identity map but has no possible center of contraction.
-/

theorem contractByIdentity :
    ContractibleSpace X ↔ (ContinuousMap.id X).Nullhomotopic :=
  contractible_iff_id_nullhomotopic X

/-!
### Example 5.3 — Shrinking the real line

Show that $`\mathbb R` with its usual topology is contractible.

*Solution.* Take zero as the center. Apply straight-line interpolation to the identity map and the constant map at zero. At time $`t` a point $`x` has position

$$`H(t,x)=(1-t)x+t\cdot0=(1-t)x.`

The formula gives a continuous map $`I\times\mathbb R\to\mathbb R` because multiplication and subtraction of real numbers are continuous. It has $`H(0,x)=x` and $`H(1,x)=0` for every $`x`. This is a nullhomotopy of the identity. The identity criterion now proves contractibility.

*Reading note.* The same clock works for every starting position. A contraction requires joint continuity in the point and the time, so separate paths to the center would leave work to do.
-/

theorem contractLine : ContractibleSpace ℝ :=
  contractByIdentity.mpr
    ⟨0, interpolateReal (ContinuousMap.id ℝ) (ContinuousMap.const ℝ 0)⟩

/-!
### Theorem 5.4 — Passing a contraction to a retract

Suppose $`X` is contractible. If continuous $`i:Y\to X` and $`r:X\to Y` satisfy $`ri=\mathrm{id}_Y`, prove that $`Y` is contractible.

*Proof.* Choose a contraction $`H` of $`X` to a point $`p`. Send $`y` into $`X`, run the motion there and project the moving point back to $`Y`. This defines

$$`K(t,y)=r(H(t,i(y))).`

Pairing the time coordinate with $`i(y)` and composing with $`H` and $`r` proves continuity. At time zero the value is $`r(i(y))=y`. At time one every point reaches $`r(p)`. Thus the identity of $`Y` is nullhomotopic, proving that $`Y` is contractible.

*Reading note.* The original motion may leave the image of $`i`. Applying $`r` during the entire motion is what keeps the new contraction in $`Y`.
-/

theorem retract_contractible [ContractibleSpace X] (i : C(Y, X))
    (r : C(X, Y)) (h : r.comp i = ContinuousMap.id Y) :
    ContractibleSpace Y := by
  rw [contractible_iff_id_nullhomotopic, ← h]
  exact ((id_nullhomotopic X).comp_left i).comp_right r

/-!
### Theorem 5.5 — Testing all outgoing maps

A space $`X` is contractible if and only if for every space $`Z` in the same type universe as $`X`, every continuous map $`f:X\to Z` is nullhomotopic.

*Proof.* Suppose $`H` contracts $`X` to $`p`. Follow the moving points by applying $`f`. The composite $`K(t,x)=f(H(t,x))` is continuous, begins at $`f(x)` and ends at $`f(p)` independently of $`x`. Hence $`f` is nullhomotopic.

Conversely, the permitted targets include $`X` itself. Choose $`Z=X` and $`f=\mathrm{id}_X`. The stated condition gives a nullhomotopy of the identity, which makes $`X` contractible.

*Reading note.* In Lean, a type universe specifies the size of the types quantified over. The forward construction works for any target size. For the converse it is enough that the test includes $`X`.
-/

theorem contractible_iff_outgoing_null :
    ContractibleSpace X ↔ ∀ (Z : Type u) [TopologicalSpace Z]
      (f : C(X, Z)), f.Nullhomotopic := by
  constructor
  · intro h Z _ f
    exact (id_nullhomotopic X).comp_right f
  · intro h
    exact (contractible_iff_id_nullhomotopic X).mpr (h X (ContinuousMap.id X))

/-!
### Theorem 5.6 — Testing all incoming maps

A space $`X` is contractible if and only if for every space $`Z` in the same type universe as $`X`, every continuous map $`f:Z\to X` is nullhomotopic.

*Proof.* Suppose $`H` contracts $`X` to $`p`. The argument of the contraction can now be supplied by $`f`. Set $`K(t,z)=H(t,f(z))`. The map $`(t,z)\mapsto(t,f(z))` is continuous by the product criterion, so $`K` is continuous.

At time zero the value is $`f(z)` and at time one it is $`p`. Thus every such map is nullhomotopic. Conversely, testing the identity with $`Z=X` shows the identity is nullhomotopic, which proves contractibility.

*Reading note.* Here the final value $`p` works simultaneously for every incoming map. In the outgoing test the final value depended on the map being tested.
-/

theorem contractible_iff_incoming_null :
    ContractibleSpace X ↔ ∀ (Z : Type u) [TopologicalSpace Z]
      (f : C(Z, X)), f.Nullhomotopic := by
  constructor
  · intro h Z _ f
    exact (id_nullhomotopic X).comp_left f
  · intro h
    exact (contractible_iff_id_nullhomotopic X).mpr (h X (ContinuousMap.id X))

/-!
### Exercise 5.7 — Connecting two points through the center

Let $`X` be contractible. For arbitrary $`x,y\in X`, construct a path from $`x` to $`y`.

*Hint.* Follow both points during one contraction. Which track needs to run backward?

*Solution.* Choose a point $`p` and a homotopy $`H` from the identity to the constant map at $`p`. Restricting $`H` to the fixed second argument $`x` gives a continuous path $`t\mapsto H(t,x)` from $`x` to $`p`. Using $`y` gives another path, this time from $`y` to $`p`.

Reverse the second path to start at $`p` and end at $`y`. The endpoint of the first path now agrees with the starting point of the second, so their concatenation joins $`x` to $`y`.

*Reading note.* No special behavior of the track of $`p` is needed. The two paths meet because of the final condition on $`H`.
-/

theorem contractionGivesPaths [ContractibleSpace X] (x y : X) :
    Joined x y := by
  obtain ⟨p, h⟩ := id_nullhomotopic X
  have hx : Joined x p := trackPoint h x
  have hy : Joined y p := trackPoint h y
  exact hx.trans hy.symm

/-!
### Exercise 5.8 — A pair of contractions

If $`X` and $`Y` are both contractible, show that $`X\times Y` is contractible.

*Hint.* Take the product of two equivalences with a point. Identify the resulting target.

*Solution.* Choose homotopy equivalences $`X\to\{*\}` and $`Y\to\{*\}` with their return maps. Multiply the forward maps coordinate by coordinate and do the same for the inverse maps. The resulting composites are the pairs of the original composites.

Running their inverse homotopies at the same time gives continuous homotopies in the products, since both coordinates vary continuously. This proves an equivalence with $`\{*\}\times\{*\}`. Projection from this singleton has the continuous inverse $`*\mapsto(*,*)`, giving a homeomorphism with one point. Composing the equivalences proves the claim.

*Reading note.* The same argument applies to two arbitrary homotopy equivalences. The final identification uses the singleton target specifically.
-/

theorem contractPair [ContractibleSpace X] [ContractibleSpace Y] :
    ContractibleSpace (X × Y) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  obtain ⟨d⟩ := ContractibleSpace.hequiv_unit Y
  exact ⟨⟨(e.prodCongr d).trans
    (Homeomorph.prodUnique Unit Unit).toHomotopyEquiv⟩⟩

/-!
### Lemma 5.9 — Restricting a motion

Let $`A\subseteq X` have inclusion $`i`. Let $`H` be a homotopy from $`\mathrm{id}_X` to $`f:X\to X` with $`f(X)\subseteq A` and $`H(t,a)\in A` for every $`a\in A` and $`t\in I`. Write $`r:X\to A` for $`f` with restricted target. Show $`\mathrm{id}_A\simeq ri`.

*Proof.* First send $`(t,a)` to $`(t,i(a))` and apply $`H`. This is continuous into $`X`. By the hypothesis on points of $`A` the image stays in $`A`, so the same formula defines a continuous map into the subspace.

At time zero its value is $`a`. At time one its underlying point is $`f(i(a))`, precisely the underlying point of $`r(i(a))`. Equality in the subspace follows from equality in $`X`. This gives the required motion.

*Reading note.* The final image condition defines $`r`. The condition at all times allows the homotopy itself to have target $`A`.
-/

lemma restrictMotion (A : Set X) {f : C(X, X)}
    (H : (ContinuousMap.id X).Homotopy f)
    (hf : ∀ x, f x ∈ A) (hs : ∀ (t : I) (a : A), H (t, a.val) ∈ A) :
    (ContinuousMap.id A).Homotopic
      ((⟨fun x => ⟨f x, hf x⟩, f.continuous.subtype_mk _⟩ : C(X, A)).comp
        ⟨Subtype.val, continuous_subtype_val⟩) := by
  refine ⟨⟨⟨fun p => ⟨H (p.1, p.2.val), hs p.1 p.2⟩,
    (H.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩,
    fun a => Subtype.ext (H.apply_zero a.val),
    fun a => Subtype.ext (H.apply_one a.val)⟩⟩

/-!
### Workshop 5.10 — When an inclusion is an equivalence

Let $`A\subseteq X` have inclusion $`i`. Suppose a homotopy $`H` from $`\mathrm{id}_X` to $`f:X\to X` carries every point into $`A` at time one and keeps points of $`A` inside $`A` throughout. Construct a homotopy equivalence with forward map $`i` and return map $`r(x)=f(x)` valued in $`A`.

*Hint.* Verify the two inverse laws separately. On which space is the original motion already sufficient?

*Solution.* The image condition gives a continuous corestriction $`r:X\to A`. On $`X` the composite $`ir` is $`f`, so the reversed motion gives $`ir\simeq\mathrm{id}_X`.

On $`A` the restriction lemma supplies $`\mathrm{id}_A\simeq ri`. Reverse this motion too. Both laws now hold for the chosen maps and exhibit the stated equivalence.

*Reading note.* Individual points of $`A` may move. Requiring them to stay fixed would give the stronger condition of a deformation retraction.
-/

theorem weakDeformationEquiv (A : Set X) {f : C(X, X)}
    (H : (ContinuousMap.id X).Homotopy f)
    (hf : ∀ x, f x ∈ A) (hs : ∀ (t : I) (a : A), H (t, a.val) ∈ A) :
    ∃ e : A ≃ₕ X, e.toFun = ⟨Subtype.val, continuous_subtype_val⟩ ∧
      ∀ x, (e.invFun x).val = f x := by
  let i : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let r : C(X, A) := ⟨fun x => ⟨f x, hf x⟩, f.continuous.subtype_mk _⟩
  have l : (r.comp i).Homotopic (ContinuousMap.id A) :=
    (restrictMotion A H hf hs).symm
  exact ⟨⟨i, r, l, ⟨H.symm⟩⟩, rfl, fun _ => rfl⟩
end

/-!
## 6. The groupoid of paths

Think of a trip from $`x` to $`z` with a transfer at $`y`. Changing how long the trip spends on each leg changes its parametrization. The endpoints and the route up to deformation can stay exactly the same.

Write $`p*q` for travel along $`p` and then $`q`, with each leg using half the time. Write $`\bar p(t)=p(1-t)` and $`e_x(t)=x`. A path class $`[p]` consists of all paths homotopic to $`p` with endpoints fixed. Gluing homotopies makes the product of classes independent of representatives. We call a system of arrows with associative composition, identities and inverses a groupoid. Its objects here are points. Only arrows with matching intermediate points can be composed.

*Scope.* Paths have fixed endpoints. Products are written in order of travel.
-/

/-!
### Lemma 6.1 — Waiting at the departure point

Given a path $`p:x\to y`, prove $`e_x*p\simeq p` relative to the endpoints.

*Proof.* The delayed journey has clock $`r(t)=\max(0,2t-1)`. For deformation parameter $`s`, use the clock $`(1-s)r(t)+st`. It takes values in $`[0,1]` by convexity, is continuous in both variables and reads zero and one at the two endpoints.

Evaluating $`p` at this clock gives exactly the delayed journey at $`s=0` and the original journey at $`s=1`. The endpoints stay fixed. Lean applies the library construction of this reparametrization.
-/

section
variable {X : Type*} [TopologicalSpace X] {x y z w : X}

lemma waitFirst (p : Path x y) :
    ((Path.refl x).trans p).Homotopic p :=
  Path.Homotopic.refl_trans p

/-!
### Exercise 6.2 — Moving the wait to the end

Prove $`p*e_y\simeq p` for every $`p:x\to y`.

*Hint.* Find a clock which finishes the journey at time one half.

*Solution.* Use $`r(t)=\min(2t,1)`. During the first half $`p(r(t))` runs through $`p` at double speed. Thereafter it stays at $`p(1)=y`. Interpolating from $`r` to the ordinary clock by $`(1-s)r(t)+st` fixes both endpoints throughout. Continuity follows from continuity of minimum, arithmetic and $`p`.

*Reading note.* For a nonconstant journey the two paths need not agree pointwise. Their classes agree.
-/

theorem waitLast (p : Path x y) :
    (p.trans (Path.refl y)).Homotopic p :=
  Path.Homotopic.trans_refl p

/-!
### Example 6.3 — A trip followed by its reversal

Contract $`p*\bar p` to the constant path at $`x`, keeping its endpoints fixed.

*Solution.* Put $`u(t)=1-|2t-1|`. This triangular clock goes from zero to one and back to zero. At stage $`s` evaluate $`p` at $`(1-s)u(t)`. At first the traveller walks the whole path and returns. Each subsequent trip visits a shorter initial segment.

The formula is continuous even at the turning point. At both ends of the time interval the clock reads zero for every $`s`, and at $`s=1` it vanishes everywhere.
-/

theorem turnAround (p : Path x y) :
    (p.trans p.symm).Homotopic (Path.refl x) :=
  Path.Homotopic.trans_symm p

/-!
### Theorem 6.4 — Three legs and two clocks

Show that $`(p*q)*r\simeq p*(q*r)` for three composable paths.

*Proof.* In the first trip the transfer times are $`1/4,1/2`. In the second they are $`1/2,3/4`. For each $`s` move each transfer time linearly from its first value to its second. The first is always strictly before the second and every leg lasts at least $`1/4`.

On each of the three intervals rescale time affinely to $`[0,1]` and evaluate the corresponding path. The formulas agree along the moving seams because adjacent endpoints match. The pasting lemma on the three closed regions gives continuity. The outside endpoints never move.
-/

theorem threeLegs (p : Path x y) (q : Path y z) (r : Path z w) :
    ((p.trans q).trans r).Homotopic (p.trans (q.trans r)) :=
  Path.Homotopic.trans_assoc p q r

/-!
### Theorem 6.5 — Cancelling the final leg

Suppose $`p*q\simeq p'*q'` and $`q\simeq q'`. Prove $`p\simeq p'`.

*Proof.* Work in path classes. Replace $`[q]` by $`[q']` and append $`[\bar q']` to each side. Associativity puts the last two factors together. They cancel to the constant class at $`y`, which is a right identity. Equality of the remaining classes is the required relative homotopy.

*Reading note.* Appending the inverse works even if the two choices of final leg run at different speeds.
-/

open Path.Homotopic.Quotient

theorem cancelTail {p p' : Path x y} {q q' : Path y z}
    (h : (p.trans q).Homotopic (p'.trans q')) (k : q.Homotopic q') :
    p.Homotopic p' := by
  have E := Path.Homotopic.Quotient.eq.mpr h
  rw [mk_trans, mk_trans, Path.Homotopic.Quotient.eq.mpr k] at E
  have F := congrArg (fun t => trans t (symm (mk q'))) E
  apply Path.Homotopic.Quotient.eq.mp
  simpa only [trans_assoc, trans_symm, trans_refl] using F

/-!
### Exercise 6.6 — Cancelling the initial leg

Suppose $`p*q\simeq p'*q'` and $`p\simeq p'`. Show that $`q\simeq q'`.

*Hint.* Which side of the composite can accept a path from $`y` to $`x`?

*Solution.* Replace the first leg by $`p'` on both sides. Prepend its reversal. Associate to the left on each side so that the two initial legs form $`\bar p'*p'`. This is a return journey from $`y`, hence represents $`e_y`. Erasing that wait proves equality of the two remaining classes.
-/

theorem cancelHead {p p' : Path x y} {q q' : Path y z}
    (h : (p.trans q).Homotopic (p'.trans q')) (k : p.Homotopic p') :
    q.Homotopic q' := by
  have E := Path.Homotopic.Quotient.eq.mpr h
  rw [mk_trans, mk_trans, Path.Homotopic.Quotient.eq.mpr k] at E
  have F := congrArg (fun t => trans (symm (mk p')) t) E
  apply Path.Homotopic.Quotient.eq.mp
  simpa only [← trans_assoc, symm_trans, refl_trans] using F

/-!
### Workshop 6.7 — Recovering a missing route

Two unknown routes $`p,p'` lie between a common approach $`a` and departure $`b`. The trips $`(a*p)*b` and $`(a*p')*b` are homotopic. What does this tell us about the middle routes?

*Hint.* Cancel in the order suggested by the parentheses.

*Solution.* The two departures are homotopic by the stationary deformation of $`b`. Right cancellation therefore produces $`a*p\simeq a*p'`. Now the two approaches are homotopic by the stationary deformation of $`a`. Left cancellation yields $`p\simeq p'`. This determines the middle class even though none of the routes need be injective.
-/

theorem isolateMiddle (a : Path w x) (p p' : Path x y) (b : Path y z)
    (h : ((a.trans p).trans b).Homotopic ((a.trans p').trans b)) :
    p.Homotopic p' :=
  cancelHead (cancelTail h (Path.Homotopic.refl b)) (Path.Homotopic.refl a)
end

/-!
## 7. The fundamental group

A loop based at $`x` is a path from $`x` to itself. With only this one object left, every pair of arrows is composable. The endomorphisms of $`x` in the path groupoid form the fundamental group $`\pi_1(X,x)`. The identity is a constant loop class and the inverse is reversal.

We must keep track of order. Path expressions $`p*q` record travel from left to right. Lean uses ordinary function order for multiplication of endomorphisms, so $`ab` travels along $`b` first. The same convention applies on both sides of any homomorphism in this chapter. A continuous map $`f:X\to Y` sends a loop $`p` to $`f\circ p`, based at $`f(x)`. Postcomposing a relative homotopy respects both endpoints, giving a well-defined map $`f_*` on classes.

*Scope.* All loops are based. Multiplication follows endomorphism order.
-/

/-!
### Theorem 7.1 — Moving the basepoint

For $`p:x\to y`, construct an isomorphism $`\pi_1(X,x)\cong\pi_1(X,y)`.

*Proof.* Given a loop $`a` at $`x`, travel along $`\bar p`, then $`a`, then $`p`. This gives a loop at $`y`. Relative homotopies can be glued to the unchanged outside legs, so the construction respects classes.

Multiplying two transported loops creates a middle $`p*\bar p`. Cancelling that trip gives the transport of the product. Transport along $`\bar p` reverses the construction since both extra return trips contract. Thus transport is a group isomorphism.
-/

section
open CategoryTheory FundamentalGroup
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {x y : X}

theorem transportExists (p : Path x y) :
    Nonempty (FundamentalGroup X x ≃* FundamentalGroup X y) :=
  ⟨fundamentalGroupMulEquivOfPath p⟩

/-!
### Lemma 7.2 — Transport depends on the class

If $`p,q:x\to y` are homotopic relative to their endpoints, show that their transport isomorphisms are equal.

*Proof.* Any based loop $`a` is carried to the class of $`\bar p*a*p`. Reverse the given deformation on the first leg, leave $`a` fixed and use the forward deformation on the last leg. This identifies the image with the class of $`\bar q*a*q`.

Equivalently, the transport operation is a function of one groupoid arrow. Equal arrows have equal images under that function. This gives equality of the bundled isomorphisms, including their inverse maps.
-/

theorem transportPathClass {p q : Path x y} (h : p.Homotopic q) :
    fundamentalGroupMulEquivOfPath p =
      fundamentalGroupMulEquivOfPath q := by
  exact congrArg (fun k : FundamentalGroupoid.mk x ⟶
      FundamentalGroupoid.mk y => ((Groupoid.isoEquivHom ..).symm k).conj)
    (Path.Homotopic.Quotient.eq.mpr h)

/-!
### Example 7.3 — Two observers in one component

Suppose $`X` is path connected. Show that any two observers at $`x,y` obtain isomorphic fundamental groups.

*Solution.* By path connectedness the set of paths between the observers is inhabited. Choose one such path. The preceding construction supplies a multiplicative equivalence of the two loop groups. No global selection of paths varying continuously with the observers is required.

*Reading note.* The isomorphism may depend on the chosen path class. Existence alone does not provide a preferred identification.
-/

def changeBasepoint [PathConnectedSpace X] (x y : X) :
    FundamentalGroup X x ≃* FundamentalGroup X y :=
  fundamentalGroupMulEquivOfPathConnected x y

theorem observerGroups [PathConnectedSpace X] (x y : X) :
    Nonempty (FundamentalGroup X x ≃* FundamentalGroup X y) :=
  ⟨changeBasepoint x y⟩

/-!
### Theorem 7.4 — Images of products

For a continuous map $`f:X\to Y` and loop classes $`a,b` at $`x`, show that $`f_*(ab)=f_*(a)f_*(b)`.

*Proof.* Choose representatives of $`a,b`. Applying $`f` to the composite applies $`f` to the representative of $`b` during the first half, and to that of $`a` during the second. These are precisely the two halves of the product of their images. Passing to classes proves the formula. Lean packages the induced map together with this law.
-/

theorem imageProduct (f : C(X, Y)) (a b : FundamentalGroup X x) :
    FundamentalGroup.map f x (a * b) =
      FundamentalGroup.map f x a * FundamentalGroup.map f x b :=
  map_mul _ _ _

/-!
### Exercise 7.5 — The image of a wait

Determine $`f_*(1)` for a continuous map $`f` at $`x`.

*Hint.* A constant path has just one value to map.

*Solution.* The value of the representing loop at every time is $`x`. Applying $`f` at every time gives the constant loop at $`f(x)`. Its class is the identity of the target group. Alternatively, the product law gives $`f_*(1)^2=f_*(1)`, and cancellation gives the same answer.
-/

theorem imageWait (f : C(X, Y)) (x : X) :
    FundamentalGroup.map f x 1 = 1 :=
  map_one _

/-!
### Exercise 7.6 — Reverse before or after mapping

Show that mapping a reversed loop gives the inverse of the mapped loop class.

*Hint.* Use the product law on $`aa^{-1}` and the uniqueness of inverses.

*Solution.* The product $`f_*(a)f_*(a^{-1})` equals $`f_*(aa^{-1})=1`. Multiplication on the left by $`f_*(a)^{-1}` isolates the second factor and gives the claim. On representatives, both orders of the two operations send $`t` to $`f(p(1-t))`.
-/

theorem imageReverse (f : C(X, Y)) (a : FundamentalGroup X x) :
    FundamentalGroup.map f x a⁻¹ = (FundamentalGroup.map f x a)⁻¹ :=
  map_inv _ _

/-!
### Workshop 7.7 — A named target basepoint

Suppose $`f(x)=z` is given as an equality. Describe the image of the class of $`p:x\to x` in the group at the named point $`z`.

*Hint.* Keep the values of the path unchanged. Check which endpoint equations need to be rewritten.

*Solution.* The path $`f\circ p` begins and ends at $`f(x)`. The equality with $`z` certifies both endpoint conditions for a loop at $`z`. In the path groupoid, changing along an equality transports both ends of a morphism. Substituting $`z=f(x)` reduces this transport to the identity, so the resulting class is precisely the retyped loop.
-/

theorem namedTarget (f : C(X, Y)) {z : Y} (h : f x = z) (p : Path x x) :
    mapOfEq f h (fromPath (.mk p)) =
      fromPath (.mk ((p.map f.continuous).cast h.symm h.symm)) :=
  mapOfEq_apply f h p
end

/-!
## 8. Simple connectivity

When can a loop be removed from a route without changing its class? Call a space simply connected when it is path connected and any two paths with the same endpoints can be deformed into each other with those endpoints fixed. In this convention a path connected space is nonempty.

A nullhomotopy of a based loop deforms it to the constant loop at its basepoint. We will recover all endpoint comparisons from this apparently smaller set of tests. To apply the idea to a subset, give it the subspace topology. Every intermediate path must stay in the subset. A deformation through the ambient space alone gives no such guarantee.

*Scope.* The basepoint stays fixed throughout each loop homotopy.
-/

/-!
### Lemma 8.1 — Every loop contracts

Let $`X` be simply connected and $`p` be any loop at $`x`. Show $`p\simeq e_x` relative to the endpoints.

*Proof.* Both $`p` and $`e_x` are paths from $`x` to $`x`. The defining uniqueness of paths up to homotopy therefore compares exactly these two maps. At each stage of the resulting deformation the two endpoints both equal $`x`, as required.
-/

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

lemma loopsCollapse [SimplyConnectedSpace X] {x : X} (p : Path x x) :
    p.Homotopic (Path.refl x) :=
  SimplyConnectedSpace.paths_homotopic _ _

/-!
### Theorem 8.2 — Closing two paths into a loop

Assume $`X` is path connected. If every based loop contracts at its own basepoint, prove that $`X` is simply connected.

*Proof.* Take paths $`p,q` from $`x` to $`y`. The departure point of $`\bar q` is $`y`, so $`p*\bar q` and $`q*\bar q` are both loops at $`x`. Each deforms to $`e_x` by hypothesis. Reverse the second deformation and concatenate it with the first.

Now $`p*\bar q\simeq q*\bar q`. The two final legs agree, so right cancellation gives $`p\simeq q`. Since all endpoints and paths were arbitrary, the path criterion applies.
-/

theorem loopCriterion [PathConnectedSpace X]
    (h : ∀ (x : X) (p : Path x x), p.Homotopic (Path.refl x)) :
    SimplyConnectedSpace X := by
  refine simply_connected_iff_paths_homotopic'.mpr ⟨inferInstance, ?_⟩
  intro x y p q
  exact cancelTail ((h x (p.trans q.symm)).trans
    (h x (q.trans q.symm)).symm) (Path.Homotopic.refl q.symm)

/-!
### Example 8.3 — A redundant detour

In a simply connected space let $`p:x\to y` and let $`q` be a loop at $`y`. Compare $`p*q` with $`p`.

*Solution.* The loop at $`y` can be contracted while the first half of the composite stays unchanged. This leaves a journey followed by a wait at $`y`. Stretching the first leg over the full interval removes the wait. Equivalently both complete journeys join $`x` to $`y`, so uniqueness of the path class gives the comparison at once.
-/

theorem redundantLoop [SimplyConnectedSpace X] {x y : X}
    (p : Path x y) (q : Path y y) : (p.trans q).Homotopic p :=
  SimplyConnectedSpace.paths_homotopic _ _

/-!
### Exercise 8.4 — One obstruction suffices

If a loop at some point cannot be contracted relative to its endpoints, prove the space is not simply connected.

*Hint.* Assume simple connectivity and use it at the specified point.

*Solution.* Suppose the space were simply connected. The loop and the constant path at that point would be homotopic by the first lemma. This supplies exactly the deformation excluded by the hypothesis, giving a contradiction.

*Reading note.* The argument requires no preliminary connectivity test. Finding the obstruction is usually the harder task.
-/

theorem oneObstruction {x : X} (p : Path x x)
    (h : ¬ p.Homotopic (Path.refl x)) : ¬ SimplyConnectedSpace X := by
  intro hX
  exact h (loopsCollapse p)

/-!
### Theorem 8.5 — Moving across a homotopy equivalence

For a homotopy equivalence $`e:X\simeq Y`, prove that $`X` is simply connected exactly when $`Y` is.

*Proof.* Let $`f,g` be the two maps. A path between images can be taken back by $`g` and joined to the original endpoints by the tracks of the homotopy $`gf\simeq 1_X`. This transfers path connectedness from $`Y` to $`X`, including nonemptiness.

For paths $`p,q` in $`X` with the same endpoints, their images in $`Y` are homotopic if $`Y` is simply connected. Map the deformation back. The two endpoint tracks identify the resulting paths with $`p,q` after attaching identical legs. Indeed the square $`(s,t)\mapsto H(s,p(t))` compares its two routes between opposite corners, and likewise for $`q`. Cancel the common legs. Interchanging $`f,g` proves the converse.
-/

theorem simpleInvariance (e : ContinuousMap.HomotopyEquiv X Y) :
    SimplyConnectedSpace X ↔ SimplyConnectedSpace Y :=
  e.simplyConnectedSpace_iff

/-!
### Exercise 8.6 — A path inside the subset

A subset $`A` is simply connected in its subspace topology. Show it is path connected as a subset of $`X`.

*Hint.* A path in the subtype remembers a membership certificate at each time.

*Solution.* For any two points in $`A`, regard them as points of the subtype. Its path connectedness supplies a continuous path there. Compose with inclusion into $`X`. Each point still belongs to $`A` because its subtype value carried that certificate. Nonemptiness transfers by the same inclusion.
-/

theorem insidePath {A : Set X} (h : IsSimplyConnected A) :
    IsPathConnected A :=
  h.isPathConnected

/-!
### Workshop 8.7 — Two rival survey routes

Two survey teams find paths $`p,q:x\to y` which cannot be deformed into each other. Exhibit a specific loop at $`x` that cannot be contracted.

*Hint.* Try $`p*\bar q`. Compare it with $`q*\bar q`.

*Solution.* Suppose $`p*\bar q` contracted. The return journey $`q*\bar q` also contracts by backtracking. Composing one contraction with the reverse of the other would give $`p*\bar q\simeq q*\bar q`. Right cancellation would force $`p\simeq q`, contrary to the observation. Therefore the proposed loop is an obstruction.
-/

theorem surveyLoop {x y : X} (p q : Path x y) (h : ¬ p.Homotopic q) :
    ¬ (p.trans q.symm).Homotopic (Path.refl x) := by
  intro c
  exact h (cancelTail (c.trans (turnAround q).symm)
    (Path.Homotopic.refl q.symm))
end

/-!
## 9. Lifts and winding on a cycle

A dial records positions modulo $`m`, while a counter remembers how far we have travelled. Fix $`m>0`. Put a directed edge from each residue to its successor, allowing reverse travel as well. A walk is a list of signed unit steps. We also allow an integer step $`a` as shorthand for $`|a|` steps in its signed direction. Let $`D(w)` be the sum of a walk.

A lift starts from an integer $`s` and adds the successive steps without reducing modulo $`m`. Its final reading is $`s+D(w)`. The projected walk closes when the displacement is a multiple of $`m`. For a closed walk its winding number $`k` counts the signed number of full turns. We prove that it can be recovered uniquely. The model describes a discrete cycle and its integer covering. The continuous circle requires a separate lifting theorem.

*Scope.* Integer walks on a cycle. The modulus is positive for winding numbers.
-/

/-!
### Lemma 9.1 — Joining walks

Show that the displacement of two walks in succession is the sum of their displacements.

*Proof.* Start with the first list empty. The concatenation is the second list and the first displacement is zero. Now prepend a step $`a` to a list for which the result holds. This adds $`a` to the sum of the concatenation. Associativity of integer addition groups it with the first displacement. Induction on the first list finishes the argument.
-/

section
def finish (s : ℤ) (w : List ℤ) : ℤ := s + w.sum
def winds (m : ℤ) (w : List ℤ) (k : ℤ) : Prop := w.sum = m * k

lemma joinSteps (u v : List ℤ) : (u ++ v).sum = u.sum + v.sum :=
  List.sum_append

/-!
### Theorem 9.2 — Translating the initial lift

If the initial reading changes from $`s` to $`s+mr`, prove that the final reading changes by $`mr` for every walk.

*Proof.* Neither the step list nor its sum depends on the initial reading. The translated reading at the end is therefore $`(s+mr)+D(w)`. By associativity and commutativity this equals $`(s+D(w))+mr`. The same identity applies to each prefix, showing why the two lifts give the same dial readings at all stages.
-/

theorem moveStart (s m r : ℤ) (w : List ℤ) :
    finish (s + m * r) w = finish s w + m * r := by
  unfold finish
  ring

/-!
### Example 9.3 — Two extra turns

On a dial with five positions take the steps $`4,-1,7`. Compute the winding and compare the lifted endpoints starting at $`2` and $`7`.

*Solution.* The displacement is $`4-1+7=10=5\cdot2`, giving winding two. The two lifted endpoints are $`2+10=12` and $`7+10=17`. Both project to position two. The difference of five persists from start to finish.
-/

theorem dialExample :
    winds 5 [4, -1, 7] 2 ∧ finish 2 [4, -1, 7] = 12 ∧
      finish 7 [4, -1, 7] = 17 := by
  norm_num [winds, finish]

/-!
### Theorem 9.4 — Existence and uniqueness of winding

Let $`m>0`. If $`m` divides the displacement of $`w`, prove there is a unique integer $`k` with $`D(w)=mk`.

*Proof.* Divisibility provides an integer witness $`k`. If a second witness $`j` works, then $`mj=D(w)=mk`. Since $`m` is positive it is nonzero. Cancellation in the integers gives $`j=k`.

*Reading note.* Allowing modulus zero would destroy uniqueness for a walk of displacement zero.
-/

theorem uniqueTurns {m : ℤ} (hm : 0 < m) (w : List ℤ)
    (h : m ∣ w.sum) : ∃! k, winds m w k := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, hk, ?_⟩
  intro j hj
  exact mul_left_cancel₀ hm.ne' ((show w.sum = m * j from hj).symm.trans hk)

/-!
### Exercise 9.5 — Erasing an excursion

Show that deleting two consecutive steps $`a,-a` anywhere leaves the lifted endpoint unchanged.

*Hint.* Split off the prefix and use the sum of the remaining list.

*Solution.* The old displacement is the prefix sum plus $`a+(-a+D(v))`, where $`v` is the suffix. The middle terms cancel and this becomes the sum of the prefix and suffix. Adding the same initial reading to both expressions gives the claim.
-/

theorem eraseSteps (s a : ℤ) (u v : List ℤ) :
    finish s (u ++ a :: -a :: v) = finish s (u ++ v) := by
  simp [finish]

/-!
### Exercise 9.6 — Adding turns

Two closed walks on the same dial have windings $`j,k`. Find the winding of the concatenation.

*Hint.* Factor out the common modulus.

*Solution.* Their displacements are $`mj` and $`mk`. Concatenation adds these numbers, giving $`mj+mk=m(j+k)`. This establishes the winding equation for $`j+k`. For positive modulus it is the unique solution.
-/

theorem joinTurns {m j k : ℤ} {u v : List ℤ}
    (hu : winds m u j) (hv : winds m v k) :
    winds m (u ++ v) (j + k) := by
  unfold winds at *
  rw [joinSteps, hu, hv, mul_add]

/-!
### Workshop 9.7 — Which counter returned home?

For a closed walk of winding $`k` on a dial with $`m>0` positions, prove that its lift ends at the starting integer exactly when $`k=0`.

*Hint.* Compare equality of readings in the integers with equality of positions on the dial.

*Solution.* The lifted endpoint is $`s+mk`. It equals $`s` precisely when $`mk=0`. Since $`m` is nonzero and the integers have no zero divisors, this holds exactly when $`k=0`. A full turn supplies the simplest way for the dial to return while its lift does not.
-/

theorem exactReturn {m k : ℤ} (hm : 0 < m) (s : ℤ) {w : List ℤ}
    (h : winds m w k) : finish s w = s ↔ k = 0 := by
  unfold winds at h
  simp [finish, h, hm.ne']
end

/-!
## 10. Oriented chains

Trace two routes from vertex $`0` to vertex $`2` of a triangle. One route goes straight there. The other passes through vertex $`1`. A list of endpoints forgets the difference. A list of signed edge counts remembers enough to let us subtract the two routes.

The oriented edges $`[01],[02],[12]` point from the smaller index to the larger one. An integer one-chain is a formal linear combination of these edges, recorded as $`(a,b,c)` in that order. A negative coefficient counts traversal in the opposite direction. A zero-chain records three integer coefficients in vertex order $`0,1,2`.

The boundary of an edge $`[ij]` is its end minus its start, $`[j]-[i]`. Extend by addition and integer multiplication to a map $`\partial_1` on chains. An element with zero boundary is a cycle. If a face is present, let $`\partial_2` record its oriented rim. We will distinguish carefully between having a rim and having a face.

*Scope.* Integer chains on a single triangle. Edge order is 01, 02, 12.
-/

/-!
### Lemma 10.1 — Reversing an oriented chain

Determine $`\partial_1(a,b,c)` from the endpoint rule and show that reversing every traversal negates the boundary.

*Proof.* The edge $`[01]` leaves vertex zero and enters vertex one, giving $`(-1,1,0)`. The corresponding columns for $`[02]` and $`[12]` are $`(-1,0,1)` and $`(0,-1,1)`. Weighting by $`a,b,c` and adding the columns gives

$$`\partial_1(a,b,c)=(-a-b,\ a-c,\ b+c).`

Each coordinate is additive in the input, so this is a group homomorphism. For any chain $`p` we have $`\partial_1(p)+\partial_1(-p)=\partial_1(0)=0`. Thus the second term is the additive inverse of the first.

*Reading note.* The two copies of the group of integer triples have different bases. Inputs count edges and outputs count vertices.
-/

abbrev TripleChain := ℤ × ℤ × ℤ

def edgeBoundary : TripleChain →+ TripleChain where
  toFun p := (-p.1 - p.2.1, p.1 - p.2.2, p.2.1 + p.2.2)
  map_zero' := by simp
  map_add' p q := by ext <;> simp <;> abel

lemma edgeReversal (p : TripleChain) :
    edgeBoundary (-p) = -edgeBoundary p :=
  map_neg _ _

/-!
### Theorem 10.2 — No net creation at the vertices

For any one-chain $`p`, the three vertex coefficients of $`\partial_1p` sum to zero.

*Proof.* Each edge contributes a negative unit at its initial vertex and a positive unit at its terminal vertex. Multiplying both by the edge coefficient preserves their cancellation. Adding across edges still gives a total of zero.

In coordinates the same reasoning is a cancellation of three pairs. For $`p=(a,b,c)` the sum equals

$$`(-a-b)+(a-c)+(b+c)=(-a+a)+(-b+b)+(-c+c)=0.`

The map adding all vertex coefficients is called the augmentation. The equation says its composite with the boundary vanishes.

*Reading note.* This condition is weaker than being a cycle. A cycle requires the individual vertex coefficients to vanish, leaving no local imbalance.
-/

theorem edgeTotal (p : TripleChain) :
    (edgeBoundary p).1 + (edgeBoundary p).2.1 +
      (edgeBoundary p).2.2 = 0 := by
  change (-p.1 - p.2.1) + (p.1 - p.2.2) + (p.2.1 + p.2.2) = 0
  abel

/-!
### Example 10.3 — A detour with the same endpoints

Compare the boundaries of the two-edge route $`[01]+[12]` and the single edge $`[02]`. Give their common value.

*Solution.* The first chain has coordinates $`(1,0,1)`. Its boundary is the sum of $`[1]-[0]` and $`[2]-[1]`. The intermediate vertex appears once with each sign, so it disappears. The result is $`[2]-[0]`.

The direct route has coordinates $`(0,1,0)`. Its boundary is $`[2]-[0]` by the endpoint rule alone. In vertex coordinates both answers are $`(-1,0,1)`.

*Reading note.* The chain description permits repeated and negative traversals. Equality of boundaries does not require the routes to visit the same intermediate vertices.
-/

theorem twoRoads :
    edgeBoundary (1, 0, 1) = edgeBoundary (0, 1, 0) ∧
    edgeBoundary (0, 1, 0) = (-1, 0, 1) := by
  decide

/-!
### Exercise 10.4 — Prescribing the imbalances

Which triples $`(u,v,w)` of integers occur as $`\partial_1p`? Prove that the single condition $`u+v+w=0` is necessary and sufficient.

*Hint.* Try to meet the two demands at vertices $`1` and $`2` using only edges that start at vertex $`0`.

*Solution.* If the triple is a boundary then the preceding conservation identity gives the condition. Conversely suppose $`u+v+w=0`. Assign coefficients $`v,w,0` to the three oriented edges. Evaluating the formula for the boundary gives

$$`\partial_1(v,w,0)=(-v-w,v,w)=(u,v,w).`

Negative demands are allowed because the chains have integer coefficients. This supplies a preimage for every zero-total triple.

*Reading note.* The proof of sufficiency uses the connecting edges from vertex zero. If the vertices were disconnected, total balance alone could miss an imbalance on a component.
-/

theorem edgeImage (u v w : ℤ) :
    (u, v, w) ∈ edgeBoundary.range ↔ u + v + w = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    have H := edgeTotal p
    rw [hp] at H
    exact H
  · intro h
    refine ⟨(v, w, 0), ?_⟩
    change (-v - w, v - 0, w + 0) = (u, v, w)
    simp only [Prod.mk.injEq]
    omega

/-!
### Theorem 10.5 — The boundary of a boundary

Orient the filled face by $`[012]`. For every integer $`n`, prove $`\partial_1\partial_2(n[012])=0`.

*Proof.* The oriented rim travels from zero to one, one to two and two back to zero. The last of these travels against the chosen orientation of $`[02]`, giving the minus sign in

$$`\partial_2[012]=[12]-[02]+[01].`

In the fixed edge order the boundary of $`n` copies is $`(n,-n,n)`. Its three vertex coefficients are $`-n-(-n)`, $`n-n` and $`-n+n`. They vanish separately, proving the composite is zero.

*Reading note.* The sequence of groups and additive boundary maps is a chain complex because consecutive maps compose to zero. This calculation verifies the rule for the triangle.
-/

def faceBoundary : ℤ →+ TripleChain where
  toFun n := (n, -n, n)
  map_zero' := by simp
  map_add' a b := by simp [add_comm]

theorem triangleSquared (n : ℤ) :
    edgeBoundary (faceBoundary n) = 0 := by
  change (-n - -n, n - n, -n + n) = (0, 0, 0)
  simp

/-!
### Exercise 10.6 — Adding complete turns

A chain has edge counts $`(a,b,c)`. Compute its new counts after adding the boundary of $`n` oriented faces, allowing $`n` to be negative.

*Hint.* In the chosen edge order, locate the edge traversed against its orientation by the positive rim.

*Solution.* One positive turn contributes $`(1,-1,1)`. Scaling the whole vector by $`n` gives $`(n,-n,n)`. Chain addition is componentwise, so the resulting counts are

$$`(a,b,c)+(n,-n,n)=(a+n,b-n,c+n).`

This remains true when $`n<0`. Such a turn travels the other way round and consequently increases the coefficient of $`[02]`.

*Reading note.* A convenient choice in later calculations is a turn count that eliminates the first coefficient. The signed update must also be applied to both remaining coordinates.
-/

theorem repairCost (a b c n : ℤ) :
    (a, b, c) + faceBoundary n = (a+n, b-n, c+n) := by
  change (a+n, b + -n, c+n) = _
  rw [sub_eq_add_neg]

/-!
### Theorem 10.7 — Solving the cycle equations

Show that an edge chain $`p=(a,b,c)` is a cycle precisely when $`p=(a,-a,a)`.

*Proof.* To have zero boundary the three vertex equations must hold individually. The first, $`-a-b=0`, forces $`b=-a`. The second, $`a-c=0`, forces $`c=a`. Substituting these into the last gives $`-a+a=0` without any further restriction on $`a`.

Conversely every triple of the form $`(a,-a,a)` satisfies all three equations. This is the vector $`\partial_2(a[012])` in the filled triangle, and the same vector describes a cycle of the wire triangle when only edges are present.

*Reading note.* The first coefficient is the signed number of turns. It is determined by the cycle itself, so there is no ambiguity in this parameter.
-/

theorem allTriangleCycles (p : TripleChain) :
    edgeBoundary p = 0 ↔ p = faceBoundary p.1 := by
  obtain ⟨a,b,c⟩ := p
  change (-a-b, a-c, b+c) = (0,0,0) ↔ (a,b,c) = (a,-a,a)
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨trivial, by omega, by omega⟩
  · rintro ⟨_,hb,hc⟩
    rw [hb,hc]
    simp

/-!
### Workshop 10.8 — When a detour can be filled

For any two chains $`p,q` in the filled triangle, prove that their boundaries agree precisely when $`p-q` is the boundary of some integer multiple of the face.

*Hint.* Move the comparison inside the boundary map. What equation does the difference satisfy?

*Solution.* Suppose $`\partial_1p=\partial_1q`. Additivity gives $`\partial_1(p-q)=0`. The cycle equations then show $`p-q=(n,-n,n)` with $`n` its first coordinate. This is exactly the boundary of $`n` copies of the face.

Conversely suppose $`p-q=\partial_2(n[012])`. Applying $`\partial_1` gives $`\partial_1p-\partial_1q=0` by the boundary-of-boundary identity. Moving the second term to the other side gives equality of the original boundaries.

*Reading note.* The ability to fill every such difference is special to this complex. Homology will measure the obstruction when a filling is unavailable.
-/

theorem roadCriterion (p q : TripleChain) :
    edgeBoundary p = edgeBoundary q ↔
      ∃ n : ℤ, p - q = faceBoundary n := by
  constructor
  · intro h
    refine ⟨(p-q).1, (allTriangleCycles (p-q)).mp ?_⟩
    rw [map_sub, h, sub_self]
  · rintro ⟨n, h⟩
    apply sub_eq_zero.mp
    rw [← map_sub, h, triangleSquared]

/-!
## 11. Cycles and boundaries

A wire triangle and its filled version have the same edges, hence exactly the same one-cycles. Only one of the two models supplies a face whose boundary is the full rim. We need an algebraic object that remembers whether a cycle can be filled.

In a chain complex $`A\to B\to C` of abelian groups let $`Z` be the kernel of the outgoing map on $`B`. The kernel consists of elements mapped to zero. Since consecutive maps compose to zero, the incoming map takes values in $`Z`. Write $`d:A\to Z` for this map with its target restricted to the cycles. Its image $`d(A)` is the subgroup of boundaries.

The homology group at $`B` is the quotient $`H=Z/d(A)`. A class $`[z]` is the set of all $`z+d(a)`, with $`a` varying in $`A`. Classes add by adding representatives. Changing either representative adds a boundary to the sum, so this rule is well defined.

*Scope.* Homology is the additive quotient of cycles by boundaries in the stated complex.
-/

/-!
### Lemma 11.1 — Recognizing the zero class

For an additive map $`d:A\to Z` into the cycle group, prove that $`[z]=0` in $`Z/d(A)` exactly when $`z=d(a)` for some $`a`.

*Proof.* The zero class consists of all elements obtained by adding a boundary to the zero cycle. These elements are precisely $`0+d(a)=d(a)`. Thus a cycle in that class must have a preimage under $`d`.

Conversely if $`z=d(a)`, it belongs to the subgroup $`d(A)`. Its coset therefore equals the coset of zero, as required. The formal quotient criterion supplies this equivalence for any additive subgroup. Here membership in the subgroup unfolds to the existence of the stated preimage.

*Reading note.* Vanishing of a class concerns a possible filling. The cycle representing it may have many nonzero coefficients.
-/

section
variable {A Z : Type*} [AddCommGroup A] [AddCommGroup Z]

abbrev Classes (d : A →+ Z) := Z ⧸ d.range

def cycleClass (d : A →+ Z) : Z →+ Classes d :=
  QuotientAddGroup.mk' d.range

lemma classZero (d : A →+ Z) (z : Z) :
    cycleClass d z = 0 ↔ ∃ a, d a = z :=
  QuotientAddGroup.eq_zero_iff z

/-!
### Theorem 11.2 — Comparing representatives

Prove that cycles $`z,w` are homologous, meaning $`[z]=[w]`, if and only if $`d(a)=z-w` for some $`a\in A`.

*Proof.* Two elements of an additive group are equal exactly when their difference vanishes. Apply this test in the quotient. Since the projection to classes is additive, it preserves subtraction, so

$$`[z]=[w]\quad\Longleftrightarrow\quad[z]-[w]=0\quad\Longleftrightarrow\quad[z-w]=0.`

By the zero-class criterion, the last condition holds precisely when $`z-w` is a boundary. This gives both directions of the equivalence.

*Reading note.* Reversing the difference reverses a chosen filling. If $`d(a)=z-w` then $`d(-a)=w-z`, so either order detects the same equality.
-/

theorem classDiff (d : A →+ Z) (z w : Z) :
    cycleClass d z = cycleClass d w ↔ ∃ a, d a = z - w := by
  rw [← sub_eq_zero, ← map_sub, classZero]

/-!
### Theorem 11.3 — When every cycle fills

The group $`Z/d(A)` has exactly one element if and only if $`d:A\to Z` is surjective.

*Proof.* If the group has a single element, every $`[z]` must be zero. The zero-class test gives a preimage of $`z` under $`d`. This proves surjectivity because $`z` was arbitrary.

Conversely suppose $`d` is onto. Take any class in the quotient and choose a representative $`z`. There is an $`a` with $`d(a)=z`, so $`[z]=0`. Any two classes must now coincide because both equal zero.

*Reading note.* The Lean type property Subsingleton means any two elements are equal. A group already has a zero element, so here the property means it has exactly one element.
-/

theorem allClassesZero (d : A →+ Z) :
    Subsingleton (Classes d) ↔ Function.Surjective d := by
  constructor
  · intro h z
    exact (classZero d z).mp (h.elim _ _)
  · intro h
    have hz (x : Classes d) : x = 0 := by
      induction x using QuotientAddGroup.induction_on with
      | _ z => exact (classZero d z).mpr (h z)
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-!
### Exercise 11.4 — Changing a representative

Let $`z` be a cycle and $`a` any chain in the next higher degree. Show that $`z+d(a)` and $`z` determine the same homology class.

*Hint.* Apply the projection separately to the two terms in the sum.

*Solution.* The element $`d(a)` is a boundary, so $`[d(a)]=0` by the zero-class criterion. The projection preserves addition, giving

$$`[z+d(a)]=[z]+[d(a)]=[z]+0=[z].`

This argument uses a specific filling $`a` of the added term. It neither presupposes nor constructs a filling of $`z` itself.

*Reading note.* When coordinates are cumbersome, look for a boundary that simplifies a representative. This operation is safe even if the original class is nonzero.
-/

theorem addABoundary (d : A →+ Z) (z : Z) (a : A) :
    cycleClass d (z + d a) = cycleClass d z := by
  have h := (classZero d (d a)).mpr ⟨a, rfl⟩
  rw [map_add, h, add_zero]

/-!
### Lemma 11.5 — No nonzero boundaries

If the incoming map $`d:A\to Z` is the zero homomorphism, prove that the class projection $`Z\to Z/d(A)` is bijective.

*Proof.* The projection is onto because a class is represented by some cycle. For injectivity, let $`[z]=[w]`. The comparison criterion produces $`a` with $`d(a)=z-w`. The left side is zero, hence $`z=w`.

These two facts prove bijectivity. The projection is also additive by construction, so it can be used as an additive isomorphism. Its inverse selects the unique representative of each class.

*Reading note.* Only the image of the incoming map matters. We may use a zero map from the integers to model the absence of faces even though the actual group of faces in a wire is trivial.
-/

theorem freeClasses (A Z : Type*) [AddCommGroup A] [AddCommGroup Z] :
    Function.Bijective (cycleClass (0 : A →+ Z)) := by
  constructor
  · intro x y h
    obtain ⟨a, ha⟩ := (classDiff (0 : A →+ Z) x y).mp h
    exact sub_eq_zero.mp ha.symm
  · exact QuotientAddGroup.mk_surjective

end

/-!
### Example 11.6 — Counting turns on a rim

Let $`Z=\ker\partial_1` for the triangular edge map. Prove that the additive map $`r:\mathbb Z\to Z` sending $`n` to $`(n,-n,n)` is bijective.

*Solution.* The boundary-of-boundary identity puts every indicated triple in $`Z`, so the map is well defined. Two equal triples have equal first coordinates. Thus $`r(m)=r(n)` forces $`m=n`.

For surjectivity, take a cycle $`z=(a,b,c)`. The cycle equations already proved give $`(a,b,c)=(a,-a,a)=r(a)`. This supplies a preimage.

*Reading note.* The parameter counts signed turns on the oriented rim. We obtained it directly from the edge equations, without a theorem comparing this chain model to a different homology theory.
-/

def rim : ℤ →+ edgeBoundary.ker :=
  faceBoundary.codRestrict edgeBoundary.ker triangleSquared

theorem rimBijective : Function.Bijective rim := by
  constructor
  · intro a b h
    exact congrArg (fun z : edgeBoundary.ker => z.val.1) h
  · intro z
    exact ⟨z.val.1,
      Subtype.ext ((allTriangleCycles z.val).mp z.property).symm⟩

/-!
### Exercise 11.7 — Filling the triangle

In the chain complex with a single filled triangular face, prove that the first homology group is trivial.

*Hint.* Which of the two properties of the rim map does the vanishing criterion use?

*Solution.* The face group is $`\mathbb Z`. The boundary of $`n` faces, viewed in the cycle group, is $`r(n)`. We have shown that every cycle is obtained this way. Thus the incoming map to $`Z` is surjective.

The general vanishing criterion now gives $`Z/r(\mathbb Z)=0`. This proof uses only the surjectivity of $`r`. Its injectivity concerns the kernel one dimension higher and is unnecessary here.

*Reading note.* Filling the face leaves the entire group of one-cycles intact. The change occurs in the subgroup by which we take the quotient.
-/

theorem diskHomology : Subsingleton (Classes rim) :=
  (allClassesZero rim).mpr rimBijective.2

/-!
### Workshop 11.8 — The homology of a wire

In the edge-only triangular complex prove that the first homology group is additively isomorphic to $`\mathbb Z`.

*Hint.* Compare the projection from $`Z` to homology with the turn-count parametrization of $`Z`.

*Solution.* With no face, the boundary subgroup is zero. Represent its inclusion as the image of the zero map $`\mathbb Z\to Z`. The class projection $`q:Z\to H` is therefore a bijective additive map. The turn parametrization $`r:\mathbb Z\to Z` is also bijective and additive.

Compose $`q^{-1}` with $`r^{-1}`, in that order. The resulting map sends a homology class to the signed turn count of its unique cycle. Its inverse takes $`n` to the class of $`(n,-n,n)`.

*Reading note.* The quotient is built from the edge complex. A comparison with singular homology would require an additional theorem.
-/

theorem wireHomology :
    Nonempty (Classes (0 : ℤ →+ edgeBoundary.ker) ≃+ ℤ) := by
  let e := AddEquiv.ofBijective rim rimBijective
  let f := AddEquiv.ofBijective (cycleClass (0 : ℤ →+ edgeBoundary.ker))
    (freeClasses ℤ edgeBoundary.ker)
  exact ⟨f.symm.trans e.symm⟩

/-!
## 12. A triangle with one vertex

Take a filled triangle and identify its three vertices to a single point. Leave the open edges distinct. The edges are now three loops with one common vertex. The interior still supplies just one face. How many independent one-dimensional classes survive?

Use the integer chain model with one vertex, three edges in order $`01,02,12` and one oriented face. The boundary of each edge is the common vertex minus itself, hence zero. Thus every integer triple is a one-cycle. The face still traverses the oriented rim, so its boundary map is $`d(n)=(n,-n,n)`.

The first homology in this model is the quotient $`\mathbb Z^3/d(\mathbb Z)`. Instead of manipulating cosets indefinitely, we seek integer-valued quantities unchanged by adding any multiple of the rim. We must also ensure that these quantities distinguish all the different classes.

*Scope.* One vertex, three distinct edges and one face with boundary vector $`(1,-1,1)`.
-/

/-!
### Lemma 12.1 — No hidden two-cycle

For the identified triangle, prove that the face boundary $`d:\mathbb Z\to\mathbb Z^3` is injective.

*Proof.* Suppose $`d(m)=d(n)`. Substituting the boundary formula yields the equality of triples $`(m,-m,m)=(n,-n,n)`. Projection onto the first coordinate returns $`m=n`. This proves injectivity for every pair of integer inputs.

In particular a two-cycle would have to satisfy $`d(m)=0=d(0)`. Injectivity forces $`m=0`. The identification of the vertices changed the boundary from edges to vertices but left this test on the face intact.

*Reading note.* Inspect the geometric identifications dimension by dimension. Identifying vertices alone never identified the three open edges in this model.
-/

theorem parachute_boundary_injective : Function.Injective faceBoundary :=
  fun _ _ h => congrArg Prod.fst h

/-!
### Lemma 12.2 — Finding two measurements

Define $`J(a,b,c)=(a+b,c-a)`. Prove that $`J` is additive and $`J(d(n))=0` for every integer $`n`.

*Proof.* Both coordinates are signed sums of the entries. Applying either coordinate to a sum of triples and distributing yields the sum of its values on the two triples. The zero triple goes to the zero pair, so $`J` is an additive homomorphism.

For the face relation, direct substitution gives

$$`J(n,-n,n)=(n+(-n),n-n)=(0,0).`

Thus adding a face boundary to a triple leaves its measured pair unchanged. Each measurement was chosen to cancel two entries of the boundary vector.

*Reading note.* This checks that the measurements are invariants. It remains to show that they detect every difference of classes.
-/

def parCode : TripleChain →+ ℤ × ℤ where
  toFun p := (p.1 + p.2.1, p.2.2 - p.1)
  map_zero' := by simp
  map_add' p q := by ext <;> simp <;> abel

lemma parKills (n : ℤ) : parCode (faceBoundary n) = 0 := by
  change (n + -n, n - n) = (0,0)
  simp

/-!
### Theorem 12.3 — A complete test for the same class

For triples $`p,q`, prove that $`p-q=d(n)` for some integer $`n` if and only if $`J(p)=J(q)`.

*Proof.* A boundary difference maps to zero under $`J`. By additivity this says $`J(p)-J(q)=0`, giving the forward implication.

Conversely write $`p=(a,b,c)` and $`q=(d_0,e,f)`. Equality of the two measured pairs means $`a+b=d_0+e` and $`c-a=f-d_0`. Set $`n=a-d_0`. Rearranging the first equality gives $`b-e=-n`, and the second gives $`c-f=n`. Hence $`p-q=(n,-n,n)` as required.

*Reading note.* The first coordinate of the difference determines the only candidate for the filling. The measurements test whether it works in the other two coordinates.
-/

theorem parachute_one_class {p q : TripleChain} :
    (∃ n : ℤ, p - q = faceBoundary n) ↔ parCode p = parCode q := by
  obtain ⟨a,b,c⟩ := p
  obtain ⟨d,e,f⟩ := q
  change (∃ n : ℤ, (a-d, b-e, c-f) = (n,-n,n)) ↔
    (a+b, c-a) = (d+e, f-d)
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨n, h₁, h₂, h₃⟩
    omega
  · rintro ⟨h₁, h₂⟩
    exact ⟨a-d, rfl, by omega, by omega⟩

/-!
### Exercise 12.4 — Reaching any prescribed pair

Prove that $`J:\mathbb Z^3\to\mathbb Z^2` is onto. Exhibit a representative for any pair $`(u,v)`.

*Hint.* Choose the first edge coefficient in advance. What happens when it is zero?

*Solution.* We want $`a+b=u` and $`c-a=v`. Taking $`a=0` reduces these equations to $`b=u` and $`c=v`. Therefore the candidate triple is $`(0,u,v)`.

$$`J(0,u,v)=(0+u,v-0)=(u,v).`

The construction uses only the supplied integers and works for negative, zero and positive values alike. Because each triple is a cycle in this model, the construction also supplies a homology class with the desired measurements.

*Reading note.* There are generally many triples with the same pair of measurements. We have specified one convenient choice for each pair.
-/

theorem parachute_invariants_surjective : Function.Surjective parCode := by
  rintro ⟨u,v⟩
  refine ⟨(0,u,v), ?_⟩
  change (0+u,v-0) = (u,v)
  simp

/-!
### Example 12.5 — Two descriptions of a loop sum

Decide whether $`(3,-2,7)` and $`(0,1,4)` give the same one-dimensional class. When they agree, exhibit a filling of their difference.

*Solution.* The measured pair of the first triple is $`(3-2,7-3)=(1,4)`. The second triple has the same pair by the formula for a representative with first entry zero.

For a direct check, subtract the second representative from the first. The signed difference is

$$`(3,-2,7)-(0,1,4)=(3,-3,3)=d(3).`

Three copies of the oriented face give an explicit filling. The class comparison lemma now proves equality.

*Reading note.* The original and reduced triples use visibly different edge counts. The quotient remembers only which differences can be made out of faces.
-/

theorem parachuteTest :
    cycleClass faceBoundary (3,-2,7) =
      cycleClass faceBoundary (0,1,4) := by
  apply (classDiff _ _ _).mpr
  exact ⟨3, by decide⟩

/-!
### Exercise 12.6 — The unique reduced representative

Show that $`[(a,b,c)]=[(0,u,v)]` if and only if $`(u,v)=(a+b,c-a)`. Deduce uniqueness among representatives whose first entry is zero.

*Hint.* Apply the complete test for the same class and simplify the measurements of the proposed representative.

*Solution.* Equality of classes is equivalent to the difference being in the image of $`d`. By the classification just proved, this holds precisely when $`J(a,b,c)=J(0,u,v)`.

Computing both sides gives $`(a+b,c-a)=(u,v)`. Thus the reduced coefficients must be $`u=a+b` and $`v=c-a`. Conversely these values reproduce the two measurements, so the resulting triple represents the original class. The same equations establish both existence and uniqueness.

*Reading note.* Eliminating a coordinate worked here because the corresponding coefficient in the face relation was one.
-/

theorem parachuteNormal (a b c : ℤ) (u v : ℤ) :
    cycleClass faceBoundary (a,b,c) = cycleClass faceBoundary (0,u,v)
      ↔ (a+b,c-a) = (u,v) := by
  rw [classDiff]
  have h := @parachute_one_class (a,b,c) (0,u,v)
  have e : (∃ n, faceBoundary n = (a,b,c) - (0,u,v)) ↔
      (∃ n, (a,b,c) - (0,u,v) = faceBoundary n) := by
    exact exists_congr fun _ => eq_comm
  rw [e,h]
  change (a+b,c-a) = (0+u,v-0) ↔ _
  simp

/-!
### Theorem 12.7 — Passing the measurements to homology

Show that $`\overline J([p])=J(p)` gives a well-defined injective homomorphism from $`\mathbb Z^3/d(\mathbb Z)` to $`\mathbb Z^2`.

*Proof.* Every element of $`d(\mathbb Z)` has the form $`d(n)` and is killed by $`J`. Consequently adding such an element does not change $`J(p)`. This lets the additive map pass to the quotient as $`\overline J`.

To check injectivity choose representatives $`p,q` of any two classes with equal values. This gives $`J(p)=J(q)`. The complete test supplies $`n` with $`p-q=d(n)`, hence $`[p]=[q]`.

*Reading note.* The two quotient inductions in Lean choose representatives for the purpose of the proof. The result is independent of every such choice.
-/

def parDescend : Classes faceBoundary →+ ℤ × ℤ :=
  QuotientAddGroup.lift faceBoundary.range parCode (by
    rintro _ ⟨n, rfl⟩
    exact parKills n)

theorem parDescendInj : Function.Injective parDescend := by
  intro x y
  induction x using QuotientAddGroup.induction_on with
  | _ p =>
    induction y using QuotientAddGroup.induction_on with
    | _ q =>
      intro e
      obtain ⟨n,h⟩ := (@parachute_one_class p q).mpr e
      exact (classDiff faceBoundary p q).mpr ⟨n,h.symm⟩

/-!
### Workshop 12.8 — Two independent integer coordinates

Construct an additive isomorphism between the first homology of the identified triangle in this chain model and $`\mathbb Z^2`.

*Hint.* Use the descended map. Determine the image of the class of $`(0,u,v)`.

*Solution.* The descended homomorphism $`\overline J` is already injective. For a prescribed $`(u,v)` choose the class of $`(0,u,v)`. Its image is $`J(0,u,v)=(u,v)`, proving surjectivity.

A bijective homomorphism has an additive inverse map. Indeed, the sum of the preimages of two values maps to their sum, so it must be its unique preimage. Thus $`\overline J` is an additive isomorphism, with inverse $`(u,v)\mapsto[(0,u,v)]`.

*Reading note.* This establishes the group structure as well as a parametrization of the classes. The two coordinates may be added independently.
-/

theorem parachuteOneCoordinates :
    Nonempty (Classes faceBoundary ≃+ ℤ × ℤ) := by
  have sur : Function.Surjective parDescend := by
    intro w
    obtain ⟨p,hp⟩ := parachute_invariants_surjective w
    exact ⟨cycleClass faceBoundary p, hp⟩
  exact ⟨AddEquiv.ofBijective parDescend ⟨parDescendInj,sur⟩⟩

/-!
## 13. Exact sequences

Suppose a calculation produces $`b` with $`g(b)=0`. Can we work backwards and find $`a` with $`f(a)=b`? A chain condition tells us that any answer will pass the test. Exactness tells us the test is sufficient. Distinguishing those two assertions is the first step in using an exact sequence.

Write $`A\xrightarrow{f}B\xrightarrow{g}C` for homomorphisms of groups written additively. The kernel of $`g` consists of elements mapped to zero. The image of $`f` consists of the values it attains. The pair is exact at $`B` if $`\operatorname{im}f=\ker g`. A longer sequence is exact when this holds at every interior group. A short exact sequence has form $`0\to A\to B\to C\to0`, where $`0` denotes a group with one element.

We will keep track of the actual preimage in each argument. This is the basic technique of a diagram chase.

*Scope.* Exactness for additive groups. The final quotient uses abelian groups.
-/

/-!
### Lemma 13.1 — The composite vanishes

For homomorphisms $`A\xrightarrow{f}B\xrightarrow{g}C` exact at $`B`, prove $`g(f(a))=0` for every $`a\in A`.

*Proof.* Fix $`a` and set $`b=f(a)`. To show that $`b` belongs to the image of $`f`, we need an input producing it. The input $`a` itself witnesses this membership. Exactness identifies the image with the kernel of $`g`. Membership in this kernel says precisely $`g(b)=0`.

Substituting back gives the result for the chosen $`a`. The formal definition writes the subgroup equality pointwise as an equivalence for each $`b`. We have used the implication from right to left.

*Reading note.* If both arrows are zero, the composite always vanishes. Exactness then requires every element of $`B` to be zero.
-/

section
variable {A B C D E : Type*}
  [AddGroup A] [AddGroup B] [AddGroup C] [AddGroup D] [AddGroup E]

def meetsExactly (f : A →+ B) (g : B →+ C) :=
  ∀ b, g b = 0 ↔ ∃ a, f a = b

lemma exactComposite (f : A →+ B) (g : B →+ C)
    (e : meetsExactly f g) (a : A) : g (f a) = 0 :=
  (e _).mpr ⟨a,rfl⟩

/-!
### Theorem 13.2 — Reading a fibre

For an exact pair $`A\xrightarrow{f}B\xrightarrow{g}C`, determine when $`b,c\in B` have the same image. Prove

$$`g(b)=g(c)\quad\Longleftrightarrow\quad\exists a\in A,\ f(a)=b-c.`

*Proof.* Move $`g(c)` to the other side. Equality is equivalent to $`g(b)-g(c)=0`. A homomorphism sends an inverse to the inverse of the image, so this expression equals $`g(b-c)`. We have converted a comparison of two values to a test for membership in $`\ker g`.

Exactness converts that test into membership in $`\operatorname{im} f`, yielding the displayed equation. Each step was an equivalence, so a solution $`a` also guarantees equal images.

*Reading note.* Fixing $`c` describes the fibre through $`c` as the set of elements $`f(a)+c`. The preimage $`a` need not be unique.
-/

theorem exactFibres (f : A →+ B) (g : B →+ C)
    (e : meetsExactly f g) (b c : B) :
    g b = g c ↔ ∃ a, f a = b - c := by
  rw [← sub_eq_zero, ← map_sub]
  exact e _

/-!
### Theorem 13.3 — An injective outgoing arrow

In an exact pair $`A\xrightarrow{f}B\xrightarrow{g}C`, the map $`g` is injective exactly when $`f` is the zero map.

*Proof.* Suppose $`g` is injective. For any $`a`, the vanishing composite gives $`g(f(a))=0=g(0)`. Cancelling the injective map gives $`f(a)=0`. This holds on the entire domain.

Conversely, suppose $`f(a)=0` for all $`a`. To test injectivity take $`b,c` such that $`g(b)=g(c)`. The fibre criterion supplies $`a` with $`b-c=f(a)`. Our assumption makes the right side zero. Adding $`c` on the right yields $`b=c`.

*Reading note.* This explains how a zero group on the left of an exact sequence encodes injectivity. Every homomorphism out of that group is forced to vanish.
-/

theorem exactLeft (f : A →+ B) (g : B →+ C)
    (e : meetsExactly f g) :
    Function.Injective g ↔ ∀ a, f a = 0 := by
  constructor
  · intro j a
    exact j ((exactComposite f g e a).trans g.map_zero.symm)
  · intro z b c h
    obtain ⟨a,ha⟩ := (exactFibres f g e b c).mp h
    exact sub_eq_zero.mp (ha.symm.trans (z a))

/-!
### Exercise 13.4 — A surjective incoming arrow

Suppose $`A\xrightarrow{f}B\xrightarrow{g}C` is exact at $`B`. Show that $`f` is surjective exactly when $`g` vanishes everywhere.

*Hint.* Write the two statements using a universal quantifier over the same group.

*Solution.* Surjectivity means that for every $`b\in B` there is some $`a\in A` with $`f(a)=b`. Fixing $`b` first, the condition on $`a` is precisely the right side of the equivalence defining exactness. It is therefore equivalent to $`g(b)=0`.

In one direction the given preimage forces $`g(b)` to vanish. In the other direction the vanishing supplies a preimage. Since the argument applies to every $`b`, it proves both implications between the required assertions.

*Reading note.* Appending a zero group on the right of a sequence makes the last map zero. Exactness at its source forces the preceding map to be onto.
-/

theorem exactRight (f : A →+ B) (g : B →+ C)
    (e : meetsExactly f g) :
    Function.Surjective f ↔ ∀ b, g b = 0 :=
  ⟨fun s b => (e b).mpr (s b), fun z b => (e b).mp (z b)⟩

/-!
### Example 13.5 — Splitting a pair into coordinates

For groups $`A,C`, let $`i(a)=(a,0)` and $`p(a,c)=c`. Prove $`A\xrightarrow{i} A\times C\xrightarrow{p} C` is exact at the product.

*Solution.* The product operation adds each coordinate separately. Thus $`i` and $`p` preserve the group operation. Take any pair $`(a,c)` in the product. It lies in the kernel of $`p` precisely when $`c=0`.

If $`c=0`, the first coordinate $`a` is a preimage under $`i`. Conversely, if $`i(x)=(a,c)`, comparing second coordinates gives $`0=c`. This proves the equivalence for each pair and hence exactness.

*Reading note.* The first coordinate plays two roles. It recovers the element inserted by $`i` and supplies the witness when the projection test succeeds.
-/

def putFirst (A C : Type*) [AddGroup A] [AddGroup C] : A →+ A × C where
  toFun a := (a,0)
  map_zero' := rfl
  map_add' _ _ := by simp

theorem productExact (A C : Type*) [AddGroup A] [AddGroup C] :
    meetsExactly (putFirst A C) (AddMonoidHom.snd A C) := by
  rintro ⟨a,c⟩
  change c = 0 ↔ ∃ x : A, (x,(0 : C)) = (a,c)
  simp [eq_comm]

/-!
### Exercise 13.6 — A unique lift

Let $`A\xrightarrow{f}B\xrightarrow{g}C` be exact at $`B` with $`f` injective. Given $`g(b)=0`, prove that there is exactly one $`a` satisfying $`f(a)=b`.

*Hint.* Use different hypotheses for existence and uniqueness. Which arrow can you cancel?

*Solution.* Since $`b` lies in the kernel of $`g`, exactness gives an element $`a` with $`f(a)=b`. Keep this particular choice fixed. If $`x` is any other candidate satisfying $`f(x)=b`, the two equalities combine to give $`f(x)=f(a)`.

Injectivity now gives $`x=a`. We have supplied a witness, verified its equation, and shown that every solution equals this witness. These are precisely the three pieces of the unique existence assertion.

*Reading note.* In a short exact sequence the required injectivity follows from exactness at $`A`. Surjectivity of $`g` plays no part in this argument.
-/

theorem exactShort (f : A →+ B) (g : B →+ C)
    (e : meetsExactly f g) (j : Function.Injective f)
    (b : B) (hb : g b = 0) : ∃! a, f a = b := by
  obtain ⟨a,ha⟩ := (e b).mp hb
  exact ⟨a,ha,fun x hx => j (hx.trans ha.symm)⟩

/-!
### Theorem 13.7 — Testing the middle group

Let $`A\xrightarrow{f}B\xrightarrow{g}C\xrightarrow{h}D\xrightarrow{k}E` be exact at $`B,C,D`. Then $`C` is trivial exactly when $`f` is onto and $`k` is injective.

*Proof.* Exactness at $`B` turns surjectivity of $`f` into $`g=0`. Exactness at $`D` turns injectivity of $`k` into $`h=0`. We now have a criterion involving just the two arrows adjacent to $`C`.

If $`C` is trivial, $`g` lands at zero and $`h` has only zero as an input. Conversely, if both arrows vanish, every $`c\in C` satisfies $`h(c)=0`. Exactness at $`C` gives $`c=g(b)` for some $`b`. Since $`g` vanishes, $`c=0` as required.

*Reading note.* The middle exactness assumption enters only in the final direction.
-/

theorem exact_five_middle_zero (f : A →+ B) (g : B →+ C)
    (h : C →+ D) (k : D →+ E)
    (e₁ : meetsExactly f g) (e₂ : meetsExactly g h)
    (e₃ : meetsExactly h k) :
    Subsingleton C ↔ Function.Surjective f ∧ Function.Injective k := by
  rw [exactRight f g e₁, exactLeft h k e₃]
  constructor
  · intro hc
    exact ⟨fun b => hc.elim _ _, fun c => by
      rw [show c = 0 from hc.elim _ _, map_zero]⟩
  · rintro ⟨zg,zh⟩
    have z (c : C) : c = 0 := by
      obtain ⟨b,hb⟩ := (e₂ c).mp (zh c)
      exact hb.symm.trans (zg b)
    exact ⟨fun c d => (z c).trans (z d).symm⟩
end

/-!
### Workshop 13.8 — Measuring failure of exactness

Given abelian groups $`A\xrightarrow{f}B\xrightarrow{g}C` with $`gf=0`, prove that exactness at $`B` is equivalent to triviality of $`\ker g/\operatorname{im} f`.

*Hint.* Restrict the codomain of $`f` to the cycles before asking whether it is surjective.

*Solution.* Put $`Z=\ker g`. Because $`gf=0`, every $`f(a)` belongs to $`Z` and defines a value of a map $`\bar f:A\to Z`. Its quotient has one element exactly when $`\bar f` is onto.

Under exactness, any $`z\in Z` equals $`f(a)` for some $`a`, so $`\bar f` is onto. Conversely, surjectivity supplies a preimage for every $`b` with $`g(b)=0`. The reverse inclusion of image in kernel is already the hypothesis $`gf=0`.

*Reading note.* The restricted map remembers the proof of cycle membership. Equality of its values reduces to equality in $`B`.
-/

theorem exactHomology {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (e : ∀ a, g (f a) = 0) :
    meetsExactly f g ↔
      Subsingleton (Classes (f.codRestrict g.ker e)) := by
  rw [allClassesZero]
  constructor
  · intro h z
    obtain ⟨a,ha⟩ := (h z.val).mp z.property
    exact ⟨a,Subtype.ext ha⟩
  · intro sur b
    constructor
    · intro hb
      obtain ⟨a,ha⟩ := sur ⟨b,hb⟩
      exact ⟨a,congrArg Subtype.val ha⟩
    · rintro ⟨a,rfl⟩
      exact e a

/-!
## 14. Maps on homology

A relabelling of the edges of a triangle acts on integer triples. To make sense of the same operation on homology we must answer two questions. Does a closed chain stay closed? Could two choices of representative lead to different answers? Each question involves one square in a diagram of chain groups.

Work with abelian groups. A chain map consists of additive maps between corresponding chain groups which commute with the boundary maps. On the outgoing square, write $`b:B\to C` and $`v:V\to W` for boundaries. A chain map carries $`\ker b` into $`\ker v`. On the incoming square we can therefore work directly with the cycle groups.

In that setting use $`B,V` for the cycle groups and $`d:A\to B`, $`e:U\to V` for incoming boundaries. Write $`[z]` for the class of $`z` in $`B/d(A)`, and likewise in the target.

*Scope.* Additive chain maps and homotopies. The last calculation uses integral chains.
-/

/-!
### Lemma 14.1 — Transporting cycles

Let $`b:B\to C`, $`v:V\to W`, $`F:B\to V` and $`G:C\to W` be additive maps with $`vF=Gb`. Show that if $`bz=0` then $`v(Fz)=0`.

*Proof.* We are trying to compute the outgoing boundary after transporting the chain. Commutativity of the square allows us to take the boundary first. Applied to $`z`, it gives

$$`v(Fz)=G(bz)=G(0)=0.`

The middle equality uses the cycle assumption and the last uses additivity of $`G`. Thus $`Fz` belongs to the target cycle group. The result gives a restriction of $`F` to a map from source cycles to target cycles.

*Reading note.* The map in the next lower degree appears in the proof even though only $`F` is applied to the original cycle.
-/

section
variable {A B C U V W : Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]

lemma cycleTransport (b : B →+ C) (v : V →+ W)
    (F : B →+ V) (G : C →+ W) (h : ∀ x, v (F x) = G (b x))
    (z : B) (hz : b z = 0) : v (F z) = 0 := by
  rw [h, hz, map_zero]

/-!
### Theorem 14.2 — Defining the induced map

Let $`d:A\to B` and $`e:U\to V` be boundaries into cycle groups. Suppose $`F:B\to V` and $`K:A\to U` satisfy $`Fd=eK`. Then $`[z]\mapsto[Fz]` defines an additive map on the quotients.

*Proof.* Suppose $`[z]=[w]`. Choose $`a` with $`z-w=d(a)`. Applying $`F` gives

$$`Fz-Fw=F(d(a))=e(K(a)).`

This difference is a target boundary, so $`[Fz]=[Fw]`. The assignment is independent of the chosen representative. It preserves sums because $`F` and the quotient maps preserve sums.

In Lean the quotient construction asks for evidence that each source boundary maps to a target boundary. Once that evidence is supplied, evaluation on a representative follows by definition.

*Reading note.* We denote the induced map by $`F_*` and keep the auxiliary map $`K` implicit.
-/

def transportClass (d : A →+ B) (e : U →+ V)
    (F : B →+ V) (K : A →+ U) (h : ∀ a, F (d a) = e (K a)) :
    Classes d →+ Classes e :=
  QuotientAddGroup.map d.range e.range F (by
    rintro _ ⟨a,rfl⟩
    exact ⟨K a, (h a).symm⟩)

theorem transportRep (d : A →+ B) (e : U →+ V)
    (F : B →+ V) (K : A →+ U) (h : ∀ a, F (d a) = e (K a)) (z : B) :
    transportClass d e F K h (cycleClass d z) = cycleClass e (F z) :=
  rfl

/-!
### Lemma 14.3 — Testing maps on representatives

Let $`d:A\to B` be additive. Two homomorphisms $`f,g:B/d(A)\to V` are equal if $`f([z])=g([z])` for every $`z\in B`.

*Proof.* Equality of homomorphisms can be checked on each input. Fix $`x\in B/d(A)`. By construction the quotient map is onto, so there is some $`z\in B` with $`[z]=x`. The assumption now gives

$$`f(x)=f([z])=g([z])=g(x).`

This argument works for every $`x`. Lean expresses the passage to a representative by induction on the quotient. Both maps already have the quotient as their domain, so their outputs are independent of any choices.

*Reading note.* This test is especially useful for composites of induced maps. Every intermediate value remains a class with an explicit representative.
-/

theorem classesExt (d : A →+ B) (f g : Classes d →+ V)
    (h : ∀ z, f (cycleClass d z) = g (cycleClass d z)) : f = g := by
  apply AddMonoidHom.ext
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ z => exact h z

/-!
### Exercise 14.4 — The identity on classes

Apply identity maps to both groups in $`d:A\to B`. Prove the resulting map on $`B/d(A)` is the identity homomorphism.

*Hint.* First check the commuting square. Then compare the two candidate maps on an arbitrary representative.

*Solution.* For every $`a`, the identity on $`B` sends $`d(a)` to $`d(a)`, which is also the boundary of the identity applied to $`a`. Hence the two identity maps satisfy the condition for constructing an induced map.

Let $`[z]` be any class. The induced map sends it to the class of the identity applied to $`z`, which is just $`[z]`. The identity of the quotient has that same value. Testing on representatives proves equality of the homomorphisms.

*Reading note.* The identities on $`B` and $`B/d(A)` have different domains. The assertion connects them through the quotient construction.
-/

theorem transportId (d : A →+ B) :
    transportClass d d (AddMonoidHom.id B) (AddMonoidHom.id A)
      (fun _ => rfl) = AddMonoidHom.id (Classes d) := by
  apply classesExt d
  intro z
  rfl

/-!
### Example 14.5 — Reversing all signs

For an additive map $`d:A\to B` of abelian groups, apply negation in both groups. Compute the induced action on a class $`[z]\in B/d(A)`.

*Solution.* Negation preserves addition here because the groups are abelian. To check the required square take $`a\in A`. Since $`d` preserves additive inverses, $`-d(a)=d(-a)`. Thus the negative of a boundary is again a boundary.

The map on representatives sends $`[z]` to $`[-z]`. The quotient projection is additive, hence it preserves inverses too. Consequently

$$`[-z]=-[z].`

This computation works even if a particular class happens to equal its own negative.

*Reading note.* Reversing signs twice restores every class. A class killed by multiplication by two is already fixed after the first reversal.
-/

theorem reverseAction (d : A →+ B) (z : B) :
    let T := transportClass d d (-(AddMonoidHom.id B))
      (-(AddMonoidHom.id A)) (fun a => (map_neg d a).symm)
    T (cycleClass d z) = -cycleClass d z := by
  dsimp only
  rw [transportRep]
  exact map_neg (cycleClass d) z

/-!
### Theorem 14.6 — Composing before or after passage to classes

Given boundaries $`d:A\to B`, $`e:U\to V` and $`f:C\to W`, suppose $`F:B\to V`, $`G:V\to W`, $`K:A\to U` and $`L:U\to C` satisfy $`Fd=eK` and $`Ge=fL`. Prove $`G_*F_*=(GF)_*`.

*Proof.* Check first that the composite has the required companion map. For each $`a\in A`,

$$`GF(d(a))=G(e(K(a)))=f(L(K(a))).`

Thus $`LK` supplies the companion. On a class $`[z]`, applying the two induced maps successively gives $`[Fz]` and then $`[G(Fz)]`. Applying the induced map of $`GF` gives $`[G(Fz)]` directly. Equality on representatives proves the claim.

*Reading note.* Together with preservation of identities, this is functoriality. The order of arrows is preserved.
-/

theorem transportComp (d : A →+ B) (e : U →+ V) (f : C →+ W)
    (F : B →+ V) (K : A →+ U) (G : V →+ W) (L : U →+ C)
    (h : ∀ a, F (d a) = e (K a)) (j : ∀ u, G (e u) = f (L u)) :
    (transportClass e f G L j).comp (transportClass d e F K h) =
    transportClass d f (G.comp F) (L.comp K)
      (fun a => by simp only [AddMonoidHom.comp_apply,h,j]) := by
  apply classesExt d
  intro z
  rfl

/-!
### Exercise 14.7 — A homotopy on one cycle

In chain groups suppose $`b:B\to C`, $`e:U\to V`, $`F,G:B\to V`, $`s:B\to U` and $`t:C\to V` are additive. For $`bz=0` prove $`Fz` and $`Gz` have the same class in $`V/e(U)` assuming for all $`x` that

$$`F(x)-G(x)=e(s(x))+t(b(x)).`

*Hint.* Apply the equation only after choosing a cycle. Which term disappears?

*Solution.* Put $`x=z` in the given equation. Since $`bz=0`, the second term becomes $`t(0)=0`. This leaves $`Fz-Gz=e(sz)`, so $`sz` is a witness that the difference is a boundary. The class difference criterion proves the result.

*Reading note.* Here $`V` is the ambient chain group. When both images are cycles and all boundaries are cycles, the same witness works inside the cycle group.
-/

theorem cycleHomotopy (b : B →+ C) (e : U →+ V) (F G : B →+ V)
    (s : B →+ U) (t : C →+ V)
    (H : ∀ x, F x - G x = e (s x) + t (b x))
    (z : B) (hz : b z = 0) :
    cycleClass e (F z) = cycleClass e (G z) := by
  apply (classDiff e _ _).mpr
  exact ⟨s z, by rw [H, hz, map_zero, add_zero]⟩

/-!
### Theorem 14.8 — Homotopic maps induce equal actions

Work with boundaries $`d:A\to B` and $`e:U\to V` into cycle groups. Let $`F,G:B\to V` have companions $`K,L:A\to U` with $`Fd=eK` and $`Gd=eL`. Suppose $`s:B\to U` satisfies $`Fz-Gz=e(sz)` for every cycle $`z`. Then $`F_*=G_*`.

*Proof.* Each companion makes its corresponding map on classes well defined. To compare the two maps fix a representative $`z`. Their values are $`[Fz]` and $`[Gz]`. The assumed identity exhibits their difference as the class of a boundary, so the two values agree.

As every class has a representative, the induced homomorphisms coincide.

*Reading note.* For a chain homotopy the preceding calculation gives exactly this identity on cycles. The homomorphisms on the original chains may still differ.
-/

theorem homotopyDescent (d : A →+ B) (e : U →+ V)
    (F G : B →+ V) (K L : A →+ U)
    (h : ∀ a, F (d a) = e (K a)) (j : ∀ a, G (d a) = e (L a))
    (s : B →+ U) (H : ∀ z, F z - G z = e (s z)) :
    transportClass d e F K h = transportClass d e G L j := by
  apply classesExt d
  intro z
  rw [transportRep, transportRep, classDiff]
  exact ⟨s z,(H z).symm⟩

end

/-!
### Workshop 14.9 — Swapping two sides

In the quotient of $`\mathbb Z^3` by the boundaries $`(n,-n,n)`, a class has normal representative $`(0,u,v)`. Swap the first and third entries of each chain. Determine the induced action on $`(u,v)`.

*Hint.* Check the boundary of one face and then eliminate the first coordinate from the transformed chain.

*Solution.* The permutation fixes every $`(n,-n,n)` because the outer entries coincide. Its companion on faces is the identity. Applying the induced map to our representative gives the class of $`(v,u,0)`.

To restore normal form, subtract the boundary $`(v,-v,v)`. This gives

$$`(v,u,0)-(v,-v,v)=(0,u+v,-v).`

Thus the required transformation is $`(u,v)\mapsto(u+v,-v)`. As a check, applying it twice gives $`(u+v-v,v)=(u,v)`.

*Reading note.* A permutation in chain coordinates can mix coordinates on the quotient.
-/

def sideSwap : TripleChain →+ TripleChain where
  toFun p := (p.2.2, p.2.1, p.1)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem swapAction (u v : ℤ) :
    let T := transportClass faceBoundary faceBoundary sideSwap
      (AddMonoidHom.id ℤ) (fun _ => rfl)
    T (cycleClass faceBoundary (0,u,v)) =
      cycleClass faceBoundary (0,u+v,-v) := by
  dsimp only
  rw [transportRep]
  change cycleClass faceBoundary (v,u,0) = _
  rw [parachuteNormal]
  simp [add_comm]

/-!
## 15. Singular homology and retractions

A singular $`n`-simplex of $`X` is a continuous map from the standard simplex $`\{(t_0,\ldots,t_n)\mid t_i\geq0,\ \sum t_i=1\}` to $`X`. In positive degrees its boundary is the alternating sum of restrictions to the faces $`t_i=0`. In degree zero the boundary vanishes. Each codimension two face occurs twice with opposite signs in the next boundary. Thus finite formal sums of simplices with coefficients form a chain complex.

We write $`H_n` for cycles modulo boundaries. The same construction works with coefficient object $`R` in a preadditive category having the required coproducts and homology. A coproduct here forms one formal copy of $`R` per simplex. In abelian groups it is a direct sum. Arrows $`f\gg g` apply $`f` first. The identity arrow is written $`1`. A chain homotopy from $`g` to $`f` writes $`f-g=ds+sd` with $`s` shifting degree opposite to $`d`.

*Scope.* Singular chains use all continuous simplices. Coefficients are fixed.
-/

/-!
### Lemma 15.1 — Chain homotopy is an equivalence

For complexes $`K,L` of a common shape in a preadditive category, prove that existence of a homotopy between chain maps $`K\to L` is an equivalence relation.

*Proof.* For reflexivity choose the zero family. Then $`f-f=d0+0d`. If $`s` witnesses $`f-g`, its negative witnesses $`g-f`, proving symmetry. Given a second witness $`t` for $`g-h`, addition gives $`f-h=d(s+t)+(s+t)d`. This proves transitivity. Each construction preserves the allowed degree shift.
-/

section
open CategoryTheory AlgebraicTopology
variable {V : Type*} [Category V] [Preadditive V]
variable {ι : Type*} {c : ComplexShape ι}

lemma homotopyRelation (K L : HomologicalComplex V c) :
    Equivalence (fun f g : K ⟶ L => Nonempty (Homotopy f g)) :=
  ⟨fun f => ⟨Homotopy.refl f⟩, fun ⟨h⟩ => ⟨h.symm⟩,
    fun ⟨h⟩ ⟨k⟩ => ⟨h.trans k⟩⟩

/-!
### Theorem 15.2 — Homotopic maps on homology

If $`f,g:K\to L` are chain homotopic and both complexes have homology at $`i`, show that $`H_i(f)=H_i(g)`.

*Proof.* Restrict $`f-g=ds+sd` to the kernel of the outgoing differential. The summand $`sd` vanishes there because the differential vanishes on its kernel. The remaining map $`ds` factors through the incoming differential. The projection from cycles to homology kills this composite.

Thus the two induced maps agree after precomposition with the quotient projection onto homology. This projection is an epimorphism, so the maps agree. The library comparison implements this argument for general complex shapes.
-/

theorem equalOnHomology {K L : HomologicalComplex V c} {f g : K ⟶ L}
    (h : Homotopy f g) (i : ι) [K.HasHomology i] [L.HasHomology i] :
    HomologicalComplex.homologyMap f i =
      HomologicalComplex.homologyMap g i := by
  classical
  exact h.homologyMap_eq i

/-!
### Example 15.3 — A composite of spatial maps

Let $`f:A\to X` and $`g:X\to Y` be continuous. Show $`H_n(g\circ f)=H_n(g)\circ H_n(f)` for fixed coefficients.

*Solution.* A simplex $`\sigma` is sent first to $`f\circ\sigma` and then to $`g\circ(f\circ\sigma)`. This equals $`(g\circ f)\circ\sigma` pointwise. Postcomposition commutes with restriction to faces. Hence both operations preserve cycles and boundaries and induce the same map on homology. This is the composition law of the homology functor.
-/

variable [Limits.HasCoproducts.{0} V] [CategoryWithHomology V]
variable (R : V) (n : ℕ) {A X Y : TopCat.{0}}

theorem singularComposite (f : A ⟶ X) (g : X ⟶ Y) :
    let H := (singularHomologyFunctor V n).obj R
    H.map (f ≫ g) = H.map f ≫ H.map g :=
  ((singularHomologyFunctor V n).obj R).map_comp f g

/-!
### Theorem 15.4 — A retract splits in every degree

Suppose $`i:A\to X` and $`r:X\to A` satisfy $`r\circ i=1_A`. Show that the map induced by $`i` has a left inverse on homology.

*Proof.* Apply the homology functor to the retraction equation. The composite on the left becomes the composite of the induced maps. The identity on the right sends every simplex to itself, hence induces the identity on the quotient. Consequently $`H_n(r)` undoes $`H_n(i)`, even if $`i\circ r` is far from the identity on $`X`.
-/

theorem singularSplit (i : A ⟶ X) (r : X ⟶ A) (hr : i ≫ r = 𝟙 A) :
    let H := (singularHomologyFunctor V n).obj R
    H.map i ≫ H.map r = 𝟙 (H.obj A) := by
  dsimp only
  rw [← Functor.map_comp, hr]
  exact ((singularHomologyFunctor V n).obj R).map_id A

/-!
### Exercise 15.5 — Detecting equality after inclusion

In the retraction setting, let two arrows $`u,v` into $`H_n(A)` become equal after the induced inclusion. Show $`u=v`.

*Hint.* Postcompose with the homology map of the retraction.

*Solution.* The new equality is $`H_n(r)H_n(i)u=H_n(r)H_n(i)v`. Associate the last two operations on each side and use the splitting equation. The identity leaves $`u,v` unchanged. For abelian groups the same computation applied to elements proves injectivity.
-/

theorem detectAfterInclusion (i : A ⟶ X) (r : X ⟶ A)
    (hr : i ≫ r = 𝟙 A) {B : V} :
    let H := (singularHomologyFunctor V n).obj R
    ∀ u v : B ⟶ H.obj A, u ≫ H.map i = v ≫ H.map i → u = v := by
  dsimp only
  intro u v e
  have E := congrArg (fun t => t ≫
    ((singularHomologyFunctor V n).obj R).map r) e
  simpa only [Category.assoc, singularSplit R n i r hr,
    Category.comp_id] using E

/-!
### Exercise 15.6 — Positive degrees on scattered points

In a totally disconnected space $`X`, every connected subset has at most one point. Prove that $`H_n(X)` vanishes for $`n>0`.

*Hint.* The domain of each simplex is convex and therefore connected.

*Solution.* Every continuous simplex has connected image and so is constant. In every dimension the chains are thus one copy of the same coproduct indexed by points. All face maps identify with the identity. The alternating sum of $`n+1` identity maps is zero for odd $`n` and the identity for even $`n`.

In positive even degree the outgoing differential has zero kernel. In odd degree every cycle lies in the image of the next identity. In both cases the homology object is zero.
-/

theorem scatteredPositive (X : TopCat.{0}) [TotallyDisconnectedSpace X]
    (hn : n ≠ 0) :
    Limits.IsZero (((singularHomologyFunctor V n).obj R).obj X) :=
  isZero_singularHomologyFunctor_of_totallyDisconnectedSpace V n R X hn

/-!
### Workshop 15.7 — Counting the surviving summands

Compute the zeroth homology of a totally disconnected space $`X` with coefficients $`R`.

*Hint.* Examine the boundary of a constant edge and remember where the complex stops.

*Solution.* Points give the generators of degree zero. Each edge has connected image so its two endpoints coincide. Its boundary is the difference of the same point with itself, hence zero. There is no outgoing differential below degree zero. Every zero-chain is therefore a cycle and the boundary subgroup is zero.

Consequently the coproduct of one $`R` for each point survives unchanged. For two isolated points and integer coefficients this gives two independent integer coordinates.
-/

open CategoryTheory.Limits

theorem scatteredZero (X : TopCat.{0}) [TotallyDisconnectedSpace X] :
    Nonempty (((singularHomologyFunctor V 0).obj R).obj X ≅
      ∐ fun _ : X => R) :=
  ⟨singularHomologyFunctorZeroOfTotallyDisconnectedSpace V R X⟩
end

/-!
## 16. Dual maps and cochains

Draw an arrow between two cities and write the altitude at each endpoint. The signed altitude gain is obtained by reading those labels on the boundary of the arrow, with a plus sign at the finish and a minus sign at the start. This is the first example of a coboundary.

Let the chains have abelian groups $`C_n` and boundary maps $`d_n:C_n\to C_{n-1}` satisfying $`d_n d_{n+1}=0`. Fix an abelian coefficient group $`G`. An $`n`-cochain is an additive map $`C_n\to G`. These maps form a group under pointwise addition. Reading a cochain $`\phi` on the boundary of a chain defines its coboundary $`\delta\phi=\phi\circ d_{n+1}`.

A cochain is closed, or a cocycle, when its coboundary is zero. It is exact when it is itself a coboundary. We will see why exact cochains are closed and how to transport these conditions between complexes.

*Scope.* Abelian chain and coefficient groups. No finiteness or choice of basis is required.
-/

/-!
### Lemma 16.1 — Adding two readings

Given a boundary $`d:B\to A` and cochains $`\phi,\psi:A\to G`, show that taking the coboundary preserves addition.

$$`\delta(\phi+\psi)=\delta\phi+\delta\psi.`

*Proof.* A cochain on $`B` is determined by its values on elements of $`B`. Fix one such element $`b`. To evaluate the left side, first form $`db` in $`A`, then evaluate the sum of the cochains there. Pointwise addition gives

$$`(\phi+\psi)(db)=\phi(db)+\psi(db).`

These two summands are precisely the values of $`\delta\phi` and $`\delta\psi` on $`b`. Since $`b` was arbitrary, we have equality of the additive maps.

*Reading note.* In Lean, the arrow decorated with a plus sign denotes a function packaged with proofs that it preserves zero and addition.
-/

section
variable {A B C D G : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D] [AddCommGroup G]

def coboundary (d : B →+ A) (φ : A →+ G) : B →+ G := φ.comp d

lemma coboundary_add (d : B →+ A) (φ ψ : A →+ G) :
    coboundary d (φ + ψ) = coboundary d φ + coboundary d ψ := by
  ext b
  rfl

/-!
### Theorem 16.2 — Why the coboundary squares to zero

Let $`C\xrightarrow{d_2}B\xrightarrow{d_1}A` be consecutive boundary maps with $`d_1d_2=0`. Every $`\phi:A\to G` satisfies $`\delta(\delta\phi)=0`.

*Proof.* The twice-transformed cochain takes inputs in $`C`. At $`x\in C` its value is

$$`((\phi\circ d_1)\circ d_2)(x)=\phi(d_1(d_2x))=\phi(0)=0.`

The middle step is the chain condition evaluated at $`x`. The final step uses additivity of $`\phi`. Equality at every input gives the zero cochain. In particular every exact cochain is closed.

*Reading note.* We may now form $`H^n=\ker(\delta^n)/\operatorname{im}(\delta^{n-1})`. Its elements are closed cochains, with two representatives identified when their difference is exact.
-/

theorem coboundary_squared (d₁ : B →+ A) (d₂ : C →+ B)
    (h : d₁.comp d₂ = 0) (φ : A →+ G) :
    coboundary d₂ (coboundary d₁ φ) = 0 := by
  ext x
  have hz : d₁ (d₂ x) = 0 := DFunLike.congr_fun h x
  change φ (d₁ (d₂ x)) = 0
  rw [hz, map_zero]

/-!
### Example 16.3 — A climb on one edge

An edge joins the first vertex to the second. Give these vertices heights $`3` and $`8`. Compute the coboundary of this height assignment on one positively oriented copy of the edge.

*Solution.* Write a vertex chain as a pair $`(a,b)` of integers. The height cochain sends it to $`3a+8b`. The boundary of $`n` copies of the edge is $`(-n,n)`, since each copy ends at the second vertex and starts at the first.

Evaluate the height cochain on the boundary of one edge. The first coordinate contributes $`-3` and the second contributes $`8`, so the result is $`5`. In the code the boundary bundles the negative identity and the identity into one pair.

*Reading note.* The minus sign records orientation. The value of the coboundary is the signed change along the arrow.
-/

def altitudeBoundary : ℤ →+ ℤ × ℤ :=
  (-(AddMonoidHom.id ℤ)).prod (AddMonoidHom.id ℤ)

theorem edgeDrop :
    coboundary altitudeBoundary
      (3 • AddMonoidHom.fst ℤ ℤ + 8 • AddMonoidHom.snd ℤ ℤ) 1 = 5 := by
  change (3 : ℕ) • (-1 : ℤ) + (8 : ℕ) • (1 : ℤ) = 5
  norm_num

/-!
### Lemma 16.4 — The order of pullbacks

For $`f:A\to B`, $`g:B\to C` and $`\phi:C\to G`, define $`f^*\psi=\psi\circ f`. Prove $`(g\circ f)^*\phi=f^*(g^*\phi)`.

*Proof.* Begin at the far end of the chain of maps, with a reading on $`C`. Pull it back along $`g` to get the reading $`b\mapsto\phi(g(b))` on $`B`. Pull back again along $`f`. An input $`a` now gives $`\phi(g(f(a)))`.

Pulling back directly along the composite gives exactly that same value. Thus the two cochains on $`A` agree. The two ways of evaluating a composite reduce to the same expression in Lean.

*Reading note.* This reversal of arrows is called contravariance. Following a chain along $`f` and $`g` transports a reading in the opposite direction.
-/

lemma pullback_comp (f : A →+ B) (g : B →+ C) (φ : C →+ G) :
    φ.comp (g.comp f) = (φ.comp g).comp f := rfl

/-!
### Theorem 16.5 — A square of boundaries

Suppose $`d_X:B\to A`, $`d_Y:D\to C`, $`f_0:A\to C` and $`f_1:B\to D` satisfy $`f_0d_X=d_Yf_1`. Prove for $`\phi:C\to G` that

$$`\delta_X(f_0^*\phi)=f_1^*(\delta_Y\phi).`

*Proof.* For each $`b\in B`, the square of maps gives two paths to an element of $`C`. The first takes its boundary in $`X` and then applies $`f_0`. The second first transports $`b` by $`f_1` and then takes its boundary in $`Y`.

The hypothesis says that these paths arrive at the same element. Applying $`\phi` to their endpoints gives the equality $`\phi(f_0(d_Xb))=\phi(d_Y(f_1b))`. These are the two readings in the assertion.

*Reading note.* This square expresses precisely the part of the chain map condition that involves two adjacent degrees.
-/

theorem pullback_coboundary
    (dX : B →+ A) (dY : D →+ C) (f₀ : A →+ C) (f₁ : B →+ D)
    (h : f₀.comp dX = dY.comp f₁) (φ : C →+ G) :
    coboundary dX (φ.comp f₀) = (coboundary dY φ).comp f₁ := by
  change φ.comp (f₀.comp dX) = φ.comp (dY.comp f₁)
  rw [h]

/-!
### Exercise 16.6 — Detecting a nonexact reading

Let $`z\in B` be a cycle, so $`dz=0` for the boundary $`d:B\to A`. Prove that every coboundary $`\delta\phi` with $`\phi:A\to G` vanishes on $`z`.

*Hint.* Compare the chain on which you evaluate $`\phi` with the one on which you evaluate $`\delta\phi`.

*Solution.* By definition, reading $`\delta\phi` on $`z` means reading $`\phi` on the element $`dz` of $`A`. Since $`z` is a cycle, this input is the zero chain. Every additive map sends zero to zero, which gives

$$`(\delta\phi)(z)=\phi(dz)=\phi(0)=0.`

The conclusion holds for every possible choice of the preceding cochain $`\phi`. Thus finding a single cycle with a nonzero reading rules out exactness.

*Reading note.* To exhibit a nonzero cohomology class by this test, first verify that the proposed representative is closed.
-/

theorem coboundary_on_cycle (d : B →+ A) (φ : A →+ G)
    (z : B) (hz : d z = 0) : coboundary d φ z = 0 := by
  change φ (d z) = 0
  rw [hz, map_zero]

/-!
### Exercise 16.7 — Pulling back a cocycle

Let $`d_X:B\to A` and $`d_Y:D\to C` be boundaries, with $`f_0:A\to C` and $`f_1:B\to D` satisfying $`f_0d_X=d_Yf_1`. Suppose $`\phi:C\to G` is closed, meaning $`\phi\circ d_Y=0`. Show that $`\phi\circ f_0` is closed.

*Hint.* Replace the coboundary of the pullback by the pullback of a coboundary.

*Solution.* The square theorem identifies the new coboundary with $`f_1^*(\delta_Y\phi)`. The hypothesis says $`\delta_Y\phi` is zero, so this is a pullback of the zero reading. Its value at $`b` is zero evaluated at $`f_1(b)`, which is zero for every $`b`.

Consequently the pulled-back cochain is closed. No inverse to $`f_0` or $`f_1` is needed, and the original closed cochain could be nonzero.

*Reading note.* This checks the first requirement for a construction on cohomology. We still have to check that changing representatives does not change the answer.
-/

theorem pullback_closed
    (dX : B →+ A) (dY : D →+ C) (f₀ : A →+ C) (f₁ : B →+ D)
    (h : f₀.comp dX = dY.comp f₁) (φ : C →+ G)
    (hφ : coboundary dY φ = 0) : coboundary dX (φ.comp f₀) = 0 := by
  rw [pullback_coboundary dX dY f₀ f₁ h, hφ]
  rfl

/-!
### Workshop 16.8 — Changing a representative

In a square $`f_0d_X=d_Yf_1`, assume $`u,v:D\to G` satisfy $`u-v=\delta_Y\phi` for some $`\phi:C\to G`. Prove $`f_1^*u-f_1^*v` is a coboundary on $`X` and construct a primitive.

*Hint.* A primitive is a cochain whose coboundary is the desired difference. Try pulling $`\phi` back one degree lower.

*Solution.* Choose $`\psi=\phi\circ f_0`. On a chain $`b\in B`, the difference of the two pullbacks equals $`(u-v)(f_1b)` by pointwise subtraction. Use the given expression for this difference to obtain

$$`(u-v)(f_1b)=\phi(d_Yf_1b)=\phi(f_0d_Xb)=\psi(d_Xb).`

The last expression is $`(\delta_X\psi)(b)`, so our choice works. Applied to closed $`u` and $`v`, this proves the required independence from the choice of a representative.

*Reading note.* No closedness assumption was needed for the calculation of the difference itself.
-/

theorem pullback_class
    (dX : B →+ A) (dY : D →+ C) (f₀ : A →+ C) (f₁ : B →+ D)
    (h : f₀.comp dX = dY.comp f₁) (u v : D →+ G)
    (hv : ∃ φ : C →+ G, u - v = coboundary dY φ) :
    ∃ ψ : A →+ G, u.comp f₁ - v.comp f₁ = coboundary dX ψ := by
  obtain ⟨φ, hφ⟩ := hv
  refine ⟨φ.comp f₀, ?_⟩
  rw [pullback_coboundary dX dY f₀ f₁ h, ← hφ]
  rfl
end

/-!
## 17. Potentials and path integrals

A traveler records a signed gain on every route. The record is additive if following one route and then a second adds their gains. Could all of these numbers come from a single table of values assigned to points, with the gain on each route equal to the difference of the two table entries?

Take a topological space $`X` and an abelian group $`G`. A path reading $`\phi` gives an element of $`G` to each continuous path $`p:a\to b`. We write $`p*q` for travel along $`p` and then $`q`, and $`\bar p` for reversal. Additivity here refers to concatenating paths.

A potential is any function $`u:X\to G`. Its endpoint difference on $`p` is $`\delta u(p)=u(b)-u(a)`. This agrees with the coboundary formula on the boundary of an oriented path. We work directly with path readings. When additivity is needed it will be an explicit hypothesis.

*Scope.* Path readings with values in an abelian group. Potentials need not be continuous.
-/

/-!
### Lemma 17.1 — Gains telescope

For paths $`p:a\to b` and $`q:b\to c` and a potential $`u`, show that $`\delta u(p*q)=\delta u(p)+\delta u(q)`.

*Proof.* The concatenated route begins at $`a` and ends at $`c`, so the left side is $`u(c)-u(a)`. If we evaluate the two legs separately, the first contributes $`u(b)-u(a)`, and the second contributes $`u(c)-u(b)`.

$$`(u(b)-u(a))+(u(c)-u(b))=u(c)-u(a).`

The two occurrences of the intermediate value cancel because the coefficient group is abelian. This gives the gain on the whole path. We did not have to sample the potential at intermediate times along either leg.

*Reading note.* In Lean, the endpoints are part of the type of the path. This is why the definition can use both endpoints without inspecting the path parameter.
-/

section
variable {X G : Type*} [TopologicalSpace X] [AddCommGroup G]

def pathDrop (u : X → G) {a b : X} (_ : Path a b) := u b - u a

lemma pathDrop_add (u : X → G) {a b c : X} (p : Path a b)
    (q : Path b c) :
    pathDrop u (p.trans q) = pathDrop u p + pathDrop u q := by
  unfold pathDrop
  abel

/-!
### Lemma 17.2 — Returning along the same route

Show that $`\delta u(\bar p)=-\delta u(p)` for every potential $`u` and path $`p:a\to b`.

*Proof.* The reversal has initial point $`b` and final point $`a`. Reading the potential on the reversed route gives $`u(a)-u(b)`. Add this to the original gain $`u(b)-u(a)`. Both endpoint values cancel, leaving zero.

Thus the reversed gain is an additive inverse of the original gain, which proves the formula. In the formal argument, unfolding the definition identifies the endpoints of the reversed path automatically. The remaining equality is an identity in an abelian group.

*Reading note.* This calculation concerns readings already known to come from potentials. For arbitrary path data, reversal need not negate the reading without additional assumptions.
-/

theorem pathDrop_reverse (u : X → G) {a b : X} (p : Path a b) :
    pathDrop u p.symm = -pathDrop u p := by
  unfold pathDrop
  abel

/-!
### Example 17.3 — A nonlinear potential

On the real line let $`u(t)=t^2`. Compute the gain assigned by this potential to any path that begins at $`2` and ends at $`5`.

*Solution.* Evaluate the potential at the two endpoints. The final value is $`25` and the initial value is $`4`. Subtraction therefore gives

$$`\delta u(p)=u(5)-u(2)=25-4=21.`

The formula did not use any monotonicity of the route. A path that turns back several times or passes through negative values receives the same gain. One can take a straight segment as a representative, but the result in Lean quantifies over every continuous path with the indicated endpoints.

*Reading note.* Dependence on endpoints is a property of the reading. The paths themselves may have very different geometric behavior.
-/

theorem pathDrop_segment (p : Path (2 : ℝ) 5) :
    pathDrop (fun t => t^2) p = 21 := by
  norm_num [pathDrop]

/-!
### Exercise 17.4 — Changing the zero level

Fix $`c\in G`. Show that replacing $`u(x)` by $`u(x)+c` for all $`x` preserves every path reading.

*Hint.* Expand the difference at the endpoints. Check the signs with which $`c` occurs.

*Solution.* Given $`p:a\to b`, the new reading is $`(u(b)+c)-(u(a)+c)`. The second parenthesis is subtracted in full, so its contribution contains $`-c`. Cancelling the pair $`c` and $`-c` gives $`u(b)-u(a)`, the original reading.

This works for each path separately, even in a space with several path components. The same choice of $`c` was used at the two ends of the path, which is exactly what made cancellation possible.

*Reading note.* A path reading can determine a relative level even when it cannot determine an absolute one.
-/

theorem pathDrop_shift (u : X → G) (c : G) {a b : X} (p : Path a b) :
    pathDrop (fun x => u x + c) p = pathDrop u p := by
  unfold pathDrop
  exact add_sub_add_right_eq_sub _ _ _

/-!
### Theorem 17.5 — Recovering a potential from routes

Assume $`X` is path connected. Fix $`o\in X`. Suppose $`\phi` is additive under concatenation and gives equal readings to any two paths with equal endpoints. Construct $`u` with $`\phi(p)=u(b)-u(a)` for all $`p:a\to b`.

*Proof.* For every $`x` choose a reference path $`r_x:o\to x` and set $`u(x)=\phi(r_x)`. The choice exists by path connectedness. For $`p:a\to b`, the routes $`r_a*p` and $`r_b` have the same endpoints. Hence

$$`u(a)+\phi(p)=\phi(r_a*p)=\phi(r_b)=u(b).`

The first equality is additivity. Subtract $`u(a)` to obtain the desired expression.

*Reading note.* Arbitrary reference paths suffice. Their dependence on $`x` need not be continuous, since the argument asks for a function on points.
-/

theorem endpoint_cochain_is_coboundary [PathConnectedSpace X]
    (base : X) (φ : ∀ {a b : X}, Path a b → G)
    (hadd : ∀ {a b c : X} (p : Path a b) (q : Path b c),
      φ (p.trans q) = φ p + φ q)
    (he : ∀ {a b : X} (p q : Path a b), φ p = φ q) :
    ∃ u : X → G, ∀ {a b : X} (p : Path a b), φ p = u b - u a := by
  let r (a : X) := PathConnectedSpace.somePath base a
  refine ⟨fun a => φ (r a), ?_⟩
  intro a b p
  have h := he ((r a).trans p) (r b)
  rw [hadd] at h
  rw [eq_sub_iff_add_eq, add_comm]
  exact h

/-!
### Theorem 17.6 — How much freedom remains?

If $`X` is path connected and the readings of $`u` and $`v` agree on every path, prove $`u(x)-v(x)=u(o)-v(o)` for every $`x`, where $`o` is fixed.

*Proof.* Choose a path from $`o` to $`x`. Applying the equality of the readings to this particular path gives $`u(x)-u(o)=v(x)-v(o)`. Move the terms involving $`x` to the left and those involving $`o` to the right.

$$`u(x)-v(x)=u(o)-v(o).`

The right side no longer depends on the destination. This proves that the difference between the potentials is constant on the space.

*Reading note.* The path from $`o` to $`x` is the only use of path connectedness. If it is unavailable between components, this argument compares values only within a component.
-/

theorem pathDrop_unique [PathConnectedSpace X] (base : X)
    (u v : X → G) (h : ∀ {a b : X} (p : Path a b),
      pathDrop u p = pathDrop v p) :
    ∀ x, u x - v x = u base - v base := by
  intro x
  have e := h (PathConnectedSpace.somePath base x)
  unfold pathDrop at e
  calc
    _ = (u x - u base) - (v x - v base) + (u base - v base) := by abel
    _ = _ := by rw [e, sub_self, zero_add]

/-!
### Exercise 17.7 — A test on closed routes

A period is the reading of a loop. Show that every period of a reading given by a potential must vanish.

*Hint.* The start and finish of a loop agree, even when the path is far from constant.

*Solution.* A loop based at $`a` is a path $`p:a\to a`. The potential formula therefore reads $`\delta u(p)=u(a)-u(a)`. This difference is zero in any additive group.

No contraction of the loop is used. It is the equality of the two endpoint values that forces the reading to vanish. Consequently a single loop with nonzero reading obstructs any representation of the form $`\delta u`.

*Reading note.* It is important to distinguish a loop having zero period for this particular reading from that loop being homotopic to a constant path.
-/

theorem pathDrop_zero_loop (u : X → G) {a : X} (p : Path a a) :
    pathDrop u p = 0 := sub_self _

/-!
### Workshop 17.8 — The period criterion

On a path-connected $`X` with basepoint $`o`, let $`\phi` be additive under concatenation. Prove that all its periods vanish exactly when it comes from a potential.

*Hint.* Given paths $`p,q:a\to b`, attach the same return path $`\bar q` to both. Do you need to know its reading?

*Solution.* Suppose all periods vanish. Both $`p*\bar q` and $`q*\bar q` are loops at $`a`, so additivity gives $`\phi(p)+\phi(\bar q)=0=\phi(q)+\phi(\bar q)`. Cancel the shared summand. Now the reading depends only on the endpoints, and the reference-path construction supplies a potential.

Conversely any potential has zero reading on every loop by endpoint cancellation. This proves both implications.

*Reading note.* No assumption of homotopy invariance enters the argument. The same return route appears on both sides.
-/

theorem loopPeriodCriterion [PathConnectedSpace X] (base : X)
    (φ : ∀ {a b : X}, Path a b → G)
    (hadd : ∀ {a b c : X} (p : Path a b) (q : Path b c),
      φ (p.trans q) = φ p + φ q) :
    (∀ {x : X} (p : Path x x), φ p = 0) ↔
      ∃ u : X → G, ∀ {a b : X} (p : Path a b), φ p = u b - u a := by
  constructor
  · intro h
    apply endpoint_cochain_is_coboundary base φ hadd
    intro a b p q
    apply add_right_cancel (b := φ q.symm)
    rw [← hadd, ← hadd, h, h]
  · rintro ⟨u, hu⟩ x p
    rw [hu, sub_self]
end

/-!
## 18. Splitting a coefficient sequence

Suppose a coefficient comes with a visible part and some hidden information. A projection $`p:B\to A` reports the visible part. When can we reconstruct each element of $`B` uniquely from its report and a correction that the projection cannot see?

Work with abelian groups and additive maps. The kernel $`K=\ker p` consists of elements $`k` with $`p(k)=0`. An additive section of $`p` is a map $`s:A\to B` satisfying $`p(s(a))=a` for all $`a`. It chooses a lift of each visible value in a way that respects addition.

A section makes the sequence $`0\to K\to B\to A\to0` split. Here the first nonzero arrow includes $`K` in $`B`, and the second is $`p`. We will construct the product coordinates explicitly, see which choices depend on the section and decide when a cochain descends through the projection.

*Scope.* Abelian groups with a specified additive section. Surjectivity alone is weaker.
-/

/-!
### Lemma 18.1 — Two consequences of a section

Given $`p:B\to A` and $`s:A\to B` with $`p\circ s=\mathrm{id}_A`, show that $`p` is surjective and $`s` is injective.

*Proof.* Let $`a\in A`. The element $`s(a)` is a preimage of $`a` under $`p` because the composite acts as the identity. This supplies a preimage for every element of $`A`.

For the second assertion, suppose $`s(a)=s(b)`. Apply $`p` to the equality. The left side becomes $`a` and the right side becomes $`b`. Thus $`a=b`, proving injectivity.

*Reading note.* The argument only used the composite identity. Additivity will become important when we begin subtracting different lifts.
-/

section
variable {A B G : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup G]

lemma sectionPair (p : B →+ A) (s : A →+ B)
    (hs : ∀ a, p (s a) = a) :
    Function.Surjective p ∧ Function.Injective s := by
  refine ⟨fun a => ⟨s a, hs a⟩, ?_⟩
  intro a b h
  simpa only [hs] using congrArg p h

/-!
### Lemma 18.2 — Isolating the invisible part

If $`s` is a section of $`p`, show that $`b-s(p(b))` belongs to $`\ker p` for every $`b\in B`.

*Proof.* First apply $`p` to both terms of the difference. Since $`p` is additive it carries a difference to the corresponding difference of its two values.

$$`p\bigl(b-s(p(b))\bigr)=p(b)-p(s(p(b)))=p(b)-p(b)=0.`

The middle equality applies the section identity to the particular element $`p(b)` of $`A`. The final equality is exactly the membership test for the kernel.

*Reading note.* The element $`s(p(b))` is the chosen lift of the report. The residual measures how far the actual element is from that chosen lift.
-/

lemma residual_kernel (p : B →+ A) (s : A →+ B)
    (hs : ∀ a, p (s a) = a) (b : B) : p (b - s (p b)) = 0 := by
  rw [map_sub, hs, sub_self]

/-!
### Lemma 18.3 — Recovering the first coordinate

Let $`K=\ker p` and suppose $`p\circ s=\mathrm{id}_A`. Construct the additive map $`R:A\times K\to B` given by $`R(a,k)=s(a)+k`. Show that $`p(R(a,k))=a`.

*Proof.* The pair $`(0,0)` goes to zero. On adding two pairs, the first components give $`s(a+a')=s(a)+s(a')`. The kernel components add in $`B`, so commuting the middle summands gives $`R(a,k)+R(a',k')`. Thus $`R` is additive.

Applying $`p` to $`R(a,k)` gives $`p(s(a))+p(k)=a+0=a`. The second term is zero by membership in $`K`.

*Reading note.* A kernel element in Lean carries an underlying element of $`B` and a proof that its projection vanishes.
-/

def reassemble (p : B →+ A) (s : A →+ B) : A × p.ker →+ B where
  toFun q := s q.1 + q.2.val
  map_zero' := by simp
  map_add' x y := by
    change s (x.1 + y.1) + (x.2.val + y.2.val) =
      s x.1 + x.2.val + (s y.1 + y.2.val)
    rw [map_add]
    abel

lemma reassemble_first (p : B →+ A) (s : A →+ B)
    (hs : ∀ a, p (s a) = a) (q : A × p.ker) :
    p (reassemble p s q) = q.1 := by
  change p (s q.1 + q.2.val) = q.1
  rw [map_add, hs, show p q.2.val = 0 from q.2.property, add_zero]

/-!
### Theorem 18.4 — Unique reconstruction

Prove that the reassembly map $`R(a,k)=s(a)+k` from $`A\times\ker p` to $`B` is bijective whenever $`p\circ s=\mathrm{id}_A`.

*Proof.* For injectivity, suppose $`s(a)+k=s(a')+k'`. Project both sides to recover $`a=a'`. Cancelling the now identical lift terms leaves $`k=k'`. Equality in the kernel follows from equality of its underlying elements.

For surjectivity, given $`b\in B` choose $`a=p(b)` and $`k=b-s(p(b))`. The residual lemma places $`k` in the kernel. Substitution gives $`s(p(b))+(b-s(p(b)))=b`. This constructs a preimage and completes the proof.

*Reading note.* Both arguments use the same section. If a different lift rule were used in each step, the chosen lift terms might differ.
-/

theorem reassemble_bijective (p : B →+ A) (s : A →+ B)
    (hs : ∀ a, p (s a) = a) : Function.Bijective (reassemble p s) := by
  constructor
  · intro x y he
    have e : x.1 = y.1 := by
      simpa only [reassemble_first p s hs] using congrArg p he
    apply Prod.ext e
    apply Subtype.ext
    change s x.1 + x.2.val = s y.1 + y.2.val at he
    rw [e] at he
    exact add_left_cancel he
  · intro b
    refine ⟨(p b, ⟨b - s (p b), residual_kernel p s hs b⟩), ?_⟩
    change s (p b) + (b - s (p b)) = b
    abel

/-!
### Theorem 18.5 — An explicit splitting isomorphism

Construct an additive isomorphism $`B\cong A\times\ker p` from a section $`s` of $`p` and verify its formula

$$`b\longmapsto\bigl(p(b),b-s(p(b))\bigr).`

*Proof.* The reassembly map is a bijective additive map. Its inverse preserves addition because the reassembly of the sum of any two input pairs is the sum of their reassemblies, and the preimage of each output is unique.

To identify this inverse at $`b`, reassemble the proposed pair. The two lift terms cancel, giving $`b`. By uniqueness the proposed pair must be the value of the inverse. The residual lemma provides the required kernel membership.

*Reading note.* The construction produces an equivalence of additive groups, including the inverse operation and its laws.
-/

def splitting (p : B →+ A) (s : A →+ B) (hs : ∀ a, p (s a) = a) :
    B ≃+ A × p.ker :=
  (AddEquiv.ofBijective (reassemble p s) (reassemble_bijective p s hs)).symm

theorem splitting_formula (p : B →+ A) (s : A →+ B)
    (hs : ∀ a, p (s a) = a) (b : B) :
    splitting p s hs b = (p b, ⟨b - s (p b), residual_kernel p s hs b⟩) := by
  apply (splitting p s hs).symm.injective
  rw [AddEquiv.symm_apply_apply]
  change b = s (p b) + (b - s (p b))
  abel

/-!
### Example 18.6 — Splitting a lattice point

In $`B=\mathbb Z^2` take $`p(x,y)=x` and $`s(x)=(x,0)`. Find the product coordinates of $`(3,2)` using the splitting isomorphism.

*Solution.* The equality $`p(s(x))=x` follows by reading the first coordinate. The kernel contains exactly the vertical vectors $`(0,y)`, and the section picks a horizontal lift for each first coordinate.

The reported value of $`(3,2)` is $`3`, whose chosen lift is $`(3,0)`. The residual is

$$`(3,2)-(3,0)=(0,2).`

The resulting pair is therefore $`(3,(0,2))`. Its first member is an integer and its second member is a vector in the kernel.

*Reading note.* Keeping the residual as a kernel element makes the same construction possible without any preferred basis.
-/

theorem splitGrid :
    let p := AddMonoidHom.fst ℤ ℤ
    let s := AddMonoidHom.inl ℤ ℤ
    let q := splitting p s (fun _ => rfl) (3, 2)
    q.1 = 3 ∧ q.2.val = (0, 2) := by
  dsimp only
  rw [splitting_formula]
  change (3 : ℤ) = 3 ∧ ((3,2) : ℤ × ℤ) - (3,0) = (0,2)
  decide

/-!
### Exercise 18.7 — Extending a cochain

Given a section $`s:A\to B` of $`p` and a cochain $`\phi:A\to G`, verify that $`\phi\circ p` restricts along $`s` to $`\phi`.

*Hint.* Take an arbitrary $`a\in A`. Track it through the lift, the projection and the evaluation.

*Solution.* Pulling $`\phi` back along $`p` gives an additive reading on all of $`B`. To test its restriction to the lifted copy of $`A`, evaluate it at an element of the form $`s(a)`. The result is

$$`(\phi\circ p)(s(a))=\phi(p(s(a)))=\phi(a).`

Since this holds for every $`a`, composition with $`s` recovers the original cochain as asserted. The calculation does not require the coefficient group $`G` to be related to either $`A` or $`B`.

*Reading note.* The extension has a simple interpretation. It uses only the visible coordinate of an element of $`B`.
-/

theorem extendSection (p : B →+ A) (s : A →+ B)
    (hs : ∀ a, p (s a) = a) (φ : A →+ G) :
    (φ.comp p).comp s = φ := by
  ext a
  change φ (p (s a)) = φ a
  rw [hs]

/-!
### Exercise 18.8 — Comparing two lift rules

Let $`s` be a section of $`p` and $`t:A\to B` another additive map. Prove $`t` is a section if and only if $`t(a)-s(a)\in\ker p` for all $`a`.

*Hint.* Expand the projection of the difference and use the known section identity only on $`s`.

*Solution.* If $`t` is a section, then $`p(t(a)-s(a))=a-a=0`. Hence the two lifts differ by an element of the kernel at each input.

Conversely, suppose the difference is always in the kernel. Its projection is zero. By additivity this says $`p(t(a))-p(s(a))=0`. Substituting $`p(s(a))=a` gives $`p(t(a))=a` for each $`a`, which is precisely the section condition for $`t`.

*Reading note.* The hypothesis that $`t` is additive is already part of its type. The test only has to check the section identity.
-/

theorem sectionChange (p : B →+ A) (s t : A →+ B)
    (hs : ∀ a, p (s a) = a) :
    (∀ a, p (t a) = a) ↔ ∀ a, t a - s a ∈ p.ker := by
  constructor
  · intro ht a
    change p (t a - s a) = 0
    rw [map_sub, hs, ht, sub_self]
  · intro he a
    have h : p (t a - s a) = 0 := he a
    rwa [map_sub, hs, sub_eq_zero] at h

/-!
### Workshop 18.9 — When a reading descends

For a projection $`p:B\to A` with section $`s`, show that an additive map $`\phi:B\to G` vanishes on $`\ker p` exactly when there exists $`\psi:A\to G` with $`\phi=\psi\circ p`.

*Hint.* If the reading is insensitive to the residual, test it on the chosen lift of each $`a`.

*Solution.* Suppose $`\phi` vanishes on the kernel. Put $`\psi=\phi\circ s`. Since $`b-s(p(b))` lies in the kernel, applying $`\phi` gives $`\phi(b)-\phi(s(p(b)))=0`. Thus $`\phi(b)=\psi(p(b))` at every input.

Conversely, if $`\phi=\psi\circ p`, each $`b` with $`p(b)=0` has reading $`\phi(b)=\psi(0)=0` by additivity of $`\psi`. This is the necessary vanishing condition.

*Reading note.* This criterion separates readings that use only the report from those that can detect the hidden coordinate.
-/

theorem factorProjection (p : B →+ A) (s : A →+ B)
    (hs : ∀ a, p (s a) = a) (φ : B →+ G) :
    (∀ b, p b = 0 → φ b = 0) ↔ ∃ ψ : A →+ G, φ = ψ.comp p := by
  constructor
  · intro h
    refine ⟨φ.comp s, ?_⟩
    ext b
    have hz := h _ (residual_kernel p s hs b)
    rw [map_sub, sub_eq_zero] at hz
    exact hz
  · rintro ⟨ψ, rfl⟩ b hb
    change ψ (p b) = 0
    rw [hb, map_zero]
end

/-!
## 19. A periodic resolution

Doubling a residue modulo four loses information. Two different inputs produce each even output. We will use the same doubling operation at every stage of a chain complex and then ask what the complex looks like to a cochain with values modulo two.

Write $`R=\mathbb Z/4\mathbb Z` and $`F=\mathbb Z/2\mathbb Z`, using representatives $`0,1,2,3` and $`0,1` respectively. Let $`d:R\to R` double a residue, and let $`\rho:R\to F` reduce it modulo two. The proposed sequence is $`\cdots\to R\xrightarrow{d}R\xrightarrow{d}R\xrightarrow{\rho}F\to0`, with all earlier arrows equal to $`d`.

A resolution here is an exact sequence ending in the given coefficient group. The repeated copies are free of rank one over $`R` itself. Our checks use their additive groups. In particular we will compute the effect of precomposing additive maps to $`F` with the repeating differential.

*Scope.* Residues modulo four and two. The repeating differential is multiplication by two.
-/

/-!
### Lemma 19.1 — Doubling as an additive map

Construct an additive endomorphism $`d` of $`R` by adding the identity map to itself. Show $`d(x)=2x` for every $`x`.

*Proof.* The proposed rule takes $`x` to $`x+x`. It sends zero to zero. On $`x+y` the rule gives $`(x+y)+(x+y)`, which can be rearranged as $`(x+x)+(y+y)` because addition of residues is commutative. Thus the rule is additive.

The distributive law gives $`2x=(1+1)x=x+x`, so the pointwise sum of identities is exactly multiplication by two. This explains why we may use the additive-map construction when composing arrows and ordinary ring arithmetic when computing values.

*Reading note.* In Lean, adding two bundled homomorphisms supplies the additivity proof automatically.
-/

def timesTwo : ZMod 4 →+ ZMod 4 :=
  AddMonoidHom.id _ + AddMonoidHom.id _

lemma timesTwo_formula (x : ZMod 4) : timesTwo x = 2 * x := by
  rw [two_mul]
  rfl

/-!
### Theorem 19.2 — Two steps erase every input

Show that the composite $`d\circ d:R\to R` is zero.

*Proof.* For a residue $`x`, two applications of the doubling rule give $`2(2x)=(2\cdot2)x`. In $`R`, the residue of $`4` is $`0`, so the product vanishes. As this holds for every $`x`, the entire composite is the zero homomorphism.

$$`d(d(x))=4x=0.`

Consequently every element in the image of one doubling map is killed by the next. This is the inclusion of images in kernels required of two consecutive maps in a chain complex.

*Reading note.* The relation uses the coefficient ring. The same calculation over the ordinary integers would give the endomorphism $`x\mapsto4x`.
-/

theorem timesTwo_square : timesTwo.comp timesTwo = 0 := by
  ext x
  change timesTwo (timesTwo x) = 0
  rw [timesTwo_formula, timesTwo_formula, ← mul_assoc]
  rw [show (2 : ZMod 4) * 2 = 0 by decide, zero_mul]

/-!
### Theorem 19.3 — Exactness at every repeating term

Prove that $`2x=0` in $`R` if and only if $`x=2y` for some $`y\in R`.

*Proof.* Evaluate $`d` on the four representatives in order. The outputs are $`0,2,0,2`, so the elements killed by $`d` are precisely $`0` and $`2`. These are also exactly the two values the map attains.

More explicitly, $`0` has preimage $`0` and $`2` has preimage $`1`. Thus every kernel element has a preimage. The converse follows by applying $`d` twice. This proves $`\ker d=\operatorname{im}d` at any place where the adjacent maps are both $`d`.

*Reading note.* The finite proof by decision checks the entire quantified proposition on four residues. It accounts for every possible input.
-/

theorem zmod_four_periodic_exact (x : ZMod 4) :
    (2 : ZMod 4) * x = 0 ↔ ∃ y : ZMod 4, 2 * y = x := by
  revert x
  decide

/-!
### Theorem 19.4 — Closing the sequence

Show that the parity map $`\rho:R\to F` is onto and that $`\rho(x)=0` holds exactly for the elements of the form $`d(y)`.

*Proof.* Replacing an integer representative by one differing by a multiple of four does not change parity. Hence reduction modulo two is well defined, and it respects addition. Both target values occur because the classes of $`0` and $`1` map to their respective classes in $`F`.

The only representatives of even parity in $`R` are $`0` and $`2`. These are the two outputs of doubling. This identifies the kernel of $`\rho` with the image of $`d` and verifies the last two exactness requirements.

*Reading note.* The map to the object being resolved is called the augmentation. It has a different target from the repeating differential.
-/

def reduceTwo : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom

theorem augmentTwo :
    Function.Surjective reduceTwo ∧
    ∀ x : ZMod 4, reduceTwo x = 0 ↔ ∃ y : ZMod 4, timesTwo y = x := by
  unfold Function.Surjective
  decide

/-!
### Example 19.5 — Two solutions or none

Solve $`d(y)=2` in $`R`. Compare the solution set with that of $`d(y)=1`.

*Solution.* For $`y=0` and $`y=2` the doubled value is zero. For $`y=1` the doubled value is $`2`, and for $`y=3` it is $`6`, whose residue modulo four is also $`2`. This gives the complete solution set $`\{1,3\}` for the first equation.

The same list exhausts all possible doubled values. Since $`1` never appears, the second equation has no solution. The two parts of the formal statement encode these two exhaustive tests.

*Reading note.* Cancelling a factor of two in arithmetic modulo four would overlook the two distinct solutions to the first equation.
-/

theorem twoPreimages :
    (∀ y : ZMod 4, timesTwo y = 2 ↔ y = 1 ∨ y = 3) ∧
    (∀ y : ZMod 4, timesTwo y ≠ 1) := by
  decide

/-!
### Lemma 19.6 — The coefficient change kills the arrows

Show that for every additive map $`\phi:R\to F` and every $`x\in R`, $`\phi(2x)=0`.

*Proof.* Use the expression $`2x=x+x` before evaluating the map. Additivity gives

$$`\phi(2x)=\phi(x)+\phi(x).`

There are only two possibilities for $`\phi(x)`. If it is zero, the sum is zero. If it is one, the sum is two, which is zero modulo two. Thus in either case the induced cochain reading on a doubled input vanishes.

*Reading note.* The argument uses the additive order of elements of the target group. No multiplicative property of $`\phi` was assumed.
-/

theorem zmod_four_resolution_dual_zero (φ : ZMod 4 →+ ZMod 2)
    (x : ZMod 4) : φ (2 * x) = 0 := by
  rw [two_mul, map_add]
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  exact h _

/-!
### Exercise 19.7 — Listing all readings

Prove that any additive map $`\phi:R\to F` is either zero or the parity map $`\rho`.

*Hint.* Express every residue as a repeated sum of the class of one.

*Solution.* For $`x\in R` choose its representative $`m` between zero and three. Then $`x=m\cdot1` as an additive multiple of the generator. Hence $`\phi(x)=m\cdot\phi(1)`. Two additive maps agreeing on $`1` consequently agree on every input.

The image of $`1` is either zero or one in $`F`. In the first case $`\phi` agrees with the zero map on the generator. In the second it agrees with $`\rho` there. The generator test proves the claimed alternatives.

*Reading note.* An element of $`R` may have several integer representatives. The proof needs only the canonical one for each input.
-/

theorem homFourTwo (φ : ZMod 4 →+ ZMod 2) :
    φ = 0 ∨ φ = reduceTwo := by
  have det : ∀ ψ : ZMod 4 →+ ZMod 2, φ 1 = ψ 1 → φ = ψ := by
    intro ψ h
    ext x
    have e : x.val • (1 : ZMod 4) = x := by simp
    rw [← e, map_nsmul, map_nsmul, h]
  have cases2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases cases2 (φ 1) with h | h
  · exact Or.inl (det 0 h)
  · exact Or.inr (det reduceTwo (h.trans (map_one
      (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2))).symm))

/-!
### Exercise 19.8 — A class survives dualization

In a cochain degree with the doubling maps on both sides, prove that $`\rho:R\to F` is closed but is not a coboundary.

*Hint.* First compute the coboundary of an arbitrary reading. Then evaluate $`\rho` at a generator.

*Solution.* Every cochain $`\phi:R\to F` satisfies $`(\delta\phi)(x)=\phi(2x)=0` for all $`x`. In particular $`\delta\rho=0`, so $`\rho` is closed.

If $`\rho` were the coboundary of a preceding cochain, it would equal zero by the same calculation. At $`1` this would give $`1=0` in $`F`, a contradiction. Thus $`\rho` determines a nonzero cohomology class.

*Reading note.* The repeating part of the original sequence is exact. This explicit class shows that passing to cochains with these coefficients can destroy exactness.
-/

theorem reduceTwo_nonexact :
    coboundary timesTwo reduceTwo = 0 ∧
    ¬ ∃ φ : ZMod 4 →+ ZMod 2, coboundary timesTwo φ = reduceTwo := by
  have z : ∀ φ : ZMod 4 →+ ZMod 2, coboundary timesTwo φ = 0 := by
    intro φ
    ext x
    change φ (timesTwo x) = 0
    rw [timesTwo_formula, zmod_four_resolution_dual_zero]
  refine ⟨z _, ?_⟩
  rintro ⟨φ, h⟩
  rw [z] at h
  have e : (0 : ZMod 2) = reduceTwo 1 := DFunLike.congr_fun h 1
  exact (by decide : (0 : ZMod 2) ≠ reduceTwo 1) e

/-!
### Workshop 19.9 — Why no additive section exists

Although $`\rho:R\to F` is surjective, prove that no additive $`s:F\to R` can satisfy $`\rho(s(a))=a` for all $`a`.

*Hint.* If $`s` exists, double $`s(1)` and use additivity. What is the parity of an element killed by doubling?

*Solution.* Since $`1+1=0` in $`F`, an additive lift must satisfy $`2s(1)=s(1+1)=s(0)=0`. Exactness of the repeated doubling map implies $`s(1)=2y` for some $`y\in R`.

Reducing this equality modulo two gives $`\rho(s(1))=0`, whereas the section identity requires $`\rho(s(1))=1`. The contradiction rules out an additive section.

*Reading note.* A choice of a preimage for each residue is easy. The obstruction is compatibility of those choices with addition.
-/

theorem reduction_unsplit :
    ¬ ∃ s : ZMod 2 →+ ZMod 4, ∀ a, reduceTwo (s a) = a := by
  rintro ⟨s, hs⟩
  have hd : 2 * s 1 = 0 := by
    rw [two_mul, ← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
  obtain ⟨y, hy⟩ := (zmod_four_periodic_exact _).mp hd
  have h := zmod_four_resolution_dual_zero reduceTwo y
  rw [hy, hs] at h
  exact one_ne_zero h

/-!
## 20. Cup products on ordered simplices

Can two edge measurements detect something on a triangular face? Try multiplying the first reading along a two-step path by the second. Interchanging the instruments can change the answer. A correction on the edges will explain what survives in cohomology.

Order the vertices of a simplicial complex. Each simplex is a finite nonempty set of vertices, and every nonempty subset of a simplex is again a simplex. Record an integer $`p`-cochain by its values on increasing lists of $`p+1` vertices spanning simplices. Lean uses functions on all tuples, whose extra values can be chosen arbitrarily. For an edge label $`a` write $`a_{ij}=a(i,j)`.

The coboundary $`\delta` sums the values obtained by deleting one vertex in turn, with alternating signs starting at plus. A cochain is closed when its coboundary vanishes, and exact when it is a coboundary. The cup product of degrees $`p,q` reads the first $`p+1` vertices and the last $`q+1` vertices of a $`(p+q)`-simplex and multiplies the readings. The two lists share one vertex.

*Scope.* Integer cochains on ordered simplices. Product identities in low degrees.
-/

/-!
### Lemma 20.1 — Three edges from one potential

If $`f` assigns integers to vertices, then $`\delta f` is closed on every triangle.

*Proof.* Write the vertices in order as $`i,j,k`. The edge $`ij` receives $`f_j-f_i`, since deleting $`i` has a plus sign. To take a second coboundary, start with the face opposite $`i`, subtract the face opposite $`j` and add the face opposite $`k`. This gives

$$`(\delta^2 f)_{ijk}=(f_k-f_j)-(f_k-f_i)+(f_j-f_i)=0.`

Each vertex occurs twice with opposite signs. The middle term is especially easy to misread. The edge $`ik` keeps the increasing order of its endpoints and the minus sign comes from its position in the face formula.

*Reading note.* Thus a potential gives the same increment along the two short steps and along the direct edge. This equality is the local meaning of a closed edge label.
-/

section
variable {V : Type*}

def edgeDiff (f : V → ℤ) (i j : V) := f j - f i

def faceDiff (a : V → V → ℤ) (i j k : V) :=
  a j k - a i k + a i j

lemma exactTriangle (f : V → ℤ) (i j k : V) :
    faceDiff (edgeDiff f) i j k = 0 := by
  unfold faceDiff edgeDiff
  ring

/-!
### Example 20.2 — Two instruments on a triangle

On vertices $`0,1,2` give $`a` the single nonzero value $`a_{01}=2` and $`b` the single nonzero value $`b_{12}=-3`. Compare both products on $`012`.

*Solution.* The common vertex must be $`1`. The first factor reads the edge that arrives there, and the second reads the edge that leaves. Thus

$$`(a\smile b)_{012}=2\cdot(-3)=-6,\qquad (b\smile a)_{012}=0\cdot0=0.`

For the second calculation the path still goes from $`0` to $`1` to $`2`. Only the instruments have exchanged places. The first now misses its sole active edge, as does the second.

*Reading note.* Neither label is closed on this triangle. We will need closedness when comparing the two orders modulo coboundaries.
-/

def cup11 (a b : V → V → ℤ) (i j k : V) := a i j * b j k

theorem orderedProduct :
    let a : ℕ → ℕ → ℤ := fun i j => if i = 0 ∧ j = 1 then 2 else 0
    let b : ℕ → ℕ → ℤ := fun i j => if i = 1 ∧ j = 2 then -3 else 0
    cup11 a b 0 1 2 = -6 ∧ cup11 b a 0 1 2 = 0 := by
  norm_num [cup11]

/-!
### Theorem 20.3 — Two ways to split a tetrahedron

For three integer edge cochains $`a,b,c`, prove $`(a\smile b)\smile c=a\smile(b\smile c)` as cochains on tetrahedra.

*Proof.* On $`ijkl` the left grouping first calls for the value of a face cochain on $`ijk` and an edge cochain on $`kl`. The face value splits once more at $`j`, yielding $`(a_{ij}b_{jk})c_{kl}`.

In the right grouping the first split happens at $`j`. The second factor is now a face cochain evaluated on $`jkl`, giving $`a_{ij}(b_{jk}c_{kl})`. The same three edges occur in the same order. Multiplication in the integers is associative, so the resulting values agree on each tetrahedron.

*Reading note.* The calculation involves no face equations. Associativity in these degrees already holds on individual cochains.
-/

def cup21 (u : V → V → V → ℤ) (a : V → V → ℤ) (i j k l : V) :=
  u i j k * a k l

def cup12 (a : V → V → ℤ) (u : V → V → V → ℤ) (i j k l : V) :=
  a i j * u j k l

theorem cupThreeEdges (a b c : V → V → ℤ) :
    cup21 (cup11 a b) c = cup12 a (cup11 b c) := by
  funext i j k l
  exact mul_assoc _ _ _

/-!
### Lemma 20.4 — Cancellation around a tetrahedron

For any edge cochain $`a` the face cochain $`\delta a` is closed on every tetrahedron.

*Proof.* Write out the contributions from the four triangular faces of $`ijkl` in deletion order.

$$`(a_{kl}-a_{jl}+a_{jk})-(a_{kl}-a_{il}+a_{ik})`

$$`{}+(a_{jl}-a_{il}+a_{ij})-(a_{jk}-a_{ik}+a_{ij}).`

For example, $`a_{ik}` occurs with a minus in the second group after distributing the outside sign. It occurs again with a plus in the last group. The same cancellation removes the other five edges, leaving zero.

*Reading note.* Each edge survives two vertex deletions. Deleting the earlier vertex first shifts the position of the later one by one place. This accounts for the opposite signs.
-/

def tetraDiff (u : V → V → V → ℤ) (i j k l : V) :=
  u j k l - u i k l + u i j l - u i j k

lemma exactTetrahedron (a : V → V → ℤ) (i j k l : V) :
    tetraDiff (faceDiff a) i j k l = 0 := by
  unfold tetraDiff faceDiff
  ring

/-!
### Theorem 20.5 — The signed product rule

For edge cochains $`a,b` prove the following identity on every tetrahedron.

$$`\delta(a\smile b)=(\delta a)\smile b-a\smile(\delta b).`

*Proof.* In the alternating sum for $`ijkl`, group together the first two faces, where $`b` reads the same edge. In the last two faces it is $`a` that reads a common edge. The resulting expression is

$$`(a_{jk}-a_{ik})b_{kl}+a_{ij}(b_{jl}-b_{jk}).`

Add $`a_{ij}b_{kl}` to the first group and subtract it from the second. The first group becomes $`(\delta a)_{ijk}b_{kl}` and the second becomes $`-a_{ij}(\delta b)_{jkl}`. These are exactly the two terms in the claimed identity.

*Reading note.* The minus sign records the odd degree of the first factor. Its position will matter when we construct a primitive.
-/

theorem cupLeibniz (a b : V → V → ℤ) (i j k l : V) :
    tetraDiff (cup11 a b) i j k l =
    cup21 (faceDiff a) b i j k l - cup12 a (faceDiff b) i j k l := by
  unfold tetraDiff cup11 cup21 cup12 faceDiff
  ring

/-!
### Corollary 20.6 — Closedness uses just two faces

Suppose $`(\delta a)_{ijk}=0` and $`(\delta b)_{jkl}=0`. Then $`\delta(a\smile b)` vanishes on $`ijkl`.

*Proof.* The signed product rule evaluates the coboundary on this tetrahedron as two products. In the first one the leading factor is $`(\delta a)_{ijk}`, hence the whole term is zero whatever $`b_{kl}` may be. The other product ends with $`(\delta b)_{jkl}` and vanishes by the second assumption.

In particular, when both inputs are closed throughout the complex, these two tests pass on every tetrahedron. Their product is then a closed face cochain.

*Reading note.* To use the local result, first read off the initial and final triples. The two faces obtained by dropping an interior vertex require no separate hypothesis.
-/

theorem cupClosed (a b : V → V → ℤ) (i j k l : V)
    (ha : faceDiff a i j k = 0) (hb : faceDiff b j k l = 0) :
    tetraDiff (cup11 a b) i j k l = 0 := by
  rw [cupLeibniz]
  unfold cup21 cup12
  rw [ha, hb, zero_mul, mul_zero, sub_zero]

/-!
### Exercise 20.7 — Changing the first label

Given a vertex cochain $`f` and an edge label $`b` closed on $`ijk`, find an edge cochain whose coboundary there is $`\delta f\smile b`.

*Hint.* Multiply each edge reading by the value of $`f` at the starting vertex.

*Solution.* Set $`c_{rs}=f_r b_{rs}`. Its coboundary at $`ijk` is $`f_j b_{jk}-f_i b_{ik}+f_i b_{ij}`. By closedness the long edge satisfies $`b_{ik}=b_{jk}+b_{ij}`. Substitution cancels both copies of $`f_i b_{ij}` and leaves

$$`(\delta c)_{ijk}=(f_j-f_i)b_{jk}=(\delta f\smile b)_{ijk}.`

The formula uses only the endpoints and reading of each edge. Consequently neighboring triangles assign the same value to a shared edge.

*Reading note.* The primitive $`c` is the product $`f\smile b` in degrees zero and one.
-/

def cup01 (f : V → ℤ) (b : V → V → ℤ) (i j : V) := f i * b i j

theorem cupExactFirst (f : V → ℤ) (b : V → V → ℤ) (i j k : V)
    (hb : faceDiff b i j k = 0) :
    cup11 (edgeDiff f) b i j k = faceDiff (cup01 f b) i j k := by
  unfold faceDiff at hb
  unfold cup11 edgeDiff faceDiff cup01
  rw [show b i k = b j k + b i j by linarith]
  ring

/-!
### Exercise 20.8 — Changing the second label

Let $`a` be closed on $`ijk` and let $`g` assign integers to vertices. Determine the sign relating $`a\smile\delta g` to $`\delta(a\smile g)` there.

*Hint.* Read $`g` at the terminal vertex of each edge. Group the terms containing $`g_k`.

*Solution.* The edge cochain $`d=a\smile g` has $`d_{rs}=a_{rs}g_s`. Hence

$$`(\delta d)_{ijk}=(a_{jk}-a_{ik})g_k+a_{ij}g_j.`

Closedness gives $`a_{jk}-a_{ik}=-a_{ij}`. Factoring the remaining expression yields $`-a_{ij}(g_k-g_j)`. Thus $`a\smile\delta g=-\delta d` on the triangle.

*Reading note.* To produce a primitive of $`a\smile\delta g`, negate $`d`. A sign error here would spoil the correction when both factors change.
-/

def cup10 (a : V → V → ℤ) (g : V → ℤ) (i j : V) := a i j * g j

theorem cupExactLast (a : V → V → ℤ) (g : V → ℤ) (i j k : V)
    (ha : faceDiff a i j k = 0) :
    cup11 a (edgeDiff g) i j k = -faceDiff (cup10 a g) i j k := by
  unfold faceDiff at ha
  unfold cup11 edgeDiff faceDiff cup10
  rw [show a i k = a j k + a i j by linarith]
  ring

/-!
### Theorem 20.9 — Exchanging two closed factors

If $`a,b` are closed on $`ijk`, then $`a\smile b+b\smile a=\delta c` on this triangle, where $`c_{rs}=-a_{rs}b_{rs}`.

*Proof.* The minus sign in $`c` gives the contribution of the long edge a plus sign in $`\delta c`. Expand its two readings using the face equations.

$$`(\delta c)_{ijk}=-a_{jk}b_{jk}+(a_{ij}+a_{jk})(b_{ij}+b_{jk})-a_{ij}b_{ij}.`

The terms in which the instruments read the same edge cancel. The remaining cross terms are $`a_{ij}b_{jk}` and $`b_{ij}a_{jk}`, the desired products.

*Reading note.* For globally closed labels this proves that the two products represent opposite classes modulo coboundaries. The correcting edge cochain uses both readings on a single edge.
-/

theorem cupSkew (a b : V → V → ℤ) (i j k : V)
    (ha : faceDiff a i j k = 0) (hb : faceDiff b i j k = 0) :
    cup11 a b i j k + cup11 b a i j k =
    faceDiff (fun r s => -(a r s * b r s)) i j k := by
  unfold faceDiff at ha hb
  unfold cup11 faceDiff
  dsimp only
  rw [show a i k = a j k + a i j by linarith,
      show b i k = b j k + b i j by linarith]
  ring

/-!
### Workshop 20.10 — A product independent of representatives

Let $`T` be a collection of triangles on which $`a,b` are closed. Replace them by $`a'=a+\delta f` and $`b'=b+\delta g`. Find one edge cochain $`c` with $`a'\smile b'-a\smile b=\delta c` on all of $`T`.

*Hint.* Insert the intermediate product $`a\smile b'`.

*Solution.* The difference splits as $`\delta f\smile b'+a\smile\delta g`. Since $`\delta^2 g=0`, the label $`b'` is closed. The two exercises therefore give the primitive

$$`c=f\smile b'-a\smile g.`

The first term already includes the mixed correction involving both $`f` and $`g`. This same formula works on every shared edge, so it certifies equality modulo coboundaries across the entire collection.
-/

theorem cupRepresentative (a b : V → V → ℤ) (f g : V → ℤ)
    (T : V → V → V → Prop)
    (h : ∀ i j k, T i j k → faceDiff a i j k = 0 ∧
      faceDiff b i j k = 0) :
    ∃ c : V → V → ℤ, ∀ i j k, T i j k →
      cup11 (a + edgeDiff f) (b + edgeDiff g) i j k - cup11 a b i j k =
      faceDiff c i j k := by
  refine ⟨cup01 f (b + edgeDiff g) - cup10 a g, ?_⟩
  intro i j k t
  obtain ⟨ha, hb⟩ := h i j k t
  have H : faceDiff (b + edgeDiff g) i j k = 0 := by
    unfold faceDiff at hb ⊢
    simp only [Pi.add_apply, edgeDiff]
    linarith
  have e := cupExactFirst f (b + edgeDiff g) i j k H
  have u := cupExactLast a g i j k ha
  simp only [cup11, faceDiff, Pi.add_apply, Pi.sub_apply] at e u ⊢
  linarith
end

/-!
## 21. Cubes as iterated loops

Sweep a vertical line across a square whose perimeter is painted one color. At each position the two tips of the line have that color. At the beginning and the end the entire line has it. Thus the square describes a loop of loops.

In general let $`I=[0,1]` and let $`I^N` consist of functions $`t:N\to I`, with the product topology. Its boundary consists of points with at least one coordinate equal to zero or one. A based cube $`p` in $`(X,x)` is continuous and takes the entire boundary to $`x`. Lean writes this space as a generalized loop space. Homotopies of such maps keep the boundary fixed. Choosing one coordinate $`i` as time leaves the smaller index set of all $`j\ne i`.

*Scope.* Based maps of cubes. Relative homotopies keep every boundary point fixed.
-/

/-!
### Lemma 21.1 — Reading a face

If some coordinate of $`t` is zero or one, prove $`p(t)=x` for every based cube $`p`.

*Proof.* The assertion about the coordinate supplies a witness for membership of $`t` in the boundary. The defining condition of the based cube then gives the value. No assumption is needed about any of the other coordinates, so the argument covers intersections of faces as well.
-/

section
open scoped Topology.Homotopy Topology
variable {N X : Type*} [TopologicalSpace X] {x : X}

lemma readFace (p : Ω^ N X x) (t : N → I) (i : N)
    (h : t i = 0 ∨ t i = 1) : p t = x :=
  GenLoop.boundary p t ⟨i, h⟩

/-!
### Example 21.2 — A silent cube

Evaluate the constant based cube at an arbitrary interior or boundary point.

*Solution.* The underlying map is the continuous constant function with value $`x`. Its boundary certificate is immediate, since it returns $`x` on every input. Packaging that certificate with the function leaves all evaluations unchanged.

*Reading note.* Unlike the face lemma this calculation applies to every point without exhibiting a special coordinate.
-/

theorem silentCube (t : N → I) :
    (GenLoop.const : Ω^ N X x) t = x :=
  rfl

/-!
### Exercise 21.3 — Comparing two cubes

Suppose $`p,q` agree at every point away from the boundary. Prove that $`p=q`.

*Hint.* On the remaining set both maps have prescribed values.

*Solution.* Fix a point $`t`. If it is on the boundary, $`p(t)=x=q(t)`. Otherwise the hypothesis gives equality. These cases exhaust the cube, so the underlying functions agree everywhere. Continuity and boundary data are propositions and do not distinguish maps with identical values.
-/

theorem interiorDetermines (p q : Ω^ N X x)
    (h : ∀ t, t ∉ Cube.boundary N → p t = q t) : p = q := by
  apply GenLoop.ext
  intro t
  by_cases ht : t ∈ Cube.boundary N
  · exact (GenLoop.boundary p t ht).trans (GenLoop.boundary q t ht).symm
  · exact h t ht

/-!
### Theorem 21.4 — Slicing and reassembling

Choose $`i\in N`. Slice a based cube along coordinate $`i`, then rebuild it from that loop of slices. Show the original map is recovered.

*Proof.* Splitting a point $`t` records the pair consisting of $`t_i` and its restriction to the other coordinates. Insertion puts the distinguished entry back. This recovers $`t` coordinate by coordinate. Evaluating $`p` after this round trip therefore gives $`p(t)`.

At times zero and one every point lies on a face, so these slices are constant. On the boundary of each smaller cube the same condition applies. The splitting homeomorphism and continuous evaluation justify the continuous family used here.
-/

variable [DecidableEq N]

theorem rebuildSlices (i : N) (p : Ω^ N X x) :
    GenLoop.fromLoop i (GenLoop.toLoop i p) = p :=
  (GenLoop.loopHomeo i).symm_apply_apply p

/-!
### Exercise 21.5 — The other round trip

Begin with a loop $`u` of based cubes on the remaining coordinates, based at the constant cube. Reassemble and then slice. Prove that the result equals $`u`.

*Hint.* Evaluate at a time and at a point in the remaining coordinates.

*Solution.* Let $`s` be the time and $`v` a point of the smaller cube. Insertion forms a full tuple with entry $`s` at $`i` and entries from $`v` elsewhere. Splitting it returns $`(s,v)` exactly. The rebuilt slice thus has value $`u(s)(v)` at every such pair, yielding the desired equality.
-/

theorem sliceAgain (i : N)
    (u : Ω (Ω^ {j // j ≠ i} X x) GenLoop.const) :
    GenLoop.toLoop i (GenLoop.fromLoop i u) = u :=
  GenLoop.to_from i u

/-!
### Theorem 21.6 — Slicing a deformation

Prove that two based cubes are homotopic relative to the boundary if and only if their loops of slices are homotopic relative to the endpoints.

*Proof.* Given a cube homotopy, slice every intermediate cube. The two end slices stay constant for the entire deformation. All remaining boundary faces ensure the slices themselves are based.

Conversely, evaluate a homotopy of loops at the distinguished coordinate and then at the remaining tuple. An extreme distinguished coordinate gives an endpoint of the loop, hence the constant cube. Any other extreme coordinate gives a boundary point of a slice. These cover every face. The continuous evaluation and currying operations for cubes give continuity in both directions.
-/

theorem sliceCriterion (i : N) (p q : Ω^ N X x) :
    GenLoop.Homotopic p q ↔
      (GenLoop.toLoop i p).Homotopic (GenLoop.toLoop i q) :=
  ⟨GenLoop.homotopicTo i, GenLoop.homotopicFrom i⟩

/-!
### Workshop 21.7 — Can a movie lose information?

A recorder stores the whole loop of slices of each cube. If two recordings are identical, must the cubes agree as maps?

*Hint.* Apply the reconstruction operation to the equality of recordings.

*Solution.* Apply the same reassembly function to both recordings. Equality is preserved under every function, so the reconstructed cubes agree. By the first round trip each reconstructed cube equals its original. Hence the recording map is injective.

*Reading note.* This conclusion needs the entire parametrized recording. Agreement of homotopy classes only gives the preceding weaker comparison.
-/

theorem recordingFaithful (i : N) :
    Function.Injective (fun p : Ω^ N X x => GenLoop.toLoop i p) := by
  intro p q e
  have E := congrArg (GenLoop.fromLoop i) e
  simpa only [rebuildSlices] using E
end

/-!
## 22. Why higher groups commute

A square can be cut into four rectangles by halving two different coordinates. Glue horizontally and then vertically, or reverse the order. The resulting map reads the same rectangle at every point. This geometric observation forces commutativity once constant pieces act as genuine identities.

Let $`\pi_n(X,x)` consist of relative homotopy classes of based $`n`-cubes. For $`n\geq1` one may multiply along a coordinate by fitting two cubes into consecutive halves. Reversing that coordinate gives inversion. Slicing reduces the group axioms to those for path classes. Denote two abstract products by $`H,V` and a common two-sided unit by $`e`. The interchange rule reads $`V(H(a,b),H(c,d))=H(V(a,c),V(b,d))`.

*Scope.* The algebraic argument needs two unital operations. A loop has only one axis.
-/

/-!
### Theorem 22.1 — Interchanging two cuts

For distinct coordinates $`i,j`, form a two by two array of based cubes $`a,b,c,d`. Show that the two orders of assembly give equal maps.

*Proof.* Fix an input tuple. Which half contains coordinate $`i` chooses the column and which half contains $`j` chooses the row. The rescaling of coordinate $`i` leaves $`j` unchanged and conversely. Hence both orders choose the same original cube with the same rescaled input away from the seams.

On a seam a rescaled coordinate is zero or one. The two neighboring pieces both return the basepoint. Thus equality holds everywhere, including the intersection of seams.
-/

section
open scoped Topology.Homotopy Topology
variable {N X : Type*} [TopologicalSpace X] {x : X}

theorem distinctCuts [DecidableEq N] {i j : N} (h : i ≠ j)
    (a b c d : Ω^ N X x) :
    GenLoop.transAt j (GenLoop.transAt i a b) (GenLoop.transAt i c d) =
      GenLoop.transAt i (GenLoop.transAt j a c) (GenLoop.transAt j b d) :=
  GenLoop.transAt_distrib h.symm a b c d

/-!
### Lemma 22.2 — The diagonal array

Two operations obey interchange and have the same two-sided unit. Prove they agree on every pair.

*Proof.* Fill the main diagonal by $`a,b` and both other entries by $`e`. Reducing each row first gives $`V(a,b)`. Reducing each column first gives $`H(a,b)`. Interchange says the two answers agree. No associativity is needed.

$$`V(H(a,e),H(e,b))=H(V(a,e),V(e,b)).`
-/

variable {T : Type*} (H V : T → T → T) (e : T)
variable (hl : ∀ a, H e a = a) (hr : ∀ a, H a e = a)
variable (vl : ∀ a, V e a = a) (vr : ∀ a, V a e = a)
variable (grid : ∀ a b c d, V (H a b) (H c d) = H (V a c) (V b d))
include hl hr vl vr grid in
lemma diagonalGrid (a b : T) : V a b = H a b := by
  simpa only [hl, hr, vl, vr] using grid a e e b

/-!
### Exercise 22.3 — The opposite diagonal

Under the same unit and interchange laws show $`H(a,b)=H(b,a)`.

*Hint.* Put $`a` in the upper right and $`b` in the lower left.

*Solution.* The row products of the opposite diagonal array are $`a,b`. The column products are $`b,a`. Thus interchange reads $`V(a,b)=H(b,a)`. By the main diagonal calculation $`V(a,b)=H(a,b)`. Replacing the left side proves commutativity.
-/

include hl hr vl vr grid in
theorem oppositeGrid (a b : T) : H a b = H b a := by
  rw [← diagonalGrid H V e hl hr vl vr grid a b]
  simpa only [hl, hr, vl, vr] using grid e a b e

/-!
### Example 22.4 — A numerical grid

Verify interchange when both operations are addition on the integers.

*Solution.* Starting with $`(a+b)+(c+d)`, associate to get $`a+(b+c)+d`, interchange the middle summands by commutativity, then reassociate to obtain $`(a+c)+(b+d)`. Here the shared unit is zero. This is a concrete test of the placement of the four entries.
-/

theorem additiveGrid (a b c d : ℤ) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  abel

/-!
### Theorem 22.5 — Independence of the axis

For coordinates $`i,j` show that the two concatenations of based cubes $`a,b` are homotopic relative to the boundary.

*Proof.* If $`i=j` the two maps coincide. Otherwise their operations on classes satisfy interchange by the two cuts calculation. Constant cubes act as units on both axes because slicing identifies them with constant paths and a wait can be removed. The diagonal array argument makes the two products equal on classes. Equality in the relative homotopy quotient is exactly the required homotopy.
-/

theorem sameProduct [DecidableEq N] (i j : N) (a b : Ω^ N X x) :
    GenLoop.Homotopic (GenLoop.transAt i a b) (GenLoop.transAt j a b) :=
  Quotient.exact (HomotopyGroup.transAt_indep j a b)

/-!
### Exercise 22.6 — Inversion along either axis

Prove that reversing a based cube along $`i` or along $`j` gives homotopic maps.

*Hint.* An inverse for a fixed group law is unique.

*Solution.* Each reversal is an inverse for the corresponding concatenation law on classes, by slicing and path reversal. The product and unit agree for the two laws. For two inverse candidates $`u,v` of $`a`, compute $`u=u(av)=(ua)v=v`. Their classes therefore coincide, which proves relative homotopy.
-/

theorem sameReverse [DecidableEq N] (i j : N) (a : Ω^ N X x) :
    GenLoop.Homotopic (GenLoop.symmAt i a) (GenLoop.symmAt j a) :=
  Quotient.exact (HomotopyGroup.symmAt_indep j a)

/-!
### Workshop 22.7 — Where dimension enters

For $`n\geq0` prove all elements of $`\pi_{n+2}(X,x)` commute. Identify the step unavailable for ordinary loops.

*Hint.* Use coordinates zero and one and the opposite diagonal array.

*Solution.* There are at least two coordinates. Their concatenations descend to unital operations on classes, with the same constant class as unit. They obey interchange. The opposite diagonal argument proves either operation commutative. The group operation agrees with this product up to the convention for order, which has no effect on commutativity. Lean uses the resulting commutative group instance.

*Reading note.* For a single coordinate there is no distinct second cut with which to carry out interchange.
-/

theorem higherCommutes (n : ℕ) (a b : π_ (n + 2) X x) :
    a * b = b * a :=
  mul_comm _ _
end

/-!
## 23. Maps between homotopy classes

Paint each point of $`X` using a continuous map $`f:X\to Y`. Applying this coloring to an entire cube should depend only on how the cube deforms. To see the issue, first work with actual cubes, then check precisely what is needed to descend to classes.

We write $`f_\#p=f\circ p` for a cube and $`f_*[p]=[f_\#p]` for its class. The target basepoint is always $`f(x)`. The index set $`N` can be empty, so the construction makes sense even in degree zero where classes form a set of path components. A path component groups together exactly those points connected by some path.

*Scope.* Induced maps are defined on classes, including degree zero as a set.
-/

/-!
### Lemma 23.1 — Mapping the boundary

Prove that $`f_\#p` is a based cube and takes each point of the boundary to $`f(x)`.

*Proof.* Composition gives a continuous map. On a boundary point $`t` the original map takes value $`x`. Applying $`f` to the equation $`p(t)=x` gives $`(f\circ p)(t)=f(x)`. This is precisely the certificate required for the new basepoint.
-/

section
open scoped Topology.Homotopy Topology
variable {N X Y Z : Type*}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {x : X}

def paint (f : C(X, Y)) (p : Ω^ N X x) : Ω^ N Y (f x) :=
  ⟨f.comp p.val, fun t ht => congrArg f (GenLoop.boundary p t ht)⟩

lemma paintBoundary (f : C(X, Y)) (p : Ω^ N X x)
    (t : N → I) (h : t ∈ Cube.boundary N) : paint f p t = f x :=
  GenLoop.boundary (paint f p) t h

/-!
### Theorem 23.2 — Independence of representatives

If $`p,q` are homotopic relative to the boundary, show that $`f_\#p,f_\#q` are also homotopic relative to the boundary.

*Proof.* Let $`H` be a deformation from $`p` to $`q`. Define $`K(s,t)=f(H(s,t))`. This is continuous by composition. At time zero it equals $`f\circ p` and at time one it equals $`f\circ q`. For each boundary point the original deformation stays at $`x`, so its image stays at $`f(x)`. Thus $`K` has all the required properties.
-/

theorem paintRespects (f : C(X, Y)) {p q : Ω^ N X x}
    (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (paint f p) (paint f q) :=
  ContinuousMap.HomotopicRel.comp_continuousMap h f

/-!
### Example 23.3 — The constant representative

Construct the map on homotopy classes and find the image of the class of the constant cube.

*Solution.* Send the class of $`p` to the class of $`f_\#p`. Independence of representatives proves that the rule descends to the quotient. Applied to the constant cube, its value at any input is $`f(x)`, so the resulting cube is the constant cube at the target basepoint. Taking classes gives the formula.
-/

def induced (f : C(X, Y)) : HomotopyGroup N X x → HomotopyGroup N Y (f x) :=
  Quotient.map (paint f) (fun _ _ h => paintRespects f h)

theorem paintConstant (f : C(X, Y)) :
    induced f (⟦GenLoop.const⟧ : HomotopyGroup N X x) =
      (⟦GenLoop.const⟧ : HomotopyGroup N Y (f x)) := by
  apply Quotient.sound
  exact GenLoop.Homotopic.refl _

/-!
### Exercise 23.4 — Painting twice

For $`f:X\to Y` and $`g:Y\to Z`, prove $`(g\circ f)_*u=g_*(f_*u)`.

*Hint.* Choose any cube representing $`u`.

*Solution.* Write $`u=[p]`. The left side is represented by $`(g\circ f)\circ p` and the right side by $`g\circ(f\circ p)`. Both give $`g(f(p(t)))` at every input and both have basepoint $`g(f(x))`. Their classes therefore coincide. Quotient induction is the formal justification for choosing the representative.
-/

theorem inducedComp (f : C(X, Y)) (g : C(Y, Z))
    (p : HomotopyGroup N X x) :
    induced (g.comp f) p = induced g (induced f p) := by
  induction p using Quotient.inductionOn
  rfl

/-!
### Exercise 23.5 — The unchanged cube

Show that the identity of $`X` induces the identity on the based classes of cubes of any dimension.

*Hint.* Reduce the assertion to a representative and evaluate the composite.

*Solution.* For a representative $`p` one has $`(1_X\circ p)(t)=p(t)` at every input. Hence the representing map is unchanged, as is its basepoint. The image of $`[p]` is $`[p]`. Every class has a representative, completing the proof.
-/

theorem inducedIdentity (p : HomotopyGroup N X x) :
    induced (ContinuousMap.id X) p = p := by
  induction p using Quotient.inductionOn
  rfl

/-!
### Theorem 23.6 — When there is no coordinate

Identify $`\pi_0(X,x)` with the set of path components of $`X`.

*Proof.* An empty tuple has a unique possible value. With no coordinate available the boundary condition has no witnesses, so a zero-cube picks an arbitrary point of $`X`. Evaluation at the empty tuple and the construction of the constant map on that singleton are inverse.

A deformation between such maps is precisely a path between the selected points. Taking quotients thus identifies the two sets of classes. The chosen basepoint singles out its component.
-/

def components (x : X) : π_ 0 X x ≃ ZerothHomotopy X :=
  HomotopyGroup.pi0EquivZerothHomotopy

theorem componentsBijective (x : X) : Function.Bijective (components x) :=
  (components x).bijective

/-!
### Workshop 23.7 — Returning to paths

Show that the set of based one-cube classes is in bijection with the underlying set of the fundamental group.

*Hint.* Replace a tuple with one entry by its single value.

*Solution.* Evaluation at the only coordinate identifies the one-cube with the interval. Its two faces become the endpoints, so a based map on the cube is a loop at $`x`. The two inverse coordinate changes take relative homotopies to endpoint-preserving homotopies and back. The resulting equivalence on quotients is the asserted bijection.

*Reading note.* The displayed declaration establishes a bijection. A multiplicative equivalence would additionally specify the conventions for composition.
-/

theorem backToLoops (x : X) :
    Nonempty (π_ 1 X x ≃ FundamentalGroup X x) :=
  ⟨HomotopyGroup.pi1EquivFundamentalGroup⟩
end

end Atlas
