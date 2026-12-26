import Std

set_option doc.verso.suggestions false

namespace MathBooks.Manifolds

/-!
# Analysis on Manifolds

How can a formula in coordinates express something independent of coordinates?
Follow a point through two charts, a direction through a derivative, and an oriented
triangle through its boundary. The last calculation turns local cancellations into
a global integral identity.

Route. Start with charts and open sets in lessons 1 and 2. Lessons 3 to 5 use the
rational plane to study rates of change and regular level sets. Read 6 and 7
together for the change of variables rule. Lessons 8 to 10 form a second route
from edge integrals to potentials. Lessons 11 to 14 return to lesson 3 and
compute a Riemann integral from its definition.

We write `Rat` for the ordered field of rational numbers. A pair has coordinates
`.1` and `.2`. An arrow denotes a function and `∀` means that the assertion holds
for every choice of the following arguments. A chart's source and coordinate
range are types, so a chart on a patch uses the points of that patch as its source.
-/

/-!
## 1. Changing coordinates

Scope. All charts in a transition share one patch. We study the inverse laws
before imposing any continuity or differentiability conditions.

A chart gives each point a coordinate and recovers the point from it.
The transition from `A` to `B` first reads a coordinate with the inverse
of `A` and then writes the point in `B`.
-/

structure Chart (P U : Type) where
  write : P → U
  read : U → P
  recover : ∀ p, read (write p) = p
  encode : ∀ u, write (read u) = u

variable {P U V W : Type}

def change (A : Chart P U) (B : Chart P V) (x : U) : V :=
  B.write (A.read x)

/-!
Lemma. Equal coordinates in a chart imply equal points.

Proof. Apply the reading map to the equality. Reading each written coordinate
recovers its own point, so the two sides become the original points.
-/

theorem chartSeparates (A : Chart P U) {p q : P}
    (h : A.write p = A.write q) : p = q := by
  have eq := congrArg A.read h
  rwa [A.recover, A.recover] at eq

/-!
Theorem. Changing from `A` to `B` and then to `C` gives the direct transition.

Proof. In the composite, `B` writes the point read by `A` and immediately reads
it back. The recovery law removes those two operations. What remains is the
coordinate of the same point in `C`.
-/

theorem transitionLaw (A : Chart P U) (B : Chart P V) (C : Chart P W) (x : U) :
    change B C (change A B x) = change A C x := by
  unfold change
  rw [B.recover]

/-!
Exercise. Prove that changing coordinates twice in opposite directions fixes
every coordinate, including one given without an underlying point.

Hint. Which of the two inverse laws acts on a coordinate?

Solution. The transition law reduces the trip to a change from `A` to itself.
Reading and rewriting an arbitrary coordinate fixes it by the encoding law.
-/

theorem roundTrip (A : Chart P U) (B : Chart P V) (x : U) :
    change B A (change A B x) = x := by
  rw [transitionLaw]
  exact A.encode x

/-!
## 2. Transporting open sets

Scope. We use the open set definition of continuity for arbitrary topologies.
A set of points of type `U` is a predicate `U → Prop`.

An open family contains the whole space and is closed under binary intersections
and arbitrary unions. Taking the empty family in the union rule produces the
empty set. For a map `f`, the inverse image of a predicate `s` is the predicate
`fun x => s (f x)`.
-/

structure Top (U : Type) where
  isOpen : (U → Prop) → Prop
  whole : isOpen (fun _ => True)
  inter : ∀ s t, isOpen s → isOpen t → isOpen (fun x => s x ∧ t x)
  unions : ∀ (I : Type) (s : I → U → Prop),
    (∀ i, isOpen (s i)) → isOpen (fun x => ∃ i, s i x)

def Continuous (X : Top U) (Y : Top V) (f : U → V) : Prop :=
  ∀ s, Y.isOpen s → X.isOpen (fun x => s (f x))

/-!
Lemma. A constant function is continuous.

Proof. For an open set containing the value, every point maps into the set.
Otherwise the inverse image is empty, the union of a family indexed by the
empty type. In each case the corresponding topology rule proves openness.
-/

theorem constantContinuous (X : Top U) (Y : Top V) (v : V) :
    Continuous X Y (fun _ => v) := by
  intro s _
  by_cases h : s v
  · simpa [h] using X.whole
  · have e := X.unions Empty (fun _ _ => True) (fun _ => X.whole)
    have ne : ¬∃ _ : Empty, True := fun ⟨i, _⟩ => nomatch i
    simpa [h, ne] using e

/-!
Theorem. Continuous maps compose.

Proof. Pull an open set in the final space back along the second map. Its
openness in the middle space allows a second pullback along the first map.
The resulting membership test is precisely the test for the composite.
-/

theorem continuousComposite (X : Top U) (Y : Top V) (Z : Top W)
    (f : U → V) (g : V → W) (hf : Continuous X Y f) (hg : Continuous Y Z g) :
    Continuous X Z (fun x => g (f x)) := by
  intro s hs
  exact hf _ (hg s hs)

/-!
Workshop. Suppose reading in `A` and writing in `B` are continuous. Prove that
the transition from `A` to `B` preserves openness by inverse image.

Hint. Identify the topology on the patch in the middle.

Solution. The patch lies between the coordinate spaces. Compose the two
continuous maps through that patch, with the reading map first.
-/

theorem continuousTransition (X : Top U) (S : Top P) (Y : Top V)
    (A : Chart P U) (B : Chart P V) (ha : Continuous X S A.read)
    (hb : Continuous S Y B.write) : Continuous X Y (change A B) :=
  continuousComposite X S Y A.read B.write ha hb

/-!
## 3. A derivative from a continuous slope

Scope. Limits here run through the rational numbers. The proof uses the
order on this field and requires no completeness assumption.

A slope function `q` at `a` factors the increment as `f(a+h) − f(a) = h q(h)`.
We require `q` to be continuous at zero with value `d`. Thus the quotient at
a nonzero increment has a specified continuous extension across zero.
The two inequalities in the definition express absolute error below `ε`.
-/

def AtZero (q : Rat → Rat) (d : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧
    ∀ h : Rat, -δ < h → h < δ → -ε < q h - d ∧ q h - d < ε

def Derivative (f : Rat → Rat) (a d : Rat) : Prop :=
  ∃ q : Rat → Rat, q 0 = d ∧ AtZero q d ∧
    ∀ h, f (a + h) - f a = h * q h

/-!
Example. An affine function `x ↦ m x + b` has derivative `m` at every point.

Proof. Use the constant slope `m`. Its error is zero on every interval, so
radius one works for any positive tolerance. Subtracting the starting value
cancels the offset and leaves the increment times `m`.
-/

theorem affineDerivative (m b a : Rat) :
    Derivative (fun x => m * x + b) a m := by
  refine ⟨fun _ => m, rfl, ?_, ?_⟩
  · intro ε hε
    exact ⟨1, by decide, by intros; constructor <;> grind⟩
  · intro h
    grind

/-!
Theorem. The function `x ↦ x²` has derivative `2a` at `a`.

Proof. Expanding the square gives an increment of `h(2a+h)`. The slope
`2a+h` has value `2a` at zero and its error is exactly `h`. Taking the
radius equal to the tolerance verifies both strict inequalities.
-/

theorem squareDerivative (a : Rat) :
    Derivative (fun x => x * x) a (2 * a) := by
  refine ⟨fun h => 2 * a + h, by grind, ?_, ?_⟩
  · intro ε hε
    exact ⟨ε, hε, by intros; constructor <;> grind⟩
  · intro h
    grind

/-!
Exercise. Show that a derivative also gives an ordinary error estimate
`−ε h < f(a+h) − f(a) − h d < ε h` for sufficiently small positive `h`.

Hint. Positivity determines the direction of both inequalities.

Solution. Choose the radius supplied by the slope limit. A positive increment
below that radius lies above its negative. Multiply the slope bounds by the
increment and use the exact factorization to rewrite the error.
-/

theorem rightError (f : Rat → Rat) (a d : Rat) (hd : Derivative f a d)
    (ε : Rat) (he : 0 < ε) :
    ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, 0 < h → h < δ →
      -ε * h < f (a + h) - f a - h * d ∧
      f (a + h) - f a - h * d < ε * h := by
  obtain ⟨q, _, lim, fac⟩ := hd
  obtain ⟨δ, pos, near⟩ := lim ε he
  refine ⟨δ, pos, ?_⟩
  intro h hp hs
  obtain ⟨l, r⟩ := near h (by grind) hs
  rw [fac]
  have low := Rat.mul_lt_mul_of_pos_right l hp
  have high := Rat.mul_lt_mul_of_pos_right r hp
  constructor <;> grind

/-!
## 4. Recovering a tangent from two coordinates

Scope. We compute derivatives along straight lines for the graph `y = x²`.
A tangent direction here means a direction where the defining function
has zero directional derivative.

Write `F(x,y) = y − x²`. For a point `p` and direction `v`, substitute
`p + h v` into `F` and take a one variable derivative at zero.
-/

abbrev Plane := Rat × Rat

def along (p v : Plane) (h : Rat) : Plane :=
  (p.1 + h * v.1, p.2 + h * v.2)

def level (p : Plane) : Rat := p.2 - p.1 * p.1

def normal (p v : Plane) : Rat := v.2 - 2 * p.1 * v.1

/-!
Lemma. The increment of the level function has a linear part with coefficient
`normal p v` and an exact quadratic remainder `−h² v₁²`.

Proof. Expand the first coordinate squared. The constant square and the old
second coordinate cancel on subtraction. Group the two mixed products with
the second coordinate increment and factor out one power of `h`.
-/

theorem increment (p v : Plane) (h : Rat) :
    level (along p v h) - level p =
      h * (normal p v - h * (v.1 * v.1)) := by
  simp only [level, along, normal]
  grind

/-!
Theorem. In the direction `(1,m)` the derivative of the level function is
`m − 2p₁`.

Proof. The increment lemma gives slope `m − 2p₁ − h`. At zero its value is
the proposed derivative. Its error has the opposite sign to the increment
and the same size, so radius `ε` again suffices.
-/

theorem graphDerivative (p : Plane) (m : Rat) :
    Derivative (fun t => level (along p (1,m) t)) 0 (m - 2 * p.1) := by
  refine ⟨fun h => m - 2 * p.1 - h, by grind, ?_, ?_⟩
  · intro ε hε
    exact ⟨ε, hε, by intros; constructor <;> grind⟩
  · intro h
    simp only [level, along]
    grind

/-!
Exercise. At the point `(a,a²)`, find the unique slope with vanishing
linear coefficient among directions whose first coordinate is one.

Hint. Keep the second coordinate unknown in the normal functional.

Solution. The equation reduces to `m − 2a = 0`. Adding `2a` forces the only
possible value, and substituting it cancels both terms.
-/

theorem tangentSlope (a m : Rat) :
    normal (a,a*a) (1,m) = 0 ↔ m = 2 * a := by
  simp only [normal]
  constructor <;> grind

/-!
## 5. Straightening a level set

Scope. This graph has a global polynomial change of coordinates. We can
construct both maps directly without a general inverse function theorem.

The new vertical coordinate is the signed vertical displacement from the
graph. The inverse adds the height of the graph back at the same abscissa.
-/

def flatten (p : Plane) : Plane := (p.1, level p)
def liftPoint (u : Plane) : Plane := (u.1, u.2 + u.1 * u.1)

/-!
Lemma. Flattening and lifting are inverse in both orders.

Proof. The horizontal coordinate never changes. The vertical coordinate
loses and regains the same square, or gains and loses it. Pair equality
then follows coordinate by coordinate.
-/

theorem inversePair (p : Plane) :
    liftPoint (flatten p) = p ∧ flatten (liftPoint p) = p := by
  obtain ⟨x,y⟩ := p
  simp [liftPoint, flatten, level] <;> grind

def graphChart : Chart Plane Plane where
  write := flatten
  read := liftPoint
  recover p := (inversePair p).1
  encode p := (inversePair p).2

/-!
Theorem. A point lies on the zero level exactly when it is the lift of
a point on the horizontal axis.

Proof. For a point on the zero level use its own first coordinate as the
parameter. Its equation identifies its height with the square of that
parameter. Conversely the lift of any axis point has just that height.
-/

theorem parametrization (p : Plane) :
    level p = 0 ↔ ∃ x : Rat, p = liftPoint (x,0) := by
  constructor
  · intro hp
    refine ⟨p.1, ?_⟩
    apply Prod.ext
    · rfl
    · simp only [level, liftPoint] at *
      grind
  · rintro ⟨x, rfl⟩
    simp only [liftPoint, level]
    grind

/-!
Workshop. Prove that the parameter on the horizontal axis is unique.

Hint. Recover a parameter without taking a square root.

Solution. Project the equality of lifted points onto their first coordinates.
This recovers the parameters themselves and works even at the vertex.
-/

theorem parameterUnique (x y : Rat)
    (h : liftPoint (x,0) = liftPoint (y,0)) : x = y :=
  congrArg Prod.fst h

/-!
## 6. Oriented area and linear substitution

Scope. We prove the signed Jacobian rule for linear coordinate changes in
two dimensions. The vectors may be dependent.

An ordered pair `u,v` spans a parallelogram of signed area `u₁v₂ − u₂v₁`.
A matrix is stored by rows. Its determinant uses the same alternating
expression on the rows.
-/

abbrev Matrix := Plane × Plane

def area (u v : Plane) : Rat := u.1 * v.2 - u.2 * v.1
def dot (u v : Plane) : Rat := u.1 * v.1 + u.2 * v.2
def act (A : Matrix) (v : Plane) : Plane := (dot A.1 v, dot A.2 v)
def det (A : Matrix) : Rat := area A.1 A.2

/-!
Lemma. Interchanging the ordered vectors reverses the sign of their area.

Proof. In the reversed expression commute each product. The old negative
term is now positive and the old positive term is now negative.
-/

theorem reverseArea (u v : Plane) : area v u = -area u v := by
  unfold area
  grind

/-!
Theorem. Applying a matrix to both vectors multiplies oriented area by
its determinant.

Proof. Expand the two products in the transformed area. Terms involving
two first coordinates or two second coordinates occur with opposite signs.
The coefficient of `u₁v₂` is the determinant, and the coefficient of
`u₂v₁` is its negative. Factor the common determinant.
-/

theorem jacobian (A : Matrix) (u v : Plane) :
    area (act A u) (act A v) = det A * area u v := by
  simp only [act, dot, det, area]
  grind

/-!
Exercise. A shear adds `t` times the second coordinate to the first.
Prove that it preserves oriented area for every `t`.

Hint. Write the two rows of its matrix.

Solution. The rows are `(1,t)` and `(0,1)`. The determinant is
`1·1 − t·0 = 1`, so the Jacobian rule leaves the area unchanged.
-/

theorem shear (t : Rat) (u v : Plane) :
    area (act ((1,t),(0,1)) u) (act ((1,t),(0,1)) v) = area u v := by
  rw [jacobian]
  simp only [det, area]
  grind

/-!
## 7. Covectors and the wedge product

Scope. A constant one-form on the plane is represented by its two
coefficients. The pullback is computed for arbitrary linear maps.

A covector `a` evaluates a vector `v` by `dot a v`. Its pullback through a
matrix is the covector obtained by multiplying the row `a` by the matrix.
The wedge evaluates two covectors on two vectors in both orders and
subtracts the crossed pairing.
-/

def pull (A : Matrix) (a : Plane) : Plane :=
  (a.1 * A.1.1 + a.2 * A.2.1, a.1 * A.1.2 + a.2 * A.2.2)

def wedge (a b u v : Plane) : Rat :=
  dot a u * dot b v - dot a v * dot b u

/-!
Lemma. Evaluating a pulled-back covector gives its original value on
the transformed vector.

Proof. Distribute both coordinates of the pulled-back row against the
input vector. Grouping by the two coefficients of the original covector
produces the two rows of the matrix applied to the vector.
-/

theorem evaluation (A : Matrix) (a v : Plane) :
    dot (pull A a) v = dot a (act A v) := by
  simp only [pull, dot, act]
  grind

/-!
Theorem. Pullback commutes with the wedge product.

Proof. There are four scalar evaluations in the alternating expression.
Move the matrix from each covector to its vector by the evaluation lemma.
The signs and order of multiplication are unchanged.
-/

theorem pullWedge (A : Matrix) (a b u v : Plane) :
    wedge (pull A a) (pull A b) u v = wedge a b (act A u) (act A v) := by
  simp only [wedge, evaluation]

/-!
Exercise. Express the wedge as a multiple of oriented area.

Hint. Use the covectors as the rows of a matrix.

Solution. The transformed vectors have coordinates given by the evaluations.
Their signed area is exactly the wedge after commuting the factors in the
crossed product. The Jacobian rule supplies the factor `area a b`.
-/

theorem wedgeArea (a b u v : Plane) :
    wedge a b u v = area a b * area u v := by
  have h := jacobian (a,b) u v
  simp only [act, det, area] at h
  unfold wedge area
  grind

/-!
## 8. Edge integrals and exterior differences

Scope. This is simplicial calculus. A one-cochain assigns a rational value
to each directed edge. A two-cochain assigns a value to each ordered triangle.
Repeated vertices are allowed.

For a potential `f`, its first difference along an edge is the final value
minus the initial value. For edge data `ω`, its exterior difference on
`(x,y,z)` is the value on the broken path through `y` minus the value on
the direct edge. These are consecutive degrees of the coboundary operator.
-/

def diff (f : P → Rat) (x y : P) := f y - f x

def curl (ω : P → P → Rat) (x y z : P) := ω x y + ω y z - ω x z

/-!
Lemma. Reversing an edge negates the first difference.

Proof. Reversal exchanges the endpoint values in the subtraction. Adding
the original and the reversed difference cancels both endpoint values.
-/

theorem reverseDifference (f : P → Rat) (x y : P) :
    diff f y x = -diff f x y := by
  unfold diff
  grind

/-!
Theorem. The exterior difference of a first difference vanishes.

Proof. The broken path contributes `f(y) − f(x) + f(z) − f(y)`. The two
middle terms cancel, leaving precisely the direct edge contribution, which
is subtracted by the last term of the exterior difference.
-/

theorem twiceZero (f : P → Rat) (x y z : P) :
    curl (diff f) x y z = 0 := by
  unfold curl diff
  grind

/-!
Exercise. Add a potential difference to arbitrary edge data. Which
triangle values change?

Hint. Separate the original contributions from the new ones.

Solution. No triangle value changes. The extra three contributions make
the exterior difference of a first difference, just proved to be zero.
-/

theorem gauge (ω : P → P → Rat) (f : P → Rat) (x y z : P) :
    curl (fun a b => ω a b + diff f a b) x y z = curl ω x y z := by
  have h := twiceZero f x y z
  unfold curl at *
  grind

/-!
## 9. Stokes on a fan of triangles

Scope. The statement covers arbitrarily long finite fans. Signs are fixed
by the order of the vertices. A repeated vertex or a crossing creates no
exception because we sum oriented contributions.

Starting at `x`, visit the vertices of a list in order. The path integral
adds one edge at a time. The fan with apex `o` adds the triangle
`(o,x,y)` for each consecutive pair `x,y`. The endpoint of an empty trip
is the starting vertex.
-/

def finishAt (x : P) : List P → P
  | [] => x
  | y :: ys => finishAt y ys

def integral (ω : P → P → Rat) (x : P) : List P → Rat
  | [] => 0
  | y :: ys => ω x y + integral ω y ys

def fan (t : P → P → P → Rat) (o x : P) : List P → Rat
  | [] => 0
  | y :: ys => t o x y + fan t o y ys

/-!
Lemma. Integrating a potential difference along any finite path gives
the potential at the final vertex minus the potential at the start.

Proof. An empty trip has integral zero and equal endpoints. Otherwise
split off the first edge. The induction hypothesis computes the integral
from the second vertex onwards. Its negative initial value cancels the
positive final value of the first edge.
-/

theorem fundamental (f : P → Rat) (x : P) (xs : List P) :
    integral (diff f) x xs = f (finishAt x xs) - f x := by
  induction xs generalizing x with
  | nil => simp only [integral, finishAt]; grind
  | cons y ys ih =>
    rw [integral, ih, finishAt, diff]
    grind

/-!
Theorem. The sum of exterior differences over the fan equals the integral
along the path plus the initial spoke minus the final spoke.

Proof. With no triangles the spokes coincide and cancel. Attach the first
triangle to the fan over the remaining path. Its negative spoke from `o`
to the second vertex cancels the initial spoke of that smaller fan.
The other two terms supply the first spoke and the first path edge.
-/

theorem fanStokes (ω : P → P → Rat) (o x : P) (xs : List P) :
    fan (curl ω) o x xs =
      ω o x + integral ω x xs - ω o (finishAt x xs) := by
  induction xs generalizing x with
  | nil => simp only [fan, integral, finishAt]; grind
  | cons y ys ih =>
    rw [fan, ih, integral, finishAt, curl]
    grind

/-!
Workshop. Close the path and eliminate the apex terms from the formula.

Hint. A closed path ends at its starting point.

Solution. In the fan identity replace the final vertex by the start.
The same spoke appears once with each sign, leaving the edge integral alone.
-/

theorem closedStokes (ω : P → P → Rat) (o x : P) (xs : List P)
    (closed : finishAt x xs = x) :
    fan (curl ω) o x xs = integral ω x xs := by
  rw [fanStokes, closed]
  grind

/-!
## 10. Detecting a potential

Scope. Every pair of vertices is connected by an edge. For the existence
argument it suffices to fill the triangles incident to one fixed vertex.
A function on the vertices is a potential for `ω` if `ω = diff f`.

To build a potential, choose a base point `o` and prescribe value zero
there. The edge from `o` to a vertex then suggests the value at that
vertex. Triangle tests decide whether these guesses agree on every edge.

Theorem. If the exterior difference vanishes on all triangles with first
vertex `o`, then `x ↦ ω(o,x)` is a potential.

Proof. The triangle equation reads `ω(o,x) + ω(x,y) − ω(o,y) = 0`.
Solving for the middle edge gives the proposed potential difference.
In particular, setting both endpoints equal to `o` forces `ω(o,o) = 0`.
-/

theorem potential (ω : P → P → Rat) (o : P)
    (flat : ∀ x y, curl ω o x y = 0) : ω = diff (ω o) := by
  funext x y
  have h := flat x y
  unfold curl at h
  unfold diff
  grind

/-!
Lemma. Two potentials for the same edge data differ by a constant.

Proof. Compare their increments from `o` to any point `x`. Move the
two terms at `x` to one side. Their difference equals the fixed difference
of the values at `o`, independent of `x`.
-/

theorem potentialUnique (f g : P → Rat) (o : P) (eq : diff f = diff g) :
    ∃ c : Rat, ∀ x, f x - g x = c := by
  refine ⟨f o - g o, ?_⟩
  intro x
  have h := congrFun (congrFun eq o) x
  unfold diff at h
  grind

def displacement (x y : Plane) : Plane := (y.1 - x.1, y.2 - x.2)

/-!
Example. Assign each plane edge `u,v` its signed area from lesson 6.
On a triangle `x,y,z` the exterior difference equals the signed
parallelogram area of the two displacement vectors based at `x`.

Proof. Expand the two displacement vectors in the determinant. The
two terms involving only `x` cancel. The remaining six products group
into the three edge determinants, with the direct edge subtracted.
-/

theorem triangleArea (x y z : Plane) :
    curl area x y z = area (displacement x y) (displacement x z) := by
  simp only [curl, displacement, area]
  grind

/-!
Exercise. Can a potential produce this area assignment on the entire plane?

Hint. Test the triangle from the origin to the two coordinate unit vectors.

Solution. A first difference would give zero exterior difference. At the
chosen triangle both edges touching the origin contribute zero, while
the other edge contributes one. The contradiction rules out a potential.
-/

theorem areaObstruction : ¬∃ f : Plane → Rat, area = diff f := by
  rintro ⟨f, hf⟩
  have h : curl area (0,0) (1,0) (0,1) = 0 := by
    rw [hf]
    exact twiceZero f _ _ _
  simp only [curl, area] at h
  grind

/-!
## 11. Partitions of arbitrarily small mesh

Scope. All endpoints, tags and widths are rational. Tags may be endpoints.
A zero width cell is allowed, and a partition of a point can be empty.

Starting at `a`, a pair `(y,t)` records the next endpoint and a tag in
the interval from `a` to `y`. Continue with new starting point `y`.
A partition is fine at scale `δ` if it ends at `b` and each width is
at most `δ`. Existence matters because an integral defined by testing
all fine partitions would otherwise risk testing none.
-/

abbrev Tags := List (Rat × Rat)

def Fine (δ a b : Rat) : Tags → Prop
  | [] => a = b
  | (y,t) :: xs => a ≤ t ∧ t ≤ y ∧ y - a ≤ δ ∧ Fine δ y b xs

/-!
Lemma. If the interval has length at most `nδ` and `δ` is positive,
there is a partition fine at that scale.

Proof. Induct on the natural number `n`. A zero budget forces equal
endpoints, so use the empty list. With a positive budget, finish in
one cell if the remaining width fits. Otherwise take a cell of width
`δ` with its left endpoint as tag. The remaining length is smaller by
exactly one allowance of `δ`, so the induction hypothesis applies.
-/

theorem budget (n : Nat) (δ a b : Rat) (hd : 0 < δ)
    (hab : a ≤ b) (bound : b - a ≤ (n : Rat) * δ) :
    ∃ xs, Fine δ a b xs := by
  induction n generalizing a with
  | zero =>
    change b - a ≤ 0 * δ at bound
    exact ⟨[], by change a = b; grind⟩
  | succ n ih =>
    by_cases short : b - a ≤ δ
    · exact ⟨[(b,a)], Rat.le_refl, hab, short, rfl⟩
    · rw [Rat.natCast_add] at bound
      change b - a ≤ ((n : Rat) + 1) * δ at bound
      obtain ⟨xs, tail⟩ := ih (a + δ) (by grind) (by grind)
      exact ⟨(a + δ,a) :: xs, Rat.le_refl, by grind, by grind, tail⟩

/-!
Theorem. Every positive scale admits a fine partition of every ordered
rational interval.

Proof. Divide the length by the scale. The integer one above the floor
of the quotient strictly exceeds it. Replacing a negative integer by zero
could only increase this bound. Multiply by the positive scale and use
the resulting natural number as the budget in the lemma.
-/

theorem fineExists (δ a b : Rat) (hd : 0 < δ) (hab : a ≤ b) :
    ∃ xs, Fine δ a b xs := by
  let k := ((b - a) / δ).floor + 1
  have above : (b - a) / δ < (k : Rat) := Rat.lt_floor_add_one _
  have bound : (k : Rat) ≤ (k.toNat : Rat) := by
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]
    omega
  apply budget k.toNat δ a b hd hab
  exact Rat.le_of_lt ((Rat.div_lt_iff hd).mp (by grind))

/-!
Exercise. If the scale increases, must the same partition still pass?

Hint. Keep the tags and endpoints unchanged.

Solution. Induct on the list. An empty list requires only equal endpoints.
On each nonempty step, transitivity gives the new width bound. Apply the
induction hypothesis to the remaining cells.
-/

theorem loosen (δ η a b : Rat) (xs : Tags) (le : δ ≤ η) (h : Fine δ a b xs) :
    Fine η a b xs := by
  induction xs generalizing a with
  | nil => exact h
  | cons cell xs ih =>
    obtain ⟨y,t⟩ := cell
    obtain ⟨lo,hi,w,tail⟩ := h
    exact ⟨lo,hi,by grind,ih y tail⟩

/-!
## 12. Defining the integral by tagged sums

Scope. An integral value here is rational. The definition quantifies over
every positive rational tolerance and every sufficiently fine tagged
partition, allowing independent tag choices in all cells.

The sum samples `f` at each tag and multiplies the sample by the cell width.
The error bound for a proposed value `I` must hold for the same scale
across all partitions and tags. Lesson 11 ensures these tests are nonempty.
-/

def taggedSum (f : Rat → Rat) (a : Rat) : Tags → Rat
  | [] => 0
  | (y,t) :: xs => f t * (y - a) + taggedSum f y xs

def Integral (f : Rat → Rat) (a b I : Rat) : Prop :=
  a ≤ b ∧ ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧
    ∀ xs, Fine δ a b xs →
      -ε < taggedSum f a xs - I ∧ taggedSum f a xs - I < ε

/-!
Lemma. A constant function has tagged sum equal to its value times the
total interval length.

Proof. The empty partition has length zero. Otherwise the first cell
contributes `c(y−a)` and the induction hypothesis gives `c(b−y)` on
the remaining cells. Their sum is `c(b−a)`.
-/

theorem constantSum (c δ a b : Rat) (xs : Tags) (h : Fine δ a b xs) :
    taggedSum (fun _ => c) a xs = c * (b - a) := by
  induction xs generalizing a with
  | nil =>
    change a = b at h
    rw [taggedSum]
    grind
  | cons cell xs ih =>
    obtain ⟨y,t⟩ := cell
    rw [taggedSum, ih y h.2.2.2]
    grind

/-!
Theorem. The integral of the constant `c` over an ordered interval is
`c(b−a)`.

Proof. For any positive tolerance choose scale one. Every permitted
tagged sum already equals the proposed value by the lemma. The zero
error lies strictly between the two tolerance bounds.
-/

theorem constantIntegral (c a b : Rat) (hab : a ≤ b) :
    Integral (fun _ => c) a b (c * (b - a)) := by
  refine ⟨hab, ?_⟩
  intro ε he
  refine ⟨1, by decide, ?_⟩
  intro xs h
  rw [constantSum c _ _ _ xs h]
  constructor <;> grind

/-!
Exercise. Show that the sum of two functions has tagged sum equal to
the sum of their tagged sums.

Hint. Use the same tags for both functions.

Solution. The statement is immediate for an empty list. On the first
cell distribute its width over the two values. Use the induction hypothesis
on the tail and regroup the terms belonging to each function.
-/

theorem addSums (f g : Rat → Rat) (a : Rat) (xs : Tags) :
    taggedSum (fun x => f x + g x) a xs = taggedSum f a xs + taggedSum g a xs := by
  induction xs generalizing a with
  | nil => simp only [taggedSum]; grind
  | cons cell xs ih =>
    obtain ⟨y,t⟩ := cell
    simp only [taggedSum, ih]
    grind

/-!
## 13. Integrating a nonconstant derivative

Scope. We compute the integral of `x ↦ 2x` on the unit interval using
all fine tagged partitions. The candidate primitive is the square map
whose derivative was established in lesson 3.

On one cell the error compares a rectangle of height `2t` with the
increment `y²−a²`. Factoring out the width produces a bound that can
be added over an arbitrary number of cells.

Lemma. If `a ≤ t ≤ y` and `y−a ≤ δ`, the error of one rectangle lies
between `−δ(y−a)` and `δ(y−a)`.

Proof. The error is `(2t−a−y)(y−a)`. The factor involving the tag lies
between the negative width and the width, hence between `−δ` and `δ`.
Multiply these inequalities by the nonnegative width.
-/

theorem cellEstimate (a t y δ : Rat) (lo : a ≤ t) (hi : t ≤ y) (w : y - a ≤ δ) :
    -δ * (y-a) ≤ 2*t*(y-a) - (y*y - a*a) ∧
    2*t*(y-a) - (y*y - a*a) ≤ δ * (y-a) := by
  have pos : 0 ≤ y-a := by grind
  have l := Rat.mul_le_mul_of_nonneg_right (by grind : -δ ≤ 2*t-a-y) pos
  have r := Rat.mul_le_mul_of_nonneg_right (by grind : 2*t-a-y ≤ δ) pos
  constructor <;> grind

/-!
Theorem. On any fine partition the total error against `b²−a²` is
bounded on both sides by the scale times the interval length.

Proof. The empty list has equal endpoints and zero error. Add the first
cell estimates to the corresponding inductive estimates for the tail.
The intermediate square cancels. The lengths in the bounds add to
the original interval length, so no factor counting cells is needed.
-/

theorem sumEstimate (δ a b : Rat) (xs : Tags) (h : Fine δ a b xs) :
    -δ * (b-a) ≤ taggedSum (fun x => 2*x) a xs - (b*b - a*a) ∧
    taggedSum (fun x => 2*x) a xs - (b*b - a*a) ≤ δ * (b-a) := by
  induction xs generalizing a with
  | nil =>
    change a = b at h
    rw [taggedSum]
    constructor <;> grind
  | cons cell xs ih =>
    obtain ⟨y,t⟩ := cell
    obtain ⟨lo,hi,w,tail⟩ := h
    obtain ⟨l,r⟩ := cellEstimate a t y δ lo hi w
    obtain ⟨lt,rt⟩ := ih y tail
    rw [taggedSum]
    constructor <;> grind

/-!
Workshop. Prove directly that the integral of `2x` from zero to one is one.

Hint. Choose the scale strictly smaller than the tolerance.

Solution. Take half the tolerance as scale. The endpoint square difference
and total length are both one. The error is between the negative and
positive half-tolerances and therefore satisfies both strict bounds.
-/

theorem twiceIntegral : Integral (fun x => 2*x) 0 1 1 := by
  refine ⟨by decide, ?_⟩
  intro ε he
  have two : (0 : Rat) < 2 := by decide
  have hd : 0 < ε / 2 := (Rat.lt_div_iff two).mpr (by grind)
  have sm : ε / 2 < ε := (Rat.div_lt_iff two).mpr (by grind)
  refine ⟨ε / 2, hd, ?_⟩
  intro xs h
  obtain ⟨l,r⟩ := sumEstimate _ _ _ xs h
  constructor <;> grind

/-!
## 14. Comparing two limits of sums

Scope. We prove uniqueness and additivity whenever rational integral
values exist. We impose no continuity assumption on the two functions.

Two integral estimates may come with different scales. Using a common
smaller positive scale lets both estimates refer to the very same sum
or to the same set of tags.
-/

/-!
Lemma. Two positive rational scales have a common positive lower bound.

Proof. Compare the scales. Choose the first when it is at most the second,
and otherwise choose the second. In either case positivity is inherited
from the chosen scale.
-/

theorem commonScale (δ η : Rat) (hd : 0 < δ) (he : 0 < η) :
    ∃ s : Rat, 0 < s ∧ s ≤ δ ∧ s ≤ η := by
  by_cases h : δ ≤ η
  · exact ⟨δ, hd, Rat.le_refl, h⟩
  · exact ⟨η, he, by grind, Rat.le_refl⟩

/-!
Theorem. A function has at most one integral value on a given interval.

Proof. If the first value were smaller, use half the gap as tolerance
for both integrals. Take a partition fine for both scales. Its sum must
lie strictly below the midpoint by the first estimate and strictly above
it by the second. This contradiction rules out either strict ordering.
-/

theorem integralUnique (f : Rat → Rat) (a b I J : Rat)
    (hi : Integral f a b I) (hj : Integral f a b J) : I = J := by
  have order : ∀ u v, Integral f a b u → Integral f a b v → ¬u < v := by
    intro u v hu hv lt
    let ε := (v - u) / 2
    have pos : 0 < ε :=
      (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mpr (by grind)
    have twice : ε * 2 = v - u := Rat.div_mul_cancel (by decide)
    obtain ⟨δ,hd,p⟩ := hu.2 ε pos
    obtain ⟨η,he,q⟩ := hv.2 ε pos
    obtain ⟨s,hs,d,e⟩ := commonScale δ η hd he
    obtain ⟨xs,h⟩ := fineExists s a b hs hu.1
    have l := (p xs (loosen s δ a b xs d h)).2
    have r := (q xs (loosen s η a b xs e h)).1
    grind
  have h := order I J hi hj
  have k := order J I hj hi
  grind

/-!
Exercise. Prove additivity of the integral for two integrable functions.

Hint. Allocate half the tolerance to each error.

Solution. Use the common scale lemma for the two half-tolerance tests.
Every partition fine for the common scale passes both tests. By additivity
of tagged sums the new error is exactly the sum of the two original errors.
Adding the lower and upper inequalities yields the required bounds.
-/

theorem integralAdd (f g : Rat → Rat) (a b I J : Rat)
    (hf : Integral f a b I) (hg : Integral g a b J) :
    Integral (fun x => f x + g x) a b (I + J) := by
  refine ⟨hf.1, ?_⟩
  intro ε he
  have pos : 0 < ε / 2 :=
    (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mpr (by grind)
  have twice : ε / 2 * 2 = ε := Rat.div_mul_cancel (by decide)
  obtain ⟨δ,hd,p⟩ := hf.2 _ pos
  obtain ⟨η,hη,q⟩ := hg.2 _ pos
  obtain ⟨s,hs,d,e⟩ := commonScale δ η hd hη
  refine ⟨s, hs, ?_⟩
  intro xs h
  obtain ⟨l,r⟩ := p xs (loosen s δ a b xs d h)
  obtain ⟨u,v⟩ := q xs (loosen s η a b xs e h)
  rw [addSums]
  constructor <;> grind

end MathBooks.Manifolds
