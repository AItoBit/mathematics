import Std

namespace MathBooks.AbstractAlgebra

/-!
# Abstract Algebra

What information survives a change of coordinates, a quotient, or reduction
modulo an integer? Follow the same question from groups to polynomial
equations and linear maps. Each proof starts from the displayed definitions.

Read the group lessons in order for the quotient construction. For a route
through arithmetic, start at integer ideals. The last lessons use rational
coordinates. In the formal text, {lit}`∀` means for every, {lit}`∃` means there exists,
and {lit}`↔` asks for both implications.
-/

/-!
## 1. Undoing a product

A group consists of a set, an associative product, an identity on both sides
and a two-sided inverse for each element. We write products in order. A factor
on the left must be removed from the left.

Scope. All groups here may be infinite and the product need not commute.
-/

class Group (G : Type) extends Mul G, One G, Inv G where
  assoc (x y z : G) : x * y * z = x * (y * z)
  unitL (x : G) : 1 * x = x
  unitR (x : G) : x * 1 = x
  invL (x : G) : x⁻¹ * x = 1
  invR (x : G) : x * x⁻¹ = 1

open Group
variable {G H : Type} [Group G] [Group H]

/-!
Lemma. Left multiplication by the inverse of {lit}`a` undoes left multiplication by {lit}`a`.

Proof. Associate the first two factors. Their product is the identity by
the left inverse law. The left identity law then returns the argument.
-/

theorem undo (a x : G) : a⁻¹ * (a * x) = x := by
  rw [← assoc, invL, unitL]

/-!
Theorem. A common left factor can be cancelled in an equality.

Proof. Multiply the equality on the left by the inverse of the common
factor. Use the lemma on both sides to recover the original inputs.
-/

theorem cancelL (a : G) {x y : G} (h : a * x = a * y) : x = y := by
  rw [← undo a x, h, undo]

/-!
Exercise. Prove that the only element equal to its square is the identity.

Hint. Supply a right identity on the shorter side.

Solution. Write the equation as {lit}`x * x = x * 1`. Cancelling the first
factor gives the desired identity. Conversely the identity law gives the
equation when the element is the identity.
-/

theorem idempotent (x : G) : x * x = x ↔ x = 1 := by
  constructor
  · intro h
    exact cancelL x (h.trans (unitR x).symm)
  · intro h
    rw [h, unitL]

/-!
## 2. Inverses and order

Scope. These are identities in a group. No assumption on the order of
any element is needed.

Lemma. If {lit}`a * b = 1`, then {lit}`b` is the specified inverse of {lit}`a`.

Proof. Both candidates give the same result when multiplied on the left
by {lit}`a`. Cancel this shared factor.
-/

theorem inverseUnique {a b : G} (h : a * b = 1) : b = a⁻¹ :=
  cancelL a (h.trans (invR a).symm)

/-!
Theorem. Taking the inverse of a product reverses its factors.

Proof. Multiply the product by the proposed inverse. Reassociate until
the second factor and its inverse are adjacent, remove them, then remove
the first factor and its inverse. Uniqueness identifies the candidate.
-/

theorem reverseProduct (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  symm
  apply inverseUnique
  rw [assoc, ← assoc b, invR, unitL, invR]

/-!
Workshop. Suppose every element is its own inverse. Show that the group
is commutative.

Hint. Apply the hypothesis to a product as well as to its factors.

Solution. Replace the product by its inverse. The product rule reverses
the factors, and each individual inverse is the element itself.
-/

theorem involutionsCommute (h : ∀ a : G, a⁻¹ = a) (a b : G) :
    a * b = b * a := by
  calc
    a * b = (a * b)⁻¹ := (h _).symm
    _ = b * a := by rw [reverseProduct, h b, h a]

/-!
## 3. Recognizing subgroups

A predicate describes a subset by saying which elements belong to it.
It defines a subgroup if it contains the identity and is closed under
products and inverses.

Scope. The test below needs a witness of membership. Closure conditions
quantified over pairs alone also hold in the empty set.
-/

structure Subgroup (S : G → Prop) : Prop where
  unit : S 1
  prod : ∀ {a b}, S a → S b → S (a * b)
  inverse : ∀ {a}, S a → S a⁻¹

/-!
Lemma. The inverse of the inverse is the original element.

Proof. Multiplying the inverse by the original on the right gives the
identity. Apply uniqueness to this product.
-/

theorem inverseTwice (a : G) : (a⁻¹)⁻¹ = a :=
  (inverseUnique (invL a)).symm

/-!
Theorem. A nonempty subset closed under {lit}`a * b⁻¹` is a subgroup.

Proof. Pair the witness with itself to obtain the identity. Pair the
identity with any member to obtain its inverse. Finally pair the first
factor with the inverse of the second, and simplify the double inverse.
-/

theorem subgroupTest (S : G → Prop) (ne : ∃ a, S a)
    (step : ∀ a b, S a → S b → S (a * b⁻¹)) : Subgroup S := by
  obtain ⟨x, hx⟩ := ne
  have e := step x x hx hx
  rw [invR] at e
  have i : ∀ a, S a → S a⁻¹ := by
    intro a ha
    have h := step 1 a e ha
    rwa [unitL] at h
  refine ⟨e, ?_, fun {a} => i a⟩
  intro a b ha hb
  have h := step a b⁻¹ ha (i b hb)
  rwa [inverseTwice] at h

/-!
Exercise. Prove that the intersection of two subgroups is a subgroup.

Hint. Membership in the intersection is a pair of proofs.

Solution. Both contain the identity. To test a quotient of two common
members, apply inverse closure and then product closure in each subgroup
separately. The two results are exactly membership in the intersection.
-/

theorem intersection {S T : G → Prop} (s : Subgroup S) (t : Subgroup T) :
    Subgroup (fun a => S a ∧ T a) := by
  apply subgroupTest _ ⟨1, s.unit, t.unit⟩
  intro a b ha hb
  exact ⟨s.prod ha.1 (s.inverse hb.1), t.prod ha.2 (t.inverse hb.2)⟩

/-!
## 4. Homomorphisms and kernels

A group homomorphism sends a product to the product of the images.
Its kernel consists of all inputs sent to the identity.

Scope. Preserving multiplication is the sole assumption on the map.
-/

structure Hom (G H : Type) [Group G] [Group H] where
  map : G → H
  prod : ∀ a b, map (a * b) = map a * map b

variable (f : Hom G H)

/-!
Lemma. A homomorphism sends the identity to the identity.

Proof. The image of the identity is idempotent, because the identity
times itself is the identity. Invoke the cancellation result of Lesson 1.
-/

theorem mapUnit : f.map 1 = 1 := by
  apply (idempotent _).mp
  rw [← f.prod, unitL]

/-!
Theorem. Homomorphisms preserve inverses.

Proof. The product of the image and the image of the inverse is the image
of the identity. This is the target identity, so inverse uniqueness applies.
-/

theorem mapInverse (x : G) : f.map x⁻¹ = (f.map x)⁻¹ := by
  apply inverseUnique
  rw [← f.prod, invR, mapUnit]

/-!
Exercise. Prove that the kernel of a homomorphism is a subgroup.

Hint. Use the subgroup test with the identity as witness.

Solution. The identity belongs by the lemma. For two kernel elements the
image of their quotient is the product of the first image and the inverse
of the second image. Both images coincide with the identity, so this
product equals the identity.
-/

theorem kernel : Subgroup (fun a => f.map a = 1) := by
  apply subgroupTest (fun a => f.map a = 1) ⟨1, mapUnit f⟩
  intro a b ha hb
  change f.map (a * b⁻¹) = 1
  change f.map a = 1 at ha
  change f.map b = 1 at hb
  rw [f.prod, mapInverse, ha, hb, invR]

/-!
## 5. Fibres and cosets

A fibre is the set of inputs with a fixed image. For a subgroup K the
left coset {lit}`aK` consists of products {lit}`a * k` with k in K.

Scope. The map need not hit every element of the target.

Theorem. Two elements have equal images precisely when the inverse of
the first times the second lies in the kernel.

Proof. Expand the image of the product. If the images agree, the left
inverse law finishes. Conversely multiply the kernel equation on the left
by the first image and cancel its inverse.
-/

theorem fibre (a b : G) : f.map a = f.map b ↔ f.map (a⁻¹ * b) = 1 := by
  rw [f.prod, mapInverse]
  constructor
  · intro h
    rw [h, invL]
  · intro h
    have eq := congrArg (fun z => f.map a * z) h
    change f.map a * ((f.map a)⁻¹ * f.map b) = f.map a * 1 at eq
    rw [← assoc, invR, unitL, unitR] at eq
    exact eq.symm

/-!
Theorem. The fibre through {lit}`a` is the left coset of the kernel at {lit}`a`.

Proof. For an element {lit}`b` of the fibre choose {lit}`a⁻¹ * b` in the kernel.
Multiplication by {lit}`a` recovers {lit}`b`. Conversely multiplying by a kernel
element leaves the image unchanged.
-/

theorem coset (a b : G) :
    f.map a = f.map b ↔ ∃ k, f.map k = 1 ∧ a * k = b := by
  constructor
  · intro h
    exact ⟨a⁻¹ * b, (fibre f a b).mp h, by rw [← assoc, invR, unitL]⟩
  · rintro ⟨k, hk, rfl⟩
    rw [f.prod, hk, unitR]

/-!
Workshop. Show that a homomorphism is injective exactly when every
kernel element is the identity.

Hint. Compare a kernel element with the identity for one direction,
then compare arbitrary elements using the coset description.

Solution. Injectivity forces equality with the identity because their
images agree. Conversely two elements of the same fibre differ by
multiplication by a kernel element. With trivial kernel this changes nothing.
-/

theorem injectivity :
    (∀ a b, f.map a = f.map b → a = b) ↔ (∀ k, f.map k = 1 → k = 1) := by
  constructor
  · exact fun h k hk => h k 1 (hk.trans (mapUnit f).symm)
  · intro h a b hab
    obtain ⟨k, hk, e⟩ := (coset f a b).mp hab
    rwa [h k hk, unitR] at e

/-!
## 6. Descending to a quotient

Identify inputs with equal images. The quotient consists of these classes.
A function defined by choosing a representative must give the same output
for equivalent representatives. In Lean, {lit}`Quot.lift` enforces this rule
and {lit}`Quot.sound` turns a related pair into equal classes.

Scope. We construct a bijection from the quotient set onto the image.
We do not require a separate group operation on the quotient.
-/

def Classes := Quot (fun a b => f.map a = f.map b)

def project (a : G) : Classes f := Quot.mk _ a

def descend : Classes f → H :=
  Quot.lift f.map (fun _ _ h => h)

/-!
Lemma. Evaluating the descended map on the class of an input returns
its original image.

Proof. The rule defining the lift evaluates directly on a representative.
-/

theorem evaluation (a : G) : descend f (project f a) = f.map a := rfl

/-!
Theorem. The descended map is injective.

Proof. Represent the classes by two elements. Equality of the outputs
is equality of the original images. This is precisely the relation defining
the quotient and therefore identifies the classes.
-/

theorem faithful (x y : Classes f) (h : descend f x = descend f y) :
    x = y := by
  induction x using Quot.ind with
  | mk a =>
    induction y using Quot.ind with
    | mk b => exact Quot.sound h

/-!
Exercise. Prove that a target element has a unique class mapping to it
exactly when it belongs to the original image.

Hint. To construct the class, start from any preimage.

Solution. A class mapping to the target has a representative whose image
is the target by evaluation. In reverse, take the class of a given preimage.
Every other class with this output equals it by injectivity.
-/

theorem uniqueClass (y : H) :
    (∃ x, descend f x = y ∧ ∀ z, descend f z = y → z = x) ↔
      (∃ a, f.map a = y) := by
  constructor
  · rintro ⟨x, hx, _⟩
    induction x using Quot.ind with
    | mk a => exact ⟨a, hx⟩
  · rintro ⟨a, ha⟩
    exact ⟨project f a, ha, fun z hz => faithful f z _ (hz.trans ha.symm)⟩

/-!
## 7. Actions and stabilizers

A left action lets each group element move points of a set. The identity
fixes every point and a product acts by applying the right factor first.
The stabilizer of a point consists of all elements fixing it.

Scope. We allow arbitrary sets of points and arbitrary actions.
-/

structure Action (G X : Type) [Group G] where
  move : G → X → X
  unit : ∀ x, move 1 x = x
  prod : ∀ a b x, move (a * b) x = move a (move b x)

variable {X : Type} (A : Action G X)

/-!
Lemma. Acting by an inverse undoes the original action.

Proof. Combine the two moves into one action of a product. The inverse
law reduces the acting element to the identity, which fixes the point.
-/

theorem undoMove (a : G) (x : X) : A.move a⁻¹ (A.move a x) = x := by
  rw [← A.prod, invL, A.unit]

/-!
Theorem. Each stabilizer is a subgroup.

Proof. The identity fixes the chosen point. A product of two elements
fixing it still fixes it, by the composition law. If a move fixes the
point, undoing the move fixes the point as well.
-/

theorem stabilizer (x : X) : Subgroup (fun a => A.move a x = x) := by
  refine ⟨A.unit x, ?_, ?_⟩
  · intro a b ha hb
    change A.move a x = x at ha
    change A.move b x = x at hb
    change A.move (a * b) x = x
    rw [A.prod, hb, ha]
  · intro a ha
    change A.move a x = x at ha
    have h := undoMove A a x
    rwa [ha] at h

/-!
Workshop. Given a move carrying x to y, express the condition that b
fixes y as a stabilizer test at x.

Hint. Follow the path from x to y, apply b, then retrace the first move.

Solution. If b fixes y, this round trip returns to x. Conversely act by
the first move on the round trip equation. Its product with its inverse
cancels, leaving the equation that b fixes y.
-/

theorem transport (a b : G) (x : X) :
    A.move b (A.move a x) = A.move a x ↔ A.move (a⁻¹ * (b * a)) x = x := by
  rw [A.prod, A.prod]
  constructor
  · intro h
    rw [h, undoMove]
  · intro h
    have e := congrArg (A.move a) h
    rwa [← A.prod, invR, A.unit] at e

/-!
## 8. Integer ideals

An ideal of the integers contains zero, is closed under differences and
absorbs multiplication by any integer. The principal ideal generated by d
consists of all multiples of d. Membership is witnessed by an integer factor.

Scope. We work in the ring of integers and allow the zero ideal.
-/

structure Ideal (I : Int → Prop) : Prop where
  zero : I 0
  diff : ∀ {a b}, I a → I b → I (a - b)
  absorb : ∀ r {a}, I a → I (r * a)

def multiples (d x : Int) : Prop := ∃ k, x = d * k

/-!
Example. Multiples of any fixed integer form an ideal.

Proof. Zero has factor zero. The difference of multiples has factor
the difference of the factors. Multiplying by r changes a factor k
to the factor {lit}`r * k`. Each equality follows by distributivity
and commutativity of integer multiplication.
-/

theorem principal (d : Int) : Ideal (multiples d) := by
  constructor
  · exact ⟨0, by grind⟩
  · rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
    exact ⟨k - l, by grind⟩
  · rintro r _ ⟨k, rfl⟩
    exact ⟨r * k, by grind⟩

/-!
Theorem. The ideal of multiples of d is contained in the ideal of multiples
of e precisely when d is a multiple of e.

Proof. Apply the inclusion to d itself, with factor one. Conversely, if
{lit}`d = e * k`, then any multiple of d with factor l is a multiple of e
with factor {lit}`k * l`.
-/

theorem containment (d e : Int) :
    (∀ x, multiples d x → multiples e x) ↔ multiples e d := by
  constructor
  · exact fun h => h d ⟨1, by grind⟩
  · rintro ⟨k, rfl⟩ _ ⟨l, rfl⟩
    exact ⟨k * l, by grind⟩

/-!
Exercise. Show that an ideal containing two elements a and b contains
every linear combination of them with integer coefficients.

Hint. Turn addition into subtraction of a negative multiple.

Solution. The ideal absorbs the coefficients r and negative s. Subtract
the second product from the first to obtain the desired sum.
-/

theorem combination {I : Int → Prop} (h : Ideal I) {a b : Int}
    (ha : I a) (hb : I b) (r s : Int) : I (r * a + s * b) := by
  have e : r * a + s * b = r * a - (-s) * b := by grind
  rw [e]
  exact h.diff (h.absorb r ha) (h.absorb (-s) hb)

/-!
## 9. Coprimality certificates

We call integers a and b coprime when some integer combination equals
one. The pair of coefficients is a certificate that anyone can check
using arithmetic.

Scope. We derive consequences of an explicit certificate. Computing it
by the extended Euclidean algorithm is a separate task.
-/

def Coprime (a b : Int) : Prop := ∃ u v, u * a + v * b = 1

/-!
Example. Consecutive integers are coprime.

Proof. Subtract the first integer from its successor. The coefficients
negative one and one give the required certificate.
-/

theorem consecutive (a : Int) : Coprime a (a + 1) :=
  ⟨-1, 1, by grind⟩

/-!
Theorem. If a and b are coprime and a divides the product of b and c,
then a divides c.

Proof. Multiply the certificate by c. The first term contains a already.
In the second substitute {lit}`b * c = a * k`. Factoring a from the sum
exhibits the quotient {lit}`u * c + v * k`.
-/

theorem removeCoprime {a b c : Int} (h : Coprime a b)
    (divides : multiples a (b * c)) : multiples a c := by
  obtain ⟨u, v, e⟩ := h
  obtain ⟨k, hk⟩ := divides
  refine ⟨u * c + v * k, ?_⟩
  calc
    c = (u * a + v * b) * c := by rw [e, Int.one_mul]
    _ = a * (u * c) + v * (b * c) := by grind
    _ = a * (u * c + v * k) := by rw [hk]; grind

/-!
Workshop. Find an integer congruent to r modulo a and to s modulo b
whenever a and b are coprime. A congruence means that the modulus
divides the difference, including when the modulus is zero.

Hint. The term containing b in the certificate is one modulo a.

Solution. Use {lit}`r * (v * b) + s * (u * a)`. Subtracting r leaves
{lit}`(s - r) * (u * a)` by the certificate. Subtracting s instead leaves
{lit}`(r - s) * (v * b)`. These two factorizations give the required
congruences.
-/

theorem simultaneous {a b : Int} (h : Coprime a b) (r s : Int) :
    ∃ x, multiples a (x - r) ∧ multiples b (x - s) := by
  obtain ⟨u, v, e⟩ := h
  refine ⟨r * (v * b) + s * (u * a), ⟨(s - r) * u, ?_⟩,
    ⟨(r - s) * v, ?_⟩⟩
  · have eq : v * b = 1 - u * a := by omega
    rw [eq]
    grind
  · have eq : u * a = 1 - v * b := by omega
    rw [eq]
    grind

/-!
## 10. Polynomial evaluation

List integer coefficients from constant term upward. Evaluate an empty
list as zero, and evaluate a nonempty list by adding its head to the
argument times the value of its tail. This recursive rule is Horner's method.

Scope. Trailing zero coefficients are allowed. We compare values, so no
choice of a canonical list is necessary.
-/

def evaluate : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evaluate cs x

/-!
Example. The polynomial with coefficients 6, negative 5 and 1 vanishes
at 2 and 3.

Proof. At 2, the inner expression is negative 3. At 3 it is negative 2.
In each case the final product is negative 6 and cancels the constant.
-/

theorem twoRoots : evaluate [6, -5, 1] 2 = 0 ∧ evaluate [6, -5, 1] 3 = 0 := by
  decide

/-!
Theorem. The difference of two integer arguments divides the difference
of their polynomial values.

Proof. Induct on the list. For the zero polynomial the factor is zero.
In the next step the constant terms cancel. Write the remaining difference
as x times the difference of the tail values plus the argument difference
times the tail value at y. Substitute the inductive factor k and collect
the common argument difference.
-/

theorem differenceFactor (p : List Int) (x y : Int) :
    multiples (x - y) (evaluate p x - evaluate p y) := by
  induction p with
  | nil => exact ⟨0, by simp [evaluate]⟩
  | cons c p ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨x * k + evaluate p y, ?_⟩
    simp only [evaluate]
    calc
      _ = x * (evaluate p x - evaluate p y) + (x - y) * evaluate p y := by grind
      _ = _ := by rw [hk]; grind

/-!
Exercise. Show that every integer root divides the constant term.

Hint. Compare the values at the root and zero.

Solution. The value at zero is the constant and the value at the root
is zero. Their difference in that order is divisible by the negative
of the root. Negating the factor yields a multiple of the root itself.
-/

theorem rootTest (c : Int) (p : List Int) (r : Int)
    (h : evaluate (c :: p) r = 0) : multiples r c := by
  obtain ⟨k, hk⟩ := differenceFactor (c :: p) 0 r
  rw [h] at hk
  simp [evaluate] at hk
  exact ⟨-k, by grind⟩

/-!
## 11. Arithmetic in a quadratic extension

Write the rational pair (a,b) for a formal expression a plus b times i,
where the square of i is negative one. Expanding products defines
multiplication. Conjugation negates the second coordinate. The norm is
the sum of the squares of the two coordinates.

Scope. Only rational coordinates are used. We check the formulas directly,
without assuming field operations for pairs.
-/

abbrev Pair := Rat × Rat

def times (z w : Pair) : Pair :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def conjugate (z : Pair) : Pair := (z.1, -z.2)

def norm (z : Pair) : Rat := z.1 * z.1 + z.2 * z.2

/-!
Lemma. Multiplication by the conjugate returns the norm in the first
coordinate and zero in the second.

Proof. The first coordinate subtracts the negative of a square. The
second is a sum of two opposite products because scalars commute.
-/

theorem conjugateProduct (z : Pair) : times z (conjugate z) = (norm z, 0) := by
  apply Prod.ext <;> simp only [times, conjugate, norm] <;> grind

/-!
Theorem. The norm is multiplicative.

Proof. Square both coordinates of the product. The two mixed terms have
opposite signs and cancel. Group the remaining four terms by the two
squared coordinates of the first factor to obtain a product of norms.
-/

theorem normProduct (z w : Pair) : norm (times z w) = norm z * norm w := by
  unfold norm times
  dsimp
  grind

/-!
Workshop. Given a pair of nonzero norm, construct a right inverse.

Hint. Scale the conjugate by the reciprocal of the norm.

Solution. Use coordinates {lit}`(a / n, -b / n)`, where n is the norm.
In the second coordinate the two cross products still cancel. The first
is n times its reciprocal, which equals one by the hypothesis.
-/

theorem rightInverse (z : Pair) (h : norm z ≠ 0) :
    ∃ w, times z w = (1, 0) := by
  refine ⟨(z.1 / norm z, -z.2 / norm z), ?_⟩
  apply Prod.ext <;> simp only [times, Rat.div_def]
  · have e := Rat.mul_inv_cancel _ h
    unfold norm at *
    grind
  · grind

/-!
## 12. Fixed points and symmetry

An involution is a map whose second application returns the starting
point. Its fixed points satisfy equality with their own image.

Scope. We investigate conjugation on the same rational pairs. The
resulting symmetry acts on the multiplicative structure.
-/

/-!
Lemma. Conjugation is an involution.

Proof. The first coordinate is unchanged both times. Double negation
restores the second coordinate.
-/

theorem involution (z : Pair) : conjugate (conjugate z) = z := by
  simp [conjugate]

/-!
Theorem. Conjugation preserves products.

Proof. In the first coordinate, changing both second coordinates to
their negatives preserves their product. In the second coordinate each
term changes sign exactly once. This gives the conjugated product.
-/

theorem conjugateTimes (z w : Pair) :
    conjugate (times z w) = times (conjugate z) (conjugate w) := by
  apply Prod.ext <;> simp only [conjugate, times] <;> grind

/-!
Exercise. Identify the fixed points of conjugation.

Hint. Compare the second coordinates and use the fact that the
coefficients are rational.

Solution. Equality forces the second coordinate to be its own negative.
Doubling it gives zero, so it is zero. Conversely if this coordinate
vanishes then negation leaves both coordinates unchanged.
-/

theorem fixedPoints (z : Pair) : conjugate z = z ↔ z.2 = 0 := by
  constructor
  · intro h
    have e : -z.2 = z.2 := congrArg Prod.snd h
    grind
  · intro h
    apply Prod.ext <;> simp [conjugate, h]

/-!
## 13. Splitting a linear projection

A linear map on the rational plane respects arbitrary linear combinations.
A projection is a linear map equal to its square under composition. A
point in the image is the output for some input, and a point in the
kernel is sent to zero.

Scope. All coordinates and all coefficients lie in the rational field.
The projection itself is arbitrary.
-/

def combine (a : Rat) (x : Pair) (b : Rat) (y : Pair) : Pair :=
  (a * x.1 + b * y.1, a * x.2 + b * y.2)

structure Projection where
  map : Pair → Pair
  linear : ∀ a x b y, map (combine a x b y) = combine a (map x) b (map y)
  square : ∀ x, map (map x) = map x

variable (P : Projection)

/-!
Lemma. A point belongs to the image precisely when it is fixed.

Proof. A second application leaves every output unchanged. Conversely
a fixed point supplies its own preimage.
-/

theorem imageTest (x : Pair) : (∃ y, P.map y = x) ↔ P.map x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact P.square y
  · exact fun h => ⟨x, h⟩

/-!
Theorem. Every vector is the sum of an image vector and a kernel vector.

Proof. Take the image vector to be the projection of the input. Subtract
it from that input. By linearity, projecting the difference gives the
projection minus its second projection, which vanishes. Adding back the
first vector recovers the input in each coordinate.
-/

theorem split (x : Pair) :
    ∃ u v, P.map u = u ∧ P.map v = (0, 0) ∧ combine 1 u 1 v = x := by
  refine ⟨P.map x, combine 1 x (-1) (P.map x), P.square x, ?_, ?_⟩
  · rw [P.linear, P.square]
    apply Prod.ext <;> simp only [combine] <;> grind
  · apply Prod.ext <;> simp only [combine] <;> grind

/-!
Workshop. Prove uniqueness of the decomposition by recovering both
summands from the sum.

Hint. Project the sum and then subtract the recovered component.

Solution. The first component is fixed, and the second projects to zero.
Thus the projection of the sum is its first component. In each coordinate,
subtracting this projection from the sum gives the second component.
-/

theorem recover (x u v : Pair) (hu : P.map u = u) (hv : P.map v = (0, 0))
    (h : combine 1 u 1 v = x) :
    u = P.map x ∧ v = combine 1 x (-1) (P.map x) := by
  subst x
  rw [P.linear, hu, hv]
  constructor <;> apply Prod.ext <;> simp only [combine] <;> grind

/-!
## 14. Exactness from a projection

Two successive maps are exact at their common space when the image of
the first equals the kernel of the second. Start from a projection P.
Its complementary map Q sends each vector to its difference from its
projection. The two maps give a sequence by using P and Q alternately.

Scope. We verify both image and kernel equalities on the rational plane.
No finite length or endpoint condition is imposed on the sequence.
-/

def remainder (x : Pair) : Pair := combine 1 x (-1) (P.map x)

/-!
Lemma. The projection of every remainder is zero.

Proof. By linearity this projection is the original projection minus
its own projection. The two terms agree by idempotence.
-/

theorem projectedRemainder (x : Pair) : P.map (remainder P x) = (0, 0) := by
  rw [remainder, P.linear, P.square]
  apply Prod.ext <;> simp only [combine] <;> grind

/-!
Theorem. The image of the remainder map equals the kernel of P.

Proof. Every remainder is in the kernel by the lemma. If a vector lies
in the kernel, subtracting its projection subtracts zero. It is therefore
its own preimage under the remainder map.
-/

theorem exactAtProjection (x : Pair) :
    (∃ y, remainder P y = x) ↔ P.map x = (0, 0) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact projectedRemainder P y
  · intro h
    refine ⟨x, ?_⟩
    rw [remainder, h]
    apply Prod.ext <;> simp only [combine] <;> grind

/-!
Exercise. Prove exactness in the other order.

Hint. Which vectors are fixed by a projection?

Solution. By the image test, membership in the image of P means that
P fixes the vector. This is equivalent to the vanishing of the difference
between the vector and its projection in each coordinate.
-/

theorem exactAtRemainder (x : Pair) :
    (∃ y, P.map y = x) ↔ remainder P x = (0, 0) := by
  rw [imageTest, remainder]
  constructor
  · intro h
    rw [h]
    apply Prod.ext <;> simp only [combine] <;> grind
  · intro h
    have e₁ := congrArg Prod.fst h
    have e₂ := congrArg Prod.snd h
    simp only [combine] at e₁ e₂
    apply Prod.ext <;> grind

/-!
## 15. Crossed homomorphisms

A scalar representation assigns a rational multiplier to each group
element. Products of group elements give products of multipliers, and
the identity gets one. A crossed homomorphism assigns a translation d
so that acting first by b and then by a produces translation
{lit}`d a + χ a * d b`. This is also called a one-cocycle.

Scope. We work with actions on the rational line. The multipliers depend
on the group element but never on the point acted upon.
-/

structure ScalarRep (G : Type) [Group G] where
  value : G → Rat
  unit : value 1 = 1
  prod : ∀ a b, value (a * b) = value a * value b

variable (χ : ScalarRep G)

def Crossed (d : G → Rat) : Prop :=
  ∀ a b, d (a * b) = d a + χ.value a * d b

def affine (d : G → Rat) (a : G) (x : Rat) := χ.value a * x + d a

/-!
Lemma. A crossed homomorphism sends the identity element to zero.

Proof. Insert the identity twice into the crossed law. Its multiplier
is one, so its translation equals twice itself. Subtraction gives zero.
-/

theorem crossedUnit {d : G → Rat} (h : Crossed χ d) : d 1 = 0 := by
  have e := h 1 1
  rw [unitL, χ.unit] at e
  grind

/-!
Theorem. The affine formulas associated to a crossed homomorphism
give a group action on the rational line.

Proof. The identity has multiplier one and translation zero, so fixes
all points. For a product, distribute the outer scalar across the inner
affine expression. The coefficient is the product of multipliers and
the constant term is exactly the crossed law.
-/

theorem affineAction {d : G → Rat} (h : Crossed χ d) :
    (∀ x, affine χ d 1 x = x) ∧
    (∀ a b x, affine χ d (a * b) x = affine χ d a (affine χ d b x)) := by
  constructor
  · intro x
    rw [affine, χ.unit, crossedUnit χ h]
    grind
  · intro a b x
    unfold affine
    rw [χ.prod, h]
    grind

/-!
Workshop. Choose a centre c. Construct translations making every affine
move fix c and prove the crossed law for them.

Hint. Solve the fixed point equation for the translation.

Solution. Subtract the image of c under the linear part from c. On
composing two moves, the two middle terms cancel and leave c minus
the product multiplier times c. Substitution also verifies the fixed
point equation.
-/

theorem centred (c : Rat) :
    Crossed χ (fun a => c - χ.value a * c) ∧
    (∀ a, affine χ (fun b => c - χ.value b * c) a c = c) := by
  constructor
  · intro a b
    dsimp only
    rw [χ.prod]
    grind
  · intro a
    unfold affine
    grind

/-!
## 16. A vanishing argument

A translation rule arising from a centre as in the workshop is called
a coboundary. The first cohomology group measures crossed homomorphisms
up to addition of coboundaries. To show that every class vanishes it
suffices to express every crossed homomorphism as a coboundary.

Scope. A central element z is an element commuting with every group
element. Our criterion requires one such z with multiplier different
from one. It need not generate the group.
-/

/-!
Lemma. For commuting a and z, the translation of a multiplied by one
minus the multiplier of z equals the translation of z multiplied by one
minus the multiplier of a.

Proof. Expand the translation of the product in both orders. Since the
products agree, the expansions agree. Collecting the terms involving
each translation gives the formula.
-/

theorem compareTranslations {d : G → Rat} (h : Crossed χ d)
    (a z : G) (e : a * z = z * a) :
    d a * (1 - χ.value z) = d z * (1 - χ.value a) := by
  have eq := h a z
  rw [e, h z a] at eq
  grind

/-!
Theorem. If a central element has multiplier different from one, every
crossed homomorphism is a coboundary.

Proof. Take the centre to be the translation of z divided by one minus
its multiplier. This denominator is nonzero. Multiply the proposed formula
for each a by the denominator. The lemma gives equality of the products,
and cancellation recovers the formula for a.
-/

theorem vanishing (z : G) (hz : ∀ a, a * z = z * a) (hn : χ.value z ≠ 1)
    {d : G → Rat} (h : Crossed χ d) :
    ∃ c : Rat, ∀ a, d a = c - χ.value a * c := by
  have nz : 1 - χ.value z ≠ 0 := by grind
  let c := d z / (1 - χ.value z)
  have hc : c * (1 - χ.value z) = d z := Rat.div_mul_cancel nz
  refine ⟨c, ?_⟩
  intro a
  have e := compareTranslations χ h a z (hz a)
  rw [← hc] at e
  have k : (d a - (c - χ.value a * c)) * (1 - χ.value z) = 0 := by grind
  have zero := (Rat.mul_eq_zero.mp k).resolve_right nz
  grind

/-!
Exercise. Prove uniqueness of the centre when any element has multiplier
different from one.

Hint. Evaluate the two proposed formulas at that element.

Solution. Subtraction gives the difference of the centres times one
minus the multiplier equal to zero. Since the second factor is nonzero,
the centres agree. This step does not use centrality.
-/

theorem uniqueCentre (z : G) (hn : χ.value z ≠ 1) (c t : Rat)
    (h : ∀ a, c - χ.value a * c = t - χ.value a * t) : c = t := by
  have e := h z
  have k : (c - t) * (1 - χ.value z) = 0 := by grind
  rcases Rat.mul_eq_zero.mp k with u | u <;> grind

/-!
## 17. Characters of plane representations

A two-dimensional representation assigns a square matrix to each group
element. The identity goes to the identity matrix and multiplication
is preserved. A matrix here lists the top row a, b and the bottom row c, d.
The trace is the sum of the two diagonal entries. The character is the
function sending a group element to the trace of its matrix.

Scope. We study representations by two-by-two rational matrices. Their
multiplication is written out using row by column products.
-/

structure Matrix where
  a : Rat
  b : Rat
  c : Rat
  d : Rat

def product (U V : Matrix) : Matrix :=
  ⟨U.a * V.a + U.b * V.c, U.a * V.b + U.b * V.d,
   U.c * V.a + U.d * V.c, U.c * V.b + U.d * V.d⟩

def trace (U : Matrix) := U.a + U.d

structure PlaneRep (G : Type) [Group G] where
  mat : G → Matrix
  unit : mat 1 = ⟨1, 0, 0, 1⟩
  prod : ∀ a b, mat (a * b) = product (mat a) (mat b)

variable (R : PlaneRep G)

def character (a : G) := trace (R.mat a)

/-!
Lemma. The trace of a product of two matrices is unchanged when the
factors are exchanged.

Proof. Expand the two diagonal entries and add. Each of the four scalar
products appears in the reverse expansion as well, with the two factors
interchanged. Scalar multiplication commutes.
-/

theorem traceSwap (U V : Matrix) : trace (product U V) = trace (product V U) := by
  simp only [trace, product]
  grind

/-!
Theorem. The character has the same value at an element and every
conjugate of that element.

Proof. Regard the conjugate as the product of the conjugating element
and the rest. Interchange these two factors inside the trace. In the new
order the conjugating element follows its inverse. Their product is
the identity, leaving the original character value.
-/

theorem classFunction (a g : G) :
    character R (g * a * g⁻¹) = character R a := by
  unfold character
  rw [assoc, R.prod, traceSwap, ← R.prod, assoc, invL, unitR]

/-!
Exercise. Show that a plane representation of the identity has character
two, and deduce that a character value different from two rules out membership
in the kernel.

Hint. The kernel consists of group elements mapped to the identity matrix.

Solution. Both diagonal entries of the identity matrix equal one. If the
matrix of a were the identity matrix, its trace would equal that same
sum. A different trace contradicts this equality.
-/

theorem kernelTest (a : G) :
    character R 1 = 2 ∧
      (character R a ≠ 2 → R.mat a ≠ ⟨1, 0, 0, 1⟩) := by
  constructor
  · rw [character, R.unit]
    decide +kernel
  · intro h e
    apply h
    rw [character, e]
    decide +kernel

/-!
## 18. Reading the determinant from the character

The determinant of a two-by-two matrix is the product along its main
diagonal minus the product along its other diagonal. It provides a way
to recover a scalar representation from a plane representation.

Scope. The last identity uses dimension two. We express it with a factor
of two on the left to avoid division in the proof.
-/

def det (U : Matrix) := U.a * U.d - U.b * U.c

/-!
Lemma. The determinant of a product is the product of the determinants.

Proof. Expand both diagonal products of the matrix product. The terms
using the same column of the first matrix twice cancel between the two
products. Collecting the four remaining terms gives exactly the two
determinant factors.
-/

theorem detProduct (U V : Matrix) : det (product U V) = det U * det V := by
  simp only [det, product]
  grind

/-!
Theorem. Taking determinants in a plane representation gives a scalar
representation.

Proof. The identity matrix has determinant one. For each product of
elements, first apply the representation law, then apply multiplicativity
of the determinant.
-/

theorem determinantLaw :
    det (R.mat 1) = 1 ∧
      (∀ a b, det (R.mat (a * b)) = det (R.mat a) * det (R.mat b)) := by
  constructor
  · rw [R.unit]
    decide +kernel
  · intro a b
    rw [R.prod, detProduct]

/-!
Workshop. Recover twice the determinant of an element's matrix from
the character at the element and at its square.

Hint. Compare the square of a trace with the trace of a square.

Solution. Squaring the trace gives the sum of the two diagonal squares
plus twice the diagonal product. Taking the trace of the squared matrix
gives the same squares plus twice the off-diagonal product. Subtraction
therefore gives twice the determinant. The representation law identifies
the squared matrix with the matrix of the squared group element.
-/

theorem recoverDeterminant (a : G) :
    2 * det (R.mat a) = character R a * character R a - character R (a * a) := by
  unfold character
  rw [R.prod]
  simp only [det, trace, product]
  grind

end MathBooks.AbstractAlgebra
