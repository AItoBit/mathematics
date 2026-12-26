import Std

set_option doc.verso.suggestions false

namespace MathBooks.ComplexPlane

/-!
# Complex Analysis

What distinguishes complex multiplication from an arbitrary transformation of
the plane? Follow that question from rotations and local slopes to the geometry
of fractional linear maps. Along the way, closed paths and Laurent coefficients
give two different tests for the existence of a primitive.

Route. Lessons 1 to 5 develop the algebra and calculus. Lessons 6 to 8 explore
integration, series and Fourier samples. For a geometric route, continue from
lesson 2 to lessons 9 to 11 on fractional linear maps and periods. For a
convergence proof, follow lessons 12 to 14 after learning the scalar multiplication
notation in lesson 9.

We work in the Gaussian rationals, the complex numbers with rational real and
imaginary parts. Write the pair `(x,y)` for `x + iy`, where `i² = −1`.
The coordinates are accessed by `.1` and `.2`. Comparisons are made only
between real coordinates or other rational quantities.
-/

/-!
## 1. Conjugation and length

Scope. All identities hold for arbitrary Gaussian rational inputs. We
compare squared lengths, which stay rational even when lengths do not.

The product follows by distributing two binomials and using `i² = −1`.
Conjugation negates the imaginary coordinate. The squared length `N(z)`
is the sum of the coordinate squares.
-/

abbrev C := Rat × Rat

def plus (z w : C) : C := (z.1 + w.1, z.2 + w.2)
def minus (z w : C) : C := (z.1 - w.1, z.2 - w.2)
def times (z w : C) : C :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def conj (z : C) : C := (z.1, -z.2)
def normSq (z : C) : Rat := z.1 * z.1 + z.2 * z.2

/-!
Lemma. The product of a number and its conjugate is real, with real
coordinate equal to its squared length.

Proof. The mixed products in the imaginary coordinate cancel. The two
minus signs on the square of the imaginary coordinate cancel each other,
so the real part is the sum of the two squares.
-/

theorem conjugateProduct (z : C) : times z (conj z) = (normSq z,0) := by
  apply Prod.ext <;> simp only [times, conj, normSq] <;> grind

/-!
Theorem. Squared length is multiplicative.

Proof. Square the two coordinates of the product. Their mixed terms have
opposite signs. The four remaining terms are the four products of a
coordinate square of the first factor with one of the second factor.
Regrouping gives the product of squared lengths.
-/

theorem productNorm (z w : C) : normSq (times z w) = normSq z * normSq w := by
  simp only [normSq, times]
  grind

/-!
Exercise. Recover the parallelogram identity by adding squared lengths
of the sum and the difference.

Hint. Work one coordinate at a time.

Solution. In each coordinate the two expansions have mixed terms of
opposite signs. Each endpoint square occurs twice. Collecting coordinates
gives twice the sum of the two original squared lengths.
-/

theorem parallelogram (z w : C) :
    normSq (plus z w) + normSq (minus z w) = 2 * (normSq z + normSq w) := by
  simp only [normSq, plus, minus]
  grind

/-!
## 2. Rotations and similarities

Scope. The multiplier can be zero in the scaling identities. In that case
both transformed vectors are zero.

A quarter turn `J` sends the positive horizontal unit to the positive
vertical unit. The Euclidean dot product tests orthogonality. The signed
area of an ordered pair measures orientation.
-/

def turn (z : C) : C := (-z.2,z.1)
def dot (z w : C) : Rat := z.1 * w.1 + z.2 * w.2
def signed (z w : C) : Rat := z.1 * w.2 - z.2 * w.1

/-!
Example. Multiplication by `i` is the quarter turn, and the turned vector
is perpendicular to the original one in the sense of a zero dot product.

Proof. Substituting `(0,1)` in the product gives `(-y,x)`. The dot
product with `(x,y)` is `−xy + yx`, which vanishes.
-/

theorem imaginaryUnit (z : C) :
    times (0,1) z = turn z ∧ dot z (turn z) = 0 := by
  constructor
  · apply Prod.ext <;> simp only [times, turn] <;> grind
  · simp only [dot, turn]
    grind

/-!
Theorem. Multiplying both vectors by `a` scales their dot product by
`N(a)`.

Proof. Expand the dot product. The crossed terms cancel in pairs. Each
of the two unmixed products acquires the same coefficient, the sum of the
squares of the coordinates of `a`.
-/

theorem scaleDot (a z w : C) :
    dot (times a z) (times a w) = normSq a * dot z w := by
  simp only [dot, times, normSq]
  grind

/-!
Exercise. Find the corresponding scaling factor for signed area.

Hint. Keep the order of the two transformed vectors fixed.

Solution. The products involving two first coordinates or two second
coordinates cancel. The coefficient on the first crossed product is
`N(a)` and the other coefficient is its negative, giving the same factor.
-/

theorem scaleArea (a z w : C) :
    signed (times a z) (times a w) = normSq a * signed z w := by
  simp only [signed, times, normSq]
  grind

/-!
## 3. The Cauchy–Riemann equations

Scope. We classify linear maps on coordinate pairs. This is a test on
the linear part of a candidate derivative at a single point.

Write a matrix by rows `(a,b)` and `(c,d)`. The Cauchy–Riemann equations
are `a = d` and `b = −c`. To recognize a complex multiplier geometrically,
compare the images of a vector and its quarter turn.
-/

def linear (a b c d : Rat) (z : C) : C :=
  (a * z.1 + b * z.2, c * z.1 + d * z.2)

/-!
Lemma. A matrix satisfying the two equations acts by multiplication
by `(a,c)`.

Proof. Replace `b` by `−c` and `d` by `a`. The first coordinate becomes
`ax − cy`, the second `cx + ay`. These are the coordinates of the claimed
complex product.
-/

theorem crMultiplier (a b c d : Rat) (h : a = d ∧ b = -c) (z : C) :
    linear a b c d z = times (a,c) z := by
  apply Prod.ext <;> simp only [linear, times] <;> grind

/-!
Theorem. The matrix commutes with the quarter turn precisely when the
Cauchy–Riemann equations hold.

Proof. Apply the commutation identity to `(1,0)`. It equates the second
column with the quarter turn of the first, forcing both equations.
Conversely substitute these equations into both compositions. Their two
coordinates agree for every input.
-/

theorem commuteTurn (a b c d : Rat) :
    (∀ z, linear a b c d (turn z) = turn (linear a b c d z)) ↔
      a = d ∧ b = -c := by
  constructor
  · intro h
    have e := h (1,0)
    simp only [linear, turn, Prod.mk.injEq] at e
    constructor <;> grind
  · intro h z
    apply Prod.ext <;> simp only [linear, turn] <;> grind

/-!
Workshop. Decide whether conjugation acts by multiplication by a fixed
complex number.

Hint. Try the horizontal and vertical units in that order.

Solution. The horizontal unit forces the multiplier to be one. It would
then fix the vertical unit, but conjugation sends that unit to its negative.
-/

theorem noConjugateMultiplier : ¬∃ a : C, ∀ z, conj z = times a z := by
  rintro ⟨a, h⟩
  have x := h (1,0)
  have y := h (0,1)
  simp only [conj, times, Prod.mk.injEq] at x y
  grind

/-!
## 4. A complex derivative

Scope. Increments approach zero through arbitrary Gaussian rational
directions. The definition uses a slope continuous at zero in the
coordinate maximum norm.

Write `Small ε z` when both coordinates lie strictly between `−ε` and `ε`.
A derivative `d` at `z` is obtained by factoring the increment as `h q(h)`
with `q(0) = d` and requiring the error `q(h) − d` to be arbitrarily
small for every sufficiently small `h`. This avoids dividing by zero.
-/

def Small (ε : Rat) (z : C) : Prop :=
  -ε < z.1 ∧ z.1 < ε ∧ -ε < z.2 ∧ z.2 < ε

def Derivative (f : C → C) (z d : C) : Prop :=
  ∃ q : C → C, q (0,0) = d ∧
    (∀ h, minus (f (plus z h)) (f z) = times h (q h)) ∧
    ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧
      ∀ h, Small δ h → Small ε (minus (q h) d)

/-!
Example. The affine map `z ↦ az + b` has derivative `a` everywhere.

Proof. Subtract the initial value to cancel the translation. Distributing
the multiplier leaves exactly `ha`, so choose the constant slope `a`.
Both errors are zero and radius one suffices for every positive tolerance.
-/

theorem affine (a b z : C) :
    Derivative (fun w => plus (times a w) b) z a := by
  refine ⟨fun _ => a, rfl, ?_, ?_⟩
  · intro h
    apply Prod.ext <;> simp only [minus, plus, times] <;> grind
  · intro ε he
    refine ⟨1, by decide, ?_⟩
    intro h _
    simp only [Small, minus]
    grind

/-!
Theorem. The complex square map has derivative `z + z` at `z`.

Proof. Distribute the square of the sum and subtract the original square.
The remaining two mixed terms and one square factor as `h(2z+h)`.
Choose `2z+h` as the slope. Its error is exactly the increment, so the
same tolerance works for the radius in both coordinates simultaneously.
-/

theorem square (z : C) :
    Derivative (fun w => times w w) z (plus z z) := by
  refine ⟨fun h => plus (plus z z) h, ?_, ?_, ?_⟩
  · apply Prod.ext <;> simp only [plus] <;> grind
  · intro h
    apply Prod.ext <;> simp only [minus, plus, times] <;> grind
  · intro ε he
    refine ⟨ε, he, ?_⟩
    intro h hs
    simp only [Small, minus, plus] at *
    grind

/-!
Exercise. Show that translating the output of a differentiable function
by a constant leaves its derivative unchanged.

Hint. Keep the entire slope, including its value at zero.

Solution. The same slope works because the two copies of the translation
cancel in the difference of the outputs. The slope limit contains no
output translation and therefore needs no modification.
-/

theorem translate (f : C → C) (z d b : C) (hf : Derivative f z d) :
    Derivative (fun w => plus (f w) b) z d := by
  obtain ⟨q, hq, fac, lim⟩ := hf
  refine ⟨q, hq, ?_, lim⟩
  intro h
  rw [← fac]
  apply Prod.ext <;> simp only [minus, plus] <;> grind

/-!
## 5. Two approaches to a point

Scope. We now rule out a complex derivative of conjugation at every point.
The argument uses actual increments of arbitrarily small positive size.

If a slope function exists, its values must satisfy the increment
factorization even before we examine the limit. Test the real coordinate
of this equation in the horizontal direction and the imaginary coordinate
in the vertical direction.

Lemma. With horizontal increment `(t,0)` for positive `t`, a slope for
conjugation has real part one.

Proof. The horizontal displacement is unchanged by conjugation, so the
first coordinate of the factorization reads `t = t w₁`. After moving all
terms to one side the product `t(w₁ − 1)` is zero. Its first factor is
positive, forcing the second to vanish.
-/

theorem horizontal (z w : C) (t : Rat) (ht : 0 < t)
    (h : minus (conj (plus z (t,0))) (conj z) = times (t,0) w) : w.1 = 1 := by
  have e := congrArg Prod.fst h
  simp only [minus, plus, conj, times] at e
  have p : t * (w.1 - 1) = 0 := by grind
  rw [Rat.mul_eq_zero] at p
  grind

/-!
Lemma. With vertical increment `(0,t)` for positive `t`, the real part
of the slope must instead be negative one.

Proof. Conjugation negates the vertical displacement. The imaginary
coordinate of the product with the vertical increment is `t w₁`.
Thus `t(w₁ + 1) = 0` and cancellation gives the claim.
-/

theorem vertical (z w : C) (t : Rat) (ht : 0 < t)
    (h : minus (conj (plus z (0,t))) (conj z) = times (0,t) w) : w.1 = -1 := by
  have e := congrArg Prod.snd h
  simp only [minus, plus, conj, times] at e
  have p : t * (w.1 + 1) = 0 := by grind
  rw [Rat.mul_eq_zero] at p
  grind

/-!
Workshop. Prove that no complex number is a derivative of conjugation at `z`.

Hint. Use tolerance one and take both increments of size half the radius.

Solution. A derivative would give a positive radius within which every
slope differs from the derivative by less than one in each coordinate.
The horizontal slope has real part one, so the derivative would have
positive real part. The vertical slope has real part negative one, so
the same derivative would have negative real part. This is impossible.
-/

theorem conjugationNowhere (z d : C) : ¬Derivative conj z d := by
  rintro ⟨q, _, fac, lim⟩
  obtain ⟨δ, pos, near⟩ := lim 1 (by decide)
  let t := δ / 2
  have two : (0 : Rat) < 2 := by decide
  have ht : 0 < t := (Rat.lt_div_iff two).mpr (by grind)
  have st : t < δ := (Rat.div_lt_iff two).mpr (by grind)
  have a := near (t,0) (by simp only [Small]; grind)
  have b := near (0,t) (by simp only [Small]; grind)
  have x := horizontal z _ t ht (fac (t,0))
  have y := vertical z _ t ht (fac (0,t))
  simp only [Small, minus] at a b
  rw [x] at a
  rw [y] at b
  grind

/-!
## 6. A primitive on polygonal contours

Scope. We use the midpoint formula for the linear integrand `2z` on
each directed segment. The integral is defined by this exact finite rule.
We prove path independence for that rule.

On an edge from `z` to `w`, twice the midpoint is `z + w` and the
displacement is `w − z`. Multiply them to obtain the edge contribution.
A contour records a starting point and the subsequent vertices in order.
-/

def edge (z w : C) := times (plus z w) (minus w z)

def contour (z : C) : List C → C
  | [] => (0,0)
  | w :: ws => plus (edge z w) (contour w ws)

def endpoint (z : C) : List C → C
  | [] => z
  | w :: ws => endpoint w ws

/-!
Lemma. The edge contribution equals the difference of the endpoint squares.

Proof. Expand the product of the sum and the difference. The two mixed
products cancel because multiplication commutes. The remaining terms
give the final square minus the initial square.
-/

theorem edgePrimitive (z w : C) :
    edge z w = minus (times w w) (times z z) := by
  apply Prod.ext <;> simp only [edge, times, plus, minus] <;> grind

/-!
Theorem. The integral over a polygonal contour equals the square of its
endpoint minus the square of its starting point.

Proof. An empty contour has equal endpoints and integral zero. For a
nonempty contour, apply the edge formula to the first step and the
induction hypothesis to the remaining steps. The first intermediate
square occurs once with each sign, leaving only the two outer squares.
-/

theorem primitive (z : C) (ws : List C) :
    contour z ws = minus (times (endpoint z ws) (endpoint z ws)) (times z z) := by
  induction ws generalizing z with
  | nil =>
    apply Prod.ext <;> simp only [endpoint, contour, minus] <;> grind
  | cons w ws ih =>
    rw [contour, edgePrimitive, ih, endpoint]
    apply Prod.ext <;> simp only [plus, minus] <;> grind

/-!
Exercise. Evaluate the integral on a closed contour that may cross itself.

Hint. The primitive formula only mentions the two endpoints.

Solution. Replace the final point by the initial one. Subtracting the
same square in both coordinates gives the zero vector, irrespective
of crossings.
-/

theorem closedIntegral (z : C) (ws : List C) (h : endpoint z ws = z) :
    contour z ws = (0,0) := by
  rw [primitive, h]
  apply Prod.ext <;> simp only [minus] <;> grind

/-!
## 7. A residue obstructs integration

Scope. Laurent coefficients here are rational and indexed by all integers.
The computations are formal and make no convergence assumption. The
residue is the coefficient of exponent `−1`.

The derivative sends a monomial of exponent `n` to one of exponent
`n − 1` multiplied by `n`. To find the output at index `k` we must
therefore read the input at index `k + 1`. The symbol `↑` converts an
integer to a rational number.
-/

abbrev Series := Int → Rat
def residue (a : Series) := a (-1)
def derive (a : Series) (k : Int) : Rat := ((k + 1 : Int) : Rat) * a (k + 1)

def integrate (a : Series) (n : Int) : Rat := a (n - 1) / (n : Rat)

/-!
Lemma. Every formal derivative has residue zero.

Proof. At index negative one the input index is zero. Its multiplier
is zero, so the constant coefficient of the input makes no contribution.
-/

theorem zeroResidue (a : Series) : residue (derive a) = 0 := by
  unfold residue derive
  rw [show (-1 : Int) + 1 = 0 by decide, Rat.intCast_zero]
  grind

/-!
Theorem. A coefficient sequence has a formal primitive if and only if
its residue is zero.

Proof. Necessity follows from the lemma. For sufficiency assign coefficient
`a(n−1)/n` to every nonzero index `n` of the primitive, choosing zero at
index zero by Lean's division convention. At an output index other than
negative one, differentiation multiplies by exactly the canceled denominator.
At negative one both the derivative and the prescribed coefficient vanish.
-/

theorem primitiveCriterion (a : Series) :
    (∃ b, derive b = a) ↔ residue a = 0 := by
  constructor
  · rintro ⟨b, rfl⟩
    exact zeroResidue b
  · intro h
    refine ⟨integrate a, ?_⟩
    funext k
    by_cases hk : k = -1
    · subst k
      exact (zeroResidue (integrate a)).trans h.symm
    · have hcast : ((k + 1 : Int) : Rat) ≠ 0 := by
        intro he
        have hn := congrArg Rat.num he
        change k + 1 = 0 at hn
        omega
      unfold derive integrate
      rw [show k + 1 - 1 = k by omega, Rat.mul_comm, Rat.div_mul_cancel hcast]

/-!
Exercise. Does the single term `z⁻¹` have a formal Laurent primitive?

Hint. Identify the only nonzero coefficient.

Solution. Its coefficient at negative one is one, so the derivative
criterion forbids a primitive within these coefficient sequences.
-/

theorem simplePole :
    ¬∃ b, derive b = (fun k => if k = -1 then 1 else 0) := by
  rw [primitiveCriterion]
  simp only [residue, ite_true]
  decide

/-!
## 8. Four samples of a Fourier transform

Scope. This is the unnormalized discrete Fourier transform of four real
rational samples `a,b,c,d`. The output is complex. No limiting integral
is involved.

At frequency `k` multiply successive samples by successive powers of
`(−i)ᵏ` and add. At zero this gives the sum, at two the alternating sum.
At one the weights are `1,−i,−1,i`. At three they are `1,i,−1,−i`.
We store the real outputs as scalars.
-/

def dc (a b c d : Rat) := a + b + c + d
def first (a b c d : Rat) : C := (a - c, d - b)
def alternating (a b c d : Rat) := a - b + c - d
def third (a b c d : Rat) : C := (a - c, b - d)

/-!
Lemma. The third frequency is the conjugate of the first.

Proof. The horizontal coordinates are both `a − c`. The other coordinates
are `b − d` and `d − b`, so changing the sign interchanges them.
-/

theorem frequencyPair (a b c d : Rat) :
    third a b c d = conj (first a b c d) := by
  apply Prod.ext <;> simp only [first, third, conj] <;> grind

/-!
Theorem. The total squared length of the four frequency outputs equals
four times the sum of the sample squares.

Proof. The squares of the two real outputs add to twice the sum of
`(a+c)²` and `(b+d)²`. The conjugate pair contributes twice the sum
of `(a−c)²` and `(b−d)²`. Adding the two groups cancels the crossed
terms, leaving four copies of each sample square.
-/

theorem parsevalFour (a b c d : Rat) :
    dc a b c d * dc a b c d + normSq (first a b c d) +
      alternating a b c d * alternating a b c d + normSq (third a b c d) =
      4 * (a*a + b*b + c*c + d*d) := by
  simp only [dc, first, alternating, third, normSq]
  grind

/-!
Workshop. Move the last sample to the front, rotating the remaining
samples one place to the right. What happens to the first frequency?

Hint. Compare the old and new real coordinates before multiplying.

Solution. The new first frequency is `(d−b,c−a)`. Its first coordinate
is the old second coordinate and its second is the negative of the old
first. This is multiplication by `−i`.
-/

theorem shiftFour (a b c d : Rat) :
    first d a b c = times (0,-1) (first a b c d) := by
  apply Prod.ext <;> simp only [first, times] <;> grind

/-!
## 9. Fractional linear maps

Scope. We work with real rational coefficients and homogeneous coordinates.
A numerator and denominator are kept separate so that the pole can be
identified explicitly.

The expression `(az+b)/(cz+d)` has numerator `N(z)` and denominator `D(z)`.
Two values agree by cross multiplication when `N(z)D(w) = N(w)D(z)`.
The determinant `ad − bc` controls whether this can happen for distinct
inputs.
-/

def row (a b : Rat) (z : C) : C := (a * z.1 + b, a * z.2)
def scale (s : Rat) (z : C) : C := (s * z.1, s * z.2)

/-!
Lemma. The difference of the two cross products equals the determinant
times the difference of the inputs.

Proof. On expansion the two quadratic terms agree by commutativity, and
the two constant products agree as well. The remaining linear terms
collect into `ad(z−w) − bc(z−w)`.
-/

theorem crossDifference (a b c d : Rat) (z w : C) :
    minus (times (row a b z) (row c d w)) (times (row a b w) (row c d z)) =
      scale (a*d - b*c) (minus z w) := by
  apply Prod.ext <;> simp only [minus, times, row, scale] <;> grind

/-!
Theorem. With nonzero determinant, equality of cross products forces
the inputs to coincide.

Proof. The difference lemma gives a zero vector after scaling the input
difference by the determinant. Each coordinate product vanishes. The
common scalar is nonzero, so each coordinate difference vanishes as well.
-/

theorem fractionalInjective (a b c d : Rat) (hd : a*d - b*c ≠ 0) (z w : C)
    (h : times (row a b z) (row c d w) = times (row a b w) (row c d z)) :
    z = w := by
  have e := crossDifference a b c d z w
  rw [h] at e
  have zx : (a*d - b*c) * (z.1 - w.1) = 0 := by
    have ex := congrArg Prod.fst e
    simp only [minus, scale] at ex
    grind
  have zy : (a*d - b*c) * (z.2 - w.2) = 0 := by
    have ey := congrArg Prod.snd e
    simp only [minus, scale] at ey
    grind
  rw [Rat.mul_eq_zero] at zx zy
  apply Prod.ext <;> grind

/-!
Exercise. Show that a nonzero first coefficient in the denominator
forces every finite pole to lie on the real axis.

Hint. Read the imaginary coordinate of the vanishing denominator.

Solution. The imaginary coordinate is `c` times the imaginary part of
the input. Since `c` is nonzero, that imaginary part must vanish.
-/

theorem realPole (c d : Rat) (hc : c ≠ 0) (z : C) (h : row c d z = (0,0)) :
    z.2 = 0 := by
  have e : c * z.2 = 0 := congrArg Prod.snd h
  exact (Rat.mul_eq_zero.mp e).resolve_left hc

/-!
## 10. From the upper half-plane to the disc

Scope. We describe the Cayley transform by the equation `(z+i)w = z−i`.
The disc criterion below is for pairs satisfying this equation with a
positive squared denominator.

The open unit disc consists of points with squared length below one.
The upper half-plane consists of points with positive imaginary coordinate.
Compare the squared distances to `i` and `−i` before attempting division.
-/

def cayley (z w : C) : Prop :=
  times (plus z (0,1)) w = minus z (0,1)

/-!
Lemma. The squared distance to `−i` minus the squared distance to `i`
equals four times the imaginary coordinate.

Proof. The two horizontal squares cancel. In the vertical contribution
`(y+1)² − (y−1)²` the squares and constants also cancel, while the
two linear contributions add.
-/

theorem distanceGap (z : C) :
    normSq (plus z (0,1)) - normSq (minus z (0,1)) = 4 * z.2 := by
  simp only [normSq, plus, minus]
  grind

/-!
Theorem. For a Cayley pair with positive squared denominator, the output
lies in the open unit disc exactly when the input lies in the upper
half-plane.

Proof. Multiplicativity rewrites the numerator square as the denominator
square times `N(w)`. Multiply `N(w) < 1` by the positive denominator
square. The resulting comparison says that the squared distance gap is
positive, equivalent by the lemma to positivity of the imaginary part.
The same steps reverse because the multiplier is positive.
-/

theorem discTest (z w : C) (hw : cayley z w) (hp : 0 < normSq (plus z (0,1))) :
    normSq w < 1 ↔ 0 < z.2 := by
  have e := congrArg normSq hw
  rw [productNorm] at e
  have gap := distanceGap z
  constructor
  · intro h
    have result := Rat.mul_lt_mul_of_pos_left h hp
    grind
  · intro h
    by_cases small : normSq w < 1
    · exact small
    · have ge : 1 ≤ normSq w := by grind
      have result := Rat.mul_le_mul_of_nonneg_left ge
        (by grind : 0 ≤ normSq (plus z (0,1)))
      grind

/-!
Exercise. Find the input whose Cayley output is zero.

Hint. Evaluate the defining equation with a zero right factor.

Solution. The product vanishes, so both coordinates of `z−i` must be zero.
This forces `z = i`. At that input the numerator vanishes, confirming
that zero satisfies the equation.
-/

theorem cayleyCenter (z : C) : cayley z (0,0) ↔ z = (0,1) := by
  simp only [cayley, times, plus, minus, Prod.mk.injEq]
  constructor
  · intro h
    apply Prod.ext <;> simp only <;> grind
  · intro h
    subst z
    constructor <;> grind

/-!
## 11. Periods and translations

Scope. A period is a translation that fixes every value of a function on
the Gaussian rational plane. The target type is arbitrary. No regularity
of the function is needed.

The simplest periodicity calculation asks which new translations can be
assembled from two known periods. We start with the entire plane so each
translated point is in the domain.
-/

def Period {T : Type} (f : C → T) (p : C) : Prop :=
  ∀ z, f (plus z p) = f z

/-!
Lemma. Reversing a period gives a period.

Proof. Apply the original period law at `z−p`. Adding `p` there gives `z`.
Thus the value at `z−p` agrees with the value at `z`, as required.
-/

theorem oppositePeriod {T : Type} (f : C → T) (p : C) (hp : Period f p) :
    Period f (minus (0,0) p) := by
  intro z
  have back : plus (plus z (minus (0,0) p)) p = z := by
    apply Prod.ext <;> simp only [plus, minus] <;> grind
  have e := hp (plus z (minus (0,0) p))
  rw [back] at e
  exact e.symm

/-!
Theorem. The difference of two periods is a period.

Proof. Translate by the first period and then by the opposite of the
second. The opposite is a period by the lemma, so the second translation
preserves the value. The first translation also preserves it, and together
they add precisely the difference.
-/

theorem differencePeriod {T : Type} (f : C → T) (p q : C)
    (hp : Period f p) (hq : Period f q) : Period f (minus p q) := by
  intro z
  have e : plus z (minus p q) = plus (plus z p) (minus (0,0) q) := by
    apply Prod.ext <;> simp only [plus, minus] <;> grind
  rw [e, oppositePeriod f q hq, hp]

/-!
Workshop. Suppose every translation is a period. Prove that the function
is constant, with value equal to its value at the origin.

Hint. Fix the starting point and vary the translation.

Solution. Start at the origin and use the desired argument itself as
the period. Translating from the origin reaches exactly that argument,
and periodicity preserves the value.
-/

theorem allPeriods {T : Type} (f : C → T) (h : ∀ p, Period f p) (z : C) :
    f z = f (0,0) := by
  have e := h z (0,0)
  rw [show plus (0,0) z = z by apply Prod.ext <;> simp only [plus] <;> grind] at e
  exact e

/-!
## 12. Dividing by a complex number

Scope. We construct a reciprocal explicitly for every input of positive
squared length. The estimates will apply on the smaller disc
`2 N(z) ≤ 1`, where the geometric series has a uniform decay bound.

For `w` of positive squared length, the product of `w` with its conjugate
is `N(w)`. Divide both coordinates of the conjugate by this scalar to
produce a candidate reciprocal.
-/

def reciprocal (w : C) := scale (1 / normSq w) (conj w)

/-!
Lemma. Squared length is nonnegative.

Proof. Each coordinate square is nonnegative. For a negative coordinate
this follows by negating both factors, which preserves the product.
The sum of the two squares is therefore nonnegative.
-/

theorem lengthNonnegative (z : C) : 0 ≤ normSq z := by
  have sq : ∀ t : Rat, 0 ≤ t*t := by
    intro t
    by_cases h : 0 ≤ t
    · exact Rat.mul_nonneg h h
    · have p : 0 ≤ -t := by grind
      have q := Rat.mul_nonneg p p
      grind
  have a := sq z.1
  have b := sq z.2
  unfold normSq
  grind

/-!
Theorem. Multiplying an input of positive squared length by its
reciprocal gives the horizontal unit.

Proof. Factor the scalar out of the product with the scaled conjugate.
The conjugate product has imaginary coordinate zero and real coordinate
`N(w)`. Multiplying by `1/N(w)` changes that coordinate to one since
the denominator is positive.
-/

theorem reciprocalLaw (w : C) (h : 0 < normSq w) :
    times w (reciprocal w) = (1,0) := by
  have factor : times w (reciprocal w) =
      scale (1 / normSq w) (times w (conj w)) := by
    apply Prod.ext <;> simp only [reciprocal, times, scale] <;> grind
  rw [factor, conjugateProduct]
  apply Prod.ext
  · exact Rat.div_mul_cancel (by grind : normSq w ≠ 0)
  · simp only [scale]
    grind

/-!
Exercise. Prove that `1−z` has positive squared length when `2 N(z) ≤ 1`.

Hint. If two nonnegative squares add to zero, each vanishes.

Solution. A zero squared length would force both coordinates of `1−z`
to vanish. Then `z` is the horizontal unit with squared length one,
contradicting the bound. Nonnegativity excludes negative values as well.
-/

theorem denominatorPositive (z : C) (h : 2 * normSq z ≤ 1) :
    0 < normSq (minus (1,0) z) := by
  have x := lengthNonnegative (1-z.1,0)
  have y := lengthNonnegative (0,z.2)
  simp only [normSq, minus] at *
  by_cases p : 0 < (1-z.1)*(1-z.1) + (0-z.2)*(0-z.2)
  · exact p
  · have a : (1-z.1)*(1-z.1) = 0 := by grind
    have b : z.2*z.2 = 0 := by grind
    rw [Rat.mul_eq_zero] at a b
    grind

/-!
## 13. Uniform decay of powers

Scope. Convergence is measured by squared length. Uniform decay means
that a single exponent threshold works for all points of the chosen
disc. We derive a rational bound without using logarithms.

Write `power z n` for the product of `n` copies of `z`, with the empty
product equal to the horizontal unit. At each step the squared length
is multiplied by at most one half.
-/

def power (z : C) : Nat → C
  | 0 => (1,0)
  | n+1 => times z (power z n)

/-!
Lemma. On `2 N(z) ≤ 1`, the squared length of the next power is at most
half the squared length of the present power.

Proof. Multiply the disc inequality by the nonnegative squared length
of the current power. Multiplicativity of squared length identifies the
product on the left with twice the next squared length.
-/

theorem decayStep (z : C) (h : 2 * normSq z ≤ 1) (n : Nat) :
    2 * normSq (power z (n+1)) ≤ normSq (power z n) := by
  rw [power, productNorm]
  have e := Rat.mul_le_mul_of_nonneg_right h (lengthNonnegative (power z n))
  grind

/-!
Theorem. The squared length of `zⁿ` multiplied by `n+1` is at most one
throughout this disc.

Proof. At exponent zero the product equals one. At the next step
`n+2 ≤ 2(n+1)`. Multiply this by the nonnegative next squared length.
The decay lemma cancels the factor two, leaving the previous bound
from the induction hypothesis.
-/

theorem powerBound (z : C) (h : 2 * normSq z ≤ 1) (n : Nat) :
    ((n : Rat) + 1) * normSq (power z n) ≤ 1 := by
  induction n with
  | zero =>
    change ((0 : Rat) + 1) * normSq (1,0) ≤ 1
    unfold normSq
    grind
  | succ n ih =>
    rw [Rat.natCast_add]
    change ((n : Rat) + 1 + 1) * normSq (power z (n+1)) ≤ 1
    have hn : 0 ≤ (n : Rat) := Rat.natCast_nonneg
    have step := Rat.mul_le_mul_of_nonneg_left (decayStep z h n)
      (by grind : 0 ≤ (n : Rat) + 1)
    have cmp := Rat.mul_le_mul_of_nonneg_right
      (by grind : (n : Rat) + 1 + 1 ≤ 2 * ((n : Rat) + 1))
      (lengthNonnegative (power z (n+1)))
    grind

/-!
Workshop. Given a positive tolerance, find a common exponent threshold
above which every such squared length is strictly smaller.

Hint. Choose the threshold above the reciprocal of the tolerance.

Solution. Take one plus the floor of the reciprocal, converting to a
natural number. For each exponent at least this large, multiplying the
tolerance by `n+1` exceeds one. A squared length at least the tolerance
would then contradict the theorem.
-/

theorem uniformDecay (ε : Rat) (he : 0 < ε) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ z, 2 * normSq z ≤ 1 →
      normSq (power z n) < ε := by
  let k := (1 / ε).floor + 1
  have above : 1 / ε < (k : Rat) := Rat.lt_floor_add_one _
  refine ⟨k.toNat, ?_⟩
  intro n hn z hz
  have c : (k : Rat) ≤ (n : Rat) := by
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]
    omega
  have big : 1 < ((n : Rat) + 1) * ε := (Rat.div_lt_iff he).mp (by grind)
  have small := powerBound z hz n
  have hn0 : 0 ≤ (n : Rat) := Rat.natCast_nonneg
  by_cases lt : normSq (power z n) < ε
  · exact lt
  · have e := Rat.mul_le_mul_of_nonneg_left
      (by grind : ε ≤ normSq (power z n)) (by grind : 0 ≤ (n : Rat) + 1)
    grind

/-!
## 14. Summing a complex geometric series

Scope. We establish convergence to an explicit Gaussian rational value
at each point of the disc `2 N(z) ≤ 1`. The convergence test uses every
positive rational tolerance on the squared error.

The partial sum with `n` terms starts with exponent zero and stops just
before exponent `n`. Its error is controlled by the first omitted power.
-/

def geometric (z : C) : Nat → C
  | 0 => (0,0)
  | n+1 => plus (geometric z n) (power z n)

/-!
Lemma. Multiplying the partial sum by `1−z` gives `1−zⁿ`.

Proof. Both sides are zero for an empty sum. Adding the term `zⁿ` to
the sum adds `zⁿ−zⁿ⁺¹` to the product. The positive power cancels the
negative term in the induction hypothesis, giving the new identity.
-/

theorem geometricIdentity (z : C) (n : Nat) :
    times (minus (1,0) z) (geometric z n) = minus (1,0) (power z n) := by
  induction n with
  | zero =>
    apply Prod.ext <;> simp only [geometric, power, times, minus] <;> grind
  | succ n ih =>
    rw [geometric, power]
    simp only [times, minus, Prod.mk.injEq] at ih
    apply Prod.ext <;> simp only [times, minus, plus] <;> grind

/-!
Theorem. The squared error between the reciprocal of `1−z` and the
partial sum, multiplied by `N(1−z)`, equals `N(zⁿ)` on the disc.

Proof. Distribute `1−z` over the difference. Its product with the
reciprocal is one by positivity of the denominator. The product with
the sum is `1−zⁿ`, leaving `zⁿ`. Take squared lengths and use their
multiplicativity.
-/

theorem geometricError (z : C) (hz : 2 * normSq z ≤ 1) (n : Nat) :
    normSq (minus (1,0) z) *
      normSq (minus (reciprocal (minus (1,0) z)) (geometric z n)) =
      normSq (power z n) := by
  have dist : ∀ u v w, times u (minus v w) = minus (times u v) (times u w) := by
    intro u v w
    apply Prod.ext <;> simp only [times, minus] <;> grind
  rw [← productNorm, dist, reciprocalLaw _ (denominatorPositive z hz),
    geometricIdentity]
  congr 1
  apply Prod.ext <;> simp only [minus] <;> grind

/-!
Exercise. Prove that the partial sums converge to the reciprocal of `1−z`
on this disc.

Hint. Apply uniform decay with a tolerance scaled by the squared
denominator.

Solution. Multiply the desired tolerance by the positive squared
denominator. All sufficiently late powers have squared length below
that product. The error identity then shows that the squared error is
below the original tolerance, since multiplication by a positive
quantity preserves strict order.
-/

theorem geometricLimit (z : C) (hz : 2 * normSq z ≤ 1) :
    ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      normSq (minus (reciprocal (minus (1,0) z)) (geometric z n)) < ε := by
  intro ε he
  have pos := denominatorPositive z hz
  obtain ⟨N, bound⟩ := uniformDecay _ (Rat.mul_pos pos he)
  refine ⟨N, ?_⟩
  intro n hn
  have h := bound n hn z hz
  rw [← geometricError z hz n] at h
  by_cases lt : normSq (minus (reciprocal (minus (1,0) z)) (geometric z n)) < ε
  · exact lt
  · have ge : ε ≤ normSq (minus (reciprocal (minus (1,0) z))
        (geometric z n)) := by grind
    have c := Rat.mul_le_mul_of_nonneg_left ge (Rat.le_of_lt pos)
    grind

end MathBooks.ComplexPlane
