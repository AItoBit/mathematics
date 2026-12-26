import Std

namespace MathBooks.NumericalLinearAlgebra

/-!
# Numerical Linear Algebra

A computed vector is a proposal. How can we check it? We will turn geometric
pictures into identities, and identities into tests of accuracy. All scalars
are rational. We work with pairs so every matrix operation can be followed by
hand. Products of scalars denote ordinary multiplication.

For a geometric route, read lessons 1 through 6 in order. For error analysis,
start with lesson 1, then read 7 through 9. Lessons 10 and 11 connect eigenvalues
to iteration. Lessons 12 through 15 bound iterative errors and develop line
searches. In each workshop, try to predict the answer before calculating.
-/

/-!
## 1. Measuring alignment

A vector is an ordered pair. Its dot product with a second vector multiplies
matching coordinates and adds the products. Write {lit}`energy u` for its dot product
with itself, the squared length. The signed area {lit}`area u v` is the determinant
of the matrix whose columns are u and v.

Scope. Squared lengths let us compare distances without extracting a square root.
-/

abbrev Vec := Rat × Rat

def dot (u v : Vec) : Rat := u.1 * v.1 + u.2 * v.2
def energy (u : Vec) : Rat := dot u u
def area (u v : Vec) : Rat := u.1 * v.2 - u.2 * v.1

/-!
Lemma. Every rational square is nonnegative.

Proof. If the number is nonnegative, multiply two nonnegative factors.
Otherwise negate both factors. Their signs change and the product stays the same.
-/

theorem squareNonneg (x : Rat) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hn : 0 ≤ -x := by grind
    have := Rat.mul_nonneg hn hn
    grind

/-!
Theorem. The product of two energies is the sum of the squared dot product
and the squared area.

Proof. On expanding the two squares, the mixed term appears once with each
sign. The four surviving terms pair each squared coordinate of u with each
squared coordinate of v. Factoring gives the product.
-/

theorem areaIdentity (u v : Vec) :
    dot u v * dot u v + area u v * area u v = energy u * energy v := by
  simp only [energy, dot, area]
  grind

/-!
Exercise. Prove the squared Cauchy inequality and identify the equality case.

Hint. Keep the discarded term in the calculation.

Solution. The missing term is a square, so the dot product squared cannot
exceed the energy product. Equality means the area has square zero. A product
of rationals can vanish only if a factor vanishes, and both factors are the area.
Conversely a zero area removes the gap.
-/

theorem cauchyWithEquality (u v : Vec) :
    dot u v * dot u v ≤ energy u * energy v ∧
    (dot u v * dot u v = energy u * energy v ↔ area u v = 0) := by
  have := areaIdentity u v
  have := squareNonneg (area u v)
  have hz := Rat.mul_eq_zero (a := area u v) (b := area u v)
  grind

/-!
## 2. Changing orthonormal coordinates

For a unit vector u, rotate the coordinate axes so the first axis points along u.
The second points along {lit}`(-u₂, u₁)`. The coordinates of v in this frame are
its dot product with u and the signed area of u and v. To return to the original
frame, combine the two axes with these coordinates.

Scope. The frame is supplied. Normalizing an arbitrary rational vector may
require an irrational number.
-/

def coords (u v : Vec) : Vec := (dot u v, area u v)
def rotate (u z : Vec) : Vec :=
  (u.1 * z.1 - u.2 * z.2, u.2 * z.1 + u.1 * z.2)

/-!
Lemma. A unit frame preserves energy when we take coordinates.

Proof. The new energy sums the squares of the dot product and area. Lesson 1
identifies this sum as the original energy times the frame energy, which is one.
-/

theorem coordsEnergy (u v : Vec) (hu : energy u = 1) :
    energy (coords u v) = energy v := by
  change dot u v * dot u v + area u v * area u v = _
  rw [areaIdentity, hu]
  grind

/-!
Theorem. Rotation and coordinate extraction undo one another in both orders.

Proof. In either composition, the off-diagonal terms cancel. The coefficient on
each original coordinate is the sum of the two squared entries of u, hence one.
-/

theorem inverseFrames (u v : Vec) (hu : energy u = 1) :
    rotate u (coords u v) = v ∧ coords u (rotate u v) = v := by
  constructor <;> apply Prod.ext <;>
    simp only [energy, rotate, coords, dot, area] at * <;> grind

/-!
Example. A rotation with first column {lit}`(3/5, 4/5)` turns {lit}`(5, 0)` into {lit}`(3, 4)`.

Proof. Five times the first column gives the claimed image. Its coefficients
have squared sum {lit}`(9 + 16)/25 = 1`.
-/

theorem threeFourFive :
    energy (3/5, 4/5) = 1 ∧ rotate (3/5, 4/5) (5, 0) = (3, 4) := by
  simp only [energy, dot, rotate, Prod.mk.injEq]
  grind

/-!
Workshop. Recover a vector from the knowledge that its second coordinate in
a unit frame is zero.

Hint. Use reconstruction before expanding the coordinates.

Solution. Insert zero into the second slot of the rotated pair. Only the first
axis contributes, with coefficient equal to the original dot product.
-/

theorem onAxis (u v : Vec) (hu : energy u = 1) (hz : area u v = 0) :
    v = (dot u v * u.1, dot u v * u.2) := by
  have h := (inverseFrames u v hu).1.symm
  unfold coords at h
  rw [hz] at h
  refine h.trans ?_
  apply Prod.ext <;> simp only [rotate] <;> grind

/-!
## 3. Least squares on a line

Fit a data vector b by a scalar multiple of a unit vector u. A residual is the
observed vector minus the fit. Least squares chooses the coefficient with the
smallest residual energy. Orthogonal vectors have dot product zero.

Scope. We solve a one-column least-squares problem for every unit column and
every data pair. The coefficient can have either sign.
-/

def residual (u b : Vec) (t : Rat) : Vec := (b.1 - t*u.1, b.2 - t*u.2)

/-!
Lemma. Choosing the coefficient {lit}`dot u b` makes the residual orthogonal to u.

Proof. Distribute the dot product over the subtraction. The fitted term
contributes the coefficient times the energy of u. This cancels the data term.
-/

theorem normalEquation (u b : Vec) (hu : energy u = 1) :
    dot u (residual u b (dot u b)) = 0 := by
  simp only [energy, dot, residual] at *
  grind

/-!
Theorem. Changing the fitted coefficient from {lit}`dot u b` to t increases the
residual energy by exactly {lit}`(t - dot u b)²`.

Proof. Expanding the residual gives the data energy minus twice t times the
dot product plus t squared. Subtract the same expression at the fitted
coefficient. The data terms cancel and the difference is a perfect square.
-/

theorem fitGap (u b : Vec) (hu : energy u = 1) (t : Rat) :
    energy (residual u b t) = energy (residual u b (dot u b)) +
      (t - dot u b) * (t - dot u b) := by
  simp only [energy, dot, residual] at *
  grind

/-!
Example. Project {lit}`(5, 0)` onto the line through {lit}`(3/5, 4/5)`.

Proof. The unit direction has dot product three with the data. Multiplying
the direction by three gives the fit {lit}`(9/5, 12/5)`. Subtracting from the
data leaves {lit}`(16/5, -12/5)`, whose dot product with the direction is zero.
-/

theorem pictureFit :
    let u : Vec := (3/5, 4/5)
    let b : Vec := (5, 0)
    dot u b = 3 ∧ (3*u.1, 3*u.2) = (9/5, 12/5) ∧
    residual u b 3 = (16/5, -12/5) ∧ dot u (residual u b 3) = 0 := by
  simp only [dot, residual, Prod.mk.injEq]
  grind

/-!
Exercise. Show that the fitted coefficient is the unique minimizer.

Hint. Assume that a competitor does at least as well.

Solution. The gap formula bounds the squared displacement above by zero.
Nonnegativity forces it to vanish, so the displacement is zero. In the reverse
direction, equal coefficients give equal residuals.
-/

theorem uniqueFit (u b : Vec) (hu : energy u = 1) (t : Rat) :
    energy (residual u b t) ≤ energy (residual u b (dot u b)) ↔ t = dot u b := by
  rw [fitGap u b hu t]
  have := squareNonneg (t - dot u b)
  have hz := Rat.mul_eq_zero (a := t - dot u b) (b := t - dot u b)
  grind

/-!
## 4. Householder reflection

A mirror with unit normal u reverses the component along u. Subtracting that
component once reaches the mirror. Subtracting it twice produces the reflection.

Scope. We prove exact arithmetic properties of a reflector. Selecting a normal
in floating point introduces an additional numerical choice.
-/

def mirror (u v : Vec) : Vec := residual u v (2 * dot u v)

/-!
Lemma. Reflection reverses the signed normal component.

Proof. The subtraction contributes twice the old component times the unit
energy. Removing twice a quantity leaves its negative.
-/

theorem flipNormal (u v : Vec) (hu : energy u = 1) :
    dot u (mirror u v) = -dot u v := by
  simp only [energy, dot, mirror, residual] at *
  grind

/-!
Theorem. A reflection preserves energy.

Proof. In the gap formula, coefficients zero and twice the dot product have
equal squared displacements from the optimum. Their residuals therefore have
equal energy. At zero the residual is v itself.
-/

theorem mirrorEnergy (u v : Vec) (hu : energy u = 1) :
    energy (mirror u v) = energy v := by
  have h := fitGap u v hu 0
  have h0 : residual u v 0 = v := by
    apply Prod.ext <;> simp only [residual] <;> grind
  rw [h0] at h
  unfold mirror
  rw [fitGap u v hu]
  grind

/-!
Workshop. Find the inverse operation without solving a linear system.

Hint. Track the sign in the second reflection.

Solution. Apply the same reflection again. Its coefficient has reversed sign by
the first lemma, so the new subtraction restores exactly what was removed.
-/

theorem mirrorTwice (u v : Vec) (hu : energy u = 1) :
    mirror u (mirror u v) = v := by
  change residual u (mirror u v) (2 * dot u (mirror u v)) = v
  rw [flipNormal u v hu]
  apply Prod.ext <;> simp only [mirror, residual] <;> grind

/-!
## 5. A QR factorization

A two-column matrix with columns a and b sends coefficients {lit}`(x, y)` to
{lit}`x a + y b`. In QR, the factor Q rotates a coordinate frame. R is upper
triangular, meaning its first column has second entry zero.

Scope. The first input column is already a unit vector. The second may be
dependent, so the second diagonal entry is allowed to vanish.
-/

def columns (a b z : Vec) : Vec :=
  (a.1*z.1 + b.1*z.2, a.2*z.1 + b.2*z.2)

def upper (a b z : Vec) : Vec := (z.1 + dot a b * z.2, area a b * z.2)

/-!
Lemma. Expressing the matrix output in the frame of a gives the triangular
map with diagonal entries one and {lit}`area a b`.

Proof. The a component of the output is x times one plus y times the dot
product. For the other component, the area of a with itself is zero. Only
the contribution of the second column remains.
-/

theorem triangularize (a b z : Vec) (ha : energy a = 1) :
    coords a (columns a b z) = upper a b z := by
  apply Prod.ext <;> simp only [energy, coords, columns, upper, dot, area] at * <;>
    grind

/-!
Theorem. The product QR reproduces the original action on every input.

Proof. Replace R by the coordinate extraction just proved. Rotating those
coordinates back into place recovers the output of the original matrix.
-/

theorem qrAction (a b z : Vec) (ha : energy a = 1) :
    rotate a (upper a b z) = columns a b z := by
  rw [← triangularize a b z ha]
  exact (inverseFrames a _ ha).1

/-!
Exercise. Produce a nonzero null vector when the second pivot vanishes.

Hint. Set the second coefficient to one and cancel the first row.

Solution. Take the first coefficient to be the negative dot product. The
first row then vanishes by construction, while the second row multiplies
one by zero. Rotating the zero vector leaves it zero.
-/

theorem zeroPivot (a b : Vec) (ha : energy a = 1) (hz : area a b = 0) :
    ∃ z : Vec, z.2 ≠ 0 ∧ columns a b z = (0, 0) := by
  refine ⟨(-dot a b, 1), by change (1 : Rat) ≠ 0; grind, ?_⟩
  rw [← qrAction a b _ ha]
  simp only [upper, hz, rotate, Prod.mk.injEq]
  grind

/-!
## 6. Singular directions and gain

A singular value decomposition expresses a map by an orthonormal change of
input coordinates, a diagonal scaling, and an orthonormal change of output
coordinates. The diagonal entries are the singular values when nonnegative.
We measure gain by comparing output energy to input energy.

Scope. We certify a supplied decomposition and find its sharp upper bound.
Both changes of coordinates are given by unit frames.
-/

def scaleAxes (s t : Rat) (z : Vec) : Vec := (s*z.1, t*z.2)

def factored (u v : Vec) (s t : Rat) (z : Vec) : Vec :=
  coords u (scaleAxes s t (coords v z))

/-!
Lemma. For a diagonal scaling by s and t, the shortfall from multiplying all
energy by {lit}`s²` is {lit}`(s² - t²) z₂²`.

Proof. The first coordinate contributes the same quantity to both energies.
Subtract the second-coordinate contributions and factor out its square.
-/

theorem gainGap (s t : Rat) (z : Vec) :
    s*s*energy z - energy (scaleAxes s t z) = (s*s - t*t) * (z.2*z.2) := by
  simp only [scaleAxes, energy, dot]
  grind

/-!
Theorem. If {lit}`t² ≤ s²`, the output energy never exceeds {lit}`s²` times the input
energy. The signs of the scales do not affect the bound.

Proof. In input coordinates, the shortfall is a product of two nonnegative
numbers. Both coordinate changes preserve energy, so the same bound holds
in the original frame.
-/

theorem gainBound (u v z : Vec) (s t : Rat) (hu : energy u = 1)
    (hv : energy v = 1) (hst : t*t ≤ s*s) :
    energy (factored u v s t z) ≤ s*s*energy z := by
  unfold factored
  rw [coordsEnergy u _ hu]
  have gap := gainGap s t (coords v z)
  rw [coordsEnergy v z hv] at gap
  have hn := Rat.mul_nonneg (show 0 ≤ s*s - t*t by grind)
    (squareNonneg (coords v z).2)
  grind

/-!
Workshop. Find an input of unit energy attaining this upper bound.

Hint. Eliminate the coordinate multiplied by the smaller scale.

Solution. The frame vector v has coordinates {lit}`(1, 0)` in its own frame.
Diagonal scaling gives {lit}`(s, 0)`. The last coordinate change preserves its
energy, so v attains the claimed value.
-/

theorem sharpGain (u v : Vec) (s t : Rat) (hu : energy u = 1)
    (hv : energy v = 1) : energy (factored u v s t v) = s*s := by
  have frame : coords v v = (1, 0) := by
    simp only [coords, area, Prod.mk.injEq, energy] at *
    grind
  unfold factored
  rw [frame, coordsEnergy u _ hu]
  simp only [energy, dot, scaleAxes]
  grind

/-!
## 7. A small residual can mislead

For a system {lit}`A x = b` and a computed answer y, the forward error is {lit}`y - x`.
The discrepancy {lit}`A y - b` measures how much the data would have to change to
make the answer exact. A nearly collapsed axis can hide a large forward error.

Scope. We measure absolute errors in squared length and perturb the right-hand
side only. The examples concern exact sensitivity to data.
-/

def difference (a b : Vec) : Vec := (a.1 - b.1, a.2 - b.2)

/-!
Lemma. For a matrix with columns a and b, the discrepancy equals the matrix
applied to the forward error whenever x solves the original system.

Proof. Replace the data by the image of x. Subtract the images coordinate by
coordinate, factoring each matrix entry out of the corresponding difference.
-/

theorem errorTransport (a b x y data : Vec) (hx : columns a b x = data) :
    difference (columns a b y) data = columns a b (difference y x) := by
  rw [← hx]
  apply Prod.ext <;> simp only [difference, columns] <;> grind

/-!
Theorem. For the diagonal map with entries one and d, where {lit}`d² ≤ 1`,
the squared discrepancy is at least {lit}`d²` times the forward error energy.

Proof. Call the forward error e. The output energy minus the proposed lower
bound is {lit}`(1 - d²) e₁²`. Both factors are nonnegative. This step explains why
recovering an error bound by division becomes costly as d approaches zero.
-/

theorem smallAxisBound (d : Rat) (e : Vec) (hd : d*d ≤ 1) :
    d*d*energy e ≤ energy (scaleAxes 1 d e) := by
  have hp := Rat.mul_nonneg (show 0 ≤ 1 - d*d by grind) (squareNonneg e.1)
  simp only [energy, dot, scaleAxes]
  grind

/-!
Exercise. Exhibit an error of energy one that attains the lower bound for
every d, including zero.

Hint. Put the entire error on the second axis.

Solution. The pair {lit}`(0, 1)` has energy one. It maps to {lit}`(0, d)`, of energy
{lit}`d²`. At zero the entire nonzero error becomes invisible.
-/

theorem hiddenError (d : Rat) :
    energy (0, 1) = 1 ∧ energy (scaleAxes 1 d (0, 1)) = d*d := by
  simp only [energy, dot, scaleAxes]
  grind

/-!
## 8. Two rounding steps

Represent a computed scalar by its exact value times {lit}`1 + e`, where e is a
relative error. Let a nonnegative tolerance u bound each error between
{lit}`-u` and u. When two operations multiply such factors, how large can the
combined error be?

Scope. This is a conditional multiplicative model. It does not specify a
machine format, exceptional values, or a particular rounding rule.
-/

def combined (e f : Rat) : Rat := (1 + e) * (1 + f) - 1

/-!
Lemma. For two inputs between {lit}`-u` and u their product lies between {lit}`-u²` and
{lit}`u²`.

Proof. The products {lit}`(u-e)(u+f)` and {lit}`(u+e)(u-f)` are nonnegative. Adding
them gives twice the upper gap. Pairing like signs instead gives twice the
lower gap. Both gaps must therefore be nonnegative.
-/

theorem productInterval (u e f : Rat) (he : -u ≤ e) (he' : e ≤ u)
    (hf : -u ≤ f) (hf' : f ≤ u) : -(u*u) ≤ e*f ∧ e*f ≤ u*u := by
  have ep : 0 ≤ u + e := by grind
  have em : 0 ≤ u - e := by grind
  have fp : 0 ≤ u + f := by grind
  have fm : 0 ≤ u - f := by grind
  have := Rat.mul_nonneg em fp
  have := Rat.mul_nonneg ep fm
  have := Rat.mul_nonneg ep fp
  have := Rat.mul_nonneg em fm
  grind

/-!
Theorem. The magnitude of the combined error is at most {lit}`2u + u²`.

Proof. Expanding leaves e plus f plus their product. Bound each linear
term by u in either direction and use the product interval for the last term.
-/

theorem twoStepError (u e f : Rat) (he : -u ≤ e) (he' : e ≤ u)
    (hf : -u ≤ f) (hf' : f ≤ u) :
    -(2*u + u*u) ≤ combined e f ∧ combined e f ≤ 2*u + u*u := by
  have := productInterval u e f he he' hf hf'
  unfold combined
  grind

/-!
Workshop. Determine the combined error when the errors have opposite signs
and equal magnitude. Do they always cancel?

Hint. Factor a difference of squares.

Solution. Multiplying {lit}`(1 + e)(1 - e)` gives {lit}`1 - e²`. Removing one leaves
{lit}`-e²`, which vanishes exactly when e is zero.
-/

theorem oppositeErrors (e : Rat) :
    combined e (-e) = -(e*e) ∧ (combined e (-e) = 0 ↔ e = 0) := by
  unfold combined
  have := Rat.mul_eq_zero (a := e) (b := e)
  grind

/-!
## 9. Elimination and back substitution

To solve {lit}`a x + b y = r` and {lit}`c x + d y = s`, subtract m times the first row
from the second. A multiplier satisfying {lit}`m a = c` cancels x. The pivot for y
is then {lit}`d - m b`.

Scope. The multiplier is supplied or computed using a nonzero first pivot.
We keep both nonzero-pivot conditions explicit.
-/

/-!
Lemma. With the first row fixed, replacing the second row by the reduced one
preserves the set of solutions.

Proof. Using the first equation and {lit}`m a = c`, the residual of the reduced
row equals the old second residual. Thus each vanishes exactly when the other
does. The first equation is unchanged.
-/

theorem rowReduction (a b c d r s m x y : Rat) (hm : m*a = c) :
    (a*x + b*y = r ∧ c*x + d*y = s) ↔
      (a*x + b*y = r ∧ (d - m*b)*y = s - m*r) := by
  constructor
  · rintro ⟨h, k⟩
    exact ⟨h, by rw [← h]; rw [← hm] at k; grind⟩
  · rintro ⟨h, k⟩
    rw [← h] at k
    exact ⟨h, by rw [← hm]; grind⟩

/-!
Theorem. If a and the reduced pivot are nonzero, dividing the reduced
right-hand side by its pivot and substituting back gives a solution.

Proof. Multiplication by a cancels the division in x, leaving the first
equation. Multiplication by the reduced pivot similarly gives the reduced
second equation. Apply row reduction in reverse.
-/

theorem backSubstitute (a b c d r s m : Rat) (hm : m*a = c)
    (ha : a ≠ 0) (hp : d - m*b ≠ 0) :
    let y := (s - m*r) / (d - m*b)
    let x := (r - b*y) / a
    a*x + b*y = r ∧ c*x + d*y = s := by
  dsimp only
  apply (rowReduction a b c d r s m _ _ hm).mpr
  constructor <;> grind

/-!
Exercise. Determine exactly when a nonzero first pivot leaves a zero
second pivot.

Hint. Multiply the second pivot by a before simplifying.

Solution. The product is {lit}`a d - m a b = a d - b c`, the determinant.
Since a is nonzero, the product vanishes exactly when the second pivot does.
-/

theorem pivotTest (a b c d m : Rat) (ha : a ≠ 0) (hm : m*a = c) :
    d - m*b = 0 ↔ a*d - b*c = 0 := by
  have det : a*d - b*c = a*(d - m*b) := by rw [← hm]; grind
  rw [det, Rat.mul_eq_zero]
  grind

/-!
## 10. Spectral separation

For a square matrix A, an eigenvector is a nonzero vector u satisfying
{lit}`A u = s u` for some scalar s, its eigenvalue. Symmetric matrices have equal
entries on opposite sides of the diagonal. This makes their eigenvectors for
distinct eigenvalues particularly easy to compare.

Scope. We reason about given eigenpairs. The identities also hold for zero
vectors and therefore require no nonzero assumptions.
-/

def sym (a b d : Rat) (v : Vec) : Vec := columns (a, b) (b, d) v
def times (s : Rat) (v : Vec) : Vec := (s*v.1, s*v.2)

/-!
Lemma. Moving a symmetric matrix from one argument of a dot product to the
other preserves the result.

Proof. Expand both dot products. The diagonal terms agree separately, and
the two cross terms have the same coefficient b in both expressions.
-/

theorem moveAcross (a b d : Rat) (u v : Vec) :
    dot (sym a b d u) v = dot u (sym a b d v) := by
  simp only [dot, sym, columns]
  grind

/-!
Theorem. Vectors scaled by distinct eigenvalues of the same symmetric matrix
are orthogonal.

Proof. Move the matrix across the dot product, then replace each image by
the appropriate scaled vector. Subtracting gives the product of the
eigenvalue difference and the dot product equal to zero. The first factor
cannot vanish, so the second must.
-/

theorem distinctOrthogonal (a b d s t : Rat) (u v : Vec) (hne : s ≠ t)
    (hu : sym a b d u = times s u) (hv : sym a b d v = times t v) :
    dot u v = 0 := by
  have h := moveAcross a b d u v
  rw [hu, hv] at h
  have prod : (s - t)*dot u v = 0 := by
    simp only [dot, times] at *
    grind
  exact (Rat.mul_eq_zero.mp prod).resolve_left (by grind)

/-!
Workshop. Test whether orthogonality still follows for repeated eigenvalues.

Hint. Use the identity matrix and two vectors that share a component.

Solution. The identity fixes both {lit}`(1, 0)` and {lit}`(1, 1)`. Their dot product
is one, so they give a pair with the same eigenvalue and nonzero overlap.
-/

theorem repeatedEigenvalue :
    sym 1 0 1 (1, 0) = times 1 (1, 0) ∧
    sym 1 0 1 (1, 1) = times 1 (1, 1) ∧ dot (1, 0) (1, 1) = 1 := by
  simp only [sym, columns, times, dot, Prod.mk.injEq]
  grind

/-!
## 11. The power method

Repeated multiplication by a matrix gives its power iteration. Imagine a
diagonal eigenbasis in which the first multiplier is one and the other is q.
Start with first component one. How much energy remains away from the first
axis after n steps?

Scope. These are exact finite iteration formulas. We track a scaled diagonal
matrix and distinguish starting vectors that miss the desired direction.
-/

def iterate (q : Rat) (z : Vec) : Nat → Vec
  | 0 => z
  | n+1 => scaleAxes 1 q (iterate q z n)

/-!
Lemma. After n iterations the first coordinate is unchanged and the second
has been multiplied by {lit}`qⁿ`.

Proof. At step zero the multiplier is one. Assuming the formula at n,
one more multiplication leaves the first coordinate alone and appends a
factor q to the second. The exponent increases by one.
-/

theorem powerFormula (q : Rat) (z : Vec) (n : Nat) :
    iterate q z n = (z.1, q^n * z.2) := by
  induction n with
  | zero =>
    rw [iterate]
    apply Prod.ext <;> dsimp only <;> grind
  | succ n ih =>
    rw [iterate, ih, Rat.pow_succ]
    simp only [scaleAxes, Prod.mk.injEq]
    grind

def errorAt (q t : Rat) (n : Nat) : Rat :=
  energy (difference (iterate q (1, t) n) (1, 0))

/-!
Theorem. Start from {lit}`(1, t)`. If {lit}`q² < 1` and the current squared
distance to {lit}`(1, 0)` is positive, the next squared distance is
{lit}`q²` times the current one and is strictly smaller.

Proof. The first component of the difference stays zero by the power formula.
The second component is multiplied by q, hence its square by {lit}`q²`. Multiplying
the strict bound on this factor by the positive old distance squared proves
the strict decrease.
-/

theorem powerDecrease (q t : Rat) (n : Nat) (hq : q*q < 1)
    (he : 0 < errorAt q t n) :
    errorAt q t (n+1) = q*q*errorAt q t n ∧ errorAt q t (n+1) < errorAt q t n := by
  have step : errorAt q t (n+1) = q*q*errorAt q t n := by
    unfold errorAt
    rw [iterate, powerFormula]
    simp only [energy, dot, difference, scaleAxes]
    grind
  have := Rat.mul_lt_mul_of_pos_left hq he
  grind

/-!
Exercise. Show how a starting vector can miss the first axis forever, even
when the second multiplier has smaller magnitude.

Hint. Put zero in the first component and inspect every iterate at once.

Solution. The power formula preserves the first coordinate exactly. Its
difference from one is always minus one. The distance squared is thus one
plus a nonnegative square, independently of q and the step count.
-/

theorem missedAxis (q t : Rat) (n : Nat) :
    1 ≤ energy (difference (iterate q (0, t) n) (1, 0)) := by
  rw [powerFormula]
  have := squareNonneg (q^n * t)
  simp only [energy, dot, difference]
  grind

/-!
## 12. Richardson iteration

For the diagonal system with entries one and three, start with a guess z.
The discrepancy from the desired data b is {lit}`b - A z`. A Richardson step adds
a fixed multiple of this discrepancy to the guess. We choose a half step.

Scope. Both diagonal entries and the step size are fixed. The right-hand side,
initial guess and number of steps are arbitrary.
-/

def update (b z : Vec) : Vec :=
  (z.1 + (b.1 - z.1)/2, z.2 + (b.2 - 3*z.2)/2)

def solveSteps (b z : Vec) : Nat → Vec
  | 0 => z
  | n+1 => update b (solveSteps b z n)

/-!
Lemma. One step halves the first error component and multiplies the second
by minus one half.

Proof. Subtract the exact solution x from the update and replace b by
{lit}`(x₁, 3x₂)`. The correction removes half the first error and three halves of
the second. The latter coordinate crosses the solution on each nonzero step.
-/

theorem halfStep (x z : Vec) :
    difference (update (scaleAxes 1 3 x) z) x =
      scaleAxes (1/2) (-1/2) (difference z x) := by
  apply Prod.ext <;> simp only [difference, update, scaleAxes] <;> grind

/-!
Theorem. After n steps the squared error is the initial squared error times
{lit}`(1/4)ⁿ`.

Proof. At zero steps the factor is one. In the induction step, each component
is scaled by a number whose square is one quarter. The sum of squares acquires
the same factor, advancing the exponent by one.
-/

theorem richardsonRate (x z : Vec) (n : Nat) :
    energy (difference (solveSteps (scaleAxes 1 3 x) z n) x) =
      (1/4)^n * energy (difference z x) := by
  have rate (e : Vec) : energy (scaleAxes (1/2) (-1/2) e) = (1/4)*energy e := by
    simp only [energy, dot, scaleAxes]
    grind
  induction n with
  | zero => rw [solveSteps]; grind
  | succ n ih =>
    rw [solveSteps, halfStep, rate, ih, Rat.pow_succ]
    grind

/-!
Workshop. Certify the error of a proposed solution using only its discrepancy
and the known matrix.

Hint. Compare the squares of the two diagonal entries to one.

Solution. The discrepancy components equal the negatives of the errors
multiplied by one and three. Squaring gives the error energy plus eight
times the second error squared. The extra term is nonnegative.
-/

theorem residualCertificate (x z : Vec) :
    energy (difference z x) ≤
      energy (difference (scaleAxes 1 3 x) (scaleAxes 1 3 z)) := by
  have := squareNonneg (x.2 - z.2)
  simp only [energy, dot, scaleAxes, difference]
  grind

/-!
## 13. Persistent perturbations

Suppose a scalar error halves at each iteration but every update introduces
a new signed perturbation. Write {lit}`e n` for the error before update n and
{lit}`noise n` for that update's perturbation. The exact recurrence is
{lit}`e (n+1) = e n / 2 + noise n`.

Scope. Every perturbation lies in the same interval from minus d to d.
No cancellation, independence or randomness is assumed.
-/

def radius (d : Rat) (n : Nat) : Rat := 2*d*(1 - (1/2)^n)

/-!
Lemma. The radius {lit}`2d(1 - (1/2)ⁿ)` starts at zero and grows by adding d to
half its previous value.

Proof. At zero the power is one and the difference vanishes. Replace the
next power by half the current power, expand, and collect terms.
-/

theorem radiusStep (d : Rat) (n : Nat) :
    radius d 0 = 0 ∧ radius d (n+1) = radius d n / 2 + d := by
  unfold radius
  rw [Rat.pow_succ]
  grind

/-!
Theorem. At step n the initial error scaled by {lit}`(1/2)ⁿ` predicts the current
error to within the stated radius on either side.

Proof. At step zero the prediction is exact. If the deviation lies within
the current radius, the next deviation is half the old one plus the next
perturbation. Its lower and upper bounds therefore move to minus and plus
the new radius by the lemma. This closes the induction.
-/

theorem noiseBound (e noise : Nat → Rat) (d : Rat)
    (step : ∀ n, e (n+1) = e n / 2 + noise n)
    (bound : ∀ n, -d ≤ noise n ∧ noise n ≤ d) (n : Nat) :
    -radius d n ≤ e n - (1/2)^n * e 0 ∧
    e n - (1/2)^n * e 0 ≤ radius d n := by
  induction n with
  | zero => rw [(radiusStep d 0).1]; grind
  | succ n ih =>
    rw [step n, (radiusStep d n).2, Rat.pow_succ]
    have := bound n
    grind

/-!
Exercise. Can we shrink this interval uniformly when the initial error is
zero?

Hint. Keep all perturbations at the same endpoint.

Solution. Choose perturbation d at every step and error equal to the radius
sequence itself. The radius lemma verifies the recurrence and the initial
value. The perturbation is allowed for every nonnegative d. Thus the upper
endpoint is attained at every step.
-/

theorem sharpNoise (d : Rat) (hd : 0 ≤ d) :
    radius d 0 = 0 ∧ (-d ≤ d ∧ d ≤ d) ∧
    ∀ n, radius d (n+1) = radius d n / 2 + d := by
  exact ⟨(radiusStep d 0).1, by grind, fun n => (radiusStep d n).2⟩

/-!
## 14. Exact line search

Restricting a quadratic objective to one line produces a scalar quadratic.
Write its value at displacement t as {lit}`a t² - 2r t + c`. The coefficient a is
the curvature parameter, r sets the initial slope and c is the starting value.

Scope. Positive curvature gives a unique best displacement. We also examine
a zero-curvature case to test the hypothesis.
-/

def lineCost (a r c t : Rat) : Rat := a*t*t - 2*r*t + c

/-!
Lemma. If a is nonzero, the cost at t minus the cost at {lit}`r/a` equals
{lit}`a(t - r/a)²`.

Proof. Write m for {lit}`r/a` and use {lit}`m a = r`. Substitute this expression for r
in both costs and subtract. The constant cancels and the three remaining
terms factor as a times the squared displacement.
-/

theorem lineGap (a r c t : Rat) (ha : a ≠ 0) :
    lineCost a r c t = lineCost a r c (r/a) + a*((t-r/a)*(t-r/a)) := by
  have h : r/a * a = r := Rat.div_mul_cancel ha
  unfold lineCost
  grind

/-!
Theorem. For positive curvature the unique best displacement is {lit}`r/a`.

Proof. The gap lemma gives a nonnegative difference because both the curvature
and the squared displacement are nonnegative. If another displacement does
at least as well, the product vanishes. Its first factor is positive, so
the square vanishes, forcing the same displacement. Equality suffices in
the other direction.
-/

theorem bestStep (a r c t : Rat) (ha : 0 < a) :
    lineCost a r c t ≤ lineCost a r c (r/a) ↔ t = r/a := by
  rw [lineGap a r c t (by grind)]
  have hn := Rat.mul_nonneg (show 0 ≤ a by grind) (squareNonneg (t-r/a))
  have hz := Rat.mul_eq_zero (a := a) (b := (t-r/a)*(t-r/a))
  have hs := Rat.mul_eq_zero (a := t-r/a) (b := t-r/a)
  grind

/-!
Exercise. Set the curvature to zero and r to one. Does a minimizing
displacement exist?

Hint. Try increasing a proposed minimizer by one.

Solution. At zero curvature the cost is {lit}`c - 2t`. Increasing any t by one
lowers the cost by two, so no displacement can be minimal.
-/

theorem flatDescent (c t : Rat) : lineCost 0 1 c (t+1) < lineCost 0 1 c t := by
  unfold lineCost
  grind

/-!
## 15. Conjugate directions

Two directions are conjugate for a symmetric matrix A when the dot product
of the first with the image of the second is zero. For a quadratic with
matrix A, this removes the mixed term when we use these directions as axes.

Scope. We prove the separation identity and minimize in the two direction
coefficients. The directions are supplied and the search ranges over their
linear combinations.
-/

def pairing (a b d : Rat) (p q : Vec) : Rat := dot p (sym a b d q)

def cost (a b d : Rat) (f z : Vec) : Rat :=
  pairing a b d z z - 2 * dot f z

/-!
Lemma. Along conjugate directions p and q, the objective at {lit}`s p + t q`
splits into two scalar line costs, one depending only on s and one only on t.

Proof. Expand the quadratic part. Its mixed contribution is twice the
pairing of p and q times st, since the matrix is symmetric. This term
vanishes by conjugacy. The linear part splits by distributivity, leaving
exactly the two line costs.
-/

theorem separateCost (a b d : Rat) (f p q : Vec) (s t : Rat)
    (hc : pairing a b d p q = 0) :
    cost a b d f (columns p q (s, t)) =
      lineCost (pairing a b d p p) (dot f p) 0 s +
      lineCost (pairing a b d q q) (dot f q) 0 t := by
  simp only [cost, lineCost, pairing, dot, sym, columns] at *
  grind

/-!
Theorem. If the two diagonal pairings are positive, solving the scalar line
problems separately gives a global minimizer over the two coefficients.

Proof. Apply the line gap formula to each term of the separation identity.
The difference from the proposed minimum is the sum of two nonnegative
weighted squares. Thus changing either coefficient, or both, cannot lower
the cost.
-/

theorem twoSearches (a b d : Rat) (f p q : Vec) (s t : Rat)
    (hc : pairing a b d p q = 0)
    (hp : 0 < pairing a b d p p) (hq : 0 < pairing a b d q q) :
    cost a b d f (columns p q
      (dot f p / pairing a b d p p, dot f q / pairing a b d q q)) ≤
    cost a b d f (columns p q (s, t)) := by
  have one (A r u : Rat) (h : 0 < A) :
      lineCost A r 0 (r/A) ≤ lineCost A r 0 u := by
    rw [lineGap A r 0 u (by grind)]
    have := Rat.mul_nonneg (show 0 ≤ A by grind) (squareNonneg (u-r/A))
    grind
  rw [separateCost a b d f p q _ _ hc, separateCost a b d f p q s t hc]
  have first := one _ (dot f p) s hp
  have second := one _ (dot f q) t hq
  grind

/-!
Workshop. Find conjugate directions that are not perpendicular in ordinary
coordinates.

Hint. Use the diagonal matrix with entries one and two. Balance the first
entry of one direction against twice its second entry.

Solution. Choose {lit}`(1, 1)` and {lit}`(2, -1)`. Their ordinary dot product is one,
while the image of the second is {lit}`(2, -2)`, perpendicular to the first.
Their two diagonal pairings are three and six, both positive.
-/

theorem skewAxes :
    let p : Vec := (1, 1)
    let q : Vec := (2, -1)
    dot p q = 1 ∧ pairing 1 0 2 p q = 0 ∧
      pairing 1 0 2 p p = 3 ∧ pairing 1 0 2 q q = 6 := by
  simp only [pairing, dot, sym, columns]
  grind

end MathBooks.NumericalLinearAlgebra
