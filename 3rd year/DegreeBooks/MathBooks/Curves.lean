-- Adapted and extended proofs from AItoBit/mathematics, third year, differential geometry.
-- Source revision 18864285e68a6fa27bd9a294659cf79518f14324 (Apache-2.0).
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace MathBooks.Curves

open scoped InnerProductSpace Matrix

/-!
# Differential Geometry · Curves and surfaces

A bead travels along a wire at steady speed. Which directions can its
acceleration take? Now let a second bead follow a neighboring track on a
surface. Will the two tracks meet again? Differentiating a squared length
answers the first question. A scalar differential equation models the second.

Reading routes. Follow 1, 3 and 5 for tangent vectors, bending and focusing.
Follow 2, 3 and 4 for measurements in a surface chart. The workshops connect
the two routes by checking where information is lost in projection.
Continue from 1 to 6 for rolling curves or from 2 through 7–10 for
planes, graph charts and the metrics of quadrics. Chapters 11 and 12
compare curvature formulas, and 13 returns to level surfaces in Chapter 8.

Conventions. Vectors belong to real inner product spaces. The norm is the
square root of the inner product of a vector with itself. Perpendicular
vectors have inner product zero. A prime denotes differentiation with respect
to the real parameter. We use the product rule, the mean value theorem and
the elementary derivatives of trigonometric and hyperbolic functions. In Lean,
HasDerivAt records existence and value of a derivative together.
-/

/-!
## 1. Speed and bending

A differentiable curve γ has velocity γ′, speed ‖γ′‖ and acceleration γ″
where the velocity is differentiable. A regular curve has nonzero velocity.
At unit speed the velocity itself is the unit tangent and ‖γ″‖ is curvature.

Lemma. If a differentiable vector field V has constant norm, its derivative
is perpendicular to its value. Conversely, perpendicularity everywhere
on the real line forces constant norm.

Proof. Differentiate the squared norm as the inner product of V with itself.
Symmetry makes the two terms equal, so the derivative is twice the inner
product of V with V′. A constant function has zero derivative. In reverse,
the mean value theorem gives equal squared norms at every pair of parameters
when the derivative vanishes. Both norms are nonnegative, so they agree.
-/

section Motion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem constant_norm_iff {V : ℝ → E} (hV : Differentiable ℝ V) :
    (∀ t, ‖V t‖ = ‖V 0‖) ↔ ∀ t, ⟪V t, deriv V t⟫_ℝ = 0 := by
  constructor
  · intro h t
    have hd := (hV t).hasDerivAt.norm_sq.deriv
    simp_rw [h] at hd
    simp at hd
    linarith
  · intro h t
    have hd (x : ℝ) : HasDerivAt (fun s ↦ ‖V s‖ ^ 2) 0 x := by
      simpa [h x] using (hV x).hasDerivAt.norm_sq
    have he := is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt)
      (fun x ↦ (hd x).deriv) t 0
    nlinarith [norm_nonneg (V t), norm_nonneg (V 0)]

/-!
Theorem. At constant speed the acceleration is perpendicular to the velocity.

Proof. Apply the lemma to the velocity field. Its norm at any time agrees
with its norm at time zero since both equal the given speed c. The argument
also covers c equal to zero.
-/

theorem acceleration_orthogonal {γ : ℝ → E} (_hγ : Differentiable ℝ γ)
    (hd : Differentiable ℝ (deriv γ))
    {c : ℝ} (h : ∀ t, ‖deriv γ t‖ = c) (t : ℝ) :
    ⟪deriv γ t, deriv (deriv γ) t⟫_ℝ = 0 :=
  (constant_norm_iff hd).mp (fun s ↦ (h s).trans (h 0).symm) t

/-!
Example. A velocity perpendicular to a fixed vector n keeps the curve at
constant signed height measured by the inner product with n.

Proof. The derivative of the height is the velocity paired with n. It
vanishes by hypothesis, so the height stays at its initial value.
-/

theorem fixed_height {γ : ℝ → E} (hγ : Differentiable ℝ γ)
    (n : E) (h : ∀ t, ⟪deriv γ t, n⟫_ℝ = 0) (t : ℝ) :
    ⟪γ t, n⟫_ℝ = ⟪γ 0, n⟫_ℝ := by
  have hd (x : ℝ) : HasDerivAt (fun s ↦ ⟪γ s, n⟫_ℝ) 0 x := by
    simpa [h x] using HasDerivAt.inner ℝ (hγ x).hasDerivAt (hasDerivAt_const x n)
  exact is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt)
    (fun x ↦ (hd x).deriv) t 0

/-!
Exercise. A regular curve has position perpendicular to velocity at all
times. Show that its image lies on a sphere of strictly positive radius.

Hint. First find the only possible radius, then test the zero case.

Solution. The lemma gives radius ‖γ(0)‖. If this vanished, every position
would be zero. Differentiating that constant curve would contradict regularity.
-/

theorem positive_radius {γ : ℝ → E} (hγ : Differentiable ℝ γ)
    (hr : ∀ t, deriv γ t ≠ 0) (h : ∀ t, ⟪γ t, deriv γ t⟫_ℝ = 0) :
    ∃ r > 0, ∀ t, ‖γ t‖ = r := by
  have hc := (constant_norm_iff hγ).mpr h
  refine ⟨‖γ 0‖, norm_pos_iff.mpr ?_, hc⟩
  intro hz
  have he : γ = fun _ ↦ 0 := by
    funext t
    exact norm_eq_zero.mp (by simpa [hz] using hc t)
  exact hr 0 (by rw [he, deriv_const])

/-!
Workshop. Recover a trajectory from zero acceleration.

Hint. Apply the zero-derivative test twice, first to velocity and then to position
minus a linear term.

Solution. The velocity is constant by the zero derivative theorem. Subtract
t times the initial velocity from γ(t). This new curve also has zero
derivative, hence is the constant γ(0). Adding back the subtracted vector
gives the complete affine formula.

Scope. Curves here are defined on the real line. The constant norm criterion
uses connectedness of this domain. Independent constants could occur on
different components of a disconnected parameter set.
-/

theorem zero_acceleration {γ : ℝ → E} (hγ : Differentiable ℝ γ)
    (hv : Differentiable ℝ (deriv γ)) (ha : ∀ t, deriv (deriv γ) t = 0) (t : ℝ) :
    γ t = γ 0 + t • deriv γ 0 := by
  have hc (x : ℝ) := is_const_of_deriv_eq_zero hv ha x 0
  have hd (x : ℝ) : HasDerivAt (fun s ↦ γ s - s • deriv γ 0) 0 x := by
    simpa [hc x] using! (hγ x).hasDerivAt.sub ((hasDerivAt_id x).smul_const (deriv γ 0))
  have h := is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt)
    (fun x ↦ (hd x).deriv) t 0
  simpa [add_comm] using sub_eq_iff_eq_add.mp (by simpa using h : γ t - t • deriv γ 0 = γ 0)

end Motion

/-!
## 2. Measuring a surface patch

A patch is a differentiable parametrization by two real coordinates. At a
point write u and v for its two partial derivatives. In this chapter triples
use the ordinary Euclidean dot product. The differential carries a coordinate
velocity (a,b) to au + bv. A regular patch has independent columns u and v.

Theorem. The squared length of au + bv is the first fundamental form
Ea² + 2Fab + Gb², with E = u · u, F = u · v and G = v · v.

Proof. Expand the dot product by bilinearity. The two mixed terms agree
by symmetry, accounting for the coefficient two.
-/

abbrev Triple := Fin 3 → ℝ

theorem metric_value (u v : Triple) (a b : ℝ) :
    (a • u + b • v) ⬝ᵥ (a • u + b • v) =
      (u ⬝ᵥ u) * a ^ 2 + 2 * (u ⬝ᵥ v) * a * b + (v ⬝ᵥ v) * b ^ 2 := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm v u]
  ring

/-!
Lemma. The determinant EG − F² is the squared length of the cross product.

Proof. Expand the three squared minors of the two columns. The product EG
contains every product of coordinate squares. Subtracting F² removes the
three matching pairs and supplies the mixed products with coefficient
minus two. These are precisely the three expanded squares.
-/

def gram (u v : Triple) : ℝ := (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2

theorem gram_cross (u v : Triple) : gram u v = (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) := by
  rw [gram, cross_dot_cross, dotProduct_comm v u, pow_two]

/-!
Theorem. The determinant is strictly positive exactly when the two columns
are linearly independent.

Proof. A sum of real squares is nonnegative, and can vanish only if all
coordinates vanish. The cross product vanishes precisely when every minor
vanishes. If u has a nonzero coordinate, divide the corresponding coordinate
of v by it. The minors force this ratio in every coordinate, so v is a
multiple of u. If u is zero the dependence is immediate. Proportional
columns conversely give zero minors.
-/

theorem regular_iff_positive (u v : Triple) :
    0 < gram u v ↔ LinearIndependent ℝ ![u, v] := by
  rw [gram_cross, ← crossProduct_ne_zero_iff_linearIndependent]
  have hn : 0 ≤ (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((u ⨯₃ v) i)
  have he : ((u ⨯₃ v) ⬝ᵥ (u ⨯₃ v)) = 0 ↔ u ⨯₃ v = 0 := by
    unfold dotProduct
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg ((u ⨯₃ v) i))]
    simp [funext_iff]
  exact (lt_iff_le_and_ne.trans (and_iff_right hn)).trans (not_congr (eq_comm.trans he))

/-!
Exercise. For the graph of a function with partial derivatives p and q,
compute the squared area density.

Hint. The coordinate projections of the columns are the two standard basis vectors.

Solution. The columns are (1,0,p) and (0,1,q). Their squared lengths are
1 + p² and 1 + q². Their dot product is pq. Its square cancels the last
term in the product of the squared lengths, leaving 1 + p² + q².
-/

theorem graph_gram (p q : ℝ) : gram ![1, 0, p] ![0, 1, q] = 1 + p ^ 2 + q ^ 2 := by
  simp only [gram, Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-!
Workshop. Can arbitrarily steep finite slopes cause a graph patch to lose rank?

Hint. Look for a lower bound for the determinant that does not depend on either
slope.

Solution. Both squares are nonnegative. The determinant is therefore at
least one, so the differential always has independent columns.

Scope. The inputs are tangent columns at a point. Constructing a differentiable
patch with prescribed columns over a whole domain is a separate problem.
-/

theorem graph_regular (p q : ℝ) : LinearIndependent ℝ ![(![1, 0, p] : Triple), ![0, 1, q]] := by
  rw [← regular_iff_positive, graph_gram]
  nlinarith [sq_nonneg p, sq_nonneg q]

/-!
## 3. Reading curvature from the normal

Choosing a unit normal N at each point defines the Gauss map. Along a curve
on the surface the normal has constant length. The negative derivative of
the Gauss map on tangent vectors is the shape operator. The sign fixes a
convention for measuring bending.

Lemma. The derivative of a unit normal has no component along the normal.

Proof. Differentiate the constant squared length one. Its derivative is
twice the inner product in question, so that inner product vanishes.
-/

section Normal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem normal_tangent {N : ℝ → E} {t : ℝ} {w : E}
    (hN : HasDerivAt N w t) (hunit : ∀ s, ‖N s‖ = 1) : ⟪N t, w⟫_ℝ = 0 := by
  have h := hN.norm_sq.deriv
  simp_rw [hunit] at h
  simp at h
  linarith

/-!
Theorem. For orthogonal fields N and V, the negative derivative of N
paired with V equals N paired with the derivative of V.

Proof. Their inner product vanishes identically. Its derivative is the
sum of the two pairings before changing the sign. Move the first term
to the opposite side.
-/

theorem normal_pairing {N V : ℝ → E} {t : ℝ} {w v : E}
    (hN : HasDerivAt N w t) (hV : HasDerivAt V v t)
    (ho : ∀ s, ⟪N s, V s⟫_ℝ = 0) :
    -⟪w, V t⟫_ℝ = ⟪N t, v⟫_ℝ := by
  have hd := (HasDerivAt.inner ℝ hN hV).deriv
  simp_rw [ho] at hd
  simp at hd
  linarith

/-!
Example. The normal component of acceleration is minus the change of
normal paired with the velocity.

Proof. A surface velocity is tangent, hence perpendicular to N. Use the
previous identity with the velocity field in place of V. At unit speed
this number is the signed normal curvature.
-/

theorem acceleration_pairing {γ N : ℝ → E} {t : ℝ} {a w : E}
    (ha : HasDerivAt (deriv γ) a t) (hN : HasDerivAt N w t)
    (ho : ∀ s, ⟪N s, deriv γ s⟫_ℝ = 0) :
    -⟪w, deriv γ t⟫_ℝ = ⟪N t, a⟫_ℝ :=
  normal_pairing hN ha ho

end Normal

/-!
In an orthonormal basis of principal directions the shape operator multiplies
the two coordinates by k₁ and k₂. Its quadratic form at angle θ is obtained
by inserting the unit vector with coordinates cos θ and sin θ.

Exercise. Bound the directional curvature between the two principal curvatures,
assuming they are listed in increasing order.

Hint. Subtract the smaller curvature from the whole expression.

Solution. The two squared trigonometric weights sum to one. The difference
from the lower bound is the nonnegative gap times sin² θ. The upper bound
minus the value is the same gap times cos² θ.
-/

noncomputable def bending (k₁ k₂ θ : ℝ) : ℝ :=
  k₁ * Real.cos θ ^ 2 + k₂ * Real.sin θ ^ 2

theorem bending_bounds {k₁ k₂ : ℝ} (h : k₁ ≤ k₂) (θ : ℝ) :
    k₁ ≤ bending k₁ k₂ θ ∧ bending k₁ k₂ θ ≤ k₂ := by
  unfold bending
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (Real.sin θ)),
      congrArg (fun x ↦ k₁ * x) (Real.sin_sq_add_cos_sq θ)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (Real.cos θ)),
      congrArg (fun x ↦ k₂ * x) (Real.sin_sq_add_cos_sq θ)]

/-!
The mean curvature is the arithmetic mean (k₁ + k₂) / 2 of the principal
curvatures. Their product K = k₁k₂ is the Gaussian curvature. Reversing the
normal changes both principal signs and preserves this product.

Workshop. Recover twice the mean curvature from any two perpendicular
unit directions.

Hint. Compare the normal curvatures at angles θ and θ + π/2.

Solution. Rotate by a quarter turn. The cosine becomes minus sine and
the sine becomes cosine. Their squares interchange. Adding the two
curvatures gives each principal curvature weight one, hence their sum.

Scope. The angular formulas start in a chosen principal frame. The earlier
differential identities only require the stated pairings along a curve.
-/

theorem perpendicular_sum (k₁ k₂ θ : ℝ) :
    bending k₁ k₂ θ + bending k₁ k₂ (θ + Real.pi / 2) = k₁ + k₂ := by
  simp only [bending, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_sq]
  nlinarith [congrArg (fun x ↦ (k₁ + k₂) * x) (Real.sin_sq_add_cos_sq θ)]

/-!
## 4. Geometry measured within the surface

Imagine rolling a sheet into a cylinder while keeping all lengths on the sheet.
Which measurements can be recovered from lengths alone? In a tangent plane a
linear isometry is a linear map that preserves every norm. A tangential
derivative is the orthogonal projection of an ambient derivative onto the
tangent plane. A field along the curve is parallel if its tangential derivative
vanishes. A geodesic has parallel velocity.

Theorem. For a real linear map, preserving lengths is equivalent to preserving
all inner products.

Proof. Pair a vector with itself to recover its squared length, then use
nonnegativity. Conversely, expand the squared length of x + y. After
subtracting the two separate squared lengths the remainder is twice the
inner product. Linearity and length preservation identify all three terms.
-/

section Transport

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem lengths_and_angles (A : E →ₗ[ℝ] F) :
    (∀ x y, ⟪A x, A y⟫_ℝ = ⟪x, y⟫_ℝ) ↔ ∀ x, ‖A x‖ = ‖x‖ := by
  constructor
  · intro h x
    have hs := h x x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hs
    nlinarith [norm_nonneg (A x), norm_nonneg x]
  · intro h x y
    have hs := norm_add_sq_real x y
    have ht := norm_add_sq_real (A x) (A y)
    rw [← map_add, h (x + y), h x, h y] at ht
    linarith

/-!
Lemma. When differentiating an inner product of tangent fields, replacing
each derivative by its tangent component gives the same answer.

Proof. The product rule differentiates one factor at a time. In the first
term the discarded normal component pairs to zero with the second vector.
The discarded part of the second derivative pairs to zero with the first
vector. These two orthogonality conditions suffice.
-/

theorem tangent_product_rule {v w : ℝ → E} {t : ℝ} {a b A B : E}
    (hv : HasDerivAt v a t) (hw : HasDerivAt w b t)
    (h₁ : ⟪a - A, w t⟫_ℝ = 0) (h₂ : ⟪v t, b - B⟫_ℝ = 0) :
    HasDerivAt (fun s ↦ ⟪v s, w s⟫_ℝ) (⟪A, w t⟫_ℝ + ⟪v t, B⟫_ℝ) t := by
  simp only [inner_sub_left, inner_sub_right, sub_eq_zero] at h₁ h₂
  simpa only [h₁, h₂, add_comm] using HasDerivAt.inner ℝ hv hw

/-!
Theorem. The inner product of parallel fields stays constant. It suffices
that each derivative is everywhere perpendicular to the other field.

Proof. In the product rule both contributions vanish. The resulting real
function has zero derivative, hence is constant by the mean value theorem.
-/

theorem parallel_pairing {v w : ℝ → E} (hv : Differentiable ℝ v) (hw : Differentiable ℝ w)
    (h₁ : ∀ t, ⟪deriv v t, w t⟫_ℝ = 0) (h₂ : ∀ t, ⟪v t, deriv w t⟫_ℝ = 0) (t s : ℝ) :
    ⟪v t, w t⟫_ℝ = ⟪v s, w s⟫_ℝ := by
  have hd (x : ℝ) : HasDerivAt (fun y ↦ ⟪v y, w y⟫_ℝ) 0 x := by
    simpa [h₁ x, h₂ x] using HasDerivAt.inner ℝ (hv x).hasDerivAt (hw x).hasDerivAt
  exact is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt)
    (fun x ↦ (hd x).deriv) t s

/-!
Exercise. A surface curve is geodesic and asymptotic at the same instant.
Show that the acceleration vanishes there.

Hint. Geodesic acceleration is normal. An asymptotic direction has zero
normal component of acceleration.

Solution. Write acceleration as k times the unit normal n. Pair with n.
The result is k times one and must vanish. Thus k is zero.
-/

theorem two_components_zero (a n : E) (k : ℝ)
    (hn : ‖n‖ = 1) (hg : a = k • n) (ha : ⟪n, a⟫_ℝ = 0) : a = 0 := by
  rw [hg, real_inner_smul_right, real_inner_self_eq_norm_sq, hn] at ha
  simp [hg, show k = 0 by simpa using ha]

/-!
Workshop. Classify a twice differentiable curve satisfying both conditions
at every instant, with a possibly changing unit normal.

Hint. First identify the acceleration vector pointwise. Then use the first
workshop.

Solution. Apply the exercise separately at every parameter. This gives
identically zero acceleration. Chapter 1 now identifies the entire curve
with the affine line given by its initial position and velocity, including
the constant case if that velocity is zero.

Scope. The projection conditions are stated as inner product equations.
They allow direct use without choosing coordinates or a connection on an
abstract manifold.
-/

theorem straight_geodesic {γ N : ℝ → E} {k : ℝ → ℝ} (hγ : Differentiable ℝ γ)
    (hv : Differentiable ℝ (deriv γ)) (hn : ∀ t, ‖N t‖ = 1)
    (hg : ∀ t, deriv (deriv γ) t = k t • N t)
    (ha : ∀ t, ⟪N t, deriv (deriv γ) t⟫_ℝ = 0) (t : ℝ) :
    γ t = γ 0 + t • deriv γ 0 :=
  zero_acceleration hγ hv (fun s ↦ two_components_zero _ _ _ (hn s) (hg s) (ha s)) t

end Transport

/-!
## 5. Focusing in the scalar Jacobi equation

In a parallel normal frame along a unit-speed geodesic, the scalar model for the first
order separation of nearby geodesics is u″ + Ku = 0. Here K is the Gaussian
curvature along the geodesic. We assume this model and study the scalar
equation with a given coefficient K. The normalized initial conditions u(0) = 0
and u′(0) = 1 describe a common starting point and unit initial spread.
A later zero is a focusing time in this model.

Theorem. For two solutions u and v with the same coefficient K the Wronskian
uv′ − u′v is constant.

Proof. Differentiate both products. The two copies of u′v′ cancel. Replace
v″ by −Kv and u″ by −Ku in the remaining difference uv″ − u″v. This leaves
zero, so the mean value theorem applies on every interval.
-/

def Jacobi (K u : ℝ → ℝ) : Prop :=
  Differentiable ℝ u ∧ Differentiable ℝ (deriv u) ∧
    ∀ s, deriv (deriv u) s + K s * u s = 0

theorem wronskian_constant {K u v : ℝ → ℝ} (hu : Jacobi K u) (hv : Jacobi K v) (s t : ℝ) :
    u s * deriv v s - deriv u s * v s = u t * deriv v t - deriv u t * v t := by
  have hd (x : ℝ) : HasDerivAt (fun r ↦ u r * deriv v r - deriv u r * v r) 0 x := by
    convert (((hu.1 x).hasDerivAt.mul (hv.2.1 x).hasDerivAt).sub
      ((hu.2.1 x).hasDerivAt.mul (hv.1 x).hasDerivAt)) using 1
    have h₁ : deriv (deriv u) x = -(K x * u x) := by linarith [hu.2.2 x]
    have h₂ : deriv (deriv v) x = -(K x * v x) := by linarith [hv.2.2 x]
    rw [h₁, h₂]
    ring
  exact is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt) (fun x ↦ (hd x).deriv) s t

/-!
Example. At zero curvature the normalized function u(s) = s never focuses
again.

Proof. Its derivative is identically one and its second derivative is
zero. The initial conditions follow by evaluation. A zero of the identity
function can occur only at the origin.
-/

theorem flat_model :
    Jacobi (fun _ ↦ 0) id ∧ id (0 : ℝ) = 0 ∧ deriv id (0 : ℝ) = 1 ∧
      ∀ t : ℝ, id t = 0 → t = 0 := by
  simp [Jacobi, differentiable_id]

/-!
Lemma. For nonzero k the derivative of sin(ks) divided by k is cos(ks).

Proof. The chain rule contributes the factor k from the inner function.
Cancel it against the fixed denominator.
-/

noncomputable def spherical (k s : ℝ) : ℝ := Real.sin (k * s) / k

theorem spherical_derivative {k : ℝ} (hk : k ≠ 0) (s : ℝ) :
    HasDerivAt (spherical k) (Real.cos (k * s)) s := by
  convert! (((hasDerivAt_id s).const_mul k).sin).div_const k using 1
  simp only [id_eq, mul_one]
  field_simp

/-!
Theorem. For k positive this function solves the normalized equation at
constant curvature k².

Proof. Differentiate the cosine once more to obtain −k sin(ks). Multiplying
the original function by k² gives its opposite. At zero the sine vanishes
and the cosine equals one.
-/

theorem spherical_model {k : ℝ} (hk : 0 < k) :
    Jacobi (fun _ ↦ k ^ 2) (spherical k) ∧
      spherical k 0 = 0 ∧ deriv (spherical k) 0 = 1 := by
  have hd : deriv (spherical k) = fun s ↦ Real.cos (k * s) :=
    funext fun s ↦ (spherical_derivative hk.ne' s).deriv
  refine ⟨⟨fun s ↦ (spherical_derivative hk.ne' s).differentiableAt, ?_, ?_⟩, ?_, ?_⟩
  · rw [hd]
    exact fun s ↦ (((hasDerivAt_id s).const_mul k).cos).differentiableAt
  · intro s
    have he := (((hasDerivAt_id s).const_mul k).cos).deriv
    simp only [id_eq, mul_one] at he
    rw [hd, he]
    simp only [spherical]
    field_simp
    ring
  · simp [spherical]
  · simp [hd]

/-!
Exercise. Find the first positive focusing time for this solution.

Hint. Locate ks on the first positive half-wave of sine.

Solution. The quotient π divided by k is positive since both terms are
positive. At this time the argument is π and the value is zero. For
any positive smaller time the argument is strictly between zero and π.
Sine and the denominator are then both positive, excluding an earlier zero.
-/

theorem spherical_first_zero {k : ℝ} (hk : 0 < k) :
    0 < Real.pi / k ∧ spherical k (Real.pi / k) = 0 ∧
      ∀ s ∈ Set.Ioo 0 (Real.pi / k), 0 < spherical k s := by
  refine ⟨div_pos Real.pi_pos hk, ?_, ?_⟩
  · have he : k * (Real.pi / k) = Real.pi := by field_simp
    simp [spherical, he]
  · rintro s ⟨hs, ht⟩
    refine div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hk hs) ?_) hk
    rwa [mul_comm, ← lt_div_iff₀ hk]

/-!
Workshop. Replace positive curvature by −k², with k positive. Construct a
normalized solution and decide whether it has a positive zero.

Hint. Which hyperbolic function vanishes at zero and has derivative one there?

Solution. Use sinh(ks) divided by k. Its first derivative is cosh(ks) and
its second is k sinh(ks), which cancels the negative curvature term. At
the origin the values are zero and one as required. Hyperbolic sine is
strictly positive for positive argument, so the solution has no positive zero.

Scope. These are solutions of the scalar equation with explicit initial data.
Derivation from a family of geodesics and comparison on a variable-curvature
surface lie outside the constant-curvature examples.
-/

noncomputable def hyperbolic (k s : ℝ) : ℝ := Real.sinh (k * s) / k

theorem hyperbolic_model {k : ℝ} (hk : 0 < k) :
    Jacobi (fun _ ↦ -(k ^ 2)) (hyperbolic k) ∧
      hyperbolic k 0 = 0 ∧ deriv (hyperbolic k) 0 = 1 ∧
      ∀ t > 0, 0 < hyperbolic k t := by
  have hh (s : ℝ) : HasDerivAt (hyperbolic k) (Real.cosh (k * s)) s := by
    convert! ((((hasDerivAt_id s).const_mul k).sinh).div_const k) using 1
    simp only [id_eq, mul_one]
    field_simp
  have hd : deriv (hyperbolic k) = fun s ↦ Real.cosh (k * s) :=
    funext fun s ↦ (hh s).deriv
  refine ⟨⟨fun s ↦ (hh s).differentiableAt, ?_, ?_⟩, by simp [hyperbolic], by simp [hd], ?_⟩
  · rw [hd]
    exact fun s ↦ (((hasDerivAt_id s).const_mul k).cosh).differentiableAt
  · intro s
    have he := (((hasDerivAt_id s).const_mul k).cosh).deriv
    simp only [id_eq, mul_one] at he
    rw [hd, he]
    simp only [hyperbolic]
    field_simp
    ring
  · intro t ht
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hk ht)) hk

/-!
## 6. A point on a rolling rim

Read this chapter after Chapter 1. In a real inner product space, signed
arc length from a fixed parameter a to b is the integral of speed from a
to b. If a ≤ b this is ordinary length. If b < a the integral reverses
sign. Throughout, the coordinate speed on the plane means the square
root of the sum of the two squared velocity components.

Theorem. If velocity is continuous then the derivative of signed length
with respect to its upper endpoint is speed. At unit speed the signed
length is b − a.

Proof. The norm of the velocity is continuous, hence integrable on each
compact interval. Apply the fundamental theorem of calculus. For a unit
speed curve the integral is that of the constant one.
-/

open MeasureTheory Set
open scoped Interval

section Length

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def arcLength (α : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ‖deriv α t‖

theorem hasDerivAt_arcLength {α : ℝ → E} (h : Continuous (deriv α)) (a b : ℝ) :
    HasDerivAt (arcLength α a) ‖deriv α b‖ b :=
  intervalIntegral.integral_hasDerivAt_right (h.norm.intervalIntegrable a b)
    h.norm.aestronglyMeasurable.stronglyMeasurableAtFilter h.norm.continuousAt

theorem unit_speed_length {α : ℝ → E} (h : ∀ t, ‖deriv α t‖ = 1) (a b : ℝ) :
    arcLength α a b = b - a := by simp [arcLength, h]

/-!
Exercise. At an interior closest approach to the origin, show that the
radius is perpendicular to the velocity.

Hint. Differentiate a function that remains smooth at the origin.

Solution. A minimum of distance is a minimum of its square, since squaring
is increasing on nonnegative numbers. The scalar derivative is zero at
an interior minimum. By the product rule it is also twice the dot product
of position with velocity. Cancelling two proves the assertion even in
the degenerate cases of zero velocity or zero radius.
-/

theorem closest_point_orthogonal {α : ℝ → E} {t : ℝ} {v : E}
    (hv : HasDerivAt α v t) (hmin : IsLocalMin (fun s => ‖α s‖ ^ 2) t) :
    ⟪α t, v⟫_ℝ = 0 := by
  have h := hv.norm_sq.deriv
  rw [hmin.deriv_eq_zero] at h
  linarith

end Length

/-!
Exercise. Trace the unit circle clockwise, starting at its highest point.

Hint. Exchange the coordinates in the usual angular parametrization.

Solution. Take (sin t, cos t). Its squared radius is one. Conversely, for
a prescribed point (x,y) use the argument of y + ix. This complex number
has modulus one, so its argument has sine x and cosine y. The initial
position is (0,1). The velocity (cos t,−sin t) has determinant −1 with
the position in the first column, fixing clockwise orientation everywhere.
-/

theorem clockwise_unit_circle (t : ℝ) :
    Real.sin t ^ 2 + Real.cos t ^ 2 = 1 ∧
    HasDerivAt (fun s => (Real.sin s, Real.cos s)) (Real.cos t, -Real.sin t) t :=
  ⟨Real.sin_sq_add_cos_sq t, (Real.hasDerivAt_sin t).prodMk (Real.hasDerivAt_cos t)⟩

theorem clockwise_circle_trace (x y : ℝ) :
    (∃ t : ℝ, (Real.sin t, Real.cos t) = (x, y)) ↔ x ^ 2 + y ^ 2 = 1 := by
  constructor
  · rintro ⟨t, ht⟩
    have hx := congrArg Prod.fst ht
    have hy := congrArg Prod.snd ht
    change Real.sin t = x at hx
    change Real.cos t = y at hy
    rw [← hx, ← hy]
    exact Real.sin_sq_add_cos_sq t
  · intro h
    let z : ℂ := ⟨y, x⟩
    have hn : ‖z‖ = 1 := by
      have hs : ‖z‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        change y * y + x * x = 1
        nlinarith
      nlinarith [norm_nonneg z]
    have hz : z ≠ 0 := by
      intro he
      simp [he] at hn
    refine ⟨Complex.arg z, Prod.ext ?_ ?_⟩
    · rw [Complex.sin_arg, hn, div_one]
    · rw [Complex.cos_arg hz, hn, div_one]

theorem clockwise_orientation (t : ℝ) :
    (Real.sin 0, Real.cos 0) = (0, 1) ∧
    Real.sin t * (-Real.sin t) - Real.cos t * Real.cos t = -1 := by
  exact ⟨by simp, by nlinarith [Real.sin_sq_add_cos_sq t]⟩

/-!
Workshop. Mark the initial contact point of a unit wheel rolling to the
right along a horizontal line. Find its trajectory, all singular parameters
and the distance travelled by the mark during one turn.

Hint. Separate translation of the center from rotation about the center.
Use half an angle to take the square root in the speed.

Solution. After a clockwise rotation through t radians the center is at
(t,1), because the unrolled rim has length t. The initially downward radius
has become (−sin t,−cos t). Adding gives the cycloid. Differentiating gives
(1 − cos t, sin t). Vanishing of the first component forces t to be an
integer multiple of 2π and automatically kills the other component.
-/

noncomputable def cycloid (t : ℝ) : ℝ × ℝ := (t - Real.sin t, 1 - Real.cos t)

theorem cycloid_velocity (t : ℝ) :
    HasDerivAt cycloid (1 - Real.cos t, Real.sin t) t := by
  simpa using!
    ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t)).prodMk
      ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t))

theorem cycloid_singular_iff (t : ℝ) :
    deriv cycloid t = 0 ↔ ∃ k : ℤ, (k : ℝ) * (2 * Real.pi) = t := by
  rw [(cycloid_velocity t).deriv, ← Real.cos_eq_one_iff]
  constructor
  · intro h
    have h' := congrArg Prod.fst h
    change 1 - Real.cos t = 0 at h'
    linarith
  · intro h
    have hs : Real.sin t = 0 := by nlinarith [Real.sin_sq_add_cos_sq t]
    exact Prod.ext (by simp [h]) (by simp [hs])

/-!
The speed squared reduces to 2 − 2 cos t, or four times the square of
sin(t/2). Its square root is twice the absolute sine. On the first turn
the half angle stays between zero and π, so the absolute value drops.
Substitution of t/2 leaves four times the integral of sine from zero to
π. The endpoint values of negative cosine give two, hence length eight.
-/

noncomputable def cycloidSpeed (t : ℝ) : ℝ :=
  Real.sqrt ((deriv cycloid t).1 ^ 2 + (deriv cycloid t).2 ^ 2)

theorem cycloid_speed (t : ℝ) :
    cycloidSpeed t = 2 * |Real.sin (t / 2)| := by
  rw [cycloidSpeed, (cycloid_velocity t).deriv]
  have hc := Real.cos_two_mul' (t / 2)
  have he : 2 * (t / 2) = t := by ring
  rw [he] at hc
  have hs := Real.sin_sq_add_cos_sq t
  have h : (1 - Real.cos t) ^ 2 + Real.sin t ^ 2 = (2 * Real.sin (t / 2)) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  rw [h, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]

theorem cycloid_length_one_turn :
    (∫ t in (0 : ℝ)..2 * Real.pi, cycloidSpeed t) = 8 := by
  have he : (∫ t in (0 : ℝ)..2 * Real.pi, cycloidSpeed t) =
      ∫ t in (0 : ℝ)..2 * Real.pi, 2 * Real.sin (t / 2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by positivity)] at ht
    rw [cycloid_speed, abs_of_nonneg]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
  rw [he, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div
    Real.sin (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num [integral_sin]

/-!
Exercise. Suppose a continuous plane curve goes arbitrarily far from the
origin at both ends, in the sense that its norm tends to infinity at each
end of the real line. Prove that a closest point exists. Test the claim
with only one of these limits.

Hint. Compare all distances with the distance at parameter zero.

Solution. Outside a sufficiently large closed interval the norm exceeds
its value at zero. Enlarge the interval to include zero and minimize
there by compactness. In Lean this argument is the extreme value theorem
for functions tending to infinity outside compact sets. For the other
part take the positive ray t ↦ (exp t,0). Its Euclidean radius is exp t,
which tends to infinity on the right, but replacing any t by t − 1 always
decreases the radius. The scalar certificate below computes this radius.
-/

theorem closest_point_exists {E : Type*} [NormedAddCommGroup E] {α : ℝ → E}
    (hα : Continuous α)
    (hp : Filter.Tendsto (fun t => ‖α t‖) Filter.atTop Filter.atTop)
    (hm : Filter.Tendsto (fun t => ‖α t‖) Filter.atBot Filter.atTop) :
    ∃ x, ∀ y, ‖α x‖ ≤ ‖α y‖ := by
  apply hα.norm.exists_forall_le
  rw [cocompact_eq_atBot_atTop]
  exact hm.sup hp

theorem one_sided_escape_counterexample :
    Filter.Tendsto (fun t => ‖Real.exp t‖) Filter.atTop Filter.atTop ∧
      ¬ ∃ x : ℝ, ∀ y, ‖Real.exp x‖ ≤ ‖Real.exp y‖ := by
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine ⟨Real.tendsto_exp_atTop, ?_⟩
  rintro ⟨x, hx⟩
  exact (not_lt_of_ge (hx (x - 1))) (Real.exp_lt_exp.mpr (by linarith))

/-!
Scope. The endpoint differentiation theorem uses continuous velocity.
The cycloid calculation permits isolated stops and integrates an explicit
Euclidean speed. The minimum argument needs only continuity.
-/

/-!
## 7. A normal vector with a chosen sign

Keep the ordered coordinates of Chapter 2. A basis is positive when the
determinant of its coordinate matrix is positive. Define u × v by requiring
w · (u × v) to equal the determinant with rows w,u,v. This determines
each component by testing a coordinate vector w.

Lemma. Interchanging the factors changes the sign, the operation is
linear in each slot, and its result is perpendicular to both inputs.
A nonzero product is equivalent to independent inputs.

Proof. Swapping rows changes determinant sign. Expanding one row proves
linearity, and repeated rows force the two orthogonality identities.
For dependence, the three components are the signed two by two minors.
If all vanish, either the first vector vanishes or its nonzero coordinate
fixes a common proportionality factor. The converse follows by linearity.
-/

theorem scalar_triple_product (u v w : Triple) :
    u ⬝ᵥ (v ⨯₃ w) = Matrix.det ![u, v, w] :=
  triple_product_eq_det u v w

theorem reverse_cross (u v : Triple) : v ⨯₃ u = -(u ⨯₃ v) :=
  (cross_anticomm u v).symm

theorem combine_cross (u v w : Triple) (a b : ℝ) :
    (a • u + b • v) ⨯₃ w = a • (u ⨯₃ w) + b • (v ⨯₃ w) ∧
    w ⨯₃ (a • u + b • v) = a • (w ⨯₃ u) + b • (w ⨯₃ v) := by
  constructor <;> ext i <;> fin_cases i <;> simp [cross_apply] <;> ring

theorem cross_perpendicular (u v : Triple) :
    u ⬝ᵥ (u ⨯₃ v) = 0 ∧ v ⬝ᵥ (u ⨯₃ v) = 0 :=
  ⟨dot_self_cross u v, dot_cross_self u v⟩

theorem regular_columns_iff_cross_ne_zero (u v : Triple) :
    LinearIndependent ℝ ![u, v] ↔ u ⨯₃ v ≠ 0 :=
  crossProduct_ne_zero_iff_linearIndependent.symm

/-!
Lemma. The dot product of two cross products is the determinant of their
pairwise dot products. The iterated product (u × v) × w is the difference
of v scaled by u · w and u scaled by v · w.

Proof. In the first identity expand the two products of sums on the
right. Terms with matching indices cancel. Group the remaining terms by
unordered index pair, yielding three products of minors. For the second,
the first component expands to v₁(u₂w₂ + u₃w₃) − u₁(v₂w₂ + v₃w₃).
Insert the two cancelling first-coordinate terms to complete the dot
products. Cyclic permutation gives both other components.
-/

theorem paired_cross (u v x y : Triple) :
    (u ⨯₃ v) ⬝ᵥ (x ⨯₃ y) = (u ⬝ᵥ x) * (v ⬝ᵥ y) - (u ⬝ᵥ y) * (v ⬝ᵥ x) :=
  cross_dot_cross u v x y

theorem iterated_cross (u v w : Triple) :
    (u ⨯₃ v) ⨯₃ w = (u ⬝ᵥ w) • v - (v ⬝ᵥ w) • u :=
  cross_cross_eq_smul_sub_smul u v w

/-!
Exercise. Decide the orientation of the plane basis (1,3), (4,2) and
the space basis (1,3,5), (2,3,7), (4,8,3).

Hint. Using rows or columns gives the same determinant.

Solution. In dimension two the determinant is 2 − 12 = −10. In dimension
three expand along the first row to obtain −47 + 66 + 20 = 39.
Only the second basis is positive.
-/

theorem exercise_plane_basis_orientation :
    Matrix.det (!![1, 3; 4, 2] : Matrix (Fin 2) (Fin 2) ℝ) = -10 := by
  norm_num [Matrix.det_fin_two]

theorem exercise_space_basis_orientation :
    Matrix.det (!![1, 3, 5; 2, 3, 7; 4, 8, 3] : Matrix (Fin 3) (Fin 3) ℝ) = 39 := by
  rw [Matrix.det_fin_three]
  change (1 : ℝ) * 3 * 3 - 1 * 7 * 8 - 3 * 2 * 3 + 3 * 7 * 4 + 5 * 2 * 8 - 5 * 3 * 4 = 39
  norm_num

/-!
Exercise. Find a normal and the minimum distance from the origin to
the plane v · p + d = 0, where v is nonzero.

Hint. A multiple of v can be found on the plane by solving one equation.

Solution. Subtract the equations at two points. Their difference pairs
to zero with v, so v is normal. Substituting p = λv gives λ = −d/‖v‖².
Its length is |d|/‖v‖. For every other candidate q, Cauchy–Schwarz
gives |d| ≤ ‖v‖ ‖q‖. The distance computation works in any real inner
product space.
-/

theorem plane_normal (v p q : Triple) (d : ℝ)
    (hp : v ⬝ᵥ p + d = 0) (hq : v ⬝ᵥ q + d = 0) :
    v ⬝ᵥ (p - q) = 0 := by
  rw [dotProduct_sub]
  linarith

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem plane_distance (v : E) (d : ℝ) (hv : v ≠ 0) :
    ∃ p : E, ⟪v, p⟫_ℝ + d = 0 ∧ ‖p‖ = |d| / ‖v‖ ∧
      ∀ q : E, ⟪v, q⟫_ℝ + d = 0 → ‖p‖ ≤ ‖q‖ := by
  have hn := norm_pos_iff.mpr hv
  let p : E := (-d / ‖v‖ ^ 2) • v
  have hp : ⟪v, p⟫_ℝ + d = 0 := by
    rw [show p = (-d / ‖v‖ ^ 2) • v from rfl, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hd : ‖p‖ = |d| / ‖v‖ := by
    dsimp [p]
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (sq_nonneg ‖v‖)]
    field_simp
  refine ⟨p, hp, hd, fun q hq => ?_⟩
  rw [hd, div_le_iff₀ hn, mul_comm]
  have he : ⟪v, q⟫_ℝ = -d := by linarith
  simpa only [he, abs_neg] using abs_real_inner_le_norm v q

end Projection

/-!
Workshop. Given a common point p of two planes with independent normals
u,v, describe the entire intersection by one parameter.

Hint. Verify both inclusions. For the harder one, cross a displacement
twice with the candidate direction.

Solution. Put n = u × v. Orthogonality puts p + tn in both planes for
every t. Conversely a common point q gives w = q − p perpendicular to u
and v. Expand w × (u × v) to get zero. Expanding n × (w × n) now gives
(n · n)w = (n · w)n. The coefficient on the left is strictly positive by
independence. Take t = (n · w)/(n · n).
-/

theorem plane_intersection_param (u v p : Triple) (t : ℝ) :
    u ⬝ᵥ (p + t • (u ⨯₃ v)) = u ⬝ᵥ p ∧
    v ⬝ᵥ (p + t • (u ⨯₃ v)) = v ⬝ᵥ p := by
  simp [dotProduct_add, dotProduct_smul, dot_self_cross, dot_cross_self]

theorem intersection_exact (u v p q : Triple) (h : LinearIndependent ℝ ![u,v]) :
    (u ⬝ᵥ q = u ⬝ᵥ p ∧ v ⬝ᵥ q = v ⬝ᵥ p) ↔
      ∃ t : ℝ, q = p + t • (u ⨯₃ v) := by
  constructor
  · rintro ⟨hu, hv⟩
    let n := u ⨯₃ v
    let w := q - p
    have hn : 0 < n ⬝ᵥ n := by
      change 0 < (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v)
      rw [← gram_cross]
      exact (regular_iff_positive u v).mpr h
    have hw : w ⨯₃ n = 0 := by
      unfold n w
      rw [cross_cross_eq_smul_sub_smul', dotProduct_comm (q - p) v,
        dotProduct_sub, dotProduct_sub, hu, hv]
      simp
    have he := cross_cross_eq_smul_sub_smul' n w n
    rw [hw, dotProduct_comm w n] at he
    have hc : (n ⬝ᵥ n) • w = (n ⬝ᵥ w) • n := sub_eq_zero.mp (by
      rw [← he]
      exact map_zero _)
    refine ⟨(n ⬝ᵥ w) / (n ⬝ᵥ n), ?_⟩
    have hw' : w = ((n ⬝ᵥ w) / (n ⬝ᵥ n)) • n := by
      rw [div_eq_inv_mul, mul_smul, ← hc, inv_smul_smul₀ hn.ne']
    exact (show q = p + w by dsimp [w]; abel).trans (congrArg (p + ·) hw')
  · rintro ⟨t, rfl⟩
    exact plane_intersection_param u v p t

/-!
Exercise. Suppose the line p + tu is called parallel to a plane when
it is contained in the plane or disjoint from it. Give the test in
terms of its direction and the normal v.

Hint. Study the set of parameters satisfying the plane equation.

Solution. The equation on the line has slope v · u. Zero slope gives
either all parameters or none. With nonzero slope the unique root is
−(v · p + d)/(v · u), and the parameter one step later is not a root.
-/

theorem line_plane_parallel (p u v : Triple) (d : ℝ) :
    ((∀ t : ℝ, v ⬝ᵥ (p + t • u) + d = 0) ∨
      (∀ t : ℝ, v ⬝ᵥ (p + t • u) + d ≠ 0)) ↔ v ⬝ᵥ u = 0 := by
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  constructor
  · rintro (ha | hn)
    · linarith [ha 0, ha 1]
    · by_contra h
      apply hn (-(v ⬝ᵥ p + d) / (v ⬝ᵥ u))
      rw [div_mul_cancel₀ _ h]
      ring
  · intro h
    by_cases he : v ⬝ᵥ p + d = 0
    · left
      simp [h, he]
    · right
      simp [h, he]

/-!
Scope. The intersection formula assumes a supplied common point. Its
denominator also explains why parallel normals must be treated separately.
-/

/-!
## 8. When a defining equation hides a smooth surface

A graph of a function f assigns height f(x) to each base point x.
A chart is a homeomorphism onto its image, with smooth parametrization
and injective differential. To express the differential, we write L for
the linear map giving the first order change in f.

Theorem. A continuous graph over any set is homeomorphic to that set.
Where f is differentiable, the derivative of the parametrization sends
v to (v,Lv) and is injective.

Proof. Projection to the base undoes the graph map and both are continuous
on their indicated domains. Differentiate the two components separately.
The first component of the result recovers the input, proving injectivity.
-/

section Graphs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def graphChart (f : X → ℝ) (hf : Continuous f) (U : Set X) :
    U ≃ₜ {p : X × ℝ | p.1 ∈ U ∧ p.2 = f p.1} where
  toFun x := ⟨(x, f x), x.property, rfl⟩
  invFun p := ⟨p.val.1, p.property.1⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl p.property.2.symm)
  continuous_toFun := (continuous_subtype_val.prodMk (hf.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _

theorem graph_derivative {f : X → ℝ} {L : X →L[ℝ] ℝ} {x : X}
    (hf : HasFDerivAt f L x) :
    HasFDerivAt (fun y => (y, f y)) ((ContinuousLinearMap.id ℝ X).prod L) x ∧
      Function.Injective ((ContinuousLinearMap.id ℝ X).prod L) := by
  refine ⟨(hasFDerivAt_id x).prodMk hf, ?_⟩
  intro y z h
  exact congrArg Prod.fst h

/-!
Exercise. Determine the affine tangent plane to a graph at (x,f(x)).

Hint. Translate the image of the derivative to the base point on the graph.

Solution. The points in this plane are exactly (x + v,f(x) + Lv).
The first component forces v = y − x, so the equation is z = f(x) +
L(y − x). In two variables, L takes the two components of y − x with the
partial derivatives of f as coefficients.
-/

theorem tangent_graph_equation (f : X → ℝ) (L : X →L[ℝ] ℝ) (x y : X) (z : ℝ) :
    (∃ v : X, (y, z) = (x + v, f x + L v)) ↔ z = f x + L (y - x) := by
  constructor
  · rintro ⟨v, h⟩
    have hy : y = x + v := congrArg Prod.fst h
    have hz : z = f x + L v := congrArg Prod.snd h
    rw [hy, add_sub_cancel_left]
    exact hz
  · intro h
    exact ⟨y - x, Prod.ext (by change y = x + (y - x); rw [add_comm x, sub_add_cancel]) h⟩

/-!
Lemma. For a curve on a level set of f, the derivative of f annihilates
the velocity at every point where both derivatives exist.

Proof. Composing with the curve gives a constant function. Its zero
derivative is L applied to the velocity, by the chain rule.
-/

theorem level_tangent_in_kernel {f : X → ℝ} {L : X →L[ℝ] ℝ}
    {γ : ℝ → X} {t : ℝ} {v : X} {c : ℝ}
    (hf : HasFDerivAt f L (γ t)) (hγ : HasDerivAt γ v t)
    (hc : ∀ s, f (γ s) = c) : L v = 0 := by
  have hd := (hf.comp_hasDerivAt t hγ).deriv
  have he : f ∘ γ = fun _ => c := funext hc
  simpa [he] using hd.symm

end Graphs

/-!
Exercise. Can the zero set of squared height be a regular surface even
though zero is a critical value?

Hint. Use different maps to test the level and the surface.

Solution. Squared height vanishes exactly at height zero. Along the base
directions it is constant and in the height direction the derivative is
twice the height. The full derivative therefore vanishes on the level.
But the surface is the graph of the constant zero function, with a global
smooth chart and injective differential by the graph theorem.
-/

theorem squared_height_zero (p : Triple) : p 2 ^ 2 = 0 ↔ p 2 = 0 :=
  sq_eq_zero_iff

theorem squared_height_derivative_zero {z : ℝ} (hz : z ^ 2 = 0) :
    HasDerivAt (fun x : ℝ => x ^ 2) 0 z := by
  have h := (hasDerivAt_id z).pow 2
  have hz' := sq_eq_zero_iff.mp hz
  simpa [hz'] using! h

theorem critical_height {p : (ℝ × ℝ) × ℝ} (h : p.2 ^ 2 = 0) :
    HasFDerivAt (𝕜 := ℝ) (fun x : (ℝ × ℝ) × ℝ => x.2 ^ 2) 0 p := by
  simpa using! (squared_height_derivative_zero h).comp_hasFDerivAt p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))

theorem flat_chart (p : ℝ × ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ => (x, (0 : ℝ)))
      ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)) p ∧
    Function.Injective ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)) :=
  graph_derivative (hasFDerivAt_const (0 : ℝ) p)

theorem flat_smooth : ContDiff ℝ ⊤ (fun x : ℝ × ℝ => (x, (0 : ℝ))) := by
  fun_prop

/-!
Exercise. Find a smooth bijection with smooth inverse between the plane
and the bowl of height x² + y².

Hint. The vertical projection has no overlapping sheets here.

Solution. Append the polynomial height to the plane coordinates. Mapping
back drops this last coordinate. The compositions are identities since
each point of the bowl already satisfies its height equation. Both
formulas are polynomial on the whole ambient spaces.
-/

theorem paraboloid_smooth :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (p, p.1 ^ 2 + p.2 ^ 2)) ∧
    ContDiff ℝ ⊤ (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) := by
  constructor <;> fun_prop

def paraboloidHomeomorph :
    (ℝ × ℝ) ≃ₜ {p : (ℝ × ℝ) × ℝ | p.2 = p.1.1 ^ 2 + p.1.2 ^ 2} where
  toFun p := ⟨(p, p.1 ^ 2 + p.2 ^ 2), rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl p.property.symm)
  continuous_toFun := paraboloid_smooth.1.continuous.subtype_mk _
  continuous_invFun := paraboloid_smooth.2.continuous.comp continuous_subtype_val

/-!
Workshop. Compute the differential of squared distance from a fixed
point p₀, including when the base point is p₀.

Hint. First work in the ambient space, then test on any surface curve.

Solution. The translation by −p₀ has identity derivative. Differentiate
the inner product of the translated vector with itself to get the linear
functional w ↦ 2(p − p₀) · w. Along any curve through p with velocity w
the same product rule gives this value, so the formula restricts to
tangent directions. At p₀ it vanishes without any division by distance.
-/

theorem squared_distance_differential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p p₀ : E) :
    HasFDerivAt (fun x : E => ‖x - p₀‖ ^ 2) (2 • innerSL ℝ (p - p₀)) p := by
  simpa only [ContinuousLinearMap.comp_id] using
    (hasFDerivAt_sub_const (𝕜 := ℝ) (x := p) p₀).norm_sq

theorem squared_distance_derivative {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {t : ℝ} {w : E} (hγ : HasDerivAt γ w t) (p₀ : E) :
    HasDerivAt (fun s => ‖γ s - p₀‖ ^ 2) (2 * ⟪γ t - p₀, w⟫_ℝ) t := by
  simpa using (hγ.sub (hasDerivAt_const t p₀)).norm_sq

/-!
Scope. Smooth maps on embedded surfaces are exhibited by smooth ambient
formulas and explicit inverse maps on the indicated subsets. The kernel
calculation alone gives only a necessary condition on velocity.
-/

/-!
## 9. Area and the spherical grid

Chapter 2 measured a pair of columns by its Gram determinant. This chapter
uses its nonnegative square root, the area of a parameter parallelogram
of unit sides after applying the differential. Write E,F,G for the two
squared column lengths and their intervening dot product, in that order.

Exercise. Prove that the differential with columns u,v is one-to-one
precisely when their cross product is nonzero.

Hint. What would a nonzero vector in the kernel mean?

Solution. The kernel consists of pairs of coefficients giving a vanishing
linear combination. Thus injectivity means independence. The criterion
of Chapter 7 gives the required test.
-/

theorem regular_differential_iff (u v : Triple) :
    Function.Injective (Fintype.linearCombination ℝ ![u, v]) ↔ u ⨯₃ v ≠ 0 := by
  rw [← linearIndependent_iff_injective_fintypeLinearCombination]
  exact regular_columns_iff_cross_ne_zero u v

def firstE (u : Triple) : ℝ := u ⬝ᵥ u
def firstF (u v : Triple) : ℝ := u ⬝ᵥ v
def firstG (v : Triple) : ℝ := v ⬝ᵥ v

noncomputable def areaDensity (u v : Triple) : ℝ := Real.sqrt (gram u v)

/-!
Exercise. Express graph area as an integral over the projected domain Q.

Hint. Projecting the graph sends its parameter point back to itself.

Solution. The columns are (1,0,fₓ) and (0,1,fᵧ). By Chapter 2 their Gram
determinant is 1 + fₓ² + fᵧ². Taking the nonnegative square root and
integrating over Q proves the formula for area.
-/

theorem graph_area_density (fx fy : ℝ) :
    areaDensity ![1, 0, fx] ![0, 1, fy] = Real.sqrt (1 + fx ^ 2 + fy ^ 2) := by
  rw [areaDensity, graph_gram]

theorem graph_area_integral (Q : Set (ℝ × ℝ)) (fx fy : ℝ × ℝ → ℝ) :
    (∫ p in Q, areaDensity ![1, 0, fx p] ![0, 1, fy p]) =
      ∫ p in Q, Real.sqrt (1 + fx p ^ 2 + fy p ^ 2) := by
  simp only [graph_area_density]

/-!
Exercise. Prove that the antipodal map of the unit sphere is a
diffeomorphism, meaning a smooth bijection with smooth inverse.

Hint. Try the same formula in both directions.

Solution. Negation preserves the squared length of every vector. Thus it
restricts to the unit sphere. Its square is the identity and the ambient
formula is linear and smooth. This provides smooth formulas for the map
and its inverse on the sphere.
-/

theorem antipodal_preserves_sphere (p : Triple) : firstE (-p) = firstE p := by
  simp [firstE]

theorem antipodal_involution : Function.Involutive (fun p : Triple => -p) :=
  neg_neg

theorem antipodal_smooth : ContDiff ℝ ⊤ (fun p : Triple => -p) := by fun_prop

def sphereAntipodal : {p : Triple | firstE p = 1} ≃ₜ {p : Triple | firstE p = 1} where
  toFun p := ⟨-p.val, (antipodal_preserves_sphere p.val).trans p.property⟩
  invFun p := ⟨-p.val, (antipodal_preserves_sphere p.val).trans p.property⟩
  left_inv p := Subtype.ext (neg_neg p.val)
  right_inv p := Subtype.ext (neg_neg p.val)
  continuous_toFun := continuous_subtype_val.neg.subtype_mk _
  continuous_invFun := continuous_subtype_val.neg.subtype_mk _

/-!
Example. Let u be polar angle measured from the positive vertical axis
and v be longitude. The unit sphere has position
(sin u cos v, sin u sin v, cos u). Its coordinate speeds are 1 and
|sin u| and the coordinates meet at right angles away from the poles.

Proof. Differentiate each coordinate, holding the other parameter fixed.
The longitude derivative has zero last coordinate. Its first two products
with the polar derivative cancel. In both squared lengths, simplify the
longitude terms using sin² v + cos² v = 1. This gives E = 1, F = 0,
G = sin² u.
-/

noncomputable def spherePoint (u v : ℝ) : Triple :=
  ![Real.sin u * Real.cos v, Real.sin u * Real.sin v, Real.cos u]

noncomputable def sphereU (u v : ℝ) : Triple :=
  ![Real.cos u * Real.cos v, Real.cos u * Real.sin v, -Real.sin u]

noncomputable def sphereV (u v : ℝ) : Triple :=
  ![-Real.sin u * Real.sin v, Real.sin u * Real.cos v, 0]

theorem sphere_partial_u (u v : ℝ) : HasDerivAt (fun s => spherePoint s v) (sphereU u v) u := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_sin u).mul_const (Real.cos v)
  · exact (Real.hasDerivAt_sin u).mul_const (Real.sin v)
  · exact Real.hasDerivAt_cos u

theorem sphere_partial_v (u v : ℝ) : HasDerivAt (spherePoint u) (sphereV u v) v := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [sphereV, mul_neg, neg_mul] using! (Real.hasDerivAt_cos v).const_mul (Real.sin u)
  · exact (Real.hasDerivAt_sin v).const_mul (Real.sin u)
  · exact hasDerivAt_const v (Real.cos u)

theorem sphere_metric (u v : ℝ) :
    firstE (sphereU u v) = 1 ∧ firstF (sphereU u v) (sphereV u v) = 0 ∧
      firstG (sphereV u v) = Real.sin u ^ 2 := by
  simp only [firstE, firstF, firstG, sphereU, sphereV, Matrix.vec3_dotProduct,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination Real.cos u ^ 2 * Real.sin_sq_add_cos_sq v + Real.sin_sq_add_cos_sq u
  · ring
  · linear_combination Real.sin u ^ 2 * Real.sin_sq_add_cos_sq v

/-!
Workshop. Compute the squared length of a velocity with coefficients a,b.
From the same metric locate all singular parameters and determine the
area density.

Hint. The two directions are orthogonal, but only one has unit speed.

Solution. Substituting the three coefficients into the quadratic form
gives a² + b² sin² u. The determinant is sin² u, so rank is two exactly
when sin u is nonzero and the area density is |sin u|. At a pole the
longitude direction has collapsed.
-/

theorem sphere_velocity (a b u v : ℝ) :
    (a • sphereU u v + b • sphereV u v) ⬝ᵥ (a • sphereU u v + b • sphereV u v) =
      a ^ 2 + b ^ 2 * Real.sin u ^ 2 := by
  obtain ⟨he,hf,hg⟩ := sphere_metric u v
  unfold firstE at he
  unfold firstF at hf
  unfold firstG at hg
  rw [metric_value, he, hf, hg]
  ring

theorem sphere_rank_area (u v : ℝ) :
    (LinearIndependent ℝ ![sphereU u v, sphereV u v] ↔ Real.sin u ≠ 0) ∧
    areaDensity (sphereU u v) (sphereV u v) = |Real.sin u| := by
  obtain ⟨he,hf,hg⟩ := sphere_metric u v
  unfold firstE at he
  unfold firstF at hf
  unfold firstG at hg
  rw [← regular_iff_positive, areaDensity, gram, he, hf, hg]
  simp [Real.sqrt_sq_eq_abs, sq_pos_iff]

/-!
Scope. The graph formula is an equality of integrals of densities. For
finite geometric area the density must be integrable. The spherical
formulas describe the local metric and allow zero density at the poles.
-/

/-!
## 10. Four quadrics and a polar plane

Workshop. Compute the first fundamental forms of four charts. The first
two coordinates always have the shape a r(u) C(v), b r(u) S(v) and the
last coordinate is h(u). Use these choices in order.

1. Ellipsoid. Take r = sin, h = c cos, C = cos, S = sin.
2. Elliptic paraboloid. Take r(u) = u, h(u) = u², C = cos, S = sin.
3. Hyperbolic paraboloid. Keep r(u) = u and h(u) = u² but use C = cosh,
   S = sinh.
4. Two-sheeted hyperboloid. Take r = sinh, h = c cosh, C = cos, S = sin.

Hint. Differentiate once for the whole family. Only the sign of the
angular derivative of C differs between circular and hyperbolic motion.

Solution. Write σ = −1 for circular motion and +1 for hyperbolic motion.
Then C′ = σS and S′ = C. Holding v fixed gives a column
(a r′ C,b r′ S,h′). Holding u fixed gives (a r σ S,b r C,0).
Compute the two squares and their mixed product. In order E,F,G are

* r′²(a²C² + b²S²) + h′²,
* (σa² + b²)rr′CS,
* r²(a²S² + b²C²).

The proof first packages the two derivatives and the three dot products
in a single assertion. This keeps the metric tied to its parametrization.
-/

def ChartMetric (x : ℝ → ℝ → Triple) (u v e f g : ℝ) : Prop :=
  ∃ U V : Triple, HasDerivAt (fun s => x s v) U u ∧ HasDerivAt (x u) V v ∧
    firstE U = e ∧ firstF U V = f ∧ firstG V = g

noncomputable def profile (a b : ℝ) (r h C S : ℝ → ℝ) (u v : ℝ) : Triple :=
  ![a * (r u * C v), b * (r u * S v), h u]

theorem profile_metric (a b : ℝ) {r h C S : ℝ → ℝ} {u v R H σ : ℝ}
    (hr : HasDerivAt r R u) (hh : HasDerivAt h H u)
    (hc : HasDerivAt C (σ * S v) v) (hs : HasDerivAt S (C v) v) (hσ : σ ^ 2 = 1) :
    ChartMetric (profile a b r h C S) u v
      (R ^ 2 * (a ^ 2 * C v ^ 2 + b ^ 2 * S v ^ 2) + H ^ 2)
      ((σ * a ^ 2 + b ^ 2) * r u * R * C v * S v)
      (r u ^ 2 * (a ^ 2 * S v ^ 2 + b ^ 2 * C v ^ 2)) := by
  refine ⟨![a * (R * C v), b * (R * S v), H],
    ![a * (r u * (σ * S v)), b * (r u * C v), 0], ?_, ?_, ?_, ?_, ?_⟩
  · apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (hr.mul_const (C v)).const_mul a
    · exact (hr.mul_const (S v)).const_mul b
    · exact hh
  · apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (hc.const_mul (r u)).const_mul a
    · exact (hs.const_mul (r u)).const_mul b
    · exact hasDerivAt_const v (h u)
  · simp [firstE]
    ring
  · simp [firstF]
    ring
  · simp only [firstG, Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination a ^ 2 * r u ^ 2 * S v ^ 2 * hσ

/-!
For the ellipsoid we substitute R = cos u and H = −c sin u. For the two
paraboloids R = 1 and H = 2u, so each E gains 4u². In the hyperbolic
case the two contributions to F add. On the hyperboloid R = cosh u
and H = c sinh u. The following four certificates give all coefficients
before cancellation of constant factors.
-/

theorem ellipsoid_metric (a b c u v : ℝ) :
    ChartMetric (profile a b Real.sin (fun s => c * Real.cos s) Real.cos Real.sin) u v
      (Real.cos u ^ 2 * (a ^ 2 * Real.cos v ^ 2 + b ^ 2 * Real.sin v ^ 2) +
        (c * -Real.sin u) ^ 2)
      ((-1 * a ^ 2 + b ^ 2) * Real.sin u * Real.cos u * Real.cos v * Real.sin v)
      (Real.sin u ^ 2 * (a ^ 2 * Real.sin v ^ 2 + b ^ 2 * Real.cos v ^ 2)) := by
  exact profile_metric a b (σ := -1) (Real.hasDerivAt_sin u)
    ((Real.hasDerivAt_cos u).const_mul c)
    (by simpa using Real.hasDerivAt_cos v) (Real.hasDerivAt_sin v) (by norm_num)

theorem elliptic_paraboloid_metric (a b u v : ℝ) :
    ChartMetric (profile a b id (fun s => s ^ 2) Real.cos Real.sin) u v
      (1 ^ 2 * (a ^ 2 * Real.cos v ^ 2 + b ^ 2 * Real.sin v ^ 2) + (2 * u) ^ 2)
      ((-1 * a ^ 2 + b ^ 2) * u * 1 * Real.cos v * Real.sin v)
      (u ^ 2 * (a ^ 2 * Real.sin v ^ 2 + b ^ 2 * Real.cos v ^ 2)) := by
  exact profile_metric a b (σ := -1) (H := 2 * u) (hasDerivAt_id u)
    (by simpa using! (hasDerivAt_id u).pow 2)
    (by simpa using Real.hasDerivAt_cos v) (Real.hasDerivAt_sin v) (by norm_num)

theorem hyperbolic_paraboloid_metric (a b u v : ℝ) :
    ChartMetric (profile a b id (fun s => s ^ 2) Real.cosh Real.sinh) u v
      (1 ^ 2 * (a ^ 2 * Real.cosh v ^ 2 + b ^ 2 * Real.sinh v ^ 2) + (2 * u) ^ 2)
      ((1 * a ^ 2 + b ^ 2) * u * 1 * Real.cosh v * Real.sinh v)
      (u ^ 2 * (a ^ 2 * Real.sinh v ^ 2 + b ^ 2 * Real.cosh v ^ 2)) := by
  exact profile_metric a b (σ := 1) (H := 2 * u) (hasDerivAt_id u)
    (by simpa using! (hasDerivAt_id u).pow 2)
    (by simpa using Real.hasDerivAt_cosh v) (Real.hasDerivAt_sinh v) (by norm_num)

theorem hyperboloid_metric (a b c u v : ℝ) :
    ChartMetric (profile a b Real.sinh (fun s => c * Real.cosh s) Real.cos Real.sin) u v
      (Real.cosh u ^ 2 * (a ^ 2 * Real.cos v ^ 2 + b ^ 2 * Real.sin v ^ 2) +
        (c * Real.sinh u) ^ 2)
      ((-1 * a ^ 2 + b ^ 2) * Real.sinh u * Real.cosh u * Real.cos v * Real.sin v)
      (Real.sinh u ^ 2 * (a ^ 2 * Real.sin v ^ 2 + b ^ 2 * Real.cos v ^ 2)) := by
  exact profile_metric a b (σ := -1) (Real.hasDerivAt_sinh u)
    ((Real.hasDerivAt_cosh u).const_mul c)
    (by simpa using Real.hasDerivAt_cos v) (Real.hasDerivAt_sin v) (by norm_num)

/-!
Exercise. Compute the plane metric in coordinates of positive radius
ρ and angle θ with height zero.

Hint. Take the radial function to be the identity and both scale
coefficients equal to one.

Solution. With height derivative zero the radial square is cos² θ +
sin² θ = 1. The mixed coefficient has factor −1 + 1 and vanishes.
The angular square is ρ² times the same trigonometric sum. Thus the
metric is dρ² + ρ² dθ².
-/

theorem polar_metric (ρ θ : ℝ) :
    ChartMetric (profile 1 1 id (fun _ => 0) Real.cos Real.sin) ρ θ 1 0 (ρ ^ 2) := by
  simpa [show Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 by linarith [Real.sin_sq_add_cos_sq θ],
    Real.sin_sq_add_cos_sq] using
    profile_metric 1 1 (σ := -1) (C := Real.cos) (S := Real.sin)
      (hasDerivAt_id ρ) (hasDerivAt_const ρ (0 : ℝ))
      (by simpa using Real.hasDerivAt_cos θ) (Real.hasDerivAt_sin θ) (by norm_num)

/-!
Scope. These are pointwise first fundamental forms. They describe a
surface metric wherever the differential has rank two. The formulas
also evaluate at collapsed parameters and then describe degenerate
quadratic forms. A single hyperboloid chart with positive c reaches
only the upper sheet.
-/

/-!
## 11. Two measurements of curvature

Read this chapter after 3 and 9. In a regular patch let I be the matrix
with rows (E,F), (F,G). Choose a unit normal N. Pair it with the second
derivatives of the patch in the order uu, uv, vv to obtain e,f,g.
They give the second fundamental form II, with rows (e,f), (f,g).
The shape operator S is the linear map satisfying I S = II.
Indeed, differentiating the orthogonality of N to each coordinate
vector, as in Chapter 3, gives the matrix of the negative normal
derivative in this basis. We define Gaussian curvature K as the
determinant of S and mean curvature H as half its trace.

Theorem. Put D = EG − F². When D is nonzero, the shape matrix below
solves I S = II. Its determinant is (eg − f²)/D, and half its trace is
(Ge − 2Ff + Eg)/(2D).

Proof. The inverse of I has diagonal entries G/D and E/D, and both
off-diagonal entries are −F/D. Multiply by II. The products of diagonal
entries of the resulting matrix minus the products of off-diagonal
entries have numerator D(eg − f²) over D². For the trace simply add
the diagonal numerators before dividing by twice D.
-/

noncomputable def shapeMatrix (E F G e f g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(G * e - F * f) / (E * G - F ^ 2), (G * f - F * g) / (E * G - F ^ 2);
     (E * f - F * e) / (E * G - F ^ 2), (E * g - F * f) / (E * G - F ^ 2)]

noncomputable def gaussian (E F G e f g : ℝ) : ℝ :=
  (e * g - f ^ 2) / (E * G - F ^ 2)

noncomputable def mean (E F G e f g : ℝ) : ℝ :=
  (G * e - 2 * F * f + E * g) / (2 * (E * G - F ^ 2))

theorem metric_mul_shape (E F G e f g : ℝ) (h : E * G - F ^ 2 ≠ 0) :
    !![E, F; F, G] * shapeMatrix E F G e f g = !![e, f; f, g] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, shapeMatrix] <;>
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h] <;> ring

theorem shape_determinant (E F G e f g : ℝ) (h : E * G - F ^ 2 ≠ 0) :
    (shapeMatrix E F G e f g).det = gaussian E F G e f g := by
  have hm := congrArg Matrix.det (metric_mul_shape E F G e f g h)
  rw [Matrix.det_mul, Matrix.det_fin_two_of, Matrix.det_fin_two_of, ← pow_two, ← pow_two] at hm
  rw [gaussian, eq_div_iff h, mul_comm]
  exact hm

theorem shape_trace (E F G e f g : ℝ) :
    (shapeMatrix E F G e f g).trace / 2 = mean E F G e f g := by
  simp only [shapeMatrix, mean, Matrix.trace_fin_two_of, ← add_div, div_div]
  rw [mul_comm (E * G - F ^ 2) (2 : ℝ)]
  congr 1
  ring

/-!
Exercise. How do the two curvatures change when the normal is reversed?
Simplify the mean curvature in equal-scale orthogonal coordinates.

Hint. The first form makes no use of the normal.

Solution. The three entries e,f,g change sign together. Their products
in K keep their signs, whereas the numerator of H reverses. For E = G = λ
and F = 0, the numerator of H is λ(e + g) and the denominator is 2λ².
Since λ is positive, H = (e + g)/(2λ).
-/

theorem gaussian_orientation_reversal (E F G e f g : ℝ) :
    gaussian E F G (-e) (-f) (-g) = gaussian E F G e f g := by
  unfold gaussian
  ring

theorem mean_orientation_reversal (E F G e f g : ℝ) :
    mean E F G (-e) (-f) (-g) = -mean E F G e f g := by
  unfold mean
  ring

theorem isothermal_mean (l e f g : ℝ) :
    mean l 0 l e f g = (e + g) / (2 * l) := by
  by_cases h : l = 0
  · simp [h, mean]
  · unfold mean
    field_simp
    ring

/-!
Exercise. At the origin of the graph z = axy, compute both curvatures.

Hint. Evaluate the slopes before attempting to normalize the graph normal.

Solution. Both slopes vanish. The two coordinate vectors are horizontal
unit vectors and we take the upward vertical normal. The pure second
derivatives of axy vanish and the mixed derivative is a. Thus I is
the identity and II has zero diagonal with off-diagonal entries a.
The determinant is −a² and the trace vanishes.
-/

theorem saddle_slopes (a x y : ℝ) :
    HasDerivAt (fun s => a * s * y) (a * y) x ∧
    HasDerivAt (fun s => a * x * s) (a * x) y ∧
    HasDerivAt (fun t => a * t) a y := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using! ((hasDerivAt_id x).const_mul a).mul_const y
  · simpa using! (hasDerivAt_id y).const_mul (a * x)
  · simpa using! (hasDerivAt_id y).const_mul a

theorem saddle_origin_curvatures (a : ℝ) :
    gaussian 1 0 1 0 a 0 = -a ^ 2 ∧ mean 1 0 1 0 a 0 = 0 := by
  norm_num [gaussian, mean]

/-!
Workshop. Average the normal curvature over a half turn, starting at an
arbitrary angle α measured from the first principal direction. Show that
the result is H. At a nonplanar point with H = 0, find perpendicular
asymptotic directions, meaning nonzero directions of zero normal curvature.

Hint. Each squared trigonometric factor has period π. For the second
question work in the orthonormal basis of principal directions.

Solution. Translate the integral to the interval from α to α + π.
The endpoint terms involving the product of sine and cosine cancel
because both factors change sign. Thus each square integrates to π/2.
The average is (k₁ + k₂)/2. When this vanishes, the diagonal vectors
(1,1) and (1,−1) both give second-form value k₁ + k₂ = 0, and their dot
product vanishes.
-/

theorem mean_angular_average_shifted (k₁ k₂ α : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, bending k₁ k₂ (θ + α)) / Real.pi =
      (k₁ + k₂) / 2 := by
  rw [intervalIntegral.integral_comp_add_right]
  unfold bending
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq]
  · simp only [zero_add, add_comm Real.pi α, Real.cos_add_pi, Real.sin_add_pi, neg_mul,
      mul_neg, neg_neg]
    field_simp [Real.pi_ne_zero]
    ring
  · exact (by fun_prop : Continuous (fun θ => k₁ * Real.cos θ ^ 2)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun θ => k₂ * Real.sin θ ^ 2)).intervalIntegrable _ _

theorem minimal_asymptotic_directions (k₁ k₂ : ℝ) (h : k₁ + k₂ = 0) :
    k₁ * (1 : ℝ) ^ 2 + k₂ * (1 : ℝ) ^ 2 = 0 ∧
    k₁ * (1 : ℝ) ^ 2 + k₂ * (-1 : ℝ) ^ 2 = 0 ∧
    (![1, 1] : Fin 2 → ℝ) ⬝ᵥ ![1, -1] = 0 := by
  constructor
  · simpa using! h
  · constructor
    · simpa using! h
    · norm_num [dotProduct, Fin.sum_univ_two]

/-!
Scope. The directional calculation assumes a principal orthonormal
basis. The shape calculation starts with first and second form data
of a regular chart. It gives no existence claim for arbitrary data.
-/

/-!
## 12. The plane in moving coordinates

The second derivatives of a chart generally have tangential and normal
parts. For each of uu, uv and vv, call the two tangential coefficients
the Christoffel symbols for that pair. To compute them, pair the second
derivative with each coordinate vector. Denote the two pairings by p,q.

Lemma. The coefficients x,y are uniquely determined by the two equations
Ex + Fy = p and Fx + Gy = q whenever D = EG − F² is nonzero.

Proof. Multiply the first equation by G and subtract F times the second
to obtain Dx = Gp − Fq. Similarly Dy = Eq − Fp. Substitution verifies
that these expressions give a solution.

Differentiating E,F,G as dot products gives the required right sides.
For uu they are Eᵤ/2 and Fᵤ − Eᵥ/2. For uv they are Eᵥ/2 and Gᵤ/2.
For vv they are Fᵥ − Gᵤ/2 and Gᵥ/2. For instance, differentiating F in
the first direction gives the second uu pairing plus the first uv pairing.
-/

noncomputable def christoffelPair (E F G p q : ℝ) : ℝ × ℝ :=
  ((G * p - F * q) / (E * G - F ^ 2), (E * q - F * p) / (E * G - F ^ 2))

noncomputable def christoffel11 (E F G Eu Ev Fu : ℝ) :=
  christoffelPair E F G (Eu / 2) (Fu - Ev / 2)

noncomputable def christoffel12 (E F G Ev Gu : ℝ) :=
  christoffelPair E F G (Ev / 2) (Gu / 2)

noncomputable def christoffel22 (E F G Gu Fv Gv : ℝ) :=
  christoffelPair E F G (Fv - Gu / 2) (Gv / 2)

theorem christoffel_metric_system (E F G p q : ℝ) (h : E * G - F ^ 2 ≠ 0) :
    let c := christoffelPair E F G p q
    E * c.1 + F * c.2 = p ∧ F * c.1 + G * c.2 = q := by
  dsimp [christoffelPair]
  constructor <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h] <;> ring

theorem christoffel_unique (E F G p q x y : ℝ) (h : E * G - F ^ 2 ≠ 0)
    (hx : E * x + F * y = p) (hy : F * x + G * y = q) :
    christoffelPair E F G p q = (x, y) := by
  apply Prod.ext
  · change (G * p - F * q) / (E * G - F ^ 2) = x
    apply (div_eq_iff h).mpr
    rw [← hx, ← hy]
    ring
  · change (E * q - F * p) / (E * G - F ^ 2) = y
    apply (div_eq_iff h).mpr
    rw [← hx, ← hy]
    ring

/-!
Example. For E = G = λ and F = 0, divide each right side by λ since
the metric is a scalar matrix. The pairs, each over 2λ, have numerators
(λᵤ,−λᵥ), (λᵥ,λᵤ) and (−λᵤ,λᵥ).
-/

theorem isothermal_christoffel (l lu lv : ℝ) (hl : l ≠ 0) :
    christoffel11 l 0 l lu lv 0 = (lu / (2 * l), -lv / (2 * l)) ∧
    christoffel12 l 0 l lv lu = (lv / (2 * l), lu / (2 * l)) ∧
    christoffel22 l 0 l lu 0 lv = (-lu / (2 * l), lv / (2 * l)) := by
  simp [christoffel11, christoffel12, christoffel22, christoffelPair]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp <;> ring

/-!
Workshop. Compute the Christoffel symbols and the intrinsic curvature
of the plane in Cartesian and polar coordinates.

Hint. Chapter 10 gives the polar metric. Track both the derivative and
the product of symbols when computing curvature.

Solution. All Cartesian metric derivatives vanish. Thus all three pairs
are (0,0). In polar coordinates G = r², E = 1 and F = 0. Only the radial
derivative of G is nonzero. After dividing the second pairing by r² the
three pairs are (0,0), (0,1/r), (−r,0).
-/

theorem cartesian_christoffel : christoffelPair 1 0 1 0 0 = (0, 0) := by
  norm_num [christoffelPair]

theorem polar_christoffel (r : ℝ) (hr : r ≠ 0) :
    christoffelPair 1 0 (r ^ 2) 0 0 = (0, 0) ∧
    christoffelPair 1 0 (r ^ 2) 0 r = (0, 1 / r) ∧
    christoffelPair 1 0 (r ^ 2) (-r) 0 = (-r, 0) := by
  refine ⟨by simp [christoffelPair], ?_, ?_⟩
  · apply christoffel_unique _ _ _ _ _ _ _ (by simpa using! pow_ne_zero 2 hr)
    · ring
    · field_simp; ring
  · apply christoffel_unique _ _ _ _ _ _ _ (by simpa using! pow_ne_zero 2 hr)
    · ring
    · ring

/-!
To finish the curvature computation, take a metric du² + r(u)²dv².
The tangential derivative of the v vector along v has coefficients
(−rr′,0). Its tangential covariant derivative along u has first
coefficient −(r′² + rr″). In the reverse order, differentiating the v
vector along u gives (0,r′/r). Taking its covariant derivative along v
gives first coefficient (−rr′)(r′/r). Subtract the latter from the former
and divide by the squared area r². This is the coordinate definition of
sectional curvature for this metric. Cancellation leaves −r″/r.

Both the constant scale one of Cartesian coordinates and the linear
scale of polar coordinates have zero second derivative. Thus both
curvatures vanish. The spherical scale sin u instead has second derivative
−sin u, giving curvature one away from the poles.
-/

noncomputable def warpedCurvature (r dr ddr : ℝ) : ℝ :=
  (-(dr ^ 2 + r * ddr) - (-r * dr) * (dr / r)) / r ^ 2

theorem warped_curvature_formula (r dr ddr : ℝ) (hr : r ≠ 0) :
    warpedCurvature r dr ddr = -ddr / r := by
  unfold warpedCurvature
  field_simp
  ring

theorem cartesian_plane_flat : warpedCurvature 1 0 0 = 0 := by
  norm_num [warpedCurvature]

theorem polar_plane_flat (r : ℝ) (hr : r ≠ 0) :
    warpedCurvature r 1 0 = 0 := by simp [warped_curvature_formula r 1 0 hr]

theorem sphere_warped_curvature (u : ℝ) (hu : Real.sin u ≠ 0) :
    warpedCurvature (Real.sin u) (Real.cos u) (-Real.sin u) = 1 := by
  rw [warped_curvature_formula _ _ _ hu, neg_neg, div_self hu]

/-!
Exercise. In geodesic polar coordinates the metric is dρ² + G dθ².
Derive the two scalar equations for a geodesic, allowing G to depend on
both coordinates.

Hint. The mixed derivative occurs twice in the acceleration.

Solution. A geodesic has zero tangential acceleration. Differentiate
its coordinate velocity times the two basis vectors. This adds to
(ρ″,θ″) the three tangential pairs weighted by ρ′², 2ρ′θ′ and θ′².
The first pair is zero, the mixed pair is (0,Gρ/(2G)) and the last
pair is (−Gρ/2,Gθ/(2G)). Thus ρ″ − Gρ θ′²/2 = 0 and
θ″ + (Gρ/G)ρ′θ′ + Gθ θ′²/(2G) = 0.
-/

theorem polar_geodesic_equations (G Gr Gθ r' θ' r'' θ'' : ℝ) (hG : G ≠ 0) :
    (r'' + (christoffelPair 1 0 G (-Gr / 2) (Gθ / 2)).1 * θ' ^ 2 = 0 ∧
      θ'' + 2 * (christoffelPair 1 0 G 0 (Gr / 2)).2 * r' * θ' +
        (christoffelPair 1 0 G (-Gr / 2) (Gθ / 2)).2 * θ' ^ 2 = 0) ↔
    (r'' - Gr / 2 * θ' ^ 2 = 0 ∧ θ'' + Gr / G * r' * θ' + Gθ / (2 * G) * θ' ^ 2 = 0) := by
  have h₁ : christoffelPair 1 0 G (-Gr / 2) (Gθ / 2) =
      (-Gr / 2, Gθ / (2 * G)) := by
    apply christoffel_unique _ _ _ _ _ _ _ (by simpa using! hG)
    · ring
    · field_simp; ring
  have h₂ : christoffelPair 1 0 G 0 (Gr / 2) = (0, Gr / (2 * G)) := by
    apply christoffel_unique _ _ _ _ _ _ _ (by simpa using! hG)
    · ring
    · field_simp; ring
  rw [h₁, h₂]
  simp only [neg_div]
  have h₃ : 2 * (Gr / (2 * G)) = Gr / G := by ring
  simp only [sub_eq_add_neg, neg_mul]
  rw [h₃]

/-!
Scope. Each coordinate equation is pointwise and uses a nondegenerate
metric. The polar origin requires another chart. Nonzero symbols by
themselves do not detect curvature, as the two plane calculations show.
-/

/-!
## 13. Turning every kernel vector into a velocity

The level-set lemma in Chapter 8 gave one inclusion. For the reverse
direction we need regularity of the defining equation, as the squared
height example demonstrates. Let f be real-valued on a complete real
normed space X, with strict derivative L at p. Strict differentiability
means that the linear approximation for f(x) − f(y) has error small
compared with ‖x − y‖ as both x and y approach p. Assume L is onto.
Write K for the kernel, the vectors w with Lw = 0.

Theorem. Near p there is a parametrization by K whose derivative at
the parameter origin is inclusion. Its value at zero is p. Its values
at small parameters lie on the level, and every sufficiently close
point of that level is reached.

Proof. The implicit function theorem supplies local coordinates whose
first coordinate is f and whose second coordinate lies in K. The inverse,
with first coordinate held fixed at f(p), is the desired parametrization.
Substitution first into the coordinate map and then into its inverse
gives the two local assertions below. The derivative of the inverse
on a displacement (0,w) is w by the choice of kernel coordinates.
-/

section LevelCharts

open Filter
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem level_chart_preserves_value [CompleteSpace X]
    {f : X → ℝ} {L : X →L[ℝ] ℝ} {p : X}
    (hf : HasStrictFDerivAt f L p) (hr : L.toLinearMap.range = ⊤) :
    ∀ᶠ k : L.toLinearMap.ker in 𝓝 0,
      f (hf.implicitFunction f L hr (f p) k) = f p := by
  have h : Tendsto (fun k : L.toLinearMap.ker => (f p, k)) (𝓝 0) (𝓝 (f p, 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact h.eventually (hf.map_implicitFunction_eq hr)

theorem level_chart_recovers_nearby_points [CompleteSpace X]
    {f : X → ℝ} {L : X →L[ℝ] ℝ} {p : X}
    (hf : HasStrictFDerivAt f L p) (hr : L.toLinearMap.range = ⊤) :
    ∀ᶠ x in 𝓝 p, f x = f p →
      hf.implicitFunction f L hr (f p) (hf.implicitToOpenPartialHomeomorph f L hr x).2 = x := by
  filter_upwards [hf.eq_implicitFunction hr] with x hx he
  rwa [he] at hx

/-!
Exercise. Characterize every possible velocity at p of a curve lying
locally in this level. Express the resulting affine tangent plane in
three dimensions.

Hint. A straight line in K need not stay on the original level when
translated by p. Use the inverse coordinates to bend it back.

Solution. If γ(0) = p and γ stays on the level near zero, the derivative
of f composed with γ is zero. The chain rule gives Lγ′(0) = 0. For
the converse, start from w in K. The line t ↦ tw passes through zero in K
with derivative w. Compose with the level parametrization. The resulting
curve passes through p and has velocity w since the differential is
inclusion. Continuity of the line keeps it inside the chart for small t.
Therefore the affine tangent plane is precisely L(q − p) = 0. In three
coordinates each partial derivative of f multiplies the corresponding
coordinate difference.
-/

theorem regular_level_velocities [CompleteSpace X] {f : X → ℝ} {L : X →L[ℝ] ℝ} {p w : X}
    (hf : HasStrictFDerivAt f L p) (hr : L.toLinearMap.range = ⊤) :
    (∃ γ : ℝ → X, γ 0 = p ∧ HasDerivAt γ w 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), f (γ t) = f p) ↔ L w = 0 := by
  constructor
  · rintro ⟨γ, h0, hγ, he⟩
    have hc : f ∘ γ =ᶠ[𝓝 (0 : ℝ)] (fun _ => f p) := he
    have hd := (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h0.symm).deriv
    rw [hc.deriv_eq, deriv_const] at hd
    exact hd.symm
  · intro hw
    let v : L.toLinearMap.ker := ⟨w, hw⟩
    let line : ℝ → L.toLinearMap.ker := fun t => t • v
    have h0 : line 0 = 0 := zero_smul ℝ v
    have hl : HasDerivAt line v 0 := by
      simpa using! (hasDerivAt_id (0 : ℝ)).smul_const v
    refine ⟨hf.implicitFunction f L hr (f p) ∘ line, ?_, ?_, ?_⟩
    · rw [Function.comp_apply, h0, hf.implicitFunction_apply_image hr]
    · exact (hf.to_implicitFunction hr).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm
    · have ht : Tendsto line (𝓝 0) (𝓝 0) := by
        simpa only [h0] using hl.continuousAt.tendsto
      exact ht.eventually (level_chart_preserves_value hf hr)



/-!
Workshop. Determine the tangent planes of the hyperboloid x² + y² − z² = 1
at the points of height zero. Prove that each is parallel to the vertical
axis.

Hint. The derivative of the vertical term vanishes at those base points.

Solution. At (a,b,0) the differential takes (h,k,l) to 2ah + 2bk.
It sends (a/2,b/2,0) to 1 because a² + b² = 1, hence is onto. Apply
the preceding tangent criterion and cancel two. At (x,y,z) we obtain
ax + by = 1. The height is unrestricted, and the vertical direction is
in the kernel.
-/

theorem waist_plane (a b x y : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    (2 * a * (x - a) + 2 * b * (y - b) = 0 ↔ a * x + b * y = 1) ∧
    2 * a * (a / 2) + 2 * b * (b / 2) = 1 ∧
    2 * a * 0 + 2 * b * 0 = 0 := by
  exact ⟨by constructor <;> intro he <;> nlinarith, by nlinarith, by ring⟩

noncomputable def waistFunctional (a b : ℝ) : Triple →L[ℝ] ℝ :=
  (2 * a) • (ContinuousLinearMap.proj 0 : Triple →L[ℝ] ℝ) +
    (2 * b) • (ContinuousLinearMap.proj 1 : Triple →L[ℝ] ℝ)

def waistQuadratic (q : Triple) : ℝ := q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2

theorem waist_strict_derivative (a b : ℝ) :
    HasStrictFDerivAt waistQuadratic (waistFunctional a b) ![a,b,0] := by
  let p : Triple := ![a,b,0]
  have h (i : Fin 3) := (hasStrictFDerivAt_apply (𝕜 := ℝ) i p).pow 2
  simpa [p, waistFunctional, two_smul, two_mul] using! ((h 0).add (h 1)).sub (h 2)

theorem waist_tangent (a b : ℝ) (q : Triple) (h : a ^ 2 + b ^ 2 = 1) :
    (∃ γ : ℝ → Triple, γ 0 = ![a,b,0] ∧ HasDerivAt γ (q - ![a,b,0]) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), waistQuadratic (γ t) = 1) ↔ a * q 0 + b * q 1 = 1 := by
  have hr : (waistFunctional a b).toLinearMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro t
    refine ⟨![t * (a / 2), t * (b / 2), 0], ?_⟩
    change waistFunctional a b ![t * (a / 2), t * (b / 2), 0] = t
    simp [waistFunctional]
    linear_combination t * h
  have he := regular_level_velocities (w := q - ![a,b,0]) (waist_strict_derivative a b) hr
  have hp : waistQuadratic ![a,b,0] = 1 := by simp [waistQuadratic, h]
  rw [hp] at he
  rw [he]
  exact (waist_plane a b (q 0) (q 1) h).1

end LevelCharts

/-!
Scope. The kernel characterization uses strict differentiability and
surjectivity at the point itself. The hyperboloid computation evaluates
the affine equation after differentiating the quadratic polynomial.
-/

end MathBooks.Curves
