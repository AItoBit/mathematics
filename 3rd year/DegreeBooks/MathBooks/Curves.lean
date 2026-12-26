-- Adapted and extended proofs from AItoBit/mathematics, third year, differential geometry.
-- Source revision 18864285e68a6fa27bd9a294659cf79518f14324 (Apache-2.0).
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
curvatures.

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
curvature along the geodesic. The normalized initial conditions u(0) = 0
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

end MathBooks.Curves
