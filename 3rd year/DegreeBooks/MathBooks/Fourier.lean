-- Adapted and extended Lean proofs from AItoBit/mathematics, third year.
-- Source revision 18864285e68a6fa27bd9a294659cf79518f14324 (Apache-2.0).
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination

namespace MathBooks.Fourier

open Filter MeasureTheory
open scoped Topology Real FourierTransform InnerProductSpace

/-!
# Fourier analysis

A string vibrates while its endpoints stay fixed. A microphone samples a note
at finitely many times. Which frequencies can explain the signal, and what
does it mean to reconstruct it? Our answers depend on the domain and on
whether error is measured pointwise, uniformly or in mean square.

Reading routes. For vibrations and periodic signals, follow Chapters 1 to 4.
For continuous spectra, read Chapters 2, 3, 5 and 6. For finite observations
and arithmetic, read Chapters 2, 4, 7 and 8. Try each workshop before revealing
the hint and solution. Chapter 9 develops the complex arithmetic used in
the opening examples. Chapters 10, 11 and 12 extend the periodic, continuous
and finite routes respectively. Chapters 13 to 15 apply these tools
to the plucked string, wave energy and Gaussian sampling.

Prerequisites. We assume differential and integral calculus, complex arithmetic,
linear algebra and the basic convergence theorems for integrals. We write i
for the imaginary unit. A complex exponential exp(iθ) has modulus one and
multiplies by adding angles, with period 2π in θ. The complex norm is modulus.
An integral of a complex function integrates its two real components.

Conventions. Frequency is measured in cycles. Analysis uses the negative phase
and synthesis the positive phase. A positive integer frequency describes that
many cycles per period. Lean writes scalar multiplication as •, the set of
natural numbers as ℕ starting at zero, and the set of integers as ℤ. Every
chapter states which normalizations and background results its proofs use.
-/

/-!
## 1. Waves and reflection

Imagine reflecting a string across each fixed endpoint. To study a candidate
displacement, define u at position x and time t as the average of f at x + t
and x − t, plus half the difference of G at these two points. This is
d'Alembert's expression for unit speed.

Scope. We check the initial displacement and the boundary conditions directly.
We then prove the differential equation for a general sum of twice
differentiable traveling profiles. The reflection identities are algebraic
and allow every real value of L, including the degenerate value zero.
-/

noncomputable def dAlembert (f G : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (f (x + t) + f (x - t) + (G (x + t) - G (x - t))) / 2

/-!
Example. At time zero the candidate displacement recovers f.

Proof. Both arguments equal x. The G terms cancel, leaving twice f at x
divided by two.
-/

theorem initial_displacement (f G : ℝ → ℝ) (x : ℝ) : dAlembert f G x 0 = f x := by
  simp [dAlembert]

/-!
Lemma. An odd function invariant under shifting by 2L takes opposite values
at L + t and L − t.

Proof. Reflect L − t about zero and shift the result by 2L to obtain L + t.
Reflection changes the sign, and the shift leaves the value unchanged.
-/

theorem odd_periodic_reflection (f : ℝ → ℝ) (L t : ℝ)
    (ho : ∀ x, f (-x) = -f x) (hp : ∀ x, f (x + 2 * L) = f x) :
    f (L + t) = -f (L - t) := by
  rw [show L + t = -(L - t) + 2 * L by ring, hp, ho]

/-!
Exercise. Determine the analogous reflection rule for an even function G.

Hint. Write L + t using the negative of L − t.

Solution. The same reflection followed by the same shift preserves the value
in both steps. Thus G agrees at the two points.
-/

theorem even_periodic_reflection (G : ℝ → ℝ) (L t : ℝ)
    (he : ∀ x, G (-x) = G x) (hp : ∀ x, G (x + 2 * L) = G x) :
    G (L + t) = G (L - t) := by
  rw [show L + t = -(L - t) + 2 * L by ring, hp, he]

/-!
Theorem. If f is odd and G even, both invariant under shifting by 2L,
the candidate displacement vanishes at both endpoints zero and L at every time.

Proof. At zero, oddness cancels the f terms and evenness cancels the G terms.
At L, apply the preceding two reflection rules to the corresponding sums
and differences.
-/

theorem fixed_endpoints (f G : ℝ → ℝ) (L t : ℝ)
    (hfo : ∀ x, f (-x) = -f x) (hfp : ∀ x, f (x + 2 * L) = f x)
    (hGe : ∀ x, G (-x) = G x) (hGp : ∀ x, G (x + 2 * L) = G x) :
    dAlembert f G 0 t = 0 ∧ dAlembert f G L t = 0 := by
  constructor
  · simp [dAlembert, hfo, hGe]
  · rw [dAlembert, odd_periodic_reflection f L t hfo hfp,
      even_periodic_reflection G L t hGe hGp]
    ring

/-!
Lemma. For the sum F(x + t) + G(x − t) the time derivative is the
difference of the two profile derivatives evaluated at their respective arguments.

Proof. Hold position fixed. The inner maps have derivatives one and negative
one. Apply the chain rule to each term and add.
-/

theorem traveling_time_derivative (F G : ℝ → ℝ) (x t a b : ℝ)
    (hF : HasDerivAt F a (x + t)) (hG : HasDerivAt G b (x - t)) :
    HasDerivAt (fun s => F (x + s) + G (x - s)) (a - b) t := by
  have hplus := (hasDerivAt_id t).const_add x
  have hminus := (hasDerivAt_id t).const_sub x
  have h := (hF.comp t hplus).add (hG.comp t hminus)
  simpa [Function.comp_def, id, sub_eq_add_neg] using! h

/-!
Lemma. The position derivative of the same sum is the sum of the two
profile derivatives.

Proof. Hold time fixed. Now both inner maps have derivative one. The chain
rule contributes the same sign to both terms.
-/

theorem traveling_space_derivative (F G : ℝ → ℝ) (x t a b : ℝ)
    (hF : HasDerivAt F a (x + t)) (hG : HasDerivAt G b (x - t)) :
    HasDerivAt (fun s => F (s + t) + G (s - t)) (a + b) x := by
  have hplus := (hasDerivAt_id x).add_const t
  have hminus := (hasDerivAt_id x).sub_const t
  have h := (hF.comp x hplus).add (hG.comp x hminus)
  simpa [Function.comp_def, id] using! h

/-!
Workshop. Show that the second time derivative equals the second space
derivative for twice differentiable profiles F and G.

Hint. Keep both signs from differentiating G with respect to time.

Solution. The first time derivative contains the negative of the derivative
of G. On differentiating in time again the inner map gives a second minus,
so the two second derivatives add. Two differentiations in space also give
their sum, evaluated at the same two arguments. This is the unit-speed
wave equation.
-/

theorem traveling_wave_equation (F G F₁ G₁ F₂ G₂ : ℝ → ℝ)
    (hF : ∀ s, HasDerivAt F (F₁ s) s) (hG : ∀ s, HasDerivAt G (G₁ s) s)
    (hF₁ : ∀ s, HasDerivAt F₁ (F₂ s) s) (hG₁ : ∀ s, HasDerivAt G₁ (G₂ s) s)
    (x t : ℝ) :
    deriv (fun s => deriv (fun v => F (x + v) + G (x - v)) s) t =
      deriv (fun s => deriv (fun v => F (v + t) + G (v - t)) s) x := by
  have ht : (fun s => deriv (fun v => F (x + v) + G (x - v)) s) =
      fun s => F₁ (x + s) - G₁ (x - s) := by
    funext s
    exact (traveling_time_derivative F G x s _ _ (hF _) (hG _)).deriv
  have hx : (fun s => deriv (fun v => F (v + t) + G (v - t)) s) =
      fun s => F₁ (s + t) + G₁ (s - t) := by
    funext s
    exact (traveling_space_derivative F G s t _ _ (hF _) (hG _)).deriv
  have hp := (hF₁ (x + t)).comp t ((hasDerivAt_id t).const_add x)
  have hm := (hG₁ (x - t)).comp t ((hasDerivAt_id t).const_sub x)
  have htime : HasDerivAt (fun s => F₁ (x + s) - G₁ (x - s))
      (F₂ (x + t) + G₂ (x - t)) t := by
    simpa [Function.comp_def, id, sub_eq_add_neg] using! hp.sub hm
  rw [ht, hx, htime.deriv,
    (traveling_space_derivative F₁ G₁ x t _ _ (hF₁ _) (hG₁ _)).deriv]

/-!
## 2. Periodic signals and kernels

The circle of period T identifies real numbers differing by an integer
multiple of T. Integrals on it use normalized length, ordinary integration
over one period divided by T. The mode eₙ at x is exp(2πinx/T).
The coefficient at n of a continuous signal f is the integral of f times e₋ₙ.
A finite synthesis adds the chosen modes multiplied by these coefficients.
Its kernel is the sum of the same modes with coefficients one.

Scope. We first use finite sums and continuous functions on a positive-period
circle. The centered sum is also studied as an algebraic expression. Division
by zero in Lean returns zero, so we distinguish the formula's values from its
interpretation as a kernel.
-/

noncomputable def finiteKernel {T : ℝ} (s : Finset ℤ) (x : AddCircle T) : ℂ :=
  ∑ n ∈ s, fourier n x

/-!
Theorem. Finite synthesis at x equals the integral of f at y times the
kernel at x − y. This averaging operation is convolution.

Proof. The integrands are continuous on a compact circle, so integrate the
finite sum term by term. The mode at x − y factors into eₙ at x times e₋ₙ
at y. Pull out the first factor. The remaining integral is the nth
coefficient. Adding recovers the synthesis formula.
-/

theorem finite_partial_sum_convolution {T : ℝ} [Fact (0 < T)]
    (f : C(AddCircle T, ℂ)) (s : Finset ℤ) (x : AddCircle T) :
    (∑ n ∈ s, fourierCoeff f n * fourier n x) =
      ∫ y : AddCircle T, f y * finiteKernel s (x - y) ∂AddCircle.haarAddCircle := by
  unfold finiteKernel
  simp_rw [Finset.mul_sum]
  have hint (n : ℤ) :
      Integrable (fun y : AddCircle T => f y * fourier n (x - y)) AddCircle.haarAddCircle := by
    have hc : Continuous (fun y : AddCircle T => f y * fourier n (x - y)) :=
      f.continuous.mul ((fourier n).continuous.comp (continuous_const.sub continuous_id))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum s (fun n _ => hint n)]
  apply Finset.sum_congr rfl
  intro n _
  have hchar (y : AddCircle T) : fourier n (x - y) = fourier n x * fourier (-n) y := by
    simp only [fourier_apply, sub_eq_add_neg, zsmul_add, neg_smul, zsmul_neg, AddCircle.toCircle_add, Circle.coe_mul]
  simp_rw [hchar, show ∀ y : AddCircle T, f y * (fourier n x * fourier (-n) y) =
    fourier n x * (fourier (-n) y * f y) from fun y => by ring]
  rw [integral_const_mul, fourierCoeff]
  simp only [smul_eq_mul]
  ring

/-!
For a nonzero complex phase z the sum from frequency −N to N is the
ordinary geometric sum from zero to 2N divided by z raised to N. Call
this the centered Dirichlet expression. The next algebraic identities hold
over any field with the stated conventions.
-/

def dirichletLaurent {K : Type*} [Field K] (N : ℕ) (z : K) : K :=
  (∑ j ∈ Finset.range (2 * N + 1), z ^ j) / z ^ N

/-!
Lemma. For z different from one the centered expression is the difference
between z raised to 2N + 1 and one divided by the product of z − 1 and z
raised to N.

Proof. Multiplying the ordinary geometric sum by z − 1 cancels all
intermediate powers. Divide by the nonzero factor and combine the two
divisions. If z is zero and N positive both displayed quotients use Lean's
zero convention.
-/

theorem dirichlet_geometric_form {K : Type*} [Field K] (N : ℕ) (z : K) (hz : z ≠ 1) :
    dirichletLaurent N z = (z ^ (2 * N + 1) - 1) / ((z - 1) * z ^ N) := by
  unfold dirichletLaurent
  rw [geom_sum_eq hz, div_div]

/-!
Example. Evaluate the centered expression at z = 1.

Proof. The original sum contains 2N + 1 copies of one and the denominator
equals one. This calculation avoids the singular geometric quotient.
-/

theorem dirichlet_value_at_one {K : Type*} [Field K] (N : ℕ) :
    dirichletLaurent N (1 : K) = (2 * N + 1 : ℕ) := by
  simp [dirichletLaurent]

/-!
A second kernel used in averaging is the Fejér kernel. For N positive
and sin(x/2) nonzero its sine formula divides sin²(Nx/2) by N sin²(x/2).
We study that quotient directly, leaving its removable singularities aside.
-/

noncomputable def fejerClosed (N : ℕ) (x : ℝ) : ℝ :=
  Real.sin ((N : ℝ) * x / 2) ^ 2 / ((N : ℝ) * Real.sin (x / 2) ^ 2)

/-!
Exercise. Prove nonnegativity of the sine quotient.

Hint. Check the signs of both factors in the denominator.

Solution. Both squares and the natural number N are nonnegative. Their
quotient is nonnegative, including at the zero denominator under Lean's
division convention.
-/

theorem fejer_closed_nonnegative (N : ℕ) (x : ℝ) : 0 ≤ fejerClosed N x := by
  unfold fejerClosed
  positivity

/-!
Workshop. Suppose sin²(x/2) is bounded below by a positive constant c and
N is positive. Bound the quotient by a quantity independent of x.

Hint. Use the other trigonometric square to bound the numerator.

Solution. The sine and cosine squares sum to one, so the numerator is at
most one. The denominator is at least Nc, strictly positive. Dividing and
reversing the denominator comparison gives the bound 1/(Nc).
-/

theorem fejer_closed_bound {N : ℕ} {x c : ℝ} (hN : 0 < N) (hc : 0 < c)
    (hx : c ≤ Real.sin (x / 2) ^ 2) : fejerClosed N x ≤ 1 / ((N : ℝ) * c) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hm : Real.sin ((N : ℝ) * x / 2) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq ((N : ℝ) * x / 2)]
  unfold fejerClosed
  exact (div_le_div_of_nonneg_right hm (by positivity)).trans
    (one_div_le_one_div_of_le (mul_pos hn hc) (mul_le_mul_of_nonneg_left hx hn.le))

/-!
## 3. Reconstruction in mean square

L² on our circle consists of square-integrable complex functions identified
when equal almost everywhere. Its inner product integrates the conjugate of
the first function times the second. Its squared norm is the integral of
squared modulus. Thus small norm of the error means small mean square error.

Scope. We use Mathlib's Hilbert basis theorem for the circle. It supplies
orthonormality of the integer modes and density of their finite linear
combinations in L². Our sums are symmetric in frequency. Convergence in this
chapter concerns L² classes and gives no pointwise error guarantee.
-/

section Reconstruction

variable {T : ℝ} [Fact (0 < T)]

noncomputable abbrev CircleL2 (T : ℝ) [Fact (0 < T)] :=
  Lp ℂ 2 (AddCircle.haarAddCircle (T := T))

def frequencies (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)

noncomputable def partialSum (f : CircleL2 T) (N : ℕ) : CircleL2 T :=
  ∑ n ∈ frequencies N, fourierCoeff f n • fourierLp 2 n

/-!
Lemma. Every fixed finite set of frequencies is eventually included in
the windows from −N through N. Lean expresses this as convergence to atTop
in the order of finite sets by inclusion.

Proof. Take the maximum of the absolute frequencies, or zero for the empty
set. Every larger window contains each member by the two inequalities
defining absolute value.
-/

theorem frequencies_cofinal : Tendsto frequencies atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro s
  refine ⟨s.sup Int.natAbs, fun N hN n hn => ?_⟩
  have h : n.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hn).trans hN
  simp only [frequencies, Finset.mem_Icc]
  omega

/-!
Lemma. The inner product of the nth basis mode with f equals its nth
Fourier coefficient.

Proof. The conjugate of eₙ is e₋ₙ. Substitution in the inner product gives
the coefficient integral, which is the coordinate in this Hilbert basis.
-/

theorem inner_fourier (f : CircleL2 T) (n : ℤ) :
    @inner ℂ _ _ (fourierLp 2 n) f = fourierCoeff f n := by
  rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply, coe_fourierBasis]

/-!
Example. For any finite choice of modes the sum of their squared coefficient
magnitudes is at most the squared norm of f.

Proof. The finite synthesis is orthogonal to its residual by the coefficient
identity and orthonormality. Pythagoras splits the squared norm into the
squared norms of the synthesis and residual. The former is the sum in the
claim, and the latter is nonnegative.
-/

theorem bessel (f : CircleL2 T) (s : Finset ℤ) :
    (∑ n ∈ s, ‖fourierCoeff f n‖ ^ 2) ≤ ‖f‖ ^ 2 := by
  simpa only [inner_fourier] using
    (orthonormal_fourier (T := T)).sum_inner_products_le (s := s) (x := f)

/-!
Theorem. Symmetric Fourier sums converge to f in L².

Proof. By density choose a finite combination approximating f within any
positive tolerance. Every sufficiently large window contains its frequencies.
The residual of the orthogonal projection is perpendicular to every
combination in that window. Pythagoras therefore makes its norm no greater
than the error of our chosen approximation. This proves convergence.
-/

theorem partialSum_tendsto (f : CircleL2 T) :
    Tendsto (partialSum f) atTop (𝓝 f) :=
  (hasSum_fourier_series_L2 f).comp frequencies_cofinal

/-!
Exercise. Show that the mean square error of symmetric reconstruction
tends to zero.

Hint. Regard subtraction, the norm and squaring as consecutive maps.

Solution. Subtract the converging partial sums from the fixed vector f.
The difference tends to zero. Continuity of the norm and of squaring carries
this limit to zero.
-/

theorem mean_square_error_tendsto_zero (f : CircleL2 T) :
    Tendsto (fun N => ‖f - partialSum f N‖ ^ 2) atTop (𝓝 0) := by
  simpa using ((tendsto_const_nhds (x := f)).sub (partialSum_tendsto f)).norm.pow 2

/-!
Workshop. Account for all the energy of f using only its coefficient
magnitudes.

Hint. The finite energy identity in the example has a residual term.

Solution. In each symmetric window the coefficient energy equals total
energy minus squared error. The latter tends to zero. As every finite
frequency set eventually lies in these windows and every summand is
nonnegative, the window limit is the full sum. It equals the integral
of squared modulus, Parseval's identity.
-/

theorem parseval (f : CircleL2 T) :
    (∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2) =
      ∫ t : AddCircle T, ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle :=
  tsum_sq_fourierCoeff f

end Reconstruction

/-!
## 4. Irrational rotations

Advance a point on the unit circle by γ turns at each step. The kth mode
is multiplied at each step by the phase exp(2πikγ). Starting at zero, the
mode readings are the successive powers of this phase.

Scope. We prove cancellation of each nonconstant mode for an irrational step.
A real number is irrational if it differs from every ratio of two integers
with nonzero denominator. We average the first N readings, beginning at
exponent zero. The initial N = 0 convention cannot affect a limit at infinity.
-/

noncomputable def phase (k : ℤ) (γ : ℝ) : ℂ :=
  Complex.exp ((k : ℂ) * (γ : ℂ) * (2 * Real.pi * Complex.I))

/-!
Example. The one-step phase has modulus one for every frequency and step.

Proof. Its exponent is purely imaginary, so the modulus is the exponential
of zero, namely one.
-/

theorem norm_phase (k : ℤ) (γ : ℝ) : ‖phase k γ‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

/-!
Exercise. For an irrational step and a nonzero integer frequency show that
the one-step phase differs from one.

Hint. Determine when a purely imaginary exponential equals one.

Solution. If the phase equaled one, its exponent would be 2πi times some
integer m. Cancel 2πi to obtain kγ = m. Dividing by the nonzero k expresses
γ as a rational number, a contradiction.
-/

theorem phase_ne_one {k : ℤ} (hk : k ≠ 0) {γ : ℝ} (hγ : Irrational γ) :
    phase k γ ≠ 1 := by
  intro h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  have hπ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have he : (k : ℂ) * (γ : ℂ) = (m : ℂ) := mul_right_cancel₀ hπ hm
  have hr : (k : ℝ) * γ = (m : ℝ) := by exact_mod_cast he
  apply (irrational_iff_ne_rational γ).mp hγ m k hk
  exact (eq_div_iff (by exact_mod_cast hk : (k : ℝ) ≠ 0)).mpr ((mul_comm _ _).trans hr)

/-!
Theorem. For a complex number of modulus one different from one, the
averages of successive powers tend to zero.

Proof. The geometric formula bounds the norm of the sum by two divided by
the distance of the phase from one, since every power has modulus one.
Divide by N for positive N. The resulting bound tends to zero, so the
nonnegative norm tends to zero by squeezing.
-/

theorem geometric_average_tendsto_zero {z : ℂ} (hz : z ≠ 1) (hn : ‖z‖ = 1) :
    Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, z ^ j) / (N : ℂ)) atTop (𝓝 0) := by
  have hb (N : ℕ) : ‖(∑ j ∈ Finset.range N, z ^ j) / (N : ℂ)‖ ≤
      (2 / ‖z - 1‖ : ℝ) / (N : ℝ) := by
    rw [geom_sum_eq hz, norm_div, norm_div, Complex.norm_natCast]
    gcongr
    simpa [norm_pow, hn, one_add_one_eq_two] using norm_sub_le (z ^ N) (1 : ℂ)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hb
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

/-!
Workshop. Compute the limiting average of a nonzero mode sampled along
the irrational rotation starting at zero.

Hint. Combine the two facts about the single step.

Solution. The one-step phase has modulus one and differs from one. The
readings are its powers. The preceding theorem therefore gives zero for
the limiting average.
-/

theorem irrational_rotation_mode_average {k : ℤ} (hk : k ≠ 0) {γ : ℝ}
    (hγ : Irrational γ) :
    Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, phase k γ ^ j) / (N : ℂ)) atTop (𝓝 0) :=
  geometric_average_tendsto_zero (phase_ne_one hk hγ) (norm_phase k γ)

/-!
## 5. From a line to a circle

For an integrable signal f on the line its Fourier transform at ξ is the
integral of f times exp(−2πixξ) against ordinary length. The inverse uses a
positive phase. A Schwartz function is smooth and every derivative, multiplied
by any nonnegative integer power of the argument, remains bounded. In
particular its tails decay faster than any fixed inverse power.

Scope. We use Mathlib's results that Fourier transformation preserves
Schwartz functions and that the real Gaussian exp(−πx²) has integral one.
Lean uses zero for a nonintegrable integral. The formula giving the
transform's definition still holds with that convention.
-/

section Line

/-!
Lemma. The real Fourier integral is the ordinary integral with the negative
exponential phase specified above.

Proof. Expand the Fourier character of the line at x against frequency ξ.
The pairing is multiplication xξ and the character acts on a complex
value by complex multiplication. Substituting these into the integral
gives the stated formula.
-/

theorem transform_formula (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = ∫ x : ℝ, Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * f x := by
  simpa only [smul_eq_mul] using Real.fourier_real_eq_integral_exp_smul f ξ

/-!
Theorem. If f and x times f are integrable, differentiating its transform
amounts to transforming −2πix times f.

Proof. For fixed x differentiate the exponential in ξ. Its derivative
is the same exponential multiplied by −2πix. The difference quotients
are bounded in modulus by 2π times the modulus of x times f, by integrating
the derivative along the real frequency interval. This majorant is integrable.
Dominated convergence moves the derivative inside the integral.
-/

theorem derivative_transform (f : ℝ → ℂ) (hf : Integrable f)
    (hi : Integrable (fun x : ℝ => x • f x)) (ξ : ℝ) :
    HasDerivAt (𝓕 f) (𝓕 (fun x : ℝ => (-2 * π * Complex.I * x) * f x) ξ) ξ := by
  simpa only [smul_eq_mul] using Real.hasDerivAt_fourier hf hi ξ

/-!
Example. The Fourier transform of exp(−πx²) is the same Gaussian.

Proof. Write g for this Gaussian and H for its transform. By the preceding theorem
and the derivative of g, H′ is i times the transform of g′.
Integration by parts gives the transform of g′ as 2πiξH, since the boundary
term vanishes by Gaussian decay. All required integrals converge by
exponential decay. Thus H′ = −2πξH. The derivative of exp(πξ²)H vanishes
and its value at zero is the Gaussian integral one. Solve for H.
-/

theorem gaussian_fixed :
    (𝓕 fun x : ℝ => Complex.exp (-π * (x : ℂ) ^ 2)) =
      fun x : ℝ => Complex.exp (-π * (x : ℂ) ^ 2) := by
  simpa using fourier_gaussian_pi (b := 1) (by simp)

/-!
Exercise. Periodize a Schwartz function by summing its integer translates.
Show that the resulting function equals the synthesis of the integer
samples of the Fourier transform.

Hint. Identify the Fourier coefficients first. Integrate over one period
and translate each piece to the real line.

Solution. On the unit interval the absolute tails are bounded by a constant
times an inverse-square series, so summation is uniform and the sum continuous.
Integrate term by term against an integer mode. Shifting by an integer
preserves the mode, so the pieces of the integral tile the whole line and
give the transform at that integer. The transform is Schwartz, so its sampled
values are absolutely summable. Their synthesis converges uniformly by the
unit modulus bound. It agrees in mean square with the periodized function by
Chapter 3. Two continuous functions equal almost everywhere here agree
everywhere because every nonempty open arc has positive length.
-/

theorem poisson_periodization (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    (∑' n : ℤ, f (x + n)) =
      ∑' n : ℤ, 𝓕 (f : ℝ → ℂ) n * fourier n (x : UnitAddCircle) :=
  f.tsum_eq_tsum_fourier x

/-!
Workshop. Show that the sum of the values of a Schwartz function on the
integers equals the sum of its transform on the integers.

Hint. Choose the simplest evaluation point for the periodic synthesis.

Solution. Evaluate the preceding identity at zero. Every mode takes the
value one there. The translates on the left are precisely the integer
samples, leaving the two requested sums.
-/

theorem poisson_summation (f : SchwartzMap ℝ ℂ) :
    (∑' n : ℤ, f n) = ∑' n : ℤ, 𝓕 (f : ℝ → ℂ) n := by
  simpa [fourier_eval_zero] using poisson_periodization f 0

end Line

/-!
## 6. Directions and rotations

Let V be a finite-dimensional real inner product space with Euclidean volume.
Replace the product xξ in the one-dimensional transform by the inner product
of x and ξ. A linear isometry here is an invertible linear map preserving
lengths, hence inner products by polarization.

Scope. We study modulation and coordinate changes, including reflections.
As on the line, identities of integrals use Lean's zero convention when a
function is not integrable. Multiplication by a unit phase preserves
absolute integrability, and an isometry preserves Euclidean volume.
-/

section Euclidean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-!
Lemma. The Euclidean transform uses the exponential of −2πi times the
inner product as its integration factor.

Proof. In the definition, substitute the inner product for the real pairing
with a frequency vector. Evaluate the character and write its scalar action
as multiplication by the displayed complex exponential.
-/

theorem euclidean_formula (f : V → ℂ) (ξ : V) :
    𝓕 f ξ = ∫ x : V, Complex.exp (↑(-2 * π * ⟪x, ξ⟫_ℝ) * Complex.I) * f x := by
  simpa only [smul_eq_mul] using Real.fourier_eq' f ξ

/-!
Example. Multiplying the signal by the negative phase of a vector h
gives at ξ the old transform evaluated at ξ + h.

Proof. The two exponential factors multiply by adding exponents. Linearity
in the second argument combines the two inner products into the pairing
with ξ + h. The integrands are identical.
-/

theorem modulation (f : V → ℂ) (h ξ : V) :
    𝓕 (fun x => Complex.exp (↑(-2 * π * ⟪x, h⟫_ℝ) * Complex.I) * f x) ξ =
      𝓕 f (ξ + h) := by
  rw [euclidean_formula, euclidean_formula]
  congr 1
  funext x
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [inner_add_right]
  push_cast
  ring

/-!
Exercise. For a linear isometry A compute the transform of f composed
with A at the frequency ξ.

Hint. Substitute y = Ax and move the inverse isometry across the inner product.

Solution. The substitution preserves volume since an orthogonal matrix
has determinant of modulus one. The inner product of the inverse image of
y with ξ equals that of y with Aξ. Thus the result is the transform of f
at Aξ. The same change of variables preserves nonintegrability as well.
-/

theorem transform_isometry (A : V ≃ₗᵢ[ℝ] V) (f : V → ℂ) (ξ : V) :
    𝓕 (f ∘ A) ξ = 𝓕 f (A ξ) :=
  Real.fourier_comp_linearIsometry A f ξ

/-!
Workshop. If f is unchanged by every linear isometry of V onto itself,
prove the same invariance for its transform.

Hint. Evaluate the claimed equality at an arbitrary frequency vector.

Solution. The transformed function at Aξ equals the transform of f composed
with A at ξ by the preceding calculation. The original invariance replaces
the composite with f, so this value equals the transform at ξ.
-/

theorem transform_preserves_orthogonal_invariance (f : V → ℂ)
    (hf : ∀ A : V ≃ₗᵢ[ℝ] V, f ∘ A = f) (A : V ≃ₗᵢ[ℝ] V) :
    (𝓕 f) ∘ A = 𝓕 f := by
  funext ξ
  change 𝓕 f (A ξ) = 𝓕 f ξ
  rw [← transform_isometry A f ξ, hf A]

end Euclidean

/-!
## 7. A finite record

A record of N complex samples is a function on the integers modulo N, written
ZMod N. We require N positive. The basic character sends j to exp(2πij/N).
Its value depends only on the residue because adding N changes the angle by
one full turn. Our coefficient at k is the average of the samples multiplied
by the basic character at −jk.

Scope. Mathlib's discrete Fourier transform uses an unnormalized sum on the
forward pass. We divide by N in the coefficient definition and therefore
reconstruct by an unweighted sum. All sums here are finite.
-/

section Records

open Finset

variable {N : ℕ} [NeZero N]

noncomputable def cyclicCoeff (f : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * ZMod.dft f k

/-!
Example. The coefficient at frequency zero is the arithmetic mean.

Proof. Every exponent at zero frequency is zero, so every character value
is one. Only the sum of the samples and the factor 1/N remain.
-/

theorem dc_coefficient (f : ZMod N → ℂ) :
    cyclicCoeff f 0 = (N : ℂ)⁻¹ * ∑ j, f j := by
  unfold cyclicCoeff
  rw [ZMod.dft_apply_zero]

/-!
Exercise. Find the kth coefficient after adding two records sample by sample.

Hint. Distribute the common complex weight at each sample.

Solution. Multiplication by the phase distributes over addition. Split the
finite sum into two sums and distribute the common factor 1/N. The result
is the sum of the two kth coefficients.
-/

theorem superpose (f g : ZMod N → ℂ) (k : ZMod N) :
    cyclicCoeff (f + g) k = cyclicCoeff f k + cyclicCoeff g k := by
  simp only [cyclicCoeff, map_add, Pi.add_apply, mul_add]

/-!
Theorem. A record is recovered at x by summing over k its coefficient
times the positive character at xk.

Proof. Insert the coefficient formula and exchange the finite sums. The
multiplier of the sample at j is the average over k of the character at
(x − j)k. For x = j every term is one. Otherwise the ratio is different
from one and its Nth power is one, so the geometric sum vanishes. Only
the sample at x remains.
-/

theorem cyclic_inversion (f : ZMod N → ℂ) (x : ZMod N) :
    (∑ k : ZMod N, ZMod.stdAddChar (x * k) * cyclicCoeff f k) = f x := by
  have h := congrFun ((ZMod.dft (N := N) (E := ℂ)).symm_apply_apply f) x
  rw [ZMod.invDFT_apply] at h
  simp only [cyclicCoeff, mul_left_comm (ZMod.stdAddChar _), ← mul_sum]
  simpa only [smul_eq_mul, mul_comm x] using h

/-!
Workshop. Suppose two finite recordings give identical coefficients at every
frequency. Can the two sample lists differ?

Hint. Compare their reconstructions at one sample index.

Solution. Fix x. Replace the first sample by its synthesis, substitute the
given equality at each frequency, then invert the second synthesis. The two
samples agree at every x, proving equality of the records.
-/

theorem same_record {f g : ZMod N → ℂ}
    (h : ∀ k, cyclicCoeff f k = cyclicCoeff g k) : f = g := by
  funext x
  calc
    f x = ∑ k : ZMod N, ZMod.stdAddChar (x * k) * cyclicCoeff f k :=
      (cyclic_inversion f x).symm
    _ = ∑ k : ZMod N, ZMod.stdAddChar (x * k) * cyclicCoeff g k := by simp_rw [h]
    _ = g x := cyclic_inversion g x

end Records

/-!
## 8. Characters and arithmetic progressions

The invertible residues modulo a positive integer q form a finite group
under multiplication. A Dirichlet character is a multiplicative homomorphism
on this group into the nonzero complex numbers, extended by zero to other
residues. Its value at one is one. The principal character is one on units.
The number of units is Euler's totient φ(q).

Scope. We use finite character duality, including that the characters
separate distinct units and number φ(q). For the prime application we use
Mathlib's theorem on infinitely many primes in a unit class. Its analytic
input is the divergence of the sum of log(p)/p over primes in that class.
We explain the implication below. Lean uses the infinitude result directly,
translates it to congruences and deduces the existence of arbitrarily large primes.
-/

section Arithmetic

variable {q : ℕ} [NeZero q]

/-!
Lemma. A nonprincipal character sums to zero over the residues.

Proof. Choose a unit where the value differs from one. Multiplying the
argument by that unit permutes the residues, so the sum stays unchanged.
By multiplicativity it is also multiplied by a scalar different from one.
The only possibility is zero.
-/

theorem nontrivial_character_sum (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    (∑ a : ZMod q, χ a) = 0 :=
  MulChar.sum_eq_zero_of_ne_one hχ

/-!
Theorem. Fix a unit a and any residue b. Sum over the characters the
product of their values at the inverse of a and at b. The result is φ(q)
if a equals b, and zero otherwise.

Proof. For a nonunit b each summand vanishes. At b = a each product is
one. Otherwise b is a distinct unit. Choose a character separating the
two units. Multiplying the character index by this character permutes all
indices and multiplies the sum by the ratio of two distinct nonzero values.
As in the lemma the sum must vanish.
-/

theorem character_orthogonality {a : ZMod q} (ha : IsUnit a) (b : ZMod q) :
    (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ b) = if a = b then (q.totient : ℂ) else 0 :=
  DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b

/-!
Theorem. For coprime natural numbers a and q with q positive, infinitely
many primes lie in the residue class of a modulo q.

Proof. Coprimality makes the residue of a invertible. If only finitely
many primes occurred there, the prime-weighted series in the scope note
would have finite support and hence converge. This contradicts the analytic
divergence theorem for that unit class.
-/

theorem dirichlet_primes (a : ℕ) (ha : a.Coprime q) :
    {p : ℕ | p.Prime ∧ p ≡ a [MOD q]}.Infinite := by
  simpa only [ZMod.natCast_eq_natCast_iff] using
    Nat.infinite_setOfPred_prime_and_eq_mod ((ZMod.isUnit_iff_coprime a q).2 ha)

/-!
Exercise. Given any natural cutoff B, prove that such a progression contains
a prime larger than B.

Hint. How many natural numbers lie at or below B?

Solution. That initial segment has B + 1 members. It cannot contain an
infinite set. Apply the theorem to obtain a prime outside it.
-/

theorem prime_above_in_progression (a : ℕ) (ha : a.Coprime q) (B : ℕ) :
    ∃ p > B, p.Prime ∧ p ≡ a [MOD q] := by
  obtain ⟨p, hp, hb⟩ := Set.infinite_iff_exists_gt.mp (dirichlet_primes a ha) B
  exact ⟨p, hb, hp⟩

/-!
Workshop. Beyond any cutoff find an increasing pair of primes, the first
congruent to one modulo four and the second congruent to three modulo four.

Hint. Use the first prime as the next cutoff.

Solution. One and three are both coprime to four. Apply the preceding
exercise first to the class of one above the given cutoff and then to the
class of three above the first prime. This ensures strict order without
imposing a gap size.
-/

theorem successive_classes (B : ℕ) :
    ∃ p r : ℕ, B < p ∧ p < r ∧ p.Prime ∧ r.Prime ∧ p ≡ 1 [MOD 4] ∧ r ≡ 3 [MOD 4] := by
  obtain ⟨p, hB, hp, h₁⟩ := prime_above_in_progression (q := 4) 1 (by decide) B
  obtain ⟨r, hr, hq, h₃⟩ := prime_above_in_progression (q := 4) 3 (by decide) p
  exact ⟨p, r, hB, hr, hp, hq, h₁, h₃⟩

end Arithmetic

/-!
## 9. Complex amplitudes and phase

Two coordinates suffice to store the strengths of a cosine and a sine.
Draw the first along a horizontal axis and the second along a vertical
axis. The length of the resulting arrow gives the new amplitude. Its
direction specifies how far to shift the cosine.

Scope. We work with complex scalars, then complex sequences indexed
from zero. We treat zero amplitude separately when taking ratios.

Exercise. Interpret the modulus geometrically, identify its zeros and
compute how real scaling affects it. Establish the product and triangle
laws for two complex numbers and find the modulus of a reciprocal.

Hint. Write each squared length as the sum of two coordinate squares.

Solution. The Pythagorean formula gives the distance to the origin and
both squares must vanish for this distance to be zero. A real dilation
multiplies each square by the square of its factor, giving the absolute
value after taking the square root. In a product the coordinates are
xu − yv and xv + yu. Squaring and adding cancels the mixed terms, leaving
the product of squared lengths. For a sum the mixed contribution is
twice the dot product, bounded above by twice the product of lengths
by Cauchy–Schwarz. This gives the square of the desired upper bound.
Finally a nonzero number times its reciprocal has modulus one, so the
reciprocal length is one divided by the original length.
-/

open scoped ComplexConjugate

theorem modulus_distance (z : ℂ) :
    ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) ∧ ‖z‖ = dist z 0 :=
  ⟨Complex.norm_eq_sqrt_sq_add_sq z, (dist_zero_right z).symm⟩

theorem modulus_zero (z : ℂ) : ‖z‖ = 0 ↔ z = 0 := norm_eq_zero

theorem modulus_dilation (a : ℝ) (z : ℂ) : ‖(a : ℂ) * z‖ = |a| * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

theorem modulus_product_sum (z w : ℂ) :
    ‖z * w‖ = ‖z‖ * ‖w‖ ∧ ‖z + w‖ ≤ ‖z‖ + ‖w‖ :=
  ⟨norm_mul _ _, norm_add_le _ _⟩

theorem modulus_reciprocal (z : ℂ) : ‖1 / z‖ = 1 / ‖z‖ := by
  rw [norm_div, norm_one]

/-!
Exercise. Describe conjugation as a motion of the plane. Find the
product of a number with its conjugate and invert a point on the unit
circle.

Hint. Use the difference of two squares and the square of the imaginary
unit.

Solution. Conjugation keeps the horizontal coordinate and negates the
vertical one. It is reflection in the horizontal axis. Multiplication by
the reflected point gives x² − (iy)² = x² + y², the squared modulus. On
the unit circle the product is one, which identifies the inverse.
-/

theorem conjugate_reflects (z : ℂ) :
    (conj z).re = z.re ∧ (conj z).im = -z.im := by simp

theorem conjugate_product (z : ℂ) : z * conj z = (‖z‖ : ℂ) ^ 2 :=
  Complex.mul_conj' z

theorem unit_circle_inverse (z : ℂ) (h : ‖z‖ = 1) : 1 / z = conj z := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [conjugate_product, h]
  simp

/-!
Workshop. A complex sequence converges to w when its distances from
w tend to zero. A Cauchy sequence has all pairs of sufficiently late
terms arbitrarily close. Prove uniqueness of a limit and equivalence
of convergence with the Cauchy property. Then prove convergence of a
series whose term lengths have a summable real majorant.

Hint. Bound both coordinate differences by the length of the difference.
For a series compare tails.

Solution. Two proposed limits lie within twice any positive tolerance
of one another by comparing both to the same late term. Hence they
coincide. Comparing two late terms to a common limit proves the Cauchy
condition in the same way. Conversely each coordinate of a Cauchy
sequence is real Cauchy and therefore converges. The Euclidean length
formula combines their limits. For the series, any finite tail has
length at most the sum of the corresponding majorant terms by the
triangle inequality. These bounds become arbitrarily small. Completeness
gives the limit, even when finite sums are taken in arbitrary order.
-/

theorem complex_limit_unique {u : ℕ → ℂ} {a b : ℂ}
    (ha : Tendsto u atTop (𝓝 a)) (hb : Tendsto u atTop (𝓝 b)) : a = b :=
  tendsto_nhds_unique ha hb

theorem complex_cauchy (u : ℕ → ℂ) :
    (∃ z, Tendsto u atTop (𝓝 z)) ↔ CauchySeq u := by
  constructor
  · rintro ⟨z, hz⟩
    exact hz.cauchySeq
  · exact cauchySeq_tendsto_of_complete

theorem complex_series_comparison {z : ℕ → ℂ} {a : ℕ → ℝ}
    (ha : Summable a) (hz : ∀ n, ‖z n‖ ≤ a n) : Summable z :=
  Summable.of_norm_bounded ha hz

/-!
Exercise. Combine a cosine of angular frequency c weighted by a and
a sine of the same frequency weighted by b into one shifted cosine.
Determine both trigonometric coordinates of its phase.

Hint. Regard a and b as the Cartesian coordinates of one complex point.

Solution. Take the phase φ to be its argument and A to be its length.
The horizontal and vertical projections are A cos φ = a and A sin φ = b.
Divide by A to obtain the phase coordinates whenever A is nonzero.
Expanding the cosine of ct − φ and multiplying through by A produces
the required sum. If A is zero both coefficients vanish and the identity
survives with any choice of phase.
-/

theorem amplitude_phase (a b c : ℝ) :
    let A := Real.sqrt (a ^ 2 + b ^ 2)
    ∃ φ : ℝ, (A ≠ 0 → Real.cos φ = a / A ∧ Real.sin φ = b / A) ∧
      ∀ t : ℝ, a * Real.cos (c * t) + b * Real.sin (c * t) =
        A * Real.cos (c * t - φ) := by
  let z : ℂ := a + b * Complex.I
  let A := Real.sqrt (a ^ 2 + b ^ 2)
  have hc : A * Real.cos z.arg = a := by
    simpa [z, A, Complex.norm_add_mul_I] using Complex.norm_mul_cos_arg z
  have hs : A * Real.sin z.arg = b := by
    simpa [z, A, Complex.norm_add_mul_I] using Complex.norm_mul_sin_arg z
  refine ⟨z.arg, fun h => ⟨(eq_div_iff h).mpr ((mul_comm _ _).trans hc),
    (eq_div_iff h).mpr ((mul_comm _ _).trans hs)⟩, ?_⟩
  intro t
  change _ = A * Real.cos (c * t - z.arg)
  rw [Real.cos_sub]
  calc
    _ = (A * Real.cos z.arg) * Real.cos (c * t) +
        (A * Real.sin z.arg) * Real.sin (c * t) := by rw [hc, hs]
    _ = _ := by ring

/-!
## 10. The price of changing a coefficient

Scope. Use the circle of period T with total measure one. We return to
the notation of Chapter 3. Elements of L² are classes of functions equal
almost everywhere. Only the continuous statements make pointwise claims.

Theorem. A continuous function with absolutely summable coefficients is
the uniform sum of its Fourier series.

Proof. Each character has length one, so the supremum norm of any finite
tail is bounded by the sum of the coefficient lengths in that tail.
Completeness gives a continuous uniform limit. Uniform convergence implies
convergence in L² since the total measure is one. The L² expansion from
Chapter 3 identifies the limit almost everywhere. If two continuous
representatives differed at a point, continuity would keep the difference
away from zero on an open arc of positive measure, a contradiction.
-/

theorem uniform_fourier_of_summable {T : ℝ} [Fact (0 < T)]
    (f : C(AddCircle T, ℂ)) (hf : Summable (fourierCoeff f)) :
    HasSum (fun n : ℤ => fourierCoeff f n • fourier n) f :=
  hasSum_fourier_series_of_summable hf

/-!
Example. Suppose a continuous recording has zero response at every
integer frequency. Does it vanish at every point?

Proof. Its coefficient sequence is identically zero, hence summable.
The series of zero functions has sum zero in the uniform norm. Uniqueness
of this limit forces the recording itself to vanish.
-/

theorem continuous_zero_of_coefficients_zero {T : ℝ} [Fact (0 < T)]
    (f : C(AddCircle T, ℂ)) (h : ∀ n : ℤ, fourierCoeff f n = 0) :
    f = 0 := by
  have hz : Summable (fourierCoeff f) := by
    simp only [show fourierCoeff f = fun _ => 0 from funext h, summable_zero]
  have hs := hasSum_fourier_series_of_summable hz
  simp only [h, zero_smul] at hs
  exact hs.unique (hasSum_zero : HasSum (fun _ : ℤ => (0 : C(AddCircle T, ℂ))) 0)

/-!
Lemma. Write S for the partial sum through frequency N. For any
polynomial p supported on the same frequency band, the squared error
of p is the squared error of S plus the squared distance between S and p.

Proof. The inner product of each retained mode with f − S vanishes.
Indeed the coefficient contribution from f is canceled by that from S
because distinct modes are orthogonal. By linearity every polynomial
in the band is orthogonal to the residual. In particular S − p is.
Now expand f − p as the sum of f − S and S − p. The two cross terms
vanish in the squared norm.
-/

section Approximation

variable {T : ℝ} [Fact (0 < T)]

theorem best_approximation_identity (f : CircleL2 T) (N : ℕ) (c : ℤ → ℂ) :
    let p : CircleL2 T := ∑ n ∈ frequencies N, c n • fourierLp 2 n
    ‖f - p‖ ^ 2 = ‖f - partialSum f N‖ ^ 2 + ‖partialSum f N - p‖ ^ 2 := by
  let p : CircleL2 T := ∑ n ∈ frequencies N, c n • fourierLp 2 n
  change ‖f - p‖ ^ 2 = _
  have hz (n : ℤ) (hn : n ∈ frequencies N) :
      @inner ℂ _ _ (fourierLp 2 n) (f - partialSum f N) = 0 := by
    rw [inner_sub_right, inner_fourier, partialSum,
      (orthonormal_fourier (T := T)).inner_right_sum _ hn, sub_self]
  have ha (a : ℤ → ℂ) :
      @inner ℂ _ _ (∑ n ∈ frequencies N, a n • fourierLp 2 n) (f - partialSum f N) = 0 := by
    rw [sum_inner]
    exact Finset.sum_eq_zero fun n hn => by rw [inner_smul_left, hz n hn, mul_zero]
  have ho : @inner ℂ _ _ (partialSum f N - p) (f - partialSum f N) = 0 := by
    rw [inner_sub_left]
    exact sub_eq_zero.mpr ((ha (fourierCoeff f)).trans (ha c).symm)
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (partialSum f N - p) (f - partialSum f N) ho
  rw [show partialSum f N - p + (f - partialSum f N) = f - p by abel, add_comm] at hp
  simpa only [pow_two] using hp

/-!
Workshop. Among all polynomials on that band find the minimum error
and characterize every list of coefficients that realizes it.

Hint. After comparing squared errors, test equality against one retained
mode at a time.

Solution. The second squared norm in the identity is nonnegative, so
taking square roots shows S minimizes the error. Equality forces the
second norm to vanish and hence p = S in L². Taking inner products with
each retained mode recovers the corresponding coefficient. Conversely
agreement on these indices gives identical finite sums. Values assigned
to coefficients outside the band have no effect.
-/

theorem best_approximation (f : CircleL2 T) (N : ℕ) (c : ℤ → ℂ) :
    ‖f - partialSum f N‖ ≤
      ‖f - ∑ n ∈ frequencies N, c n • fourierLp 2 n‖ := by
  have h := best_approximation_identity f N c
  dsimp only at h
  nlinarith [sq_nonneg ‖partialSum f N - ∑ n ∈ frequencies N, c n • fourierLp 2 n‖,
    norm_nonneg (f - ∑ n ∈ frequencies N, c n • fourierLp 2 n)]

theorem best_approximation_eq_iff (f : CircleL2 T) (N : ℕ) (c : ℤ → ℂ) :
    ‖f - partialSum f N‖ =
      ‖f - ∑ n ∈ frequencies N, c n • fourierLp 2 n‖ ↔
    ∀ n ∈ frequencies N, c n = fourierCoeff f n := by
  constructor
  · intro he
    have h := best_approximation_identity f N c
    dsimp only at h
    rw [← he, left_eq_add, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h
    intro n hn
    have hi := congrArg (fun g : CircleL2 T => @inner ℂ _ _ (fourierLp 2 n) g) h
    change @inner ℂ _ _ (fourierLp 2 n) (∑ j ∈ frequencies N, fourierCoeff f j • fourierLp 2 j) =
      @inner ℂ _ _ (fourierLp 2 n) (∑ j ∈ frequencies N, c j • fourierLp 2 j) at hi
    rw [(orthonormal_fourier (T := T)).inner_right_sum _ hn,
      (orthonormal_fourier (T := T)).inner_right_sum _ hn] at hi
    exact hi.symm
  · intro hc
    congr 2
    exact Finset.sum_congr rfl fun n hn => by rw [hc n hn]

/-!
Theorem. The coefficients of a square integrable function tend to
zero as the absolute frequency tends to infinity.

Proof. Bessel bounds all finite sums of squared coefficient lengths by
the same number. For any positive ε there can be only finitely many
coefficients of length at least ε. Otherwise the partial sum over k
such indices would exceed the bound once k times ε² is large enough.
Excluding these finitely many indices works in both directions.
-/

theorem fourierCoeff_tendsto_zero (f : CircleL2 T) :
    Tendsto (fourierCoeff f) cofinite (𝓝 0) := by
  have hs : Summable (fun n : ℤ => ‖fourierCoeff f n‖ ^ 2) := by
    simpa only [inner_fourier] using (orthonormal_fourier (T := T)).inner_products_summable f
  have h := hs.tendsto_cofinite_zero
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  filter_upwards [h (ε ^ 2) (sq_pos_of_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg (‖fourierCoeff f n‖))] at hn
  rw [dist_zero_right]
  nlinarith [norm_nonneg (fourierCoeff f n)]

/-!
Theorem. The inner product of two signals is the sum of the products
of their matching coefficients, conjugating the first coefficient.

Proof. Expand the first input in a complete orthonormal basis. Pairing
with the second input is continuous, so one can pass to the limit of the
finite sums. Conjugate linearity in the first variable puts a conjugation
on its coefficients. Cauchy–Schwarz bounds the sum of absolute products
by the product of the two L² norms, using Parseval for each input.
-/

theorem mixed_parseval (f g : CircleL2 T) :
    HasSum (fun n : ℤ => conj (fourierCoeff f n) * fourierCoeff g n)
      (@inner ℂ _ _ f g) := by
  have h := (fourierBasis (T := T)).hasSum_inner_mul_inner f g
  simp only [coe_fourierBasis] at h
  convert h using 1
  funext n
  rw [← inner_conj_symm, inner_fourier, inner_fourier]

end Approximation

/-!
Exercise. Show that every Cauchy sequence of square summable complex
records indexed by the integers has a limit in that space.

Hint. First pass to a limit on each fixed finite set of indices.

Solution. Each coordinate difference is bounded by the norm of the
difference. Thus every coordinate is Cauchy and converges by Chapter 9.
Call the resulting record b. Choose a tail on which pairwise distances
are below ε. Fix one record in the tail and any finite set of indices.
Pass the other record to the coordinatewise limit in the finite sum of
squared differences. The resulting sum is at most ε². Taking the supremum
over finite sets shows the difference from b is square summable with
norm at most ε. Adding back the fixed record puts b in the space.
Arbitrarily small choices of ε now give convergence in norm.
-/

theorem square_complete (u : ℕ → lp (fun _ : ℤ ↦ ℂ) 2) (hu : CauchySeq u) :
    ∃ b, Tendsto u atTop (𝓝 b) :=
  cauchySeq_tendsto_of_complete hu

/-!
## 11. Rapid decay and the inverse transform

Scope. A Schwartz function on the real line is infinitely differentiable.
Every derivative, including the function itself, remains bounded after
multiplication by any nonnegative integer power of the variable. In
particular each such weighted derivative is integrable, by using two
additional powers to bound the tails. The forward transform has phase
−2πxξ and the inverse has the opposite phase.

Theorem. Transforming a Schwartz function gives another Schwartz function.

Proof. Differentiate under the integral k times. The resulting integrand
has acquired a constant times x to the power k and is still integrable.
To multiply this derivative by ξ to the power m, integrate by parts m
times. Boundary terms vanish by rapid decay. What remains is the transform
of an integrable derivative of a polynomial times the original function,
up to a fixed factor. Its absolute value is bounded by a constant times
the integral of that derivative's absolute value, uniformly in ξ.
-/

theorem schwartz_image (f : SchwartzMap ℝ ℂ) :
    ∃ g : SchwartzMap ℝ ℂ, (g : ℝ → ℂ) = 𝓕 (f : ℝ → ℂ) :=
  ⟨𝓕 f, rfl⟩

/-!
Exercise. Transfer the Fourier transform from one factor of an
integrated product to the other without conjugating either input.

Hint. The kernel is symmetric in position and frequency.

Solution. Insert the integral defining the first transform. The absolute
value of the double integrand is the product of the two input lengths,
whose double integral is finite by integrability of each factor. Fubini
allows the integrals to be exchanged. The inner integral is now the
second transform because xξ = ξx.
-/

theorem transform_transfer (f g : SchwartzMap ℝ ℂ) :
    (∫ ξ, 𝓕 f ξ * g ξ) = ∫ x, f x * 𝓕 g x :=
  SchwartzMap.integral_fourier_mul_eq f g

/-!
Theorem. Applying the inverse transform to the transformed signal
recovers it everywhere.

Proof. Multiply the inverse integrand by a Gaussian exp(−πδξ²) with
δ positive. By Fubini and the Gaussian identity of Chapter 5 the result
is the average of f at x − (√δ)t, with t integrated against the
density exp(−πt²).
This density integrates to one. The integrand tends pointwise to the
constant value f(x) times the density and is bounded by the supremum
norm of f times the density. Dominated convergence therefore gives f(x).
On the frequency side the integrable magnitude of the transformed
signal dominates the regularized integrands. Their limit is the desired
inverse integral.
-/

theorem schwartz_inversion (f : SchwartzMap ℝ ℂ) :
    𝓕⁻ (𝓕 (f : ℝ → ℂ)) = (f : ℝ → ℂ) :=
  f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable

/-!
Workshop. Prove that the transform gives a bijection on Schwartz
functions and preserves the integral of the squared modulus.

Hint. Reflecting the argument reverses the sign of the kernel. Apply
the transfer identity with a conjugated transform as the second input.

Solution. Reflection preserves the Schwartz bounds and commutes with
the transform by changing variables. The inverse is the forward transform
followed by reflection, so the two operations commute. The preceding
left inverse is consequently a right inverse too. Next the transform of
the conjugated transform equals the conjugate of the original function
by conjugation under the integral and inversion. The transfer identity
therefore equates the integrated products of each signal with its own
conjugate. These products are exactly the squared magnitudes.
-/

theorem schwartz_bijection :
    Function.Bijective (fun f : SchwartzMap ℝ ℂ ↦ 𝓕 f) :=
  (FourierTransform.fourierEquiv ℂ (SchwartzMap ℝ ℂ)).bijective

theorem schwartz_energy (f : SchwartzMap ℝ ℂ) :
    (∫ ξ, ‖𝓕 f ξ‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 :=
  SchwartzMap.integral_norm_sq_fourier f

/-!
## 12. Frequencies on a finite abelian group

Scope. Write the group operation as addition and the identity as zero.
A character is a complex function sending zero to one and sums to
products. Its values are roots of unity because repeated addition of
any element eventually gives zero. Consequently evaluating at the
negative element gives the complex conjugate. We average over the
group and sum over its characters without a normalizing factor.

Definition. The coefficient at a character χ is the average of the
signal times the conjugate of χ. The inner product in this chapter
conjugates the second input.
-/

section FiniteSignals

open Finset Module
open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def coefficient (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x, f x * χ (-x)

/-!
Lemma. A nonconstant character sums to zero over the group.

Proof. Choose an element where its value differs from one. Translating
the sum by this element preserves the sum because translation is a
permutation. It also multiplies the sum by the chosen value. Subtraction
therefore forces the sum to vanish.
-/

theorem additive_character_sum {χ : AddChar G ℂ} (h : χ ≠ 0) :
    ∑ x, χ x = 0 :=
  AddChar.sum_eq_zero_iff_ne_zero.mpr h

/-!
Theorem. The characters form an orthonormal basis for all complex
signals on G.

Proof. The inner product of two characters averages their quotient.
For distinct characters the quotient is nonconstant, so its sum is
zero. For equal characters every summand is one. This proves orthonormality
and hence linear independence. To see spanning, translate signals by
each group element. These operators commute and are unitary because
they permute the samples. They have a joint eigenbasis by diagonalizing
one operator at a time on the invariant eigenspaces of the earlier ones.
For a joint eigenvector v, evaluation at zero gives v(x) = λ(x)v(0),
where λ(x) is its eigenvalue for translation by x. Thus v(0) is nonzero.
Composition of translations shows λ is a character. This puts every
joint eigenvector in the span of the characters.
-/

theorem additive_orthogonality (χ ψ : AddChar G ℂ) :
    (Fintype.card G : ℂ)⁻¹ * ∑ x, χ x * ψ (-x) = if χ = ψ then 1 else 0 := by
  classical
  have h := AddChar.expect_eq_ite (χ - ψ)
  simpa [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, mul_comm ((Fintype.card G : ℂ)⁻¹), smul_eq_mul, AddChar.sub_apply, sub_eq_zero] using h

theorem characters_basis :
    ∃ B : Basis (AddChar G ℂ) ℂ (G → ℂ), ∀ χ x, B χ x = χ x :=
  ⟨AddChar.complexBasis G, fun χ x => congrFun (AddChar.complexBasis_apply χ) x⟩

/-!
Lemma. The sum D of all characters is the group size at zero and
is zero elsewhere.

Proof. A basis has as many members as the dimension of the signal
space, which equals the group size. Each character contributes one at zero.
At any other point x some character differs from one, since otherwise
every linear combination would take the same value at x and at zero,
contrary to spanning. Multiplication by this character permutes the
characters and multiplies their sum at x by a factor different from one.
The sum must vanish there.
-/

theorem character_kernel [DecidableEq G] (x : G) :
    (∑ χ : AddChar G ℂ, χ x) = if x = 0 then (Fintype.card G : ℂ) else 0 := by
  classical exact AddChar.sum_apply_eq_ite x

/-!
Theorem. Summing all the characters weighted by the signal's
coefficients reconstructs the signal at every point.

Proof. Expand the coefficients and interchange the two finite sums.
For each observation y the multiplier at x is D(x − y) divided by
the size of the group. It is zero unless y = x, when it is one.
-/

theorem abelian_inversion (f : G → ℂ) (x : G) :
    (∑ χ : AddChar G ℂ, coefficient f χ * χ x) = f x := by
  classical
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ χ : AddChar G ℂ, ∑ y, f y * χ (-y + x) := by
      simp only [coefficient, mul_assoc, sum_mul, ← AddChar.map_add_eq_mul, mul_sum]
    _ = (Fintype.card G : ℂ)⁻¹ * (f x * (Fintype.card G : ℂ)) := by
      congr 1
      rw [sum_comm]
      simp only [← mul_sum, character_kernel, neg_add_eq_zero, mul_ite, mul_zero]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy
        simp [hy]
      · simp
    _ = _ := by field_simp

/-!
Theorem. The average product of one signal with the conjugate of
a second is the sum of the analogous coefficient products. Thus the
sum of squared coefficient lengths is the mean squared signal length.

Proof. Expand only the first coefficient in each product. Interchange
the character and sample sums. At a fixed sample the character sum left
beside the first signal is the conjugate of the reconstruction of the
second. Inversion identifies it with the conjugated second signal.
Setting the two inputs equal gives the energy identity.
-/

theorem abelian_parseval (f g : G → ℂ) :
    (∑ χ : AddChar G ℂ, coefficient f χ * conj (coefficient g χ)) =
      (Fintype.card G : ℂ)⁻¹ * ∑ x, f x * conj (g x) := by
  classical
  have h (x : G) :
      (∑ χ : AddChar G ℂ, χ (-x) * conj (coefficient g χ)) = conj (g x) := by
    rw [← abelian_inversion g x, map_sum]
    apply Finset.sum_congr rfl
    intro χ _
    rw [map_mul, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, mul_comm]
  have hf (χ : AddChar G ℂ) :
      coefficient f χ * conj (coefficient g χ) =
        (Fintype.card G : ℂ)⁻¹ * ∑ x, f x * (χ (-x) * conj (coefficient g χ)) := by
    simp only [coefficient, mul_assoc, sum_mul]
  -- Expand only the first coefficient.
  simp_rw [hf]
  rw [← mul_sum, sum_comm]
  simp_rw [← mul_sum, h]

theorem abelian_plancherel (f : G → ℂ) :
    (∑ χ : AddChar G ℂ, ‖coefficient f χ‖ ^ 2) =
      (Fintype.card G : ℝ)⁻¹ * ∑ x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simpa only [Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_pow] using abelian_parseval f f

/-!
Workshop. Define the convolution at x by averaging f(y)g(x − y)
over y. Compute its coefficients, locate the support of the sum D of
the characters, and express synthesis as convolution with D. Determine
its normalized mass and verify recovery of every input.

Hint. For fixed y the change of variable x = t + y permutes G. Then
apply the character rule for sums and the formula for D.

Solution. In the coefficient of a convolution, exchange the averages
over x and y. After substitution the conjugated character splits into
factors at t and y. This separates the averages into the product of
the two coefficients. The preceding character sum lemma gives D zero
away from the identity and the group size there, so its average is
one. Convolution with D retains only the term y = x with weight one.
Expanding D inside that convolution and collecting each character at x
gives exactly the synthesis sum of the inversion formula.
-/

noncomputable def convolution (f g : G → ℂ) (x : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ y, f y * g (x - y)

theorem coefficient_convolution (f g : G → ℂ) (χ : AddChar G ℂ) :
    coefficient (convolution f g) χ = coefficient f χ * coefficient g χ := by
  classical
  unfold coefficient convolution
  simp only [mul_assoc, sum_mul, ← mul_sum]
  congr 1
  rw [sum_comm]
  simp only [mul_sum]
  apply sum_congr rfl
  intro y _
  have h := Fintype.sum_equiv (Equiv.addRight y)
    (fun x : G => g ((x + y) - y) * χ (-(x + y)))
    (fun x : G => g (x - y) * χ (-x)) (fun _ => rfl)
  simp only [add_sub_cancel_right, neg_add, AddChar.map_add_eq_mul, ← mul_assoc, ← sum_mul] at h
  calc
    _ = ((Fintype.card G : ℂ)⁻¹ * f y) * ∑ x : G, g (x - y) * χ (-x) := by
      simp only [mul_sum, mul_assoc]
    _ = (f y * χ (-y) * (Fintype.card G : ℂ)⁻¹) * ∑ x : G, g x * χ (-x) := by
      rw [← h]
      ring
    _ = _ := by simp only [mul_sum, mul_assoc]

theorem character_kernel_mass :
    ((Fintype.card G : ℂ)⁻¹ * ∑ x : G, ∑ χ : AddChar G ℂ, χ x) = 1 := by
  classical
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [character_kernel, hc]

theorem delta_convolution (f : G → ℂ) (x : G) :
    (Fintype.card G : ℂ)⁻¹ * ∑ y : G, f y * (∑ χ : AddChar G ℂ, χ (x - y)) = f x := by
  classical
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [character_kernel, sub_eq_zero, mul_ite, mul_zero]
  rw [Finset.sum_eq_single x]
  · field_simp
    simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

theorem synthesis_as_convolution (f : G → ℂ) (x : G) :
    (∑ χ : AddChar G ℂ, coefficient f χ * χ x) =
      convolution f (fun y ↦ ∑ χ : AddChar G ℂ, χ y) x :=
  (abelian_inversion f x).trans (delta_convolution f x).symm

/-!
Exercise. For N positive, classify all characters on the residues
modulo N and identify the character group with the same residue group.

Hint. Start with the value at the residue of one.

Solution. That value raised to the power N equals one. It is uniquely
exp(2πik/N) with k a residue modulo N. Repeated addition forces the
value at x to be exp(2πikx/N). Conversely this expression is well defined
on residues, takes zero to one and turns sums into products. Multiplying
two such characters adds the parameters. The resulting additive equivalence
in Lean supplies a character for each parameter and its inverse recovers
the parameter.
-/

variable {N : ℕ} [NeZero N]

noncomputable def cyclicDual : ZMod N ≃+ AddChar (ZMod N) ℂ := AddChar.zmodAddEquiv

theorem cyclicDual_apply (k x : ZMod N) :
    cyclicDual k x = ZMod.stdAddChar (k * x) := rfl

theorem cyclic_character_unique (χ : AddChar (ZMod N) ℂ) :
    ∃! k : ZMod N, (cyclicDual (N := N)) k = χ :=
  ⟨cyclicDual.symm χ, cyclicDual.apply_symm_apply χ,
    fun _ hk => cyclicDual.injective (hk.trans (cyclicDual.apply_symm_apply χ).symm)⟩

/-!
Example. For a record of length N, Chapter 7 gives the reconstruction.
The sum of squared coefficient lengths equals the mean sample energy.

Proof. The negative phase in the discrete transform is the value of the
character at the negative residue. The normalization is the reciprocal
of the number of samples. Thus both definitions of a coefficient agree.
Reindex the general energy identity by the additive equivalence above.
-/

theorem cyclicCoeff_eq_coefficient (f : ZMod N → ℂ) (k : ZMod N) :
    cyclicCoeff f k = coefficient f (cyclicDual k) := by
  simp only [cyclicCoeff, coefficient, ZMod.card, ZMod.dft_apply, cyclicDual_apply, smul_eq_mul]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [mul_comm (f x), mul_neg, mul_comm k x]

theorem cyclic_plancherel (f : ZMod N → ℂ) :
    (∑ k : ZMod N, ‖cyclicCoeff f k‖ ^ 2) = (N : ℝ)⁻¹ * ∑ x, ‖f x‖ ^ 2 := by
  classical
  simp_rw [cyclicCoeff_eq_coefficient]
  rw [Fintype.sum_equiv cyclicDual.toEquiv
    (fun k => ‖coefficient f (cyclicDual k)‖ ^ 2)
    (fun χ => ‖coefficient f χ‖ ^ 2) (fun _ => rfl), abelian_plancherel, ZMod.card]

/-!
Exercise. Decide exactly when a finite abelian group is isomorphic
to a residue group.

Hint. Track the image of the residue of one under an isomorphism.

Solution. Any such image generates the entire group because every
residue is an integer multiple of one. Conversely, for a generator g
send an integer k to kg. This surjection has kernel the multiples of
the order of g, which equals the size of the group. Passing to residues
therefore gives an additive bijection.
-/

end FiniteSignals

noncomputable def cyclicClassification (G : Type*) [AddGroup G] (h : IsAddCyclic G) :
    ZMod (Nat.card G) ≃+ G := zmodAddCyclicAddEquiv h

theorem cyclic_iff_zmod (G : Type*) [AddGroup G] [Finite G] :
    IsAddCyclic G ↔ ∃ n : ℕ, Nonempty (ZMod n ≃+ G) := by
  constructor
  · intro h
    exact ⟨Nat.card G, ⟨cyclicClassification G h⟩⟩
  · rintro ⟨n, ⟨e⟩⟩
    exact isAddCyclic_of_surjective e.toAddMonoidHom e.surjective

/-!
## 13. The overtones of a plucked string

Scope. A string of length π is lifted to height h at p, with 0 < p < π,
and released from rest. We determine its initial sine coefficients. The
corner in the profile prevents twice differentiability there. The last
calculation on initial velocity concerns smooth data in Chapter 1.

Definition. The displacement rises linearly from zero to h and then
returns linearly to zero. The normalized sine coefficient of a profile
at positive integer m is 2/π times the integral of the profile multiplied
by sin(mx) over the string.
-/

noncomputable def tent (h p x : ℝ) : ℝ :=
  if x ≤ p then h / p * x + 0 else -h / (π - p) * x + h * π / (π - p)

noncomputable def sineCoefficient (f : ℝ → ℝ) (m : ℕ) : ℝ :=
  2 / π * ∫ x in (0 : ℝ)..π, f x * Real.sin ((m : ℝ) * x)

/-!
Lemma. The two formulas coincide at p. The profile is continuous,
has height h at p and vanishes at both ends.

Proof. The first slope is h/p and the second is −h/(π − p). Substituting
p into the first gives h. The second gives h(π − p)/(π − p) with the
same value. Each piece is continuous, and substituting the corresponding
endpoint into each piece gives zero.
-/

theorem tent_join (h p : ℝ) (hp : 0 < p) (hq : p < π) :
    h / p * p + 0 = -h / (π - p) * p + h * π / (π - p) := by
  have h₁ := hp.ne'
  have h₂ := (sub_pos.mpr hq).ne'
  field_simp
  ring

theorem tent_continuous (h p : ℝ) (hp : 0 < p) (hq : p < π) :
    Continuous (tent h p) := by
  unfold tent
  refine continuous_if_le continuous_id continuous_const ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · intro x hx
    change x = p at hx
    subst x
    exact tent_join h p hp hq

theorem tent_values (h p : ℝ) (hp : 0 < p) (hq : p < π) :
    tent h p 0 = 0 ∧ tent h p p = h ∧ tent h p π = 0 := by
  refine ⟨by simp [tent, hp.le], by simp [tent, hp.ne'], ?_⟩
  rw [tent, ite_eq_right hq.not_ge]
  ring

/-!
Lemma. For an affine function ax + b and nonzero frequency w, a
primitive of its product with sin(wx) is the sum of two terms. The
first is −(ax + b) cos(wx)/w and the second is a sin(wx)/w².

Proof. The first derivative contributes the desired product and an
extra term −a cos(wx)/w. The derivative of the second term cancels the
extra term. The integrand is continuous, so subtracting the endpoint
values computes its integral over any oriented interval.
-/

noncomputable def sinePrimitive (a b w x : ℝ) : ℝ :=
  -((a * x + b) * Real.cos (w * x)) / w + a * Real.sin (w * x) / w ^ 2

theorem affine_sine_integral (a b w l r : ℝ) (hw : w ≠ 0) :
    (∫ x in l..r, (a * x + b) * Real.sin (w * x)) =
      sinePrimitive a b w r - sinePrimitive a b w l := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    have hl := ((hasDerivAt_id' x).const_mul a).add_const b
    have hu := (hasDerivAt_id' x).const_mul w
    have hd := (((hl.mul hu.cos).neg).div_const w).add
      ((hu.sin.const_mul a).div_const (w ^ 2))
    unfold sinePrimitive
    convert hd using 1
    field_simp
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) l r

/-!
Workshop. Compute the sine coefficients exactly. Which positive
frequencies disappear for a nonzero lift? Find all positions suppressing
the even frequencies and all positions suppressing multiples of three.

Hint. Split the integral at the corner. Keep the two endpoint terms
involving cos(mp) together. For the last two questions the first
frequency of each family already restricts the possible positions.

Solution. The outer endpoints yield zero because the profile vanishes
and sin(mπ) = sin(0) = 0. At p the two terms in cos(mp) cancel since
the height agrees. The remaining difference equals the drop in slope,
h/p + h/(π − p), multiplied by sin(mp)/m². Multiplication by 2/π gives
2h sin(mp) divided by m²p(π − p).

For a nonzero lift vanishing requires exactly that mp be an integer
multiple of π. For m = 2 only the integer one is strictly between zero
and two, giving p = π/2. For m = 3 either one or two is possible, giving
p = π/3 or 2π/3. Conversely multiplying an integer phase by any positive
integer still gives an integer phase, so the entire corresponding family
is missing. At zero lift all frequencies vanish.
-/

noncomputable def pluckedCoefficient (h p : ℝ) (m : ℕ) : ℝ :=
  2 * h * Real.sin ((m : ℝ) * p) / ((m : ℝ) ^ 2 * p * (Real.pi - p))

theorem tent_spectrum (h p : ℝ) (hp : 0 < p) (hq : p < π)
    (m : ℕ) (hm : 0 < m) :
    sineCoefficient (tent h p) m = pluckedCoefficient h p m := by
  have hc : Continuous (fun x ↦ tent h p x * Real.sin ((m : ℝ) * x)) :=
    (tent_continuous h p hp hq).mul (by fun_prop)
  have hl : (∫ x in (0 : ℝ)..p, tent h p x * Real.sin ((m : ℝ) * x)) =
      ∫ x in (0 : ℝ)..p, (h / p * x + 0) * Real.sin ((m : ℝ) * x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hp.le] at hx
    simp only [tent, ite_eq_left hx.2]
  have hr : (∫ x in p..π, tent h p x * Real.sin ((m : ℝ) * x)) =
      ∫ x in p..π, (-h / (π - p) * x + h * π / (π - p)) * Real.sin ((m : ℝ) * x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hq.le] at hx
    rcases hx.1.eq_or_lt with he | he
    · subst x
      simp only [tent, ite_eq_left le_rfl, tent_join h p hp hq]
    · simp only [tent, ite_eq_right he.not_ge]
  have hw : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h₁ := hp.ne'
  have h₂ := (sub_pos.mpr hq).ne'
  have h₃ := Real.pi_ne_zero
  rw [sineCoefficient, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 p) (hc.intervalIntegrable p π), hl, hr,
    affine_sine_integral _ _ _ _ _ hw, affine_sine_integral _ _ _ _ _ hw]
  simp only [sinePrimitive, pluckedCoefficient, Real.sin_nat_mul_pi, mul_zero, Real.sin_zero]
  field_simp
  ring

theorem missing_mode_iff {h p : ℝ} (hh : h ≠ 0) (hp : 0 < p) (hq : p < π)
    (m : ℕ) (hm : 0 < m) :
    pluckedCoefficient h p m = 0 ↔
      ∃ j : ℤ, 0 < j ∧ j < (m : ℤ) ∧ (j : ℝ) * π = (m : ℝ) * p := by
  have hw : (m : ℝ) > 0 := by exact_mod_cast hm
  have hd : (m : ℝ) ^ 2 * p * (π - p) ≠ 0 :=
    (mul_pos (mul_pos (pow_pos hw 2) hp) (sub_pos.mpr hq)).ne'
  rw [pluckedCoefficient, div_eq_zero_iff, or_iff_left hd, mul_eq_zero,
    or_iff_right (mul_ne_zero two_ne_zero hh), Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨j, hj⟩
    have hl : (0 : ℝ) < j := (mul_pos_iff_of_pos_right Real.pi_pos).mp
      (hj.symm ▸ mul_pos hw hp)
    have hu : (j : ℝ) < m := (mul_lt_mul_iff_left₀ Real.pi_pos).mp
      (hj.symm ▸ mul_lt_mul_of_pos_left hq hw)
    exact ⟨j, by exact_mod_cast hl, by exact_mod_cast hu, hj⟩
  · rintro ⟨j, _, _, hj⟩
    exact ⟨j, hj⟩

theorem missing_multiples (h p : ℝ) (m : ℕ) (j : ℤ)
    (he : (j : ℝ) * π = (m : ℝ) * p) (k : ℕ) :
    pluckedCoefficient h p (m * k) = 0 := by
  have hz : Real.sin ((↑(m * k) : ℝ) * p) = 0 := by
    apply Real.sin_eq_zero_iff.mpr
    refine ⟨(k : ℤ) * j, ?_⟩
    push_cast
    rw [mul_assoc, he]
    ring
  rw [pluckedCoefficient, hz, mul_zero, zero_div]

theorem even_suppression {h p : ℝ} (hh : h ≠ 0) (hp : 0 < p) (hq : p < π) :
    (∀ k : ℕ, pluckedCoefficient h p (2 * k) = 0) ↔ p = π / 2 := by
  constructor
  · intro hm
    obtain ⟨j, hj, hj', he⟩ := (missing_mode_iff hh hp hq 2 (by decide)).mp
      (by simpa using hm 1)
    have hj₁ : j = 1 := by omega
    rw [hj₁] at he
    norm_num at he
    linarith
  · intro he
    exact missing_multiples h p 2 1 (by norm_num; linarith)

theorem thirds_suppression {h p : ℝ} (hh : h ≠ 0) (hp : 0 < p) (hq : p < π) :
    (∀ k : ℕ, pluckedCoefficient h p (3 * k) = 0) ↔ p = π / 3 ∨ p = 2 * π / 3 := by
  constructor
  · intro hm
    obtain ⟨j, hj, hj', he⟩ := (missing_mode_iff hh hp hq 3 (by decide)).mp
      (by simpa using hm 1)
    have hj₁ : j = 1 ∨ j = 2 := by omega
    rcases hj₁ with rfl | rfl
    · left
      norm_num at he
      linarith
    · right
      norm_num at he
      linarith
  · rintro (he | he)
    · exact missing_multiples h p 3 1 (by norm_num; linarith)
    · exact missing_multiples h p 3 2 (by norm_num; linarith)

/-!
Exercise. For the displacement formula of Chapter 1, suppose f and
the primitive G are differentiable at x. Verify that the initial
velocity at x is the derivative of G there.

Hint. Group the terms of the displacement by direction of travel.

Solution. The right argument contributes half the sum of the two
derivatives. The left argument travels with speed minus one, so it
contributes minus half their difference. The derivatives of f cancel.
The remaining two halves of the derivative of G add up to the prescribed
initial velocity.
-/

theorem initial_velocity (f G : ℝ → ℝ) (x df g : ℝ)
    (hf : HasDerivAt f df x) (hG : HasDerivAt G g x) :
    HasDerivAt (dAlembert f G x) g 0 := by
  have hp : HasDerivAt (fun y => (f y + G y) / 2) ((df + g) / 2) (x + 0) := by
    simpa [Pi.add_apply] using (hf.add hG).div_const 2
  have hm : HasDerivAt (fun y => (f y - G y) / 2) ((df - g) / 2) (x - 0) := by
    simpa [Pi.sub_apply] using (hf.sub hG).div_const 2
  have he : (fun s => (f (x + s) + G (x + s)) / 2 + (f (x - s) - G (x - s)) / 2) =
      dAlembert f G x := by
    funext s
    unfold dAlembert
    ring
  have h := traveling_time_derivative _ _ x 0 _ _ hp hm
  rw [he, show (df + g) / 2 - (df - g) / 2 = g by ring] at h
  exact h

/-!
## 14. Euclidean waves and rotation of the data

Scope. Work on a finite-dimensional real inner product space with its
usual volume. Chapter 6 gives invariance under orthogonal changes of
coordinates. The last identity concerns individual wave modes, with
no differentiability needed for their complex amplitudes.

Exercise. Let a signal be radial, meaning its value depends only on
distance to the origin. Prove that its Fourier transform is radial.

Hint. For two vectors of equal length reflect across the hyperplane
perpendicular to their difference.

Solution. If the two vectors agree the conclusion holds immediately.
Otherwise their midpoint is orthogonal to the difference because the
two squared lengths agree. Reflection therefore exchanges the two
vectors. Since the signal is unchanged by every linear isometry, so is
its transform by Chapter 6. Evaluating at the two vectors gives equality.
-/

section EuclideanReconstruction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem transform_radial (f : V → ℂ)
    (hf : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) {x y : V} (hxy : ‖x‖ = ‖y‖) :
    𝓕 f x = 𝓕 f y := by
  let A : V ≃ₗᵢ[ℝ] V := Submodule.reflection (ℝ ∙ (x - y))ᗮ
  have hinv (B : V ≃ₗᵢ[ℝ] V) : f ∘ B = f :=
    funext fun z => hf (B z) z (B.norm_map z)
  have h := congrFun (transform_preserves_orthogonal_invariance f hinv A) x
  change 𝓕 f (A x) = 𝓕 f x at h
  have ha : A x = y := Submodule.reflection_sub hxy
  rwa [ha, eq_comm] at h

/-!
Example. The Gaussian exp(−π‖x‖²) is fixed by the transform in
every finite dimension.

Proof. Choose orthonormal coordinates. The squared norm is the sum
of their squares and the inner product is a sum of coordinate products.
Both the Gaussian and the phase thus factor. Fubini gives a product
of one-dimensional Gaussian integrals, each transformed into the same
one-dimensional Gaussian by Chapter 5. Their product has the stated
radial form.
-/

theorem euclidean_gaussian_fixed (ξ : V) :
    𝓕 (fun x : V => Complex.exp (-π * (‖x‖ : ℂ) ^ 2)) ξ =
      Complex.exp (-π * (‖ξ‖ : ℂ) ^ 2) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h := fourier_gaussian_innerProductSpace (b := (π : ℂ))
    (by simpa using Real.pi_pos) ξ
  rw [div_self hπ, Complex.one_cpow, one_mul] at h
  convert h using 2
  field_simp

/-!
Theorem. The transform of a Schwartz function on Euclidean space
is again Schwartz. Here the defining bounds require that every partial
derivative remain bounded after multiplication by any monomial.

Proof. For differentiation in one frequency coordinate, insert the
corresponding position coordinate times −2πi in the integral. Repeated
differentiation is legitimate by rapid decay. To multiply by a frequency
coordinate, integrate by parts in the corresponding position coordinate.
All boundary terms vanish. Repeated integration by parts bounds any
monomial times any transformed derivative by an integral of an absolute
value of a rapidly decreasing function.
-/

theorem euclidean_schwartz_image (f : SchwartzMap V ℂ) :
    ∃ g : SchwartzMap V ℂ, (g : V → ℂ) = 𝓕 (f : V → ℂ) :=
  ⟨𝓕 f, rfl⟩

/-!
Theorem. An inverse integral with the positive phase reconstructs
each Schwartz function at every point. The transform preserves the
integral of its squared modulus.

Proof. Insert a Gaussian cutoff exp(−πδ‖ξ‖²) into the inverse integral.
The transformed Gaussian calculation and a change of variables give
the integral of f(x − √δ y) against the unit Gaussian density in y.
Continuity and boundedness of f give the limit f(x) by dominated
convergence. Integrability of the transformed function lets us remove
the cutoff on the frequency side. For the second assertion, transfer
the transform between factors in the product of the transform with its
conjugate. The conjugate reverses the phase and the inner integral is
therefore the conjugate of f by inversion. Fubini applies since both
the signal and its transform are integrable.
-/

theorem euclidean_inversion (f : SchwartzMap V ℂ) (x : V) :
    f x = ∫ ξ : V, Complex.exp (↑(2 * π * ⟪ξ, x⟫_ℝ) * Complex.I) * 𝓕 (f : V → ℂ) ξ := by
  have he : 𝓕⁻ (𝓕 (f : V → ℂ)) = (f : V → ℂ) :=
    f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable
  simpa only [Real.fourierInv_eq', smul_eq_mul] using (congrFun he x).symm

theorem euclidean_plancherel (f : SchwartzMap V ℂ) :
    (∫ ξ : V, ‖𝓕 (f : V → ℂ) ξ‖ ^ 2) = ∫ x : V, ‖f x‖ ^ 2 :=
  SchwartzMap.integral_norm_sq_fourier f

end EuclideanReconstruction

/-!
Workshop. One oscillation rotates a pair of complex amplitudes a,b
to a cos θ + b sin θ and −a sin θ + b cos θ. Show that the sum of the
two squared magnitudes is unchanged.

Hint. Treat real and imaginary parts as two separate planar rotations.

Solution. Expand the two real coordinate squares. Their mixed terms
have opposite signs and cancel. The coefficient of each original square
is cos² θ + sin² θ = 1. Repeat this computation for the imaginary
coordinates. Adding gives exactly the sum of the two squared complex
magnitudes, which Lean denotes by the sum of the two normSq values.
-/

theorem wave_mode_energy (a b : ℂ) (θ : ℝ) :
    Complex.normSq (a * Real.cos θ + b * Real.sin θ) +
      Complex.normSq (-a * Real.sin θ + b * Real.cos θ) =
        Complex.normSq a + Complex.normSq b := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
    mul_zero, sub_zero]
  linear_combination ((a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2)) *
    Real.sin_sq_add_cos_sq θ

/-!
## 15. Gaussian scale and a series identity

Scope. Use the normalization of Chapter 5. The Gaussian width parameter
δ is positive. Positivity, mass and the discrete identity below concern
the real Gaussian. The transform identity also allows a complex parameter
with positive real part.

Definition. Set Kδ(x) equal to exp(−πx²/δ) divided by √δ. This normalizes
the total area as the scale changes.
-/

noncomputable def gaussianKernel (δ x : ℝ) : ℝ :=
  (Real.sqrt δ)⁻¹ * Real.exp (-(π / δ) * x ^ 2)

/-!
Exercise. Show that Kδ is strictly positive and has integral one.

Hint. Rescale by √δ.

Solution. Both the exponential and reciprocal square root are positive.
The substitution x = √δ y cancels the normalizing denominator. The
remaining integral of exp(−πy²) is one by evaluating the fixed Gaussian
transform at zero.
-/

theorem gaussianKernel_pos {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 < gaussianKernel δ x :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.2 hδ)) (Real.exp_pos _)

theorem gaussianKernel_mass {δ : ℝ} (hδ : 0 < δ) :
    (∫ x : ℝ, gaussianKernel δ x) = 1 := by
  unfold gaussianKernel
  rw [integral_const_mul, integral_gaussian, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ Real.pi_ne_zero, inv_mul_cancel₀ (Real.sqrt_pos.2 hδ).ne']

/-!
Lemma. For b with positive real part, the transform of exp(−πb x²)
is exp(−πξ²/b) divided by the principal square root of b.

Proof. For positive real b substitute y = √b x and apply the fixed
Gaussian identity to the frequency ξ/√b. Both expressions are analytic
in b on the right half-plane. Indeed on a compact subset the integrands
and their parameter derivatives are dominated by a polynomial times a
Gaussian with fixed positive decay rate. The identity theorem extends
the formula from the positive real axis throughout the half-plane.
-/

theorem gaussian_transform {b : ℂ} (hb : 0 < b.re) :
    (𝓕 fun x : ℝ => Complex.exp (-π * b * x ^ 2)) =
      fun ξ : ℝ => 1 / b ^ (1 / 2 : ℂ) * Complex.exp (-π / b * ξ ^ 2) :=
  fourier_gaussian_pi hb

/-!
Workshop. Sum exp(−πs n²) over all integers for a positive scale s.
How is this sum related to the sum at the reciprocal scale?

Hint. Sample both sides of the preceding transform identity at integer
frequencies, then use Poisson summation.

Solution. A Gaussian and every derivative decay faster than every power,
so Poisson summation identifies the two sampled sums. The frequency side
contributes a common factor 1/√s and the terms exp(−πn²/s). Both series
converge absolutely by comparison with geometric tails. Thus multiplication
by 1/√s turns the sum at the reciprocal scale into the sum at s.
-/

theorem theta_transformation {s : ℝ} (hs : 0 < s) :
    (∑' n : ℤ, Real.exp (-π * s * (n : ℝ) ^ 2)) =
      1 / s ^ (1 / 2 : ℝ) * (∑' n : ℤ, Real.exp (-π / s * (n : ℝ) ^ 2)) :=
  Real.tsum_exp_neg_mul_int_sq hs

end MathBooks.Fourier
