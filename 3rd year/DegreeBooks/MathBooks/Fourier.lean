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
the hint and solution.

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
Mathlib's analytic divergence theorem. It states that for a unit class a
the series of log(p)/p over primes in that class diverges. Our task is to
isolate a residue by averaging and deduce unbounded prime occurrence.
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

end MathBooks.Fourier
