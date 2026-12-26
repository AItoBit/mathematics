import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

set_option doc.verso true

noncomputable section
namespace Dynamics

/-!
# Nonlinear Dynamics and Chaos

Read each statement first. For a problem, pause at the hint and try to construct the argument. Each solution is followed by its formal proof.

*1.* Autonomous flows and trajectories. *2.* Exponential stability. *3.* Logistic growth. *4.* The saddle-node bifurcation. *5.* Symmetry and the pitchfork. *6.* The overdamped pendulum. *7.* Planar linear systems. *8.* Mechanical energy in the phase plane. *9.* Periodic orbits and limit cycles. *10.* The Hopf normal form. *11.* The Lorenz system. *12.* The logistic map. *13.* Chaos in the binary shift. *14.* The Cantor set and fractal scaling. *15.* The Hénon map.
-/

/-!
## 1. Autonomous flows and trajectories

Imagine a bead moving along a wire. Every mark on the wire carries a signed velocity. If two visits to a mark always prescribe the same velocity, a single function $`F` describes the rule. Positive values point right and negative values point left.

An autonomous equation is $`\dot x=F(x)`. A global solution is a function $`x:\mathbb R\to\mathbb R` whose derivative exists at every time $`t` and equals $`F(x(t))`. An equilibrium is a state whose constant trajectory solves the equation. We assume global solutions only where specified. A general field may have solutions on shorter intervals.

When each initial state $`a` determines a trajectory, write $`\phi(t,a)` for its value after time $`t`. A global flow should start at $`a` and compose by adding elapsed times. We call these two algebraic requirements the time law. Its consequences below need neither differentiability nor continuity.

*Scope.* Scalar equations on real time. Time-law arguments assume all real times.
-/

/-!
### Theorem 1.1 — Reading rest from velocity

Let $`F:\mathbb R\to\mathbb R`. Prove that $`x(t)=p` for all $`t` solves $`\dot x=F(x)` exactly when $`F(p)=0`.

*Proof.* A constant trajectory has derivative zero at every time. If it solves the equation, evaluate the equation at time zero. By uniqueness of the derivative, its prescribed value $`F(p)` must equal the actual derivative zero.

Conversely suppose $`F(p)=0`. At an arbitrary time $`t` the trajectory has derivative zero and the right side is $`F(x(t))=F(p)=0`. The equation holds everywhere.

*Reading note.* The test guarantees a stationary solution. Whether every trajectory starting at $`p` must stay there is a separate uniqueness question.
-/

def SolvesField (F x : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt x (F (x t)) t

theorem steadyField (F : ℝ → ℝ) (p : ℝ) :
    SolvesField F (fun _ => p) ↔ F p = 0 := by
  constructor
  · intro h
    exact (h 0).unique (hasDerivAt_const _ _)
  · intro h t
    rw [h]
    exact hasDerivAt_const _ _

/-!
### Theorem 1.2 — Changing the clock origin

If $`x` is a global solution of $`\dot x=F(x)` and $`s` is real, prove that $`y(t)=x(t+s)` solves the same equation.

*Proof.* The inner clock $`u(t)=t+s` has derivative one. The chain rule and the original equation give

$$`y'(t)=x'(t+s)\cdot1=F(x(t+s))=F(y(t)).`

This computation works for every real $`t` since $`x` is defined and differentiable at every shifted time. Thus the new trajectory solves the same equation starting at $`x(s)`.

*Reading note.* Autonomy matters in the last step. A velocity depending explicitly on the old clock would still carry the shifted time $`t+s`.
-/

theorem fieldShift {F x : ℝ → ℝ} (h : SolvesField F x) (s : ℝ) :
    SolvesField F (fun t => x (t + s)) := by
  intro t
  simpa only [Function.comp_def, id_eq, mul_one] using
    (h (t + s)).comp t ((hasDerivAt_id t).add_const s)

/-!
### Example 1.3 — Uniform motion

For arbitrary real $`a,v`, show that $`x(t)=a+vt` is a global solution of the constant field $`F(x)=v`.

*Solution.* The map $`t\mapsto t` has derivative one. Multiplying by the fixed velocity $`v` gives derivative $`v`, and adding $`a` contributes zero. Therefore $`x'(t)=v` at every real time.

Evaluating the constant field at the current position also gives $`v`, which proves the equation. The offset $`a` controls the initial position because $`x(0)=a`.

*Reading note.* A negative velocity moves the bead toward smaller coordinates. The case $`v=0` gives a stationary trajectory through every possible starting point.
-/

theorem uniformDrift (a v : ℝ) :
    SolvesField (fun _ => v) (fun t => a + v * t) := by
  intro t
  simpa using (((hasDerivAt_id t).const_mul v).const_add a)

/-!
### Lemma 1.4 — Splitting a journey

For fixed $`v` set $`\phi(t,a)=a+vt`. Verify $`\phi(0,a)=a` and $`\phi(t+s,a)=\phi(t,\phi(s,a))` for all $`t,s,a`.

*Proof.* The displacement for zero elapsed time is $`v\cdot0=0`, so the starting condition holds. After $`s` time units the position is $`a+vs`. Treating that position as the new initial state gives

$$`\phi(t,\phi(s,a))=(a+vs)+vt=a+v(t+s).`

This is exactly the position obtained by evolving once for $`t+s`. The calculation uses distributivity and addition of real numbers and so allows negative elapsed times as well.

*Reading note.* The time law compares complete trajectories under restart. The differential equation instead prescribes an instantaneous velocity.
-/

structure TimeLaw (φ : ℝ → ℝ → ℝ) : Prop where
  start : ∀ a, φ 0 a = a
  add : ∀ t s a, φ (t + s) a = φ t (φ s a)

theorem driftLaw (v : ℝ) :
    TimeLaw (fun t a => a + v * t) := by
  constructor
  · intro a
    ring
  · intro t s a
    ring

/-!
### Exercise 1.5 — Undoing elapsed time

Let $`\phi` satisfy the time law. Prove $`\phi(-t,\phi(t,a))=a` for every real $`t` and every initial state $`a`.

*Hint.* Replace the two stages by a single evolution of their total duration.

*Solution.* Apply the composition law with outer time $`-t` and inner time $`t`. The result is $`\phi(-t+t,a)`. Their sum is zero, so the starting law gives $`\phi(0,a)=a`.

The same calculation with $`-t` in place of $`t` also undoes a backward journey. Hence for each fixed time the map of states has a two-sided inverse.

*Reading note.* For a rule defined only for forward times, this particular argument is unavailable because its first step needs a negative duration.
-/

theorem undoTime {φ : ℝ → ℝ → ℝ} (h : TimeLaw φ) (t a : ℝ) :
    φ (-t) (φ t a) = a := by
  rw [← h.add, neg_add_cancel, h.start]

/-!
### Exercise 1.6 — Recovering the initial state

Assume the time law. If $`\phi(t,a)=\phi(t,b)` for one common time $`t`, show $`a=b`.

*Hint.* Apply the same inverse evolution to both observed states.

*Solution.* The two final states are equal, so applying the function $`z\mapsto\phi(-t,z)` preserves equality. On the first side undoing the elapsed time gives $`a`. On the second side it gives $`b`. Thus the initial states agree.

*Reading note.* Common observation time is essential. For unit-speed drift the journey from zero at time two and the journey from one at time one both end at two.
-/

theorem noCollision {φ : ℝ → ℝ → ℝ} (h : TimeLaw φ)
    {t a b : ℝ} (meet : φ t a = φ t b) : a = b := by
  have H := congrArg (φ (-t)) meet
  simpa only [undoTime h] using H

/-!
### Theorem 1.7 — A single return propagates

Let $`\phi` satisfy the time law. If $`\phi(T,a)=a`, prove $`\phi(t+T,a)=\phi(t,a)` for all real $`t`.

*Proof.* Run the trajectory for the return time $`T` before evolving for the arbitrary duration $`t`. By the composition law and the given return,

$$`\phi(t+T,a)=\phi(t,\phi(T,a))=\phi(t,a).`

This identity holds at every starting position along this trajectory because $`t` was arbitrary. It is the periodicity equation for the time function through $`a`.

*Reading note.* Usually we seek $`T>0`. The identity itself also makes sense at $`T=0`, which gives no information about recurrence, and it makes no assertion of a least positive period.
-/

theorem recurrenceLaw {φ : ℝ → ℝ → ℝ} (h : TimeLaw φ)
    {T a : ℝ} (back : φ T a = a) :
    Function.Periodic (fun t => φ t a) T := by
  intro t
  exact (h.add t T a).trans (congrArg (φ t) back)

/-!
### Workshop 1.8 — Transporting a velocity field

Suppose $`x` solves $`\dot x=F(x)`. Let $`u` be differentiable on the real line with derivative $`d`. Prove that $`y=u\circ x` solves $`\dot y=G(y)` if $`d(z)F(z)=G(u(z))` for all $`z`.

*Hint.* Compute the new speed before trying to express it in the new state variable.

*Solution.* At time $`t`, the chain rule gives the derivative $`u'(x(t))x'(t)`. Substitute the prescribed derivative and the equation for $`x`, obtaining $`d(x(t))F(x(t))`. The compatibility assumption evaluated at $`z=x(t)` turns this product into $`G(u(x(t)))=G(y(t))`.

The calculation applies at every time. No inverse of $`u` entered the proof.

*Reading note.* If several states share the same new coordinate, they must prescribe the same new velocity for a single-valued $`G` to work.
-/

theorem transportField {F G x u : ℝ → ℝ} (h : SolvesField F x)
    (du : ℝ → ℝ) (hu : ∀ y, HasDerivAt u (du y) y)
    (hg : ∀ y, du y * F y = G (u y)) : SolvesField G (u ∘ x) := by
  intro t
  rw [Function.comp_apply, ← hg]
  exact (hu _).comp t (h t)

/-!
## 2. Exponential stability

A cooling experiment records the difference $`x` between a body temperature and a fixed ambient temperature. Proportional heat loss suggests $`\dot x=rx` with $`r<0`. Reversing the sign changes the behavior completely. We will measure the separation between any two experiments as well as the distance to equilibrium.

Write $`L_r(a,t)=a e^{rt}` for the proposed trajectory starting at $`a`. The zero state is stable if for each tolerance $`\varepsilon>0` some initial allowance $`\delta>0` keeps all trajectories starting within $`\delta` of zero inside that tolerance for every future time. It is globally attractive if all initial states tend to zero.

Exponential stability asks for a bound $`|x(t)|\leq C e^{-\alpha t}|x(0)|` with fixed $`C,\alpha>0` for $`t\geq0`. Here the exact separation formula will give $`C=1` and $`\alpha=-r` when $`r<0`. We first verify that the formula describes every global solution.

*Scope.* Scalar linear dynamics, with stability and escape tested in forward time.
-/

/-!
### Theorem 2.1 — Solving the initial value problem

For real $`a,r`, prove that $`L_r(a,t)=a e^{rt}` solves $`\dot x=rx` globally and takes value $`a` at time zero.

*Proof.* The derivative of the inner function $`rt` is $`r`. The exponential is its own derivative, so the chain rule gives

$$`\frac{d}{dt}\bigl(a e^{rt}\bigr)=a e^{rt}r=rL_r(a,t).`

This identity holds for all real times. At zero the exponent vanishes, and $`e^0=1` gives $`L_r(a,0)=a`. Thus the same expression satisfies the differential equation and the prescribed initial condition.

*Reading note.* No division by $`a` was used. The zero initial condition is included without a separate limiting argument.
-/

section
open Real Filter Topology

def linOrbit (r a t : ℝ) := a * exp (r * t)

theorem linSolution (r a : ℝ) :
    SolvesField (fun x => r * x) (linOrbit r a) ∧
    linOrbit r a 0 = a := by
  constructor
  · intro t
    have d := ((hasDerivAt_id' t).const_mul r).exp.const_mul a
    unfold linOrbit
    convert d using 1
    ring
  · simp [linOrbit]

/-!
### Theorem 2.2 — Why the solution is unique

If $`x` is any global solution of $`\dot x=rx`, show $`x(t)=L_r(x(0),t)` for every $`t`.

*Proof.* Multiply by the compensating factor $`e^{-rt}` and differentiate $`u(t)=x(t)e^{-rt}`. The product rule gives

$$`u'(t)=rx(t)e^{-rt}-rx(t)e^{-rt}=0.`

By the mean value theorem a differentiable function with zero derivative on the line has equal values at any two times. Hence $`x(t)e^{-rt}=u(t)=u(0)=x(0)`. Multiply by the positive number $`e^{rt}` to recover the formula.

*Reading note.* This also covers a trajectory that passes through zero. Separating variables by dividing by $`x(t)` would require extra justification there.
-/

theorem linUnique {r : ℝ} {x : ℝ → ℝ}
    (h : SolvesField (fun y => r * y) x) (t : ℝ) :
    x t = linOrbit r (x 0) t := by
  let u := fun s => x s * exp (-r * s)
  have d (s : ℝ) : HasDerivAt u 0 s := by
    convert (h s).mul ((hasDerivAt_id' s).const_mul (-r)).exp using 1
    ring
  have e := is_const_of_deriv_eq_zero
    (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  simp only [u, neg_mul, exp_neg, mul_zero, exp_zero,
    div_one, ← div_eq_mul_inv] at e
  exact (div_eq_iff (exp_pos _).ne').mp e

/-!
### Lemma 2.3 — Multiplication of time factors

For every $`r`, prove the time law for $`\phi(t,a)=L_r(a,t)`.

*Proof.* The initial condition has already given $`\phi(0,a)=a`. For two durations use $`e^{u+v}=e^u e^v` and distribute $`r` across their sum.

$$`a e^{r(t+s)}=a e^{rt}e^{rs}=(a e^{rs})e^{rt}.`

The last expression first evolves $`a` for time $`s` and then takes that result as initial value for time $`t`. Thus evolving in stages agrees with evolving once.

*Reading note.* Exponential multiplication factors encode elapsed time. The return formula also works for negative durations since every factor is strictly positive.
-/

theorem linTimeLaw (r : ℝ) : TimeLaw (fun t a => linOrbit r a t) := by
  constructor
  · intro a
    exact (linSolution r a).2
  · intro t s a
    simp only [linOrbit, mul_add, exp_add]
    ring

/-!
### Theorem 2.4 — Exact separation of trajectories

For arbitrary $`r,a,b,t`, establish

$$`|L_r(a,t)-L_r(b,t)|=|a-b|e^{rt}.`

*Proof.* Both experiments use the same coefficient and clock. Subtract their states before taking absolute values. Factoring out the common multiplier gives $`(a-b)e^{rt}`. The absolute value of a product is the product of the absolute values, and the exponential is positive. We therefore obtain the stated identity.

*Reading note.* Taking $`b=0` measures distance to equilibrium. For $`r<0` the right side has the exact exponential decay rate $`-r`. For $`r=0` the distance stays unchanged.
-/

theorem linDistance (r a b t : ℝ) :
    |linOrbit r a t - linOrbit r b t| = |a - b| * exp (r * t) := by
  rw [linOrbit, linOrbit, ← sub_mul, abs_mul, abs_of_pos (exp_pos _)]

/-!
### Exercise 2.5 — One tolerance for all future times

Let $`r\leq0` and $`|a-b|<\varepsilon`. Show that $`|L_r(a,t)-L_r(b,t)|<\varepsilon` for every $`t\geq0`.

*Hint.* Bound the common exponential factor by its value at time zero.

*Solution.* Since $`r\leq0` and $`t\geq0`, we have $`rt\leq0`. Monotonicity of the exponential yields $`e^{rt}\leq1`. Multiply this inequality by the nonnegative distance $`|a-b|` and apply the separation formula.

$$`|L_r(a,t)-L_r(b,t)|\leq |a-b|<\varepsilon.`

This single initial tolerance works independently of the observation time.

*Reading note.* With $`b=0`, the same argument gives stability with $`\delta=\varepsilon`. It includes the zero rate, where attraction fails for nonzero initial states.
-/

theorem linStable {r : ℝ} (hr : r ≤ 0) {a b ε : ℝ}
    (h : |a - b| < ε) {t : ℝ} (ht : 0 ≤ t) :
    |linOrbit r a t - linOrbit r b t| < ε := by
  rw [linDistance]
  have e := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hr ht)
  exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) e) h

/-!
### Exercise 2.6 — Attraction from any starting value

Let $`r<0`. Show $`\lim_{t\to+\infty}L_r(a,t)=0` for every real $`a`.

*Hint.* Track the exponent as time increases. Use the exponential limit at negative infinity.

*Solution.* Multiplication by the fixed negative number $`r` sends a variable tending to positive infinity to one tending to negative infinity. Therefore $`rt\to-\infty`. The exponential tends to zero at that end of the line, so $`e^{rt}\to0`.

Multiplication by the fixed real number $`a` preserves convergence, with limiting value $`a\cdot0=0`. This conclusion holds on both sides of the equilibrium.

*Reading note.* Together with stability and uniqueness this proves global asymptotic stability for negative rates.
-/

theorem linDecay {r : ℝ} (hr : r < 0) (a : ℝ) :
    Tendsto (linOrbit r a) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => r * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg hr
  simpa [linOrbit, Function.comp_def] using
    (tendsto_exp_atBot.comp h).const_mul a

/-!
### Example 2.7 — A one-unit doubling time

At rate $`r=\log 2`, prove that one unit of elapsed time sends any initial value $`a` to $`2a`.

*Solution.* Substitute into the solution formula. Since multiplication by one leaves the rate unchanged, the exponential factor is $`e^{\log 2}`. The logarithm is the inverse of the real exponential on positive inputs, and $`2` is positive. Consequently

$$`L_{\log 2}(a,1)=a e^{\log 2}=2a.`

The calculation is independent of the initial value.

*Reading note.* The time law lets the same multiplier act on each later unit interval. The rate is a logarithm because elapsed times add while growth factors multiply.
-/

theorem linDouble (a : ℝ) : linOrbit (log 2) a 1 = 2 * a := by
  rw [linOrbit, mul_one, exp_log (by norm_num), mul_comm]

/-!
### Workshop 2.8 — Escaping any prescribed bound

Suppose $`r>0` and $`a\ne0`. Given any real bound $`B`, find a time $`t\geq0` with $`|L_r(a,t)|>B`.

*Hint.* Aim for the positive target $`M=|B|+|a|` and invert the exponential.

*Solution.* Since $`|a|>0` and $`M\geq|a|`, the ratio $`M/|a|` is at least one. Its logarithm is nonnegative. Take

$$`t=\frac{\log(M/|a|)}{r}.`

Then $`t\geq0` and $`e^{rt}=M/|a|`. The resulting absolute value is $`|a|M/|a|=M>B`.

*Reading note.* Choose $`B=1` and a nonzero starting value as close to zero as desired. This gives a direct failure of stability for positive rates.
-/

theorem linEscape {r a : ℝ} (hr : 0 < r) (ha : a ≠ 0) (B : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ B < |linOrbit r a t| := by
  let M := |B| + |a|
  have hm : 0 < |a| := abs_pos.mpr ha
  have e : 1 ≤ M / |a| :=
    (one_le_div hm).mpr (le_add_of_nonneg_left (abs_nonneg _))
  refine ⟨log (M / |a|) / r, div_nonneg (log_nonneg e) hr.le, ?_⟩
  rw [linOrbit, mul_div_cancel₀ _ hr.ne', exp_log (by linarith),
    abs_mul, abs_of_pos (by linarith : 0 < M / |a|),
    mul_div_cancel₀ _ hm.ne']
  exact lt_of_le_of_lt (le_abs_self B) (lt_add_of_pos_right _ hm)
end

/-!
## 3. Logistic growth

When a population is small its growth can be nearly proportional to its size. Crowding makes that prediction less reliable near a resource limit. Measure population in units of carrying capacity and time in units of the reciprocal low-density growth rate. A simple model for the resulting fraction $`x` is $`\dot x=F(x)=x(1-x)`.

The factor $`x` counts the population available to reproduce. The factor $`1-x` decreases as resources fill. We will locate the fastest growth exactly, then construct trajectories for initial fractions strictly between zero and one.

The proposed solution uses a constant $`c` to record the initial ratio of unused capacity to occupied capacity. Its formula is $`S_c(t)=1/(1+c e^{-t})`. For $`c\geq0` this denominator stays positive at all times. This check is essential before differentiating the reciprocal or calling the formula a global solution.

*Scope.* Normalized growth with global trajectories constructed for interior data.
-/

/-!
### Lemma 3.1 — Two stationary populations

Determine all real equilibria of the field $`F(x)=x(1-x)`.

*Proof.* A stationary trajectory requires $`F(x)=0`. Over the real numbers a product is zero exactly when at least one factor vanishes. The first factor gives $`x=0`, and the second gives $`1-x=0`, or $`x=1`.

Both values indeed make the product zero, so the equilibrium list is complete.

*Reading note.* Dividing the equilibrium equation by $`x` would discard the empty population. The other root represents a population at capacity.
-/

section
open Real Filter Topology

def crowd (x : ℝ) := x * (1 - x)

theorem crowdZeros (x : ℝ) : crowd x = 0 ↔ x = 0 ∨ x = 1 := by
  rw [crowd, mul_eq_zero, sub_eq_zero, eq_comm (a := 1)]

/-!
### Theorem 3.2 — Direction below capacity

For $`x>0`, show that $`F(x)>0` exactly when $`x<1`.

*Proof.* Multiplication by the strictly positive number $`x` preserves signs. Thus $`x(1-x)>0` is equivalent to $`1-x>0`. Adding $`x` to both sides gives the stated condition.

Conversely a positive fraction below one has two positive factors, so the velocity really is positive.

*Reading note.* A phase line records arrows determined by signs of the velocity. The arrow for $`0<x<1` points toward larger populations.
-/

theorem crowdGrowth {x : ℝ} (h : 0 < x) :
    0 < crowd x ↔ x < 1 := by
  rw [crowd, mul_pos_iff_of_pos_left h, sub_pos]

/-!
### Exercise 3.3 — Fastest absolute growth

Prove that $`F(x)\leq1/4` for all real $`x`, with equality exactly at $`x=1/2`.

*Hint.* Compare the quadratic with a square centered halfway between its zeros.

*Solution.* Expanding the square gives an exact identity.

$$`\tfrac14-x(1-x)=(x-\tfrac12)^2.`

The square is nonnegative, so the difference on the left cannot be negative. Equality requires the square to vanish. A real square vanishes precisely when its base is zero, giving $`x=1/2`. Substitution gives growth $`1/4`.

*Reading note.* The absolute increase peaks at half capacity. The per capita increase for positive populations is $`1-x` and has a different dependence on density.
-/

theorem crowdMaximum (x : ℝ) :
    crowd x ≤ 1 / 4 ∧ (crowd x = 1 / 4 ↔ x = 1 / 2) := by
  unfold crowd
  have h := sq_nonneg (x - 1 / 2)
  refine ⟨by nlinarith, ?_⟩
  constructor
  · intro e
    have z : (x - 1 / 2) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)
  · intro e
    rw [e]
    norm_num

/-!
### Theorem 3.4 — Checking the logistic curve

For $`c\geq0`, show that $`S_c(t)=(1+c e^{-t})^{-1}` solves $`\dot x=x(1-x)` at every real time.

*Proof.* Put $`D(t)=1+c e^{-t}`. The denominator is at least one, so differentiation of its reciprocal is valid everywhere. Since $`D'(t)=-c e^{-t}`, we obtain

$$`S_c'(t)=\frac{c e^{-t}}{D(t)^2}`

$$`=\frac{1}{D(t)}\frac{D(t)-1}{D(t)}=S_c(t)(1-S_c(t)).`

This gives the prescribed velocity at every point of the trajectory.

*Reading note.* A negative $`c` would allow a vanishing denominator, so the derivative calculation alone would no longer supply a global solution.
-/

def sigmoid (c t : ℝ) := (1 + c * exp (-t))⁻¹

theorem sigmoidSolves {c : ℝ} (hc : 0 ≤ c) :
    SolvesField crowd (sigmoid c) := by
  intro t
  have e : 0 < 1 + c * exp (-t) := by positivity
  have d := (((hasDerivAt_id' t).neg.exp.const_mul c).const_add 1)
  unfold crowd sigmoid
  convert d.inv e.ne' using 1
  simp only [Pi.neg_apply]
  field_simp
  ring

/-!
### Example 3.5 — Centering the curve

For the choice $`c=1`, show that the logistic curve begins at half capacity at time zero.

*Solution.* The term $`e^{-t}` becomes $`e^0=1` at time zero. With $`c=1` the denominator is $`1+1\cdot1=2`. Its reciprocal is $`1/2`, as claimed.

At this time the occupied and unused shares are equal. The maximum growth calculation therefore identifies the position of this particular trajectory at its fastest increase.

*Reading note.* The parameter $`c` sets the time at which the whole population reaches a given intermediate fraction.
-/

theorem sigmoidHalf : sigmoid 1 0 = 1 / 2 := by
  norm_num [sigmoid]

/-!
### Exercise 3.6 — Staying between the barriers

For $`c>0` prove $`0<S_c(t)<1` at every real time $`t`.

*Hint.* Bound the denominator strictly before taking its reciprocal.

*Solution.* Every finite real exponent has positive exponential. Multiplication by $`c>0` gives $`c e^{-t}>0`. Therefore $`D=1+c e^{-t}>1`.

Its reciprocal is positive since $`D` is positive. Taking reciprocals reverses the strict inequality between the two positive numbers $`D` and one, so $`D^{-1}<1`. This proves both inequalities simultaneously.

*Reading note.* These bounds apply equally far into the past and the future. Approaching capacity need not mean reaching it at a finite time.
-/

theorem sigmoidBand {c : ℝ} (hc : 0 < c) (t : ℝ) :
    0 < sigmoid c t ∧ sigmoid c t < 1 := by
  unfold sigmoid
  have h := mul_pos hc (exp_pos (-t))
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩

/-!
### Theorem 3.7 — Saturation in the long run

For each fixed real $`c`, show that the expression $`S_c(t)` tends to one as $`t\to+\infty`, using its values for sufficiently large $`t`.

*Proof.* As time tends to positive infinity, $`-t` tends to negative infinity. Thus $`e^{-t}\to0` and multiplication by the fixed constant gives $`c e^{-t}\to0`. The denominator tends to one.

Since the limiting denominator is nonzero, the reciprocal is continuous there. Its limit is the reciprocal of one, again one.

*Reading note.* Even for negative $`c` the denominator eventually stays close to one. The limit concerns only that tail of the expression and makes no global solution claim for negative $`c`.
-/

theorem sigmoidLimit (c : ℝ) : Tendsto (sigmoid c) atTop (𝓝 1) := by
  have h := (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul c
  have d : Tendsto (fun t => 1 + c * exp (-t)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using h.const_add 1
  simpa only [inv_one] using d.inv₀ one_ne_zero

/-!
### Workshop 3.8 — Fitting an initial fraction

For $`0<a<1`, construct a global logistic solution starting at $`a`, remaining strictly between zero and one and tending to one.

*Hint.* Solve $`a=1/(1+c)` for $`c`. Check the sign before applying the previous results.

*Solution.* Set $`c=a^{-1}-1`. The inequalities on $`a` imply $`a^{-1}>1`, so $`c>0`. The verified curve $`S_c` solves the equation and remains in the required open interval for every time.

At time zero its value is $`(1+a^{-1}-1)^{-1}=a`. The saturation result gives the limit one, completing the construction.

*Reading note.* This produces a solution with the stated properties. It does not rely on a general existence or uniqueness theorem.
-/

theorem sigmoidFit {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    ∃ x, SolvesField crowd x ∧ x 0 = a ∧
      (∀ t, 0 < x t ∧ x t < 1) ∧ Tendsto x atTop (𝓝 1) := by
  have h : 0 < a⁻¹ - 1 := sub_pos.mpr (one_lt_inv₀ ha |>.mpr hb)
  refine ⟨sigmoid (a⁻¹ - 1), sigmoidSolves h.le, ?_, sigmoidBand h,
    sigmoidLimit _⟩
  simp [sigmoid]
end

/-!
## 4. The saddle-node bifurcation

A system can lose all nearby stationary states when a control changes only slightly. Consider $`\dot x=F_\mu(x)=\mu-x^2`, where the real parameter $`\mu` stays fixed during each run. To draw the equilibrium diagram, put $`\mu` on the horizontal axis and mark every state with zero velocity above that parameter.

A bifurcation is a qualitative change in the dynamics as a parameter varies. A saddle-node bifurcation joins two equilibrium branches at a fold. In this example the equation $`\mu=x^2` makes the fold visible. We will determine where the two branches occur and which way the arrows between them point.

The field derivative at an equilibrium measures the first-order response to displacement. A negative slope gives a restoring linearized velocity and a positive slope gives a repelling one. A zero slope requires higher-order information. The branch calculations below concern the actual field and its derivative.

*Scope.* Equilibria, signs and linearized slopes of a scalar fold.
-/

/-!
### Lemma 4.1 — Before the fold

For $`\mu<0`, prove that $`F_\mu(x)<0` at every real state.

*Proof.* The square of a real number is nonnegative. Subtracting $`x^2` can therefore only decrease the value of $`\mu` or leave it unchanged. Consequently $`F_\mu(x)=\mu-x^2\leq\mu<0`.

The strict inequality excludes every possible equilibrium in this regime. All arrows on the phase line point toward smaller values of $`x`.

*Reading note.* The bound by $`\mu` is uniform over the entire line. It remains valid even very close to the place where the first equilibrium will appear.
-/

section
open Real

def foldField (μ x : ℝ) := μ - x ^ 2

theorem foldNoRoots {μ : ℝ} (h : μ < 0) (x : ℝ) :
    foldField μ x < 0 := by
  unfold foldField
  linarith [sq_nonneg x]

/-!
### Example 4.2 — The collision parameter

At $`\mu=0`, show that $`F_0(x)=0` holds precisely at $`x=0`.

*Solution.* The equilibrium equation is $`-x^2=0`. Multiplying by $`-1` gives $`x^2=0`, which for real $`x` forces $`x=0`. Conversely substitution of zero gives zero velocity.

Here the field has two identical linear factors up to the overall sign. The single equilibrium is a double root of the field polynomial.

*Reading note.* On both sides of zero the squared term makes the velocity negative. Zero velocity at the root alone would miss this one-sided behavior.
-/

theorem foldVertex (x : ℝ) : foldField 0 x = 0 ↔ x = 0 := by
  simp [foldField]

/-!
### Theorem 4.3 — The two equilibrium branches

For $`\mu\geq0`, prove $`F_\mu(x)=0` if and only if $`x=\sqrt\mu` or $`x=-\sqrt\mu`.

*Proof.* Move the squared term to the other side. The equation becomes $`x^2=\mu`. The nonnegative square root satisfies $`(\sqrt\mu)^2=\mu`, so we can compare two squares.

Factoring their difference gives $`(x-\sqrt\mu)(x+\sqrt\mu)=0`. Either factor may vanish, and either resulting value solves the original equation. These are all the possibilities.

*Reading note.* For positive $`\mu` the roots have opposite signs. At zero the two formulas specify one and the same equilibrium.
-/

theorem foldRoots {μ : ℝ} (h : 0 ≤ μ) (x : ℝ) :
    foldField μ x = 0 ↔ x = √μ ∨ x = -√μ := by
  rw [foldField, sub_eq_zero, eq_comm,
    ← sq_sqrt h, sq_eq_sq_iff_eq_or_eq_neg, sq_sqrt h]

/-!
### Lemma 4.4 — Computing the local slope

For fixed real $`\mu`, prove $`F_\mu'(x)=-2x` for every $`x`.

*Proof.* The parameter is held fixed as $`x` varies, so its derivative with respect to the state is zero. By the power rule the derivative of $`x^2` is $`2x`. Subtracting the derivatives gives $`0-2x=-2x`.

The calculation holds at the origin too, where the derivative vanishes.

*Reading note.* This derivative concerns nearby states at one fixed parameter. Differentiating the equilibrium branch with respect to $`\mu` would ask a different question.
-/

theorem foldDerivative (μ x : ℝ) :
    HasDerivAt (foldField μ) (-2 * x) x := by
  convert ((hasDerivAt_id' x).pow 2).const_sub μ using 1
  norm_num

/-!
### Theorem 4.5 — Opposite slopes after the collision

For $`\mu>0`, prove $`F_\mu'(\sqrt\mu)<0` and $`F_\mu'(-\sqrt\mu)>0`.

*Proof.* The positive square root is strictly positive in this parameter range. At the positive equilibrium the derivative formula gives $`-2\sqrt\mu`, a strictly negative number.

At the negative equilibrium the same formula gives $`-2(-\sqrt\mu)=2\sqrt\mu`, which is strictly positive. Thus the linearized scalar equations have opposite growth signs.

*Reading note.* The magnitude of both slopes approaches zero as the branches meet. The linear approximation at the meeting point has no preferred direction.
-/

theorem foldSlopes {μ : ℝ} (h : 0 < μ) :
    deriv (foldField μ) (√μ) < 0 ∧ 0 < deriv (foldField μ) (-√μ) := by
  rw [(foldDerivative _ _).deriv, (foldDerivative _ _).deriv]
  constructor <;> linarith [sqrt_pos.mpr h]

/-!
### Exercise 4.6 — Locating rightward motion

Show that $`F_\mu(x)>0` exactly when $`|x|<\sqrt\mu`, with the convention $`\sqrt\mu=0` for negative $`\mu`.

*Hint.* First isolate $`x^2`. The nonnegative square root of $`x^2` is $`|x|`.

*Solution.* For $`\mu\geq0`, positive velocity means $`x^2<\mu`. The square root is strictly increasing on nonnegative numbers, so this is equivalent to $`\sqrt{x^2}<\sqrt\mu`, giving the claim.

For $`\mu<0` the velocity is always negative and the inequality $`|x|<0` is impossible. The two conditions are therefore equivalent in this case too.

*Reading note.* For positive parameters the interval between the equilibria is exactly the part of the phase line with rightward arrows.
-/

theorem foldArrows (μ x : ℝ) :
    0 < foldField μ x ↔ |x| < √μ := by
  rw [foldField, sub_pos, ← Real.sqrt_sq_eq_abs x]
  exact (Real.sqrt_lt_sqrt_iff (sq_nonneg x)).symm

/-!
### Exercise 4.7 — Reading one slice of the diagram

Find every equilibrium at parameter $`\mu=4` and prove the list is exhaustive.

*Hint.* Specialize the two-branch formula and check the sign convention for the square root.

*Solution.* The parameter four is positive, so the branch theorem applies. Its nonnegative square root equals two because $`2\geq0` and $`2^2=4`. Consequently the equilibrium condition is $`x=2` or $`x=-2`.

Each value squares to four. Conversely the branch theorem has reduced every possible root to one of these two choices, which proves completeness.

*Reading note.* An equilibrium diagram records both solutions over the same horizontal coordinate. A single-valued graph of $`x` as a function of $`\mu` would lose one branch.
-/

theorem foldExample (x : ℝ) :
    foldField 4 x = 0 ↔ x = 2 ∨ x = -2 := by
  have e : √(4 : ℝ) = 2 := by
    exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr
      (by norm_num)
  rw [foldRoots (by norm_num : (0 : ℝ) ≤ 4), e]

/-!
### Workshop 4.8 — Harvesting and a fold

For a constant removal rate $`h`, prove that $`x(1-x)-h=0` is equivalent to $`F_{1/4-h}(x-1/2)=0`.

*Hint.* Translate the state to the point of maximum unharvested growth.

*Solution.* Complete the square in the net growth rate.

$$`x(1-x)-h=(\tfrac14-h)-(x-\tfrac12)^2.`

With the shifted coordinate $`u=x-1/2` and the new parameter $`\mu=1/4-h`, the expression is exactly $`F_\mu(u)`. Setting either expression to zero is therefore the same condition.

*Reading note.* The sign of $`\mu` changes at $`h=1/4`. The equilibrium branches meet when removal equals the largest possible natural growth.
-/

theorem harvestThreshold (h x : ℝ) :
    crowd x - h = 0 ↔ foldField (1 / 4 - h) (x - 1 / 2) = 0 := by
  unfold crowd foldField
  have e : x * (1 - x) - h = 1 / 4 - h - (x - 1 / 2) ^ 2 := by ring
  rw [e]
end

/-!
## 5. Symmetry and the pitchfork

A straight rod bent to the left can have a mirror image bent to the right. To model the choice of direction, let $`x` be signed displacement from a symmetric state and take $`\dot x=P_\mu(x)=x(\mu-x^2)`. Changing $`x` to $`-x` should reverse the velocity.

In a supercritical pitchfork the central equilibrium persists as a parameter increases and a pair of symmetric branches emerges on the positive parameter side. We will read that diagram directly from the zeros of $`P_\mu` and compare the slopes with the scalar exponential equation.

For contrast we will also analyze the transcritical field $`Q_\mu(x)=x(\mu-x)`. Its two branches cross and exchange their linearized growth signs. Both examples have a persistent equilibrium at zero. What distinguishes them is the number and placement of the other branches and the symmetry of the velocity field.

*Scope.* Scalar pitchfork and transcritical branches, with exact field derivatives.
-/

/-!
### Lemma 5.1 — Reflection reverses velocity

Prove that $`P_\mu(-x)=-P_\mu(x)` for every parameter and state.

*Proof.* The square of the reflected state equals the square of the original state. Thus the even factor $`\mu-x^2` has the same value at both positions. The linear factor changes sign, giving

$$`P_\mu(-x)=(-x)(\mu-x^2)=-P_\mu(x).`

This equation is precisely the definition of oddness in the state variable.

*Reading note.* If a positive state is stationary, its negative must be stationary too. This is a useful check on any proposed equilibrium diagram for a symmetric model.
-/

section
open Real

def pitch (μ x : ℝ) := x * (μ - x ^ 2)

theorem pitchOdd (μ x : ℝ) : pitch μ (-x) = -pitch μ x := by
  unfold pitch
  ring

/-!
### Theorem 5.2 — Splitting the equilibrium equation

Show that $`P_\mu(x)=0` exactly when $`x=0` or $`x^2=\mu`.

*Proof.* The field is a product of the state and a quadratic factor. A product of real numbers vanishes if and only if either factor vanishes. The first gives the central branch $`x=0` for every $`\mu`.

The second factor vanishes precisely when $`\mu-x^2=0`, or equivalently $`x^2=\mu`. Both alternatives make the original field zero, so this decomposition is exhaustive.

*Reading note.* Retaining the factor $`x` separates this picture from the fold. A branch is present even when the quadratic factor has no real roots.
-/

theorem pitchRoots (μ x : ℝ) :
    pitch μ x = 0 ↔ x = 0 ∨ x ^ 2 = μ := by
  rw [pitch, mul_eq_zero, sub_eq_zero, eq_comm (a := μ)]

/-!
### Exercise 5.3 — The nonpositive side

For $`\mu\leq0`, prove that zero is the only equilibrium of $`P_\mu`.

*Hint.* Compare any candidate square $`x^2=\mu` with the lower bound zero.

*Solution.* The branch decomposition leaves the alternative $`x^2=\mu` to analyze. Since $`x^2\geq0` and $`\mu\leq0`, equality implies $`0\leq x^2\leq0`. Thus $`x^2=0` and $`x=0`.

Conversely $`P_\mu(0)=0` because the first factor vanishes. This proves existence and uniqueness on the entire nonpositive parameter side.

*Reading note.* At zero parameter the quadratic factor also vanishes at the origin. It increases the multiplicity of the existing root.
-/

theorem pitchBelow {μ : ℝ} (h : μ ≤ 0) (x : ℝ) :
    pitch μ x = 0 ↔ x = 0 := by
  rw [pitchRoots]
  exact or_iff_left_of_imp (fun e => sq_eq_zero_iff.mp
    (le_antisymm (e.trans_le h) (sq_nonneg x)))

/-!
### Theorem 5.4 — Three branches after onset

For $`\mu>0`, show that $`P_\mu(x)=0` exactly when $`x=0`, $`x=\sqrt\mu` or $`x=-\sqrt\mu`.

*Proof.* The factor $`x` again gives the central solution. The remaining factor is the fold field $`\mu-x^2`. Its zeros for positive $`\mu` are exactly the two signed square roots. The product vanishes at every one of these values and nowhere else.

Since $`\sqrt\mu>0`, the additional solutions lie on opposite sides of zero.

*Reading note.* The two displaced equilibria select opposite signs, although the equation itself treats the two directions symmetrically.
-/

theorem pitchAbove {μ : ℝ} (h : 0 < μ) (x : ℝ) :
    pitch μ x = 0 ↔ x = 0 ∨ x = √μ ∨ x = -√μ := by
  rw [pitch, mul_eq_zero]
  exact or_congr_right (foldRoots h.le x)

/-!
### Lemma 5.5 — The linearized coefficient

Compute the derivative of $`P_\mu` with respect to the state and show that it equals $`\mu-3x^2`.

*Proof.* Differentiate the product $`x(\mu-x^2)` with $`\mu` fixed. The derivative of the first factor is one and that of the second is $`-2x`. Hence

$$`P_\mu'(x)=1\cdot(\mu-x^2)+x(-2x)=\mu-3x^2.`

Both factors are polynomials, so this holds for every real state.

*Reading note.* At zero the slope is $`\mu`. Thus the central branch changes its linearized growth sign as the two outer branches appear.
-/

theorem pitchDerivative (μ x : ℝ) :
    HasDerivAt (pitch μ) (μ - 3 * x ^ 2) x := by
  convert (hasDerivAt_id' x).mul (foldDerivative μ x) using 1
  unfold foldField
  ring

/-!
### Exercise 5.6 — Slopes on both outer branches

Suppose $`x\ne0` and $`P_\mu(x)=0`. Prove $`P_\mu'(x)=-2\mu`.

*Hint.* First use the equilibrium equation to eliminate $`x^2`.

*Solution.* The condition $`x\ne0` rules out the first alternative in the branch decomposition. Therefore $`x^2=\mu`. Substitute into the derivative formula to get $`P_\mu'(x)=\mu-3\mu=-2\mu`.

This computation works for either sign of $`x` and so treats the two outer branches at once.

*Reading note.* A nonzero real square is positive. Consequently both outer slopes are negative whenever the corresponding branches exist.
-/

theorem pitchBranchSlope {μ x : ℝ} (hx : x ≠ 0)
    (h : pitch μ x = 0) : deriv (pitch μ) x = -2 * μ := by
  rw [(pitchDerivative μ x).deriv, ((pitchRoots μ x).mp h).resolve_left hx]
  ring

/-!
### Example 5.7 — Direction when the slope vanishes

At parameter zero, prove $`xP_0(x)<0` for every $`x\ne0`.

*Solution.* Substitution of zero gives the field $`P_0(x)=-x^3`. Its product with the state is $`-x^4`. For a nonzero state the square $`x^2` is strictly positive, and multiplying it by itself gives $`x^4>0`. Negating gives the strict inequality.

Thus state and velocity have opposite signs on either side of the origin.

*Reading note.* The derivative at the origin vanishes. The cubic term still determines a restoring direction, which the linearized field alone cannot show.
-/

theorem pitchCritical (x : ℝ) (hx : x ≠ 0) :
    x * pitch 0 x < 0 := by
  have h : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  unfold pitch
  nlinarith [mul_pos h h]

/-!
### Workshop 5.8 — Two branches exchange slopes

For $`Q_\mu(x)=x(\mu-x)` show its roots are exactly $`0` and $`\mu`, allowing coincidence. Prove $`Q_\mu'(0)=\mu` and $`Q_\mu'(\mu)=-\mu`.

*Hint.* Keep the factorization to find the roots. Apply the product rule before inserting either root.

*Solution.* The first factor vanishes at zero and the second at $`\mu`. These are all the roots by the zero-product law. Differentiating gives $`Q_\mu'(x)=(\mu-x)-x=\mu-2x`.

At $`x=0` this gives $`\mu`. At $`x=\mu` it gives $`\mu-2\mu=-\mu`. The two slopes have opposite signs whenever the branches are distinct.

*Reading note.* Here the second branch exists for negative parameters too. It passes through the central branch as the parameter crosses zero.
-/

def exchange (μ x : ℝ) := x * (μ - x)

theorem exchangeBranches (μ x : ℝ) :
    (exchange μ x = 0 ↔ x = 0 ∨ x = μ) ∧
    deriv (exchange μ) 0 = μ ∧ deriv (exchange μ) μ = -μ := by
  have d (z : ℝ) : HasDerivAt (exchange μ) (μ - 2 * z) z := by
    convert (hasDerivAt_id' z).mul ((hasDerivAt_id' z).const_sub μ)
      using 1
    ring
  rw [(d 0).deriv, (d μ).deriv, exchange, mul_eq_zero, sub_eq_zero]
  exact ⟨by rw [eq_comm (a := μ)], by ring, by ring⟩
end

/-!
## 6. The overdamped pendulum

A heavily damped rotor can settle at a fixed angle under weak forcing and keep turning under stronger forcing. In the first-order model $`\dot\theta=T_a(\theta)=a-\sin\theta`, the drive $`a` is constant and the restoring torque is periodic. Time has been scaled so that the sine term has coefficient one.

Treat $`\theta` as a real coordinate that counts turns. Angles differing by an integer multiple of $`2\pi` describe the same point on the circle. An angular velocity is well defined there if it is unchanged by all such shifts. A locked phase is a zero of this velocity.

We will find the exact range of drives permitting locking. Inside that range, reflection across $`\pi/2` produces a second balance and reverses the slope. Finally a scalar function on the real angle will measure dissipation. Its dependence on the turn count matters whenever the drive is nonzero.

*Scope.* A first-order angular equation lifted to real angles, in radians.
-/

/-!
### Lemma 6.1 — Independence of turn count

For every integer $`n` and real $`a,\theta`, show $`T_a(\theta+2\pi n)=T_a(\theta)`.

*Proof.* Adding one full turn preserves sine. Repeated application gives the same conclusion for any positive integer number of turns. Subtracting a turn also preserves sine, giving the negative integer cases. Zero turns changes nothing.

In $`a-\sin(\theta+2\pi n)` the drive is constant and the sine therefore reduces to $`\sin\theta`. This proves the claimed equality.

*Reading note.* The same angular velocity is assigned to all representatives of a point on the circle. This allows us to do the calculations on the real line.
-/

section
open Real

def torque (a θ : ℝ) := a - sin θ

theorem torquePeriodic (a θ : ℝ) (n : ℤ) :
    torque a (θ + n * (2 * π)) = torque a θ := by
  rw [torque, torque, sin_add_int_mul_two_pi]

/-!
### Theorem 6.2 — The locking window

Prove that an angle with $`T_a(\theta)=0` exists if and only if $`-1\leq a\leq1`.

*Proof.* If the torque vanishes, then $`a=\sin\theta`. The sine of a real angle lies between $`-1` and one inclusive, giving the necessary bounds.

Conversely assume both bounds. The principal inverse sine $`\alpha=\arcsin a` satisfies $`\sin\alpha=a` on this interval. Substituting $`\alpha` in the field gives $`T_a(\alpha)=a-a=0` and provides a specific locked phase.

*Reading note.* The endpoints belong to the locking window. They require separate attention because the slope at the balance can vanish.
-/

theorem torqueLock (a : ℝ) :
    (∃ θ, torque a θ = 0) ↔ -1 ≤ a ∧ a ≤ 1 := by
  constructor
  · rintro ⟨θ, h⟩
    rw [torque, sub_eq_zero] at h
    rw [h]
    exact ⟨neg_one_le_sin _, sin_le_one _⟩
  · rintro ⟨hl, hu⟩
    exact ⟨arcsin a, sub_eq_zero.mpr (sin_arcsin hl hu).symm⟩

/-!
### Exercise 6.3 — Bounding the running speed

For $`a>1`, show $`0<a-1\leq T_a(\theta)\leq a+1` at every angle.

*Hint.* Subtract the bounds on sine from $`a`, remembering the reversal of inequalities.

*Solution.* The drive condition gives $`a-1>0`. Since $`\sin\theta\leq1`, subtracting the sine gives at least $`a-1`. Since $`\sin\theta\geq-1`, the same difference is at most $`a+1`. Together these are the proposed bounds.

*Reading note.* The positive lower bound excludes a stationary phase. It also quantifies how the guarantee of forward motion weakens as the drive approaches one from above.
-/

theorem torqueFast {a : ℝ} (ha : 1 < a) (θ : ℝ) :
    0 < a - 1 ∧ a - 1 ≤ torque a θ ∧ torque a θ ≤ a + 1 := by
  unfold torque
  exact ⟨by linarith, by linarith [sin_le_one θ],
    by linarith [neg_one_le_sin θ]⟩

/-!
### Lemma 6.4 — Sensitivity to angular displacement

Compute the field derivative and prove $`T_a'(\theta)=-\cos\theta`.

*Proof.* Differentiate with respect to angle, holding the drive fixed. The constant $`a` has zero derivative, while the derivative of $`\sin\theta` is $`\cos\theta` in radians. The subtraction rule gives $`0-\cos\theta=-\cos\theta`.

Both terms are differentiable for every real angle, so the formula is global.

*Reading note.* The drive changes where the field vanishes. Its value enters the slope at a locked phase indirectly through the angle of that phase.
-/

theorem torqueSlope (a θ : ℝ) :
    HasDerivAt (torque a) (-cos θ) θ :=
  (hasDerivAt_sin θ).const_sub a

/-!
### Example 6.5 — A degenerate balance

At drive $`a=1`, verify $`T_1(\pi/2)=0` and $`T_1'(\pi/2)=0`.

*Solution.* The angle $`\pi/2` has sine one. Substituting into the velocity field gives $`1-1=0`. The derivative formula gives $`-\cos(\pi/2)`, which vanishes because the cosine there is zero.

The same point is therefore a stationary phase and a horizontal tangent of the velocity graph.

*Reading note.* Just above this drive the positive speed bound holds everywhere. At the threshold the bound weakens to zero and is attained.
-/

theorem torqueCritical :
    torque 1 (π / 2) = 0 ∧ deriv (torque 1) (π / 2) = 0 := by
  rw [(torqueSlope _ _).deriv, torque, sin_pi_div_two, cos_pi_div_two]
  norm_num

/-!
### Theorem 6.6 — Two balances of opposite slope

Let $`-1<a<1` and $`\alpha=\arcsin a`. Show that $`\alpha` and $`\pi-\alpha` are both locked, with negative and positive field slopes respectively.

*Proof.* The sine of each angle equals $`a` because reflection preserves sine. Thus both torques vanish. The cosine at $`\alpha` is $`\sqrt{1-a^2}`. The radicand equals $`(1-a)(1+a)>0`, so this cosine is positive.

The field slope is the negative cosine. At $`\alpha` it is therefore negative. Reflection negates the cosine, giving a positive slope at $`\pi-\alpha`.

*Reading note.* The opposite slopes distinguish the two phases even on the circle. The strict bounds on the drive are used to make the square root positive.
-/

theorem torquePair {a : ℝ} (hl : -1 < a) (hu : a < 1) :
    torque a (arcsin a) = 0 ∧ torque a (π - arcsin a) = 0 ∧
    deriv (torque a) (arcsin a) < 0 ∧
    0 < deriv (torque a) (π - arcsin a) := by
  have h : 0 < √(1 - a ^ 2) := sqrt_pos.mpr
    (by nlinarith [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hl)])
  rw [(torqueSlope _ _).deriv, (torqueSlope _ _).deriv,
    torque, torque, sin_pi_sub, sin_arcsin hl.le hu.le, cos_pi_sub,
    cos_arcsin]
  exact ⟨sub_self _, sub_self _, neg_neg_of_pos h, by linarith⟩

/-!
### Exercise 6.7 — Reversing the applied drive

Prove $`T_{-a}(-\theta)=-T_a(\theta)`.

*Hint.* Apply the oddness of sine to the reflected angle.

*Solution.* Substitute the negative drive and angle into the field. Since $`\sin(-\theta)=-\sin\theta`, the result is

$$`-a-\sin(-\theta)=-a+\sin\theta=-(a-\sin\theta).`

This is exactly the negative of the original velocity at $`\theta`.

*Reading note.* The bound for $`a>1` can now be read in reverse for drives below $`-1`. Both the drive and the observed direction must be reflected.
-/

theorem torqueReflection (a θ : ℝ) :
    torque (-a) (-θ) = -torque a θ := by
  rw [torque, torque, sin_neg]
  ring

/-!
### Workshop 6.8 — A descending potential

If $`\theta(t)` solves the lifted equation, prove that $`U(t)=-a\theta(t)-\cos(\theta(t))` has derivative $`-T_a(\theta(t))^2`.

*Hint.* Differentiate the cosine through the trajectory and factor out the angular speed.

*Solution.* The chain rule gives $`U'=(-a+\sin\theta)\theta'`. The first factor equals $`-T_a(\theta)` and the second is $`T_a(\theta)` by the equation of motion. Their product is the negative square of the angular velocity.

Thus the derivative is nonpositive and can vanish only at a locked phase.

*Reading note.* One turn changes the linear term by $`-2\pi a`. For nonzero drive this potential belongs to the real lift, even though its derivative along solutions depends only on phase.
-/

theorem torqueDissipation {a : ℝ} {x : ℝ → ℝ}
    (h : SolvesField (torque a) x) (t : ℝ) :
    HasDerivAt (fun s => -a * x s - cos (x s))
      (-(torque a (x t)) ^ 2) t := by
  convert ((h t).const_mul (-a)).sub (h t).cos using 1
  unfold torque
  ring
end

/-!
## 7. Planar linear systems

A particle in the plane has position $`(x,y)` and two velocity components. A linear field takes the form $`\dot x=ax+by`, $`\dot y=cx+dy` with constant real coefficients. Even when neither coordinate follows an independent scalar equation, the sum and difference sometimes do.

Package the coefficients in a matrix $`A` with rows $`(a,b)` and $`(c,d)`. Its trace is $`a+d` and its determinant is $`ad-bc`. A real eigenvector is a nonzero vector $`w` with $`Aw=zw` for some real number $`z`, its eigenvalue. The characteristic polynomial is $`\det(zI-A)`, where $`I` is the identity matrix.

We will work in coordinates and then solve the modes of a saddle, a system with contracting and expanding directions. In our example the coordinate axes mix, so we must identify the right linear combinations before applying scalar exponential growth.

*Scope.* Real two-dimensional matrices and the saddle $`\dot x=-y,\ \dot y=-x`.
-/

/-!
### Theorem 7.1 — Reading the characteristic polynomial

For a real matrix with rows $`(a,b)` and $`(c,d)`, expand $`\det(zI-A)` and show that it equals $`z^2-(a+d)z+ad-bc`.

*Proof.* The shifted matrix has diagonal entries $`z-a,z-d` and off-diagonal entries $`-b,-c`. By the two-dimensional determinant formula its determinant is

$$`(z-a)(z-d)-(-b)(-c)=z^2-az-dz+ad-bc.`

Collect the two terms containing one power of $`z`. Their coefficient is the negative trace, and the constant term is the original determinant.

*Reading note.* The two matrix invariants reduce the characteristic equation to a single quadratic.
-/

theorem charPlane (a b c d z : ℝ) :
    (z - a) * (z - d) - (-b) * (-c) =
    z ^ 2 - (a + d) * z + (a * d - b * c) := by
  ring

/-!
### Example 7.2 — A pair of opposite rates

For $`\dot x=-y`, $`\dot y=-x`, show that the characteristic equation $`z^2-1=0` holds exactly for $`z=1` or $`z=-1`.

*Solution.* The diagonal entries are zero and the off-diagonal entries are both $`-1`. Thus the trace is zero and the determinant is $`-1`. Substitution gives $`z^2-1`.

Factor the difference of squares as $`(z-1)(z+1)`. The product vanishes precisely when $`z-1=0` or $`z+1=0`, yielding the stated values.

*Reading note.* The opposite signs suggest one expanding direction and one contracting direction. We will exhibit them directly through the differential equations.
-/

theorem saddleRates (z : ℝ) :
    z * z - 1 = 0 ↔ z = 1 ∨ z = -1 := by
  rw [show z * z - 1 = (z - 1) * (z + 1) by ring]
  rw [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-!
### Exercise 7.3 — One eigendirection for a repeated root

Let $`A` have rows $`(a,b)` and $`(0,a)` with $`b\ne0`. Prove $`A(x,y)=a(x,y)` exactly when $`y=0`.

*Hint.* Compare the first coordinates. The second coordinates already match.

*Solution.* Matrix multiplication gives $`(ax+by,ay)`. Equality with $`(ax,ay)` requires only $`ax+by=ax`. Subtracting $`ax` gives $`by=0`. Since $`b` is nonzero, this forces $`y=0`.

Conversely $`y=0` makes both coordinates agree. The eigenspace is the horizontal line, including its zero vector.

*Reading note.* The characteristic polynomial is $`(z-a)^2`. Repetition of the root does not supply two independent eigenvectors.
-/

theorem jordanLine (a b x y : ℝ) (hb : b ≠ 0) :
    (a * x + b * y = a * x ∧ a * y = a * y) ↔ y = 0 := by
  simp [mul_eq_zero, hb]

/-!
### Lemma 7.4 — Separating the saddle equations

At a time when $`x'=-y` and $`y'=-x`, show $`(x+y)'=-(x+y)` and $`(x-y)'=x-y`.

*Proof.* Differentiate the sum. The two velocities add to $`-y-x=-(x+y)`, so the sum obeys a closed scalar equation.

Differentiating the difference gives $`-y-(-x)=x-y`, another closed equation. Thus the original coupling disappears in these two coordinates.

*Reading note.* The original variables can be recovered by taking half the sum and half the difference of the new coordinates. Separating the equations has lost no information.
-/

theorem splitSaddle {x y : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (-y t) t) (hy : HasDerivAt y (-x t) t) :
    HasDerivAt (x + y) (-(x t + y t)) t ∧
    HasDerivAt (x - y) (x t - y t) t := by
  exact ⟨by simpa [neg_add] using hx.add hy,
    by simpa [sub_eq_add_neg, add_comm] using hx.sub hy⟩

/-!
### Theorem 7.5 — Exact evolution of the modes

Suppose $`x'=-y` and $`y'=-x` hold for every real time. Prove

$$`x(t)+y(t)=(x(0)+y(0))e^{-t},`

$$`x(t)-y(t)=(x(0)-y(0))e^t.`

*Proof.* The sum and difference satisfy scalar linear equations with respective rates $`-1` and one. For each, the integrating-factor uniqueness theorem gives its initial value times the exponential of its rate multiplied by time.

Evaluating both combinations at zero supplies the two coefficients in the formulas.

*Reading note.* The growing term vanishes exactly for equal initial coordinates. An arbitrarily small initial difference can eventually become large.
-/

theorem saddleModes {x y : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (-y t) t)
    (hy : ∀ t, HasDerivAt y (-x t) t) (t : ℝ) :
    x t + y t = linOrbit (-1) (x 0 + y 0) t ∧
    x t - y t = linOrbit 1 (x 0 - y 0) t := by
  have p : SolvesField (fun z => -1 * z) (x + y) := by
    intro s
    simpa using (splitSaddle (hx s) (hy s)).1
  have q : SolvesField (fun z => 1 * z) (x - y) := by
    intro s
    simpa using (splitSaddle (hx s) (hy s)).2
  exact ⟨linUnique p t, linUnique q t⟩

/-!
### Exercise 7.6 — A conserved hyperbolic quantity

At a time when $`x'=-y` and $`y'=-x`, prove that the derivative of $`x^2-y^2` is zero.

*Hint.* Apply the chain rule to each square and keep the subtraction sign.

*Solution.* Differentiate and insert the equations.

$$`\frac{d}{dt}(x^2-y^2)=2xx'-2yy'=-2xy+2yx=0.`

The two mixed products cancel by commutativity. Thus on any interval where the equations hold the expression is constant by the mean value theorem.

*Reading note.* A nonzero level gives a hyperbola. The zero level consists of the two straight lines $`x=y` and $`x=-y`.
-/

theorem saddleProduct {x y : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (-y t) t) (hy : HasDerivAt y (-x t) t) :
    HasDerivAt (fun s => x s ^ 2 - y s ^ 2) 0 t := by
  convert (hx.pow 2).sub (hy.pow 2) using 1
  norm_num
  ring

/-!
### Workshop 7.7 — Following the stable line

Assume the saddle equations $`x'=-y`, $`y'=-x` hold globally and $`x(0)=y(0)`. Show $`x(t)=x(0)e^{-t}` and $`y(t)=x(t)` for all $`t`.

*Hint.* Eliminate the growing mode first. Then solve the equation for the remaining sum.

*Solution.* The mode formula for the difference contains the initial multiplier $`x(0)-y(0)=0`. Hence $`x(t)-y(t)=0` throughout the motion.

The sum formula now reads $`2x(t)=2x(0)e^{-t}`, because both coordinates agree initially and finally. Divide by two to obtain the desired expression.

*Reading note.* Starting on the diagonal keeps the state on it. The negative exponential brings both coordinates to zero in forward time.
-/

theorem saddleStableLine {x y : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (-y t) t)
    (hy : ∀ t, HasDerivAt y (-x t) t) (h : x 0 = y 0) (t : ℝ) :
    x t = x 0 * Real.exp (-t) ∧ y t = x t := by
  obtain ⟨p,q⟩ := saddleModes hx hy t
  simp [linOrbit, ← h] at p q
  constructor <;> linarith

/-!
## 8. Mechanical energy in the phase plane

A second-order equation needs two initial data. Recording position $`x` and velocity $`v` gives a point in the phase plane. For unit mass under a position-dependent force the equations are $`x'=v` and $`v'=-V'(x)`, where $`V` is a differentiable potential.

The kinetic energy is $`v^2/2` and the total energy is $`E=v^2/2+V(x)`. If $`E` stays constant, each trajectory lies on one level set of a known function. This can reveal geometric restrictions on motion even when an explicit time formula is difficult to find.

We will derive the cancellation behind conservation and then choose potentials for several forces. The global statements assume solutions defined for all real times. The final example adds friction and computes the energy derivative at a single time, so it only requires the differential equations at that time.

*Scope.* Unit mass, differentiable potentials and exact energy identities.
-/

/-!
### Lemma 8.1 — Where the cancellation occurs

At time $`t` suppose $`x'=v`, $`v'=-w` and $`V'(x)=w`. Prove that $`v^2/2+V(x)` has derivative zero there.

*Proof.* Apply the power rule to kinetic energy. Its derivative is $`vv'=-vw`. By the chain rule the potential energy has derivative $`V'(x)x'=wv`.

Adding the derivatives gives $`-vw+wv=0`. All quantities in this calculation are evaluated at the same time and position.

*Reading note.* The opposite signs express the transfer between kinetic and potential energy. Either part may vary while their sum remains unchanged.
-/

theorem energyRate {x v V : ℝ → ℝ} {t w : ℝ}
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v (-w) t)
    (hV : HasDerivAt V w (x t)) :
    HasDerivAt (fun s => v s ^ 2 / 2 + V (x s)) 0 t := by
  convert ((hv.pow 2).div_const 2).add (hV.comp t hx) using 1
  norm_num
  ring

/-!
### Theorem 8.2 — Equality of energy at two times

If $`V'=W` everywhere and $`x'=v`, $`v'=-W(x)` globally, show that $`v(t)^2/2+V(x(t))` has the same value at any two times $`t,u`.

*Proof.* At each time $`s` choose $`w=W(x(s))`. The derivative calculation applies because the force and potential use this same value with opposite signs. Thus the energy is differentiable and its derivative is zero everywhere.

Apply the mean value theorem on the interval between $`t` and $`u`. Its endpoint difference is zero, giving the required equality.

*Reading note.* The proof compares energy values without solving for the path between them.
-/

theorem mechEnergy {x v V W : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (-W (x t)) t)
    (hV : ∀ q, HasDerivAt V (W q) q) (t u : ℝ) :
    v t ^ 2 / 2 + V (x t) = v u ^ 2 / 2 + V (x u) := by
  have d := fun s => energyRate (hx s) (hv s) (hV (x s))
  exact is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) t u

/-!
### Example 8.3 — Ellipses for a harmonic oscillator

Suppose $`x'=v` and $`v'=-\omega^2x` globally. Prove $`\omega^2x(t)^2+v(t)^2=\omega^2x(s)^2+v(s)^2` for arbitrary $`s,t`.

*Solution.* Differentiate the proposed quantity. The first term contributes $`2\omega^2xv` and the second contributes $`2v(-\omega^2x)`. Their sum vanishes at every time.

The mean value theorem gives equal values at any two times. Equivalently, the quantity is twice the mechanical energy for $`V(x)=\omega^2x^2/2`.

*Reading note.* For $`\omega\ne0` the positive levels are ellipses. At frequency zero the same identity merely conserves the squared velocity.
-/

theorem oscillator_energy_constant {x v : ℝ → ℝ} (ω : ℝ)
    (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (-(ω ^ 2) * x t) t) (t s : ℝ) :
    ω ^ 2 * x t ^ 2 + v t ^ 2 = ω ^ 2 * x s ^ 2 + v s ^ 2 := by
  have h (u : ℝ) : HasDerivAt (fun a ↦ ω ^ 2 * x a ^ 2 + v a ^ 2) 0 u := by
    convert (((hx u).pow 2).const_mul (ω ^ 2)).add ((hv u).pow 2) using 1
    norm_num; ring
  exact is_const_of_deriv_eq_zero (fun u ↦ (h u).differentiableAt)
    (fun u ↦ (h u).deriv) t s

/-!
### Exercise 8.4 — Rest points of a cubic force

Determine all equilibria for $`x'=v`, $`v'=x^3-x`.

*Hint.* Both velocity components in the phase plane must vanish.

*Solution.* The first equation requires $`v=0`. The second requires $`x^3-x=0`. Factor the cubic as $`x(x-1)(x+1)`. One of these real factors must vanish, giving $`x=0,1,-1`.

Conversely, setting the velocity to zero and taking any of those three positions makes each component of the vector field zero. These are all the equilibria.

*Reading note.* A turning point can have zero velocity but nonzero acceleration. The second condition distinguishes it from rest.
-/

theorem cubicRest (q v : ℝ) :
    (v = 0 ∧ q ^ 3 - q = 0) ↔ v = 0 ∧ (q = -1 ∨ q = 0 ∨ q = 1) := by
  rw [show q ^ 3 - q = q * (q - 1) * (q + 1) by ring]
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  tauto

/-!
### Theorem 8.5 — A quartic energy landscape

For any global solution of $`x'=v`, $`v'=x^3-x`, show that $`v^2/2+x^2/2-x^4/4` takes equal values at any two times.

*Proof.* Seek a potential whose derivative is the negative force. Define $`V(q)=q^2/2-q^4/4`. The power rule gives $`V'(q)=q-q^3`.

At $`q=x(t)` the acceleration is exactly $`-V'(x(t))`. The mechanical energy theorem therefore applies and gives the proposed identity after inserting $`V`.

*Reading note.* The sign of the quartic term matters. A positive quartic term would give a different force at large displacement.
-/

theorem cubicEnergy {x v : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (x t ^ 3 - x t) t) (t u : ℝ) :
    v t ^ 2 / 2 + (x t ^ 2 / 2 - x t ^ 4 / 4) =
    v u ^ 2 / 2 + (x u ^ 2 / 2 - x u ^ 4 / 4) := by
  refine mechEnergy (V := fun q => q ^ 2 / 2 - q ^ 4 / 4)
    (W := fun q => q - q ^ 3) hx ?_ ?_ t u
  · intro s
    simpa [neg_sub] using hv s
  · intro q
    convert (((hasDerivAt_id q).pow 2).div_const 2).sub
      (((hasDerivAt_id q).pow 4).div_const 4) using 1
    norm_num

/-!
### Exercise 8.6 — An exponential force

Suppose $`x'=v` and $`v'=a-e^x` globally for constant $`a`. Prove that $`v^2/2+e^x-ax` takes the same value at every pair of times.

*Hint.* Find a primitive of $`e^x-a`.

*Solution.* The potential $`V(q)=e^q-aq` has derivative $`e^q-a`. Negating and inserting the position yields $`a-e^{x(t)}`, which matches the acceleration.

Since the position derivative is the velocity, the hypotheses of energy conservation hold. Substituting this potential into the general energy equality proves the claim.

*Reading note.* An arbitrary additive constant in the potential would contribute the same amount at both times.
-/

theorem expEnergy (a : ℝ) {x v : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (a - Real.exp (x t)) t) (t u : ℝ) :
    v t ^ 2 / 2 + (Real.exp (x t) - a * x t) =
    v u ^ 2 / 2 + (Real.exp (x u) - a * x u) := by
  refine mechEnergy (V := fun q => Real.exp q - a * q)
    (W := fun q => Real.exp q - a) hx ?_ ?_ t u
  · intro s
    simpa [neg_sub] using hv s
  · intro q
    simpa using (Real.hasDerivAt_exp q).sub ((hasDerivAt_id' q).const_mul a)

/-!
### Workshop 8.7 — Measuring the loss to friction

At a time when $`q'=v` and $`v'=-\sin q-bv`, show that the energy $`v^2/2-\cos q` has derivative $`-bv^2`.

*Hint.* Differentiate the kinetic and potential terms separately. Locate the terms involving the sine.

*Solution.* The kinetic term contributes $`v(-\sin q-bv)`. Differentiating $`-\cos q` through $`q` contributes $`\sin q\cdot v`. Upon addition the sine terms cancel and only $`-bv^2` remains.

This computation works for arbitrary real $`b`. For positive friction the rate is strictly negative wherever the velocity is nonzero.

*Reading note.* At a turning point the instantaneous loss can vanish even though energy decreases elsewhere during the swing.
-/

theorem lossyPendulum (b : ℝ) {q v : ℝ → ℝ} {t : ℝ}
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (-Real.sin (q t) - b * v t) t) :
    HasDerivAt (fun s => v s ^ 2 / 2 - Real.cos (q s))
      (-b * v t ^ 2) t := by
  convert ((hv.pow 2).div_const 2).sub hq.cos using 1
  norm_num
  ring

/-!
## 9. Periodic orbits and limit cycles

A trace that seems closed on a plot may actually be drifting inward by a small amount on every revolution. An exact identity for a scalar quantity can distinguish these cases. We will use the squared distance to the origin and examine its derivative over a proposed cycle.

A function is periodic with period $`T>0` if its values at $`t` and $`t+T` agree for every $`t`. A planar periodic solution has a common period for its two coordinates. The image of a nonconstant periodic solution is a periodic orbit. A limit cycle is a periodic orbit isolated from other periodic orbits in some neighborhood.

Constructing one orbit and proving isolation are distinct tasks. Here we exclude periodic motion in a damped model and construct a periodic orbit in another. The isolation argument for a related radial model will follow in the next chapter.

*Scope.* Exact periodicity and dissipation tests for differentiable planar trajectories.
-/

/-!
### Theorem 9.1 — A periodic quantity cannot keep falling

Suppose $`E` has positive period $`T` and derivative $`D(t)\leq0` everywhere. Prove $`D(t)=0` for every $`t`.

*Proof.* The mean value theorem makes $`E` nonincreasing. Fix $`t`. Periodicity gives $`E(t-T)=E(t)=E(t+T)`, so monotonicity squeezes every value between the two outer times to $`E(t)`.

Since $`T>0`, this interval contains a neighborhood of $`t`. The function agrees there with a constant and therefore has derivative zero at $`t`. Uniqueness of the derivative gives $`D(t)=0`.

*Reading note.* Even one strictly negative derivative would contradict periodicity under the nonincrease hypothesis.
-/

section
open Set Filter Topology Real

theorem derivative_zero_of_periodic_of_nonpos {E D : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hperiod : Function.Periodic E T)
    (hderiv : ∀ t, HasDerivAt E (D t) t) (hnonpos : ∀ t, D t ≤ 0) (t : ℝ) :
    D t = 0 := by
  have hanti : Antitone E := antitone_of_deriv_nonpos
    (fun u ↦ (hderiv u).differentiableAt)
    (fun u ↦ by rw [(hderiv u).deriv]; exact hnonpos u)
  have hbefore : E (t - T) = E t := by
    simpa only [sub_add_cancel] using (hperiod (t - T)).symm
  have heq : E =ᶠ[𝓝 t] fun _ ↦ E t := by
    filter_upwards [Ioo_mem_nhds (show t - T < t by linarith)
      (show t < t + T by linarith)] with u hu
    exact le_antisymm ((hbefore ▸ hanti hu.1.le))
      ((hperiod t ▸ hanti hu.2.le))
  exact (hderiv t).unique
    ((hasDerivAt_const t (E t)).congr_of_eventuallyEq heq)

/-!
### Lemma 9.2 — Cubic damping drains the radius

At a time when $`x'=y-x^3` and $`y'=-x-y^3`, show $`(x^2+y^2)'=-2(x^4+y^4)`.

*Proof.* The two square derivatives contribute $`2xx'` and $`2yy'`. Substituting the equations gives

$$`2x(y-x^3)+2y(-x-y^3)=-2x^4-2y^4.`

The mixed products cancel exactly. Factoring out $`-2` proves the formula.

*Reading note.* Fourth powers are nonnegative, so the squared radius can decrease even when one of the two coordinates is increasing.
-/

theorem dampingRadius {x y : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (y t - x t ^ 3) t)
    (hy : HasDerivAt y (-x t - y t ^ 3) t) :
    HasDerivAt (fun s => x s ^ 2 + y s ^ 2)
      (-(2 * (x t ^ 4 + y t ^ 4))) t := by
  convert (hx.pow 2).add (hy.pow 2) using 1
  norm_num
  ring

/-!
### Theorem 9.3 — No nonconstant periodic orbit

Suppose $`x'=y-x^3`, $`y'=-x-y^3` hold globally and $`x,y` have a common positive period. Prove $`x(t)=y(t)=0` for all $`t`.

*Proof.* The squared radius is periodic because both coordinates repeat. Its derivative is $`-2(x^4+y^4)` and is everywhere nonpositive. The periodic observable theorem therefore forces that derivative to vanish at each time.

Thus $`x^4+y^4=0`. Each summand is nonnegative, so each vanishes separately. A real number with zero fourth power is zero, giving the conclusion.

*Reading note.* No special assumption about how small the damping becomes near the origin was required.
-/

theorem cubicNoCycle {x y : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (px : Function.Periodic x T) (py : Function.Periodic y T)
    (hx : ∀ t, HasDerivAt x (y t - x t ^ 3) t)
    (hy : ∀ t, HasDerivAt y (-x t - y t ^ 3) t) (t : ℝ) :
    x t = 0 ∧ y t = 0 := by
  have hz := derivative_zero_of_periodic_of_nonpos hT
    (E := fun s => x s ^ 2 + y s ^ 2)
    (fun s => by dsimp; rw [px s, py s])
    (fun s => dampingRadius (hx s) (hy s))
    (fun s => neg_nonpos.mpr (by positivity)) t
  have h : 0 ≤ x t ^ 4 := by positivity
  have k : 0 ≤ y t ^ 4 := by positivity
  exact ⟨eq_zero_of_pow_eq_zero (by linarith : x t ^ 4 = 0),
    eq_zero_of_pow_eq_zero (by linarith : y t ^ 4 = 0)⟩

/-!
### Example 9.4 — A nonconstant closed motion

Show that $`x(t)=\cos t` and $`v(t)=-\sin t` both have period $`2\pi` and that $`x(0)\ne x(\pi)`.

*Solution.* Both sine and cosine are unchanged when their arguments increase by $`2\pi`. Negating the sine after this shift still gives the original velocity coordinate, so both components repeat simultaneously.

The first coordinate takes the value one at zero and negative one at $`\pi`. These distinct values show that the parametrized motion is nonconstant.

*Reading note.* A common positive period plus nonconstancy makes this curve a candidate for a periodic orbit once we verify the equations of motion.
-/

theorem unitMotion :
    Function.Periodic cos (2 * π) ∧
    Function.Periodic (fun t => -sin t) (2 * π) ∧ cos 0 ≠ cos π := by
  exact ⟨cos_periodic, fun t => by simp [sin_periodic t], by norm_num⟩

/-!
### Exercise 9.5 — Which oscillator admits the circle?

Prove that $`x=\cos t`, $`v=-\sin t` satisfy $`x'=v` and $`v'=-x-av(x^2+v^2-1)` for every real coefficient $`a`.

*Hint.* Compute the squared radius before substituting the derivatives.

*Solution.* The identity $`\cos^2t+\sin^2t=1` makes the entire term multiplying $`a` vanish. The required right sides therefore reduce to $`v` and $`-x`.

Direct differentiation gives $`x'=-\sin t=v` and $`v'=-\cos t=-x`. Thus the same closed motion solves the equations for every $`a`.

*Reading note.* This calculation identifies a genuine periodic solution. By itself it gives no information about other periodic orbits nearby.
-/

theorem circleOscillator (a t : ℝ) :
    HasDerivAt cos (-sin t) t ∧
    HasDerivAt (fun u => -sin u)
      (-cos t - a * (-sin t) * (cos t ^ 2 + (-sin t) ^ 2 - 1)) t := by
  refine ⟨hasDerivAt_cos t, ?_⟩
  simpa [neg_sq, add_comm (cos t ^ 2), sin_sq_add_cos_sq] using
    (hasDerivAt_sin t).neg

/-!
### Exercise 9.6 — Feedback away from the circle

For $`x'=v` and $`v'=-x-av(x^2+v^2-1)`, compute the derivative of $`R=x^2+v^2` and prove $`R'=-2av^2(R-1)`.

*Hint.* Expand $`2xx'+2vv'` and cancel the two terms independent of $`a`.

*Solution.* Substitution gives $`R'=2xv+2v(-x-av(R-1))`. The products $`2xv` and $`-2vx` sum to zero. The remaining term is precisely $`-2av^2(R-1)`.

*Reading note.* For $`a>0` and $`v\ne0`, the sign points toward the unit circle from either side. At $`v=0` the instantaneous radial derivative vanishes even off the circle.
-/

theorem radiusFeedback (a : ℝ) {x v : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v
      (-x t - a * v t * (x t ^ 2 + v t ^ 2 - 1)) t) :
    HasDerivAt (fun s => x s ^ 2 + v s ^ 2)
      (-2 * a * v t ^ 2 * (x t ^ 2 + v t ^ 2 - 1)) t := by
  convert (hx.pow 2).add (hv.pow 2) using 1
  norm_num
  ring

/-!
### Workshop 9.7 — Removing the damping term from one equation

At a time when $`x'=v`, $`v'=-x-\mu(x^2-1)v`, show that $`w=v+\mu(x^3/3-x)` satisfies $`w'=-x`.

*Hint.* Find a primitive of $`x^2-1` and differentiate it along the trajectory.

*Solution.* Differentiate the correction by the chain rule. Its derivative is $`\mu(x^2-1)x'=\mu(x^2-1)v`. Adding it to $`v'` cancels the velocity-dependent contribution, leaving $`-x`.

The corresponding first equation is recovered by solving the coordinate definition for $`v`, giving $`x'=w-\mu(x^3/3-x)`.

*Reading note.* The calculation moves the nonlinear term into the first equation. It can simplify a phase-plane argument without eliminating the underlying nonlinearity.
-/

theorem van_der_pol_lienard (μ : ℝ) {x v : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-x t - μ * (x t ^ 2 - 1) * v t) t) :
    HasDerivAt (fun u ↦ v u + μ * (x u ^ 3 / 3 - x u)) (-x t) t := by
  convert hv.add ((((hx.pow 3).div_const 3).sub hx).const_mul μ) using 1
  norm_num
  ring
end

/-!
## 10. The Hopf normal form

A rotating solution can change amplitude while continuing to turn. Write $`\rho=x^2+y^2` for the squared radius. Our planar system is $`\dot x=(\mu-\rho)x-\omega y` and $`\dot y=\omega x+(\mu-\rho)y`, where $`\mu` controls radial growth and $`\omega` controls rotation.

The term $`(\mu-\rho)(x,y)` points along the radius. The term $`\omega(-y,x)` is perpendicular to it. Squared radius avoids division by distance and remains differentiable even at the origin. Its evolution will determine the candidate radius of a periodic orbit.

In this Hopf normal form an oscillation of small amplitude appears as $`\mu` increases through zero. We will construct the circular solution for unit angular speed, check its periodicity and use a decreasing quantity to force every positive periodic squared radius to have the same value. The argument is specific to this model.

*Scope.* Exact radial dynamics and isolation in the planar Hopf normal form.
-/

/-!
### Theorem 10.1 — Separating rotation from growth

At any time when the Hopf equations hold, prove $`\rho'=2(\mu-\rho)\rho` for $`\rho=x^2+y^2`.

*Proof.* Differentiate the squared radius and substitute the two velocities. The result is

$$`2x((\mu-\rho)x-\omega y)+2y(\omega x+(\mu-\rho)y).`

The two rotation terms cancel. The remaining terms have the common factor $`2(\mu-\rho)`, and their other factors add to $`x^2+y^2=\rho`. This proves the radial equation.

*Reading note.* The formula holds at the origin because no division by the radius occurred.
-/

section
open Real

theorem hopf_squared_radius (μ ω : ℝ) {x y : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x ((μ - (x t ^ 2 + y t ^ 2)) * x t - ω * y t) t)
    (hy : HasDerivAt y (ω * x t + (μ - (x t ^ 2 + y t ^ 2)) * y t) t) :
    HasDerivAt (fun s ↦ x s ^ 2 + y s ^ 2)
      (2 * (μ - (x t ^ 2 + y t ^ 2)) * (x t ^ 2 + y t ^ 2)) t := by
  convert (hx.pow 2).add (hy.pow 2) using 1
  norm_num
  ring

/-!
### Lemma 10.2 — Which way does the radius move?

For $`\rho>0`, prove that $`2(\mu-\rho)\rho` is positive exactly when $`\rho<\mu` and negative exactly when $`\mu<\rho`.

*Proof.* Rewrite the product as $`(2\rho)(\mu-\rho)`. Its first factor is strictly positive by hypothesis. Thus the product has the sign of $`\mu-\rho`.

The latter is positive when $`\rho<\mu` and negative when $`\mu<\rho`, with both implications reversible. Equality gives a zero radial derivative.

*Reading note.* For nonpositive $`\mu` every positive squared radius has negative derivative. For positive $`\mu` the sign changes at $`\rho=\mu`.
-/

theorem hopfSign {μ ρ : ℝ} (h : 0 < ρ) :
    (0 < 2 * (μ - ρ) * ρ ↔ ρ < μ) ∧
    (2 * (μ - ρ) * ρ < 0 ↔ μ < ρ) := by
  rw [show 2 * (μ - ρ) * ρ = (2 * ρ) * (μ - ρ) by ring]
  have e : 0 < 2 * ρ := by positivity
  rw [mul_pos_iff_of_pos_left e, sub_pos]
  refine ⟨Iff.rfl, ?_⟩
  constructor
  · intro hn
    by_contra hh
    exact (not_le.mpr hn)
      (mul_nonneg e.le (sub_nonneg.mpr (le_of_not_gt hh)))
  · intro hl
    exact mul_neg_of_pos_of_neg e (sub_neg.mpr hl)

/-!
### Exercise 10.3 — Ruling out off-center rest

Assume $`\omega\ne0`. Prove that any equilibrium of the Hopf field has $`x=y=0`.

*Hint.* Multiply the second velocity by $`x` and subtract the first velocity multiplied by $`y`.

*Solution.* At equilibrium both velocities vanish. Their indicated combination is

$$`x(\omega x+(\mu-\rho)y)-y((\mu-\rho)x-\omega y)=\omega\rho.`

The left side is zero. Since $`\omega\ne0`, we must have $`\rho=0`. The nonnegative squares $`x^2,y^2` sum to zero, forcing $`x=y=0`.

*Reading note.* A vanishing radial velocity allows tangential motion. The combination above isolates the rotational contribution.
-/

theorem hopfRest {ω : ℝ} (hw : ω ≠ 0) (μ x y : ℝ)
    (hx : (μ - (x ^ 2 + y ^ 2)) * x - ω * y = 0)
    (hy : ω * x + (μ - (x ^ 2 + y ^ 2)) * y = 0) :
    x = 0 ∧ y = 0 := by
  have e : ω * (x ^ 2 + y ^ 2) = 0 := by
    nlinarith [congrArg (fun z => y * z) hx,
      congrArg (fun z => x * z) hy]
  have z := (mul_eq_zero.mp e).resolve_left hw
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]

/-!
### Lemma 10.4 — Scaling the unit circle

For any real $`a,t`, prove $`(a\cos t)^2+(a\sin t)^2=a^2`.

*Proof.* Square each product separately. Both terms have the factor $`a^2`, which can be taken outside the sum. The remaining expression is $`\cos^2t+\sin^2t=1`. Multiplication by $`a^2` gives the result.

*Reading note.* The geometric radius is $`|a|`. Keeping the signed scale in the parametrization allows either choice of starting point on the horizontal axis.
-/

theorem hopfCircle (a t : ℝ) :
    (a * cos t) ^ 2 + (a * sin t) ^ 2 = a ^ 2 := by
  rw [mul_pow, mul_pow, ← mul_add, add_comm, sin_sq_add_cos_sq, mul_one]

/-!
### Example 10.5 — A rotating solution

For $`\omega=1` and $`\mu=a^2`, verify that $`x(t)=a\cos t`, $`y(t)=a\sin t` solve the Hopf equations for all real times.

*Solution.* The circle identity gives $`\rho=a^2=\mu`. Consequently the radial term is zero throughout the motion, and the two prescribed velocities reduce to $`-y` and $`x`.

Differentiating gives $`x'=-a\sin t=-y` and $`y'=a\cos t=x`. The parametrization therefore solves both equations simultaneously.

*Reading note.* Choosing $`a=\sqrt\mu` for each positive parameter produces a circle whose radius approaches zero as the parameter decreases to zero.
-/

theorem hopfMotion (a t : ℝ) :
    HasDerivAt (fun s => a * cos s)
      ((a ^ 2 - ((a * cos t) ^ 2 + (a * sin t) ^ 2))
        * (a * cos t) - a * sin t) t ∧
    HasDerivAt (fun s => a * sin s)
      (a * cos t + (a ^ 2 - ((a * cos t) ^ 2 + (a * sin t) ^ 2))
        * (a * sin t)) t := by
  rw [hopfCircle, sub_self]
  constructor
  · simpa using (hasDerivAt_cos t).const_mul a
  · simpa using (hasDerivAt_sin t).const_mul a

/-!
### Exercise 10.6 — Verifying a periodic orbit

For $`a\ne0`, show that $`a\cos t` and $`a\sin t` have common period $`2\pi` and that the first coordinate differs at times zero and $`\pi`.

*Hint.* Evaluate the first coordinate half a turn apart.

*Solution.* A full turn preserves sine and cosine. Multiplying both by the constant $`a` preserves the two periodicity equations.

At time zero the first coordinate equals $`a`, and at $`\pi` it equals $`-a`. Equality would imply $`2a=0`, contrary to the hypothesis. Thus the motion is nonconstant.

*Reading note.* Combined with the differential equation check, this gives a periodic orbit for every nonzero scale at parameter $`\mu=a^2`.
-/

theorem hopfReturns {a : ℝ} (ha : a ≠ 0) :
    Function.Periodic (fun t => a * cos t) (2 * π) ∧
    Function.Periodic (fun t => a * sin t) (2 * π) ∧
    a * cos 0 ≠ a * cos π := by
  refine ⟨fun t => by simp, fun t => by simp, ?_⟩
  simp only [cos_zero, mul_one, cos_pi, mul_neg]
  intro h
  exact ha (by linarith)

/-!
### Lemma 10.7 — Squared error of the amplitude

Suppose $`\rho'=2(\mu-\rho)\rho` at some time. Show that $`E=(\rho-\mu)^2` has derivative $`-4\rho(\rho-\mu)^2` there.

*Proof.* Differentiate the square with $`\mu` held fixed. This gives $`E'=2(\rho-\mu)\rho'`. Substitution of the radial equation gives $`4(\rho-\mu)(\mu-\rho)\rho`.

The middle factors are opposites, so the product simplifies to the required negative multiple of the square.

*Reading note.* For a squared radius $`\rho\geq0`, this error cannot increase. Its derivative vanishes when the radius is zero or when the target level is reached.
-/

theorem radialError {ρ : ℝ → ℝ} {μ t : ℝ}
    (h : HasDerivAt ρ (2 * (μ - ρ t) * ρ t) t) :
    HasDerivAt (fun s => (ρ s - μ) ^ 2)
      (-4 * ρ t * (ρ t - μ) ^ 2) t := by
  convert ((h.sub_const μ).pow 2) using 1
  norm_num
  ring

/-!
### Workshop 10.8 — Isolating the periodic radius

Let $`\rho` be positive and periodic with period $`T>0`. If $`\rho'=2(\mu-\rho)\rho` everywhere, prove $`\rho(t)=\mu` for all $`t`.

*Hint.* Apply the periodic observable theorem to the squared error.

*Solution.* The error $`(\rho-\mu)^2` repeats after $`T`. Its derivative is $`-4\rho(\rho-\mu)^2\leq0`, so periodicity forces this derivative to vanish at every time. Since $`\rho>0`, the factor $`-4\rho` is nonzero. The square must vanish, giving $`\rho=\mu` throughout.

*Reading note.* Any periodic orbit near the constructed circle and away from the origin must lie on that same circle. On it the field is pure rotation, so a distinct nearby periodic orbit is impossible.
-/

theorem hopfIsolation {ρ : ℝ → ℝ} {T μ : ℝ}
    (hT : 0 < T) (hp : Function.Periodic ρ T) (h : ∀ t, 0 < ρ t)
    (hd : ∀ t, HasDerivAt ρ (2 * (μ - ρ t) * ρ t) t) (t : ℝ) :
    ρ t = μ := by
  have e := derivative_zero_of_periodic_of_nonpos hT
    (E := fun s => (ρ s - μ) ^ 2)
    (fun s => by dsimp; rw [hp s]) (fun s => radialError (hd s))
    (fun s => mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (h s).le)
      (sq_nonneg _)) t
  have k : -4 * ρ t ≠ 0 := mul_ne_zero (by norm_num) (h t).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left k))
end

/-!
## 11. The Lorenz system

A three-dimensional vector field can mix simple linear decay with nonlinear transfer among coordinates. For the Lorenz system we will see this interaction both at rest and far from the origin. A suitable choice of center makes an apparently complicated energy calculation lose all cubic terms.

For parameters $`\sigma,b,r` write $`F(x,y,z)=(\sigma(y-x),rx-y-xz,xy-bz)`. A solution has derivative in each coordinate given by the corresponding component of $`F`. An equilibrium is a point where all three components vanish. We keep parameters real and state the required sign assumptions locally.

To measure distance from the point $`(0,0,r+\sigma)`, set $`c=r+\sigma` and $`E=x^2+y^2+(z-c)^2`. We will bound its time derivative by a constant minus a multiple of $`E`. This gives a precise region outside which the motion points inward. Such a bound alone does not establish chaotic behavior.

*Scope.* Lorenz equilibria, one exact trajectory and a spherical dissipation bound.
-/

/-!
### Lemma 11.1 — Half-turn symmetry

Let $`S(x,y,z)=(-x,-y,z)`. Prove $`F(S(x,y,z))=S(F(x,y,z))` for every choice of parameters.

*Proof.* In the first component the difference $`y-x` changes sign. In the second, each of $`rx`, $`-y` and $`-xz` changes sign because $`z` is fixed while $`x` and $`y` are negated.

In the third component the two sign changes in $`xy` cancel, and $`-bz` is unchanged. The resulting three components are exactly the half-turn applied to the original velocity.

*Reading note.* A stationary point off the vertical axis must have a partner obtained by this symmetry.
-/

def lorenz (σ b r : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (σ * (p.2.1 - p.1), r * p.1 - p.2.1 - p.1 * p.2.2, p.1 * p.2.1 - b * p.2.2)

theorem lorenz_symmetry (σ b r x y z : ℝ) :
    lorenz σ b r (-x, -y, z) =
      (-(lorenz σ b r (x, y, z)).1, -(lorenz σ b r (x, y, z)).2.1,
        (lorenz σ b r (x, y, z)).2.2) := by
  simp [lorenz]
  exact ⟨by ring, by ring⟩

/-!
### Theorem 11.2 — Classifying all stationary states

For $`\sigma\ne0`, $`b\ne0`, show that $`F=0` exactly at the origin or where $`y=x`, $`z=r-1` and $`x^2=b(r-1)`.

*Proof.* The first equation forces $`y=x`. The second then reads $`x(r-1-z)=0`. If $`x=0`, the third equation gives $`bz=0`, hence $`z=0`.

Otherwise $`z=r-1` and the third equation requires $`x^2=b(r-1)`. Conversely the origin plainly works. For the other conditions, the first two components vanish by $`y=x` and $`z=r-1`, while the square identity kills the third.

*Reading note.* The two alternatives may coincide at the threshold.
-/

theorem lorenz_equilibria {σ b : ℝ} (hσ : σ ≠ 0) (hb : b ≠ 0) (r x y z : ℝ) :
    lorenz σ b r (x, y, z) = (0, 0, 0) ↔
      (x = 0 ∧ y = 0 ∧ z = 0) ∨
      (y = x ∧ z = r - 1 ∧ x ^ 2 = b * (r - 1)) := by
  simp only [lorenz, Prod.mk.injEq]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have hy := sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hσ)
    subst y
    by_cases hx : x = 0
    · subst x
      exact Or.inl ⟨rfl, rfl,
        (mul_eq_zero.mp (by linarith : b * z = 0)).resolve_left hb⟩
    · have hh : x * (r - 1 - z) = 0 := by nlinarith
      have hz : z = r - 1 :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hx)).symm
      exact Or.inr ⟨rfl, hz, by rw [hz] at h₃; nlinarith⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, h⟩)
    · simp
    · refine ⟨by ring, by ring, ?_⟩
      nlinarith

/-!
### Exercise 11.3 — Below the branching value

For $`\sigma\ne0`, $`b>0` and $`r\leq1`, prove that every Lorenz equilibrium is the origin.

*Hint.* Compare the sign of $`b(r-1)` with the sign of $`x^2`.

*Solution.* The classification leaves only the branch $`y=x`, $`z=r-1`, $`x^2=b(r-1)` to check. The right side is nonpositive and the left side is nonnegative. They can agree only at zero, so $`x=y=0`.

Since $`b` is positive, $`b(r-1)=0` forces $`r-1=0`. Thus $`z=0` too. This branch cannot contribute another point.

*Reading note.* At equality the two signed formulas meet the persistent equilibrium at the origin.
-/

theorem lorenzUnit {σ b : ℝ} (hs : σ ≠ 0) (hb : 0 < b)
    {r : ℝ} (hr : r ≤ 1) (x y z : ℝ)
    (h : lorenz σ b r (x, y, z) = (0, 0, 0)) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  rcases (lorenz_equilibria hs hb.ne' r x y z).mp h with h | ⟨hy,hz,hx⟩
  · exact h
  have a : x = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have e : b * (r - 1) = 0 := by rw [← hx, a]; norm_num
  exact ⟨a, hy.trans a, hz.trans ((mul_eq_zero.mp e).resolve_left hb.ne')⟩

/-!
### Example 11.4 — A concrete equilibrium pair

For $`\sigma=10`, $`b=8/3`, $`r=28`, show that the equilibria are exactly the origin and the points satisfying $`y=x`, $`z=27`, $`x^2=72`.

*Solution.* Both required nonzero parameters are positive, so the complete classification applies. Compute $`r-1=27` and $`b(r-1)=(8/3)\cdot27=72`. Substitution gives precisely the displayed conditions and the origin.

The positive square has two signed roots. The corresponding points have the same height and opposite first two coordinates.

*Reading note.* The equilibrium calculation needs no numerical integration. It supplies exact reference points for a phase portrait.
-/

theorem lorenzSample (x y z : ℝ) :
    lorenz 10 (8 / 3) 28 (x, y, z) = (0, 0, 0) ↔
      (x = 0 ∧ y = 0 ∧ z = 0) ∨ (y = x ∧ z = 27 ∧ x ^ 2 = 72) := by
  rw [lorenz_equilibria (by norm_num : (10 : ℝ) ≠ 0)
    (by norm_num : (8 / 3 : ℝ) ≠ 0)]
  norm_num

/-!
### Exercise 11.5 — An exact vertical trajectory

Let $`z(t)=a e^{-bt}`. Verify that $`F(0,0,z(t))=(0,0,-bz(t))` and that $`z'(t)=-bz(t)`.

*Hint.* Substitute zeros into the nonlinear products, then reuse the scalar exponential equation.

*Solution.* Setting $`x=y=0` annuls the first two components. The product $`xy` in the last component vanishes, leaving only $`-bz`. For the proposed trajectory the derivative of the exponential gives $`a e^{-bt}(-b)=-bz(t)`.

Thus the fixed zero coordinates and this vertical coordinate solve all three equations.

*Reading note.* When $`b>0` the displayed solution tends to the origin, regardless of the other parameters.
-/

theorem lorenzAxis (σ b r a t : ℝ) :
    let z := linOrbit (-b) a
    lorenz σ b r (0, 0, z t) = (0, 0, -b * z t) ∧
    HasDerivAt z (-b * z t) t := by
  intro z
  exact ⟨by simp [lorenz], (linSolution (-b) a).1 t⟩

/-!
### Theorem 11.6 — Choosing the center to cancel mixed terms

Along a Lorenz trajectory let $`c=r+\sigma` and $`E=x^2+y^2+(z-c)^2`. Prove

$$`E'=-2\sigma x^2-2y^2-2bz(z-c).`

*Proof.* Differentiate each square, divide by two and insert the equations. This gives

$$`\tfrac12 E'=\sigma x(y-x)+y(rx-y-xz)+(z-c)(xy-bz).`

The cubic terms $`-xyz` and $`zxy` cancel. The coefficient of $`xy` is $`\sigma+r-c=0`. Collecting the remaining terms and multiplying by two gives the identity.

*Reading note.* Shifting the center changes the derivative of the squared distance. The chosen shift removes the mixed quadratic term exactly.
-/

theorem spherical_energy_derivative (σ b r : ℝ) {x y z : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (σ * (y t - x t)) t)
    (hy : HasDerivAt y (r * x t - y t - x t * z t) t)
    (hz : HasDerivAt z (x t * y t - b * z t) t) :
    HasDerivAt (fun s ↦ x s ^ 2 + y s ^ 2 + (z s - (r + σ)) ^ 2)
      (-2 * σ * x t ^ 2 - 2 * y t ^ 2 - 2 * b * z t * (z t - (r + σ))) t := by
  convert ((hx.pow 2).add (hy.pow 2)).add
    ((hz.sub_const (r + σ)).pow 2) using 1
  norm_num
  ring

/-!
### Lemma 11.7 — A uniform upper bound

Write $`c=r+\sigma`, $`E=x^2+y^2+(z-c)^2` and $`D=-2\sigma x^2-2y^2-2bz(z-c)`. If $`b\geq0` and $`k\leq2\sigma,2,b`, prove $`D\leq bc^2-kE`.

*Proof.* Move $`D` to the right and group by squares. Expansion gives

$$`bc^2-kE-D=(2\sigma-k)x^2+(2-k)y^2`

$$`{}+(b-k)(z-c)^2+bz^2.`

Every coefficient is nonnegative by the assumptions, and every squared quantity is nonnegative. Thus the difference is nonnegative, giving the desired bound.

*Reading note.* Positive $`k` is useful when comparing the constant term with the contribution from a large distance.
-/

theorem spherical_energy_bound {σ b k r x y z : ℝ}
    (hσ : k ≤ 2 * σ) (hk : k ≤ 2) (hb : k ≤ b) (hb₀ : 0 ≤ b) :
    -2 * σ * x ^ 2 - 2 * y ^ 2 - 2 * b * z * (z - (r + σ)) ≤
      b * (r + σ) ^ 2 - k * (x ^ 2 + y ^ 2 + (z - (r + σ)) ^ 2) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hσ) (sq_nonneg x),
    mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg y),
    mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (z - (r + σ))),
    mul_nonneg hb₀ (sq_nonneg z)]

/-!
### Workshop 11.8 — Where the field points inward

Suppose $`0<k\leq2\sigma,2,b` and let $`c=r+\sigma`. If $`x^2+y^2+(z-c)^2>bc^2/k`, prove $`-2\sigma x^2-2y^2-2bz(z-c)<0`.

*Hint.* Compare the squared distance with the zero of the affine upper bound.

*Solution.* Since $`b\geq k>0`, the uniform bound applies. Multiplying the strict distance inequality by $`k` gives $`kE>bc^2`. Therefore $`D\leq bc^2-kE<0`.

The derivative formula identifies $`D` with the rate of squared distance along a solution. Thus outside the stated sphere the squared distance is strictly decreasing.

*Reading note.* The strict conclusion concerns points outside the sphere. At the threshold the same estimate gives only a nonpositive rate.
-/

theorem lorenzOutside {σ b k r x y z : ℝ}
    (hσ : k ≤ 2 * σ) (hk : k ≤ 2) (hb : k ≤ b) (hp : 0 < k)
    (h : b * (r + σ) ^ 2 / k < x ^ 2 + y ^ 2 + (z - (r + σ)) ^ 2) :
    -2 * σ * x ^ 2 - 2 * y ^ 2 - 2 * b * z * (z - (r + σ)) < 0 := by
  have e := spherical_energy_bound (r := r) (x := x) (y := y) (z := z)
    hσ hk hb (hp.le.trans hb)
  linarith [(div_lt_iff₀ hp).mp h]

/-!
## 12. The logistic map

A population observed once per generation can be modeled directly by a rule for its next size. Let $`f_r(x)=rx(1-x)` and $`x_{n+1}=f_r(x_n)`. Here $`n` counts discrete updates and $`r` is a fixed real parameter. The value of the map is the new state itself.

Write $`f_r^n` for $`n` successive applications, with $`f_r^0` the identity. A fixed point satisfies $`f_r(x)=x`. A two-cycle consists of distinct points $`p,q` with $`f_r(p)=q` and $`f_r(q)=p`. The multiplier of a fixed point is the derivative there. For a two-cycle it is the product of the two derivatives by the chain rule.

A zero multiplier is called superstable. We will locate the superstable fixed points and identify a necessary feature of superstable two-cycles. A trigonometric identity then lets us evaluate an arbitrary number of updates exactly at $`r=4`.

*Scope.* Real quadratic updates, with the unit interval preserved for $`0\leq r\leq4`.
-/

/-!
### Theorem 12.1 — Keeping the population in range

If $`0\leq r\leq4`, prove that $`f_r` maps $`[0,1]` into $`[0,1]`.

*Proof.* For $`0\leq x\leq1` the factors $`x` and $`1-x` are nonnegative, so their product is nonnegative. Completing the square gives $`x(1-x)=1/4-(x-1/2)^2\leq1/4`.

Multiplying by the nonnegative parameter and using its upper bound gives $`0\leq rx(1-x)\leq4\cdot(1/4)=1`. This proves both interval bounds.

*Reading note.* By repeating this argument after each update, every orbit starting in the interval stays there.
-/

section
open Set Real

def logistic (r x : ℝ) : ℝ := r * x * (1 - x)

theorem logistic_maps_interval {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 4) :
    MapsTo (logistic r) (Icc 0 1) (Icc 0 1) := by
  intro x hx
  have h : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have he : logistic r x = r * (x * (1 - x)) := mul_assoc _ _ _
  rw [mem_Icc, he]
  exact ⟨mul_nonneg hr.1 h, by
    have p : x * (1 - x) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (x - 1 / 2)]
    nlinarith [mul_le_mul hr.2 p h (by norm_num)]⟩

/-!
### Theorem 12.2 — Intersections with the diagonal

For $`r\ne0`, show that $`f_r(x)=x` holds exactly when $`x=0` or $`x=1-1/r`.

*Proof.* Subtract $`x` and factor the result as $`x(r(1-x)-1)`. The zero-product rule gives either $`x=0` or $`r(1-x)=1`.

The parameter is nonzero, so division gives $`1-x=1/r` in the second case. Solving for $`x` yields the proposed branch. Each of the two answers makes one factor vanish and therefore gives a fixed point.

*Reading note.* At $`r=1` the two formulas agree. For $`0<r<1` the second solution lies outside the population interval.
-/

theorem logistic_fixed_iff {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    logistic r x = x ↔ x = 0 ∨ x = 1 - 1 / r := by
  have h : logistic r x - x = x * (r * (1 - x) - 1) := by
    unfold logistic
    ring
  rw [← sub_eq_zero (a := logistic r x), h, mul_eq_zero, sub_eq_zero]
  refine or_congr_right ?_
  constructor
  · intro he
    apply (eq_sub_iff_add_eq).2
    field_simp [hr]
    nlinarith
  · rintro rfl
    field_simp [hr]
    ring

/-!
### Lemma 12.3 — The derivative of an update

Prove that $`f_r'(x)=r(1-2x)` for all real $`r,x`.

*Proof.* Differentiate the two factors $`rx` and $`1-x` with $`r` held fixed. Their respective derivatives are $`r` and $`-1`. The product rule yields

$$`f_r'(x)=r(1-x)+(rx)(-1)=r(1-2x).`

Both factors are differentiable on the whole line, so the formula is global.

*Reading note.* When $`r\ne0` the derivative vanishes only at the midpoint. This critical point will reappear in the analysis of two-cycles.
-/

theorem logistic_derivative (r x : ℝ) :
    HasDerivAt (logistic r) (r * (1 - 2 * x)) x := by
  convert ((hasDerivAt_id' x).const_mul r).mul
    ((hasDerivAt_id' x).const_sub 1) using 1
  ring

/-!
### Exercise 12.4 — When the branch multiplier contracts

For $`r\ne0`, prove that $`|f_r'(1-1/r)|<1` exactly when $`1<r<3`.

*Hint.* Simplify the derivative first. Translate the absolute value into a pair of inequalities.

*Solution.* Substitution gives $`r(1-2(1-1/r))=2-r` since $`r\ne0`. Thus the condition is $`-1<2-r<1`.

The lower inequality is equivalent to $`r<3` and the upper inequality to $`1<r`. All operations are reversible, proving both directions.

*Reading note.* A multiplier of magnitude one is excluded. At either endpoint a first-order contraction test alone cannot decide the behavior.
-/

theorem logistic_nonzero_branch_multiplier {r : ℝ} (hr : r ≠ 0) :
    |deriv (logistic r) (1 - 1 / r)| < 1 ↔ 1 < r ∧ r < 3 := by
  rw [(logistic_derivative r (1 - 1 / r)).deriv,
    show r * (1 - 2 * (1 - 1 / r)) = 2 - r by field_simp [hr]; ring, abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-!
### Example 12.5 — Zero multiplier at a fixed point

Determine all real pairs $`(r,x)` for which $`f_r(x)=x` and $`f_r'(x)=0`.

*Solution.* The derivative equation is $`r(1-2x)=0`. If $`r=0`, the map is constant zero and its only fixed point is zero. Otherwise the derivative forces $`x=1/2`.

At the midpoint the fixed-point equation becomes $`r/4=1/2`, so $`r=2`. Conversely both $`(0,0)` and $`(2,1/2)` satisfy the update and derivative conditions by direct substitution.

*Reading note.* The constant map would disappear from the calculation if we divided the derivative equation by $`r` without checking the zero case.
-/

theorem logistic_superstable_fixed (r x : ℝ) :
    (logistic r x = x ∧ deriv (logistic r) x = 0) ↔
      (r = 2 ∧ x = 1 / 2) ∨ (r = 0 ∧ x = 0) := by
  rw [(logistic_derivative r x).deriv]
  constructor
  · rintro ⟨he, hd⟩
    rcases mul_eq_zero.mp hd with hr | hx
    · right
      subst r
      exact ⟨rfl, by simpa [logistic] using he.symm⟩
    · left
      have hx' : x = 1 / 2 := by linarith
      subst x
      exact ⟨by unfold logistic at he; linarith, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num [logistic]

/-!
### Exercise 12.6 — A superstable pair must visit the peak

Let $`p\ne q`, $`f_r(p)=q` and $`f_r(q)=p`. If $`f_r'(p)f_r'(q)=0`, prove $`p=1/2` or $`q=1/2`.

*Hint.* Can a constant zero map have a two-cycle of distinct points?

*Solution.* If $`r=0`, both images are zero, forcing $`p=q=0`, which contradicts distinctness. Thus $`r\ne0`.

The product of derivatives vanishes, so one derivative is zero. At that point $`u` the formula $`r(1-2u)=0` reduces to $`1-2u=0`. Hence $`u=1/2`, proving that the cycle contains the critical point.

*Reading note.* This condition helps search for a superstable two-cycle by starting at a single known state.
-/

theorem superstable_two_cycle_critical {r p q : ℝ} (hp : logistic r p = q)
    (hq : logistic r q = p) (hpq : p ≠ q)
    (h : deriv (logistic r) p * deriv (logistic r) q = 0) :
    p = 1 / 2 ∨ q = 1 / 2 := by
  have hr : r ≠ 0 := by
    rintro rfl
    apply hpq
    simp [logistic] at hp hq
    rw [← hp, ← hq]
  rw [(logistic_derivative r p).deriv, (logistic_derivative r q).deriv] at h
  rcases mul_eq_zero.mp h with h₁ | h₂
  · exact Or.inl (by linarith [(mul_eq_zero.mp h₁).resolve_left hr])
  · exact Or.inr (by linarith [(mul_eq_zero.mp h₂).resolve_left hr])

/-!
### Theorem 12.7 — A quadratic coordinate

For $`u(x)=r(1/2-x)`, prove $`u(f_r(x))=u(x)^2+r(2-r)/4` for arbitrary $`r,x`.

*Proof.* Expand the left side to obtain $`r/2-r^2x+r^2x^2`. Expanding the square on the right gives $`r^2/4-r^2x+r^2x^2`.

Adding $`r(2-r)/4` replaces the constant term $`r^2/4` by $`r/2`. Every coefficient now agrees, giving the identity.

*Reading note.* For $`r\ne0` the coordinate change is invertible. At $`r=0` the identity still holds but the coordinate collapses all states to zero.
-/

theorem logistic_quadratic_change (r x : ℝ) :
    r * (1 / 2 - logistic r x) = (r * (1 / 2 - x)) ^ 2 + r * (2 - r) / 4 := by
  unfold logistic
  ring

/-!
### Lemma 12.8 — Doubling an angle in one update

For any angle $`\theta`, prove $`f_4(\sin^2\theta)=\sin^2(2\theta)`.

*Proof.* Substitute into the quadratic map. The complementary factor $`1-\sin^2\theta` equals $`\cos^2\theta`, giving

$$`4\sin^2\theta\cos^2\theta=(2\sin\theta\cos\theta)^2.`

The double-angle formula identifies the factor inside the square with $`\sin(2\theta)`, as required.

*Reading note.* Several angles can represent the same state. The identity transports updates from angles to populations without requiring a unique inverse angle.
-/

theorem logisticDouble (θ : ℝ) :
    logistic 4 (sin θ ^ 2) = sin (2 * θ) ^ 2 := by
  rw [logistic, sin_two_mul, mul_pow, cos_sq']
  ring

/-!
### Workshop 12.9 — An exact formula for every generation

For real $`\theta` and integer $`n\geq0`, show that $`f_4^n(\sin^2\theta)=\sin^2(2^n\theta)`.

*Hint.* Use induction on the number of updates. Regard $`2^n\theta` as the current angle.

*Solution.* At zero updates both sides equal $`\sin^2\theta`. Suppose the formula holds after $`n` updates. Apply $`f_4` once more and use the one-step angle identity at $`2^n\theta`.

$$`f_4(\sin^2(2^n\theta))=\sin^2(2\cdot2^n\theta).`

The angle is $`2^{n+1}\theta`, giving the next formula and completing the induction.

*Reading note.* The power on $`f_4` counts compositions. The power on the sine value denotes ordinary squaring.
-/

theorem logistic_four_orbit (θ : ℝ) (n : ℕ) :
    (logistic 4)^[n] (sin θ ^ 2) = sin ((2 : ℝ) ^ n * θ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, logisticDouble,
      pow_succ' (2 : ℝ) n, mul_assoc]
end

/-!
## 13. Chaos in the binary shift

Imagine observing a machine through a window of $`m` bits. Each tick discards the first bit and exposes a new one. Two tapes can agree for as long as we choose and still give opposite answers when the next bit enters the window. We can make this intuition precise without estimating a derivative.

A tape is an infinite sequence $`u:\mathbb N\to\{0,1\}`, indexed from zero. The shift $`S` sends $`u` to the sequence with $`i`th entry $`u_{i+1}`. A cylinder of length $`m` fixes the first $`m` entries. Cylinders form a basis for the topology, meaning every open set is a union of cylinders. We use Boolean values for bits. A point has period $`p>0` when $`S^pu=u`. We do not require $`p` to be the least such number.

*Scope.* One-sided full binary shift. All finite prefixes are allowed.
-/

/-!
### Lemma 13.1 — What the window sees

For every tape $`u` and $`n,i\geq0`, show $`(S^nu)_i=u_{i+n}`.

*Proof.* At $`n=0` both sides equal $`u_i`. Suppose the formula holds after $`n` ticks. Shift the resulting tape once more. Entry $`i` now reads the old entry $`i+1`, which by the induction hypothesis is $`u_{(i+1)+n}`. This is $`u_{i+(n+1)}` by arithmetic.
-/

section
abbrev Tape := ℕ → Bool
def slide (u : Tape) : Tape := fun i => u (i + 1)
def agrees (m : ℕ) (u v : Tape) : Prop := ∀ i < m, u i = v i

lemma window (u : Tape) (n i : ℕ) : (slide^[n]) u i = u (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (slide^[n]) u (i + 1) = _
    rw [ih, show i + 1 + n = i + n.succ by omega]

/-!
### Theorem 13.2 — Continuity from a finite prefix

Prove that input agreement on $`m+1` entries guarantees agreement of the shifted tapes on $`m` entries.

*Proof.* For each $`i<m` the entry of interest comes from input position $`i+1<m+1`. The hypothesis identifies the two entries there. Thus for any prescribed output window a finite input window suffices. In the cylinder topology this is the continuity test at every tape.
-/

theorem windowContinuity {m : ℕ} {u v : Tape} (h : agrees (m+1) u v) :
    agrees m (slide u) (slide v) := by
  intro i hi
  exact h (i+1) (by omega)

/-!
### Example 13.3 — Two histories with one future

Exhibit distinct tapes with identical images under $`S`.

*Solution.* Let one tape have a one only at position zero and the other contain only zeros. Testing position zero rules out equality. Every entry after a shift comes from an index at least one, where both tapes carry zero. The entire images coincide.
-/

theorem lostBit : ∃ u v : Tape, u ≠ v ∧ slide u = slide v := by
  refine ⟨fun i => decide (i = 0), fun _ => false, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp at this
  · funext i
    simp [slide]

/-!
### Exercise 13.4 — Splicing a prescribed future

Given a tape $`u`, a target $`v` and a time $`n`, construct a tape $`w` that agrees with $`u` for $`n` entries and satisfies $`S^nw=v`.

*Hint.* Use $`u` below index $`n`. Above that threshold restart the target at index zero.

*Solution.* Set $`w_i=u_i` for $`i<n` and $`w_i=v_{i-n}` otherwise. The first clause handles the prefix. For each $`j\geq0`, the window formula reads the entry at $`j+n`, so the second clause returns $`v_{(j+n)-n}=v_j`. This also works for $`n=0`.
-/

theorem spliceFuture (u v : Tape) (n : ℕ) :
    ∃ w, agrees n u w ∧ (slide^[n]) w = v := by
  refine ⟨fun i => if i < n then u i else v (i-n), ?_, ?_⟩
  · intro i hi
    simp [hi]
  · funext i
    rw [window]
    simp

/-!
### Theorem 13.5 — Mixing of cylinders

Given cylinders around $`u,v` of lengths $`m,k`, prove that for every $`n\geq m` some tape in the first cylinder shifts into the second after $`n` steps.

*Proof.* Splice the exact target $`v` after the first $`n` entries of $`u`. Since $`n\geq m` the new tape belongs to the source cylinder. Its image after $`n` steps is $`v` itself and in particular has the required $`k` initial entries.

*Reading note.* Any two nonempty open sets contain such cylinders. The threshold $`m` therefore suffices for eventual intersection for that pair of cylinders.
-/

theorem cylinderMix (u v : Tape) (m k n : ℕ) (h : m ≤ n) :
    ∃ w, agrees m u w ∧ agrees k v ((slide^[n]) w) := by
  obtain ⟨w, hw, e⟩ := spliceFuture u v n
  exact ⟨w, fun i hi => hw i (lt_of_lt_of_le hi h),
    by rw [e]; exact fun _ _ => rfl⟩

/-!
### Exercise 13.6 — A periodic tape in every window

Show that every length $`m` cylinder contains a tape with period $`m+1`.

*Hint.* Repeat the first $`m+1` bits, indexing by the remainder after division.

*Solution.* Put $`p=m+1` and define $`w_i=u_{i\bmod p}`. Every $`i<m` has remainder $`i`, so the tape belongs to the cylinder. Adding $`p` leaves the remainder unchanged. The window formula then gives $`S^pw=w`. Even the unrestricted cylinder $`m=0` contains a constant tape by this construction.
-/

theorem periodicWindow (u : Tape) (m : ℕ) :
    ∃ w, agrees m u w ∧ (slide^[m+1]) w = w := by
  refine ⟨fun i => u (i % (m+1)), ?_, ?_⟩
  · intro i hi
    exact congrArg u (Nat.mod_eq_of_lt (by omega : i < m+1)).symm
  · funext i
    rw [window]
    simp

/-!
### Workshop 13.7 — A limit on prediction

For any initial tape $`u` and any $`m`, exhibit a tape agreeing on the first $`m` bits whose initial visible bit after $`m` steps differs from that of $`u`.

*Hint.* Prescribe an opposite bit at the first unread position.

*Solution.* Splice onto $`u` a constant tape carrying the complement of $`u_m`, starting exactly at index $`m`. The original observations agree. After $`m` steps the modified tape reads the complement at position zero, while the old tape reads $`u_m`. A Boolean value differs from its complement in both possible cases.

*Reading note.* Mixing, periodic approximation and this loss of predictability have now been proved for the full shift. Applying these conclusions to a different system requires a separate relation between the two systems.
-/

theorem unpredictable (u : Tape) (m : ℕ) :
    ∃ w, agrees m u w ∧ (slide^[m]) w 0 ≠ (slide^[m]) u 0 := by
  obtain ⟨w, hw, e⟩ := spliceFuture u (fun _ => !(u m)) m
  refine ⟨w, hw, ?_⟩
  rw [e, window, zero_add]
  cases u m <;> decide
end

/-!
## 14. The Cantor set and fractal scaling

Begin with $`C_0=[0,1]`. At each step keep a left copy and a right copy of the preceding set, each scaled by $`c`. Precisely, $`C_{n+1}=cC_n\cup(1-c+cC_n)`, where $`a+cS` means the set of numbers $`a+cx` for $`x\in S`. The limiting set $`C(c)` is the intersection of every $`C_n`. At $`c=1/3` this gives the middle-thirds Cantor set.

Write $`m(S)` for Lebesgue outer measure on the real line. It assigns length $`b-a` to an interval with endpoints $`a<b`. It is monotone under inclusion and subadditive under unions. Equivalently one can take the infimum of total lengths of countable interval covers.

We compare this notion of size with a scaling calculation. For $`N` pieces each requiring magnification $`M` to recover the original scale, the similarity exponent solves $`M^d=N`. Establishing this equation gives a scaling exponent without assuming any theorem about Hausdorff dimension.

*Scope.* Two scaled copies at each step. Length and similarity exponent are distinct.
-/

/-!
### Lemma 14.1 — Two points that always survive

Prove that $`0` and $`1` belong to $`C(c)` for every real $`c` in the recursive set formula.

*Proof.* Both endpoints belong to the initial closed interval. Suppose both belong to $`C_n`. The left copy contains $`c\cdot0=0` and the right copy contains $`1-c+c\cdot1=1`.

Induction gives both points in every stage. By the definition of intersection they therefore belong to $`C(c)`.

*Reading note.* The endpoint identities do not require a particular scale. The geometric picture of two separated subintervals requires $`0<c<1/2`.
-/

section
open Set Filter MeasureTheory
open scoped ENNReal Topology

def middleStage (c : ℝ) : ℕ → Set ℝ
  | 0 => Icc 0 1
  | n + 1 => (fun x ↦ c * x) '' middleStage c n ∪
      (fun x ↦ (1 - c) + c * x) '' middleStage c n

def middleSet (c : ℝ) : Set ℝ := ⋂ n, middleStage c n

theorem middleEndpoints (c : ℝ) :
    0 ∈ middleSet c ∧ 1 ∈ middleSet c := by
  have h (n : ℕ) : 0 ∈ middleStage c n ∧ 1 ∈ middleStage c n := by
    induction n with
    | zero => simp [middleStage]
    | succ n ih =>
      rw [middleStage]
      exact ⟨Or.inl ⟨0, ih.1, by ring⟩, Or.inr ⟨1, ih.2, by ring⟩⟩
  exact ⟨mem_iInter.mpr (fun n => (h n).1),
    mem_iInter.mpr (fun n => (h n).2)⟩

/-!
### Lemma 14.2 — How length changes under dilation

For $`c>0` and $`S\subseteq\mathbb R`, prove $`m(cS)=c\,m(S)`.

*Proof.* Scaling each interval of a countable cover by $`c` scales its length by $`c` and gives a cover of $`cS`. Taking infima yields $`m(cS)\leq c\,m(S)`.

Conversely every cover of $`cS` scales back by $`1/c` to a cover of $`S`. Thus $`m(S)\leq m(cS)/c`. Combine the inequalities. In the formal proof the reverse scaling appears in the identity $`cS=\{x:c^{-1}x\in S\}`.

*Reading note.* Positivity lets us rescale in either direction without changing the order of interval endpoints.
-/

theorem volume_scale {c : ℝ} (hc : 0 < c) (s : Set ℝ) :
    volume ((fun x ↦ c * x) '' s) = ENNReal.ofReal c * volume s := by
  have he : (fun x ↦ c * x) '' s = (fun x ↦ c⁻¹ * x) ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [← mul_assoc, hc.ne'] using hy
    · intro hx
      exact ⟨c⁻¹ * x, hx, by simp [hc.ne']⟩
  rw [he, Real.volume_preimage_mul_left (inv_ne_zero hc.ne'), inv_inv,
    abs_of_pos hc]

/-!
### Exercise 14.3 — Sliding a copy into position

Show that $`m(a+S)=m(S)` for every real translation $`a` and every subset $`S` of the line.

*Hint.* Translate an interval cover in each direction and compare total lengths.

*Solution.* Adding $`a` to both endpoints of any interval leaves their difference unchanged. Therefore translating a countable interval cover of $`S` yields one of $`a+S` of the same total length. Taking infima gives $`m(a+S)\leq m(S)`.

Translating back by $`-a` gives the reverse inequality. The two sets have equal outer measure.

*Reading note.* The right-hand copy in a Cantor stage uses both a dilation and a translation. Only the dilation changes its length.
-/

theorem volume_translate (a : ℝ) (s : Set ℝ) :
    volume ((fun x ↦ a + x) '' s) = volume s := by
  have he : (fun x ↦ a + x) '' s = (fun x ↦ -a + x) ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [← add_assoc] using hy
    · intro hx
      exact ⟨-a + x, hx, by simp [← add_assoc]⟩
  rw [he, measure_preimage_add]

/-!
### Theorem 14.4 — A bound at every finite stage

For $`c>0` and every integer $`n\geq0`, prove $`m(C_n)\leq(2c)^n`.

*Proof.* The initial interval has measure one, giving the bound at $`n=0`. Each copy in the next stage has measure $`c\,m(C_n)` by dilation and translation invariance.

Subadditivity bounds the union by the sum of those two measures. Using the inductive bound gives

$$`m(C_{n+1})\leq 2c\,m(C_n)\leq 2c(2c)^n=(2c)^{n+1}.`

The induction is complete.

*Reading note.* Subadditivity avoids any need to analyze overlap. This is why the estimate still holds for scales larger than one half.
-/

theorem middleStage_volume_le {c : ℝ} (hc : 0 < c) (n : ℕ) :
    volume (middleStage c n) ≤ (ENNReal.ofReal (2 * c)) ^ n := by
  induction n with
  | zero => simp [middleStage, Real.volume_Icc]
  | succ n ih =>
    have he : (fun x ↦ (1 - c) + c * x) '' middleStage c n =
        (fun x ↦ (1 - c) + x) '' ((fun x ↦ c * x) '' middleStage c n) := by
      rw [Set.image_image]
    rw [middleStage, he]
    refine (measure_union_le _ _).trans ?_
    rw [volume_translate, volume_scale hc, ← add_mul, pow_succ']
    have hsum :
        ENNReal.ofReal c + ENNReal.ofReal c = ENNReal.ofReal (2 * c) := by
      rw [← ENNReal.ofReal_add hc.le hc.le, two_mul]
    rw [hsum]
    exact mul_le_mul_right ih _

/-!
### Theorem 14.5 — Vanishing length of the limit

If $`0<c<1/2`, prove $`m(C(c))=0`.

*Proof.* The intersection lies inside every stage. By monotonicity and the finite-stage estimate,

$$`0\leq m(C(c))\leq m(C_n)\leq(2c)^n`

for every nonnegative integer $`n`. The factor $`2c` lies strictly between zero and one, so its powers tend to zero. A fixed nonnegative number bounded by all those powers must be zero.

*Reading note.* The endpoints still belong to the set. Vanishing measure is compatible with having points and gives no count of them.
-/

theorem middleSet_null {c : ℝ} (hc : 0 < c) (hhalf : c < 1 / 2) :
    volume (middleSet c) = 0 := by
  have hlt : ENNReal.ofReal (2 * c) < 1 := by
    rw [← ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr
    linarith
  have hle (n : ℕ) : volume (middleSet c) ≤ ENNReal.ofReal (2 * c) ^ n :=
    (measure_mono (iInter_subset _ n)).trans (middleStage_volume_le hc n)
  have hz := ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt)
    (Eventually.of_forall hle)
  exact le_antisymm hz bot_le

/-!
### Example 14.6 — No interval survives middle thirds

Show that $`C(1/3)` has measure zero and contains no open interval $`(a,b)` with $`a<b`.

*Solution.* Since $`0<1/3<1/2`, the nullity theorem applies immediately. Suppose that a nonempty interval $`(a,b)` lies inside this Cantor set. Monotonicity then gives $`m((a,b))\leq0`.

The interval has length $`b-a>0`, a contradiction. Thus no such interval is contained in the set.

*Reading note.* Any nonempty open subset of the line contains an open interval. The result therefore gives empty interior as well.
-/

theorem cantorThirds :
    volume (middleSet (1 / 3)) = 0 ∧
    ∀ a b : ℝ, a < b → ¬ Ioo a b ⊆ middleSet (1 / 3) := by
  have h : volume (middleSet (1 / 3)) = 0 :=
    middleSet_null (by norm_num) (by norm_num)
  refine ⟨h, ?_⟩
  intro a b hab hi
  have e := measure_mono (μ := volume) hi
  rw [h, Real.volume_Ioo] at e
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))) e

/-!
### Theorem 14.7 — Solving the scaling equation

Let $`M>1` and $`N>0`. Prove $`M^d=N` for real $`d` exactly when $`d=\log N/\log M`.

*Proof.* Both sides of the exponential equation are positive. Taking logarithms gives $`d\log M=\log N`. Since $`M>1`, the logarithm of $`M` is positive, so division gives the claimed expression.

Conversely multiply the proposed value by $`\log M` and exponentiate. The result is $`M^d=e^{\log N}=N`, proving the reverse implication.

*Reading note.* For two copies at scale one third the formula gives $`\log 2/\log 3`. This is a different calculation from estimating total length.
-/

theorem similarity_exponent {M N : ℝ} (hM : 1 < M) (hN : 0 < N) (d : ℝ) :
    M ^ d = N ↔ d = Real.log N / Real.log M := by
  have hlog := (Real.log_pos hM).ne'
  rw [Real.rpow_def_of_pos (by linarith : 0 < M) d, ← Real.exp_log hN,
    Real.exp_eq_exp,
    Real.log_exp, eq_div_iff hlog, mul_comm d]

/-!
### Exercise 14.8 — Removing a prescribed fraction

Suppose $`0<a<1` of each interval is removed from the middle. Show that $`(2/(1-a))^d=2` exactly for $`d=\log2/\log(2/(1-a))`.

*Hint.* Divide the remaining fraction equally between the two pieces. Magnification is the reciprocal of the scale.

*Solution.* The total fraction remaining is $`1-a`, so each copy has scale $`(1-a)/2`. Its magnification is $`M=2/(1-a)`. Since $`0<1-a<1`, this is greater than one.

The scaling theorem applies with $`N=2` and this value of $`M`. Substituting gives the claimed equivalence.

*Reading note.* Removing a larger fraction makes each surviving piece smaller and raises the required magnification.
-/

theorem generalized_cantor_similarity {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (d : ℝ) :
    (2 / (1 - a)) ^ d = 2 ↔ d = Real.log 2 / Real.log (2 / (1 - a)) := by
  have h : 1 < 2 / (1 - a) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  exact similarity_exponent h (by norm_num) d

/-!
### Workshop 14.9 — Removing the middle half

For the construction retaining two quarter-length copies, prove $`m(C(1/4))=0` and show that $`4^d=2` holds exactly for $`d=1/2`.

*Hint.* Apply the nullity criterion and the scaling equation separately. Express four as a power of two.

*Solution.* The scale $`1/4` is positive and less than one half, so the limiting set has zero measure. There are two copies with magnification four, giving the exponent $`d=\log2/\log4`.

Since $`\log4=2\log2` and $`\log2>0`, the ratio is one half. The equivalence in the scaling theorem confirms that this value solves the equation and is unique.

*Reading note.* Both the middle-thirds and middle-halves constructions have zero length. Their similarity exponents distinguish the two rates of geometric refinement.
-/

theorem middle_halves :
    volume (middleSet (1 / 4)) = 0 ∧
      ∀ d : ℝ, (4 : ℝ) ^ d = 2 ↔ d = 1 / 2 := by
  refine ⟨middleSet_null (by norm_num) (by norm_num), fun d ↦ ?_⟩
  rw [similarity_exponent (by norm_num : (1 : ℝ) < 4)
    (by norm_num : (0 : ℝ) < 2),
    show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [show Real.log 2 / ((2 : ℕ) * Real.log 2) = 1 / 2 by
    push_cast
    field_simp]
end

/-!
## 15. The Hénon map

A planar update can fold a horizontal line into a parabola and still be invertible. Let $`H(x,y)=(1+y-ax^2,bx)` for real parameters $`a,b`. Denote an output by $`(X,Y)`. The second coordinate records the old horizontal position whenever $`b\ne0`, which lets us recover the information needed to undo the quadratic term.

A fixed point satisfies $`H(x,y)=(x,y)`. A two-cycle consists of different points that map to one another. We will derive a quadratic test for fixed-point existence and construct an exact family of two-cycles by placing one point on the vertical axis.

For iterated states $`(x_n,y_n)` the second coordinate also stores a scaled copy of the preceding horizontal coordinate. This gives a scalar update with memory. All calculations concern exact real arithmetic. None requires estimating long orbits from rounded data.

*Scope.* Polynomial plane maps, inverse formulas and exact short orbits.
-/

/-!
### Lemma 15.1 — Bending a horizontal line

If $`(X,Y)=H(x,y)`, prove $`b^2(X-y-1)=-aY^2`.

*Proof.* The first coordinate gives $`X-(y+1)=-ax^2`. Multiplying by $`b^2` yields $`-ab^2x^2`. Since the second coordinate is $`Y=bx`, this is exactly $`-aY^2`.

No division was needed, so the identity remains valid for zero parameters too.

*Reading note.* For fixed $`y` with $`ab\ne0` the equation describes a sideways parabola. The coefficient $`a` determines its opening direction.
-/

def henon (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 + 1 - a * p.1 ^ 2, b * p.1)

theorem henonHorizontal (a b x y : ℝ) :
    b ^ 2 * ((henon a b (x,y)).1 - (y + 1)) =
      -a * (henon a b (x,y)).2 ^ 2 := by
  simp only [henon]
  ring

/-!
### Theorem 15.2 — Undoing one nonlinear update

If $`b\ne0`, show that $`G(X,Y)=(Y/b,X-1+a(Y/b)^2)` satisfies $`G(H(p))=p` and $`H(G(p))=p` for all points $`p`.

*Proof.* From $`Y=bx` recover $`x=Y/b`. Then $`X=1+y-ax^2` gives $`y=X-1+a(Y/b)^2`. Substituting the output of $`H` into these formulas reproduces both original coordinates.

Conversely apply $`H` to the displayed candidate inverse. Its first coordinate is $`1+X-1+a(Y/b)^2-a(Y/b)^2=X`. Its second coordinate is $`b(Y/b)=Y`. This verifies both compositions.

*Reading note.* Folding the image of a line is compatible with retaining enough information for a unique inverse.
-/

def hReverse (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 / b, p.1 - 1 + a * (p.2 / b) ^ 2)

theorem henonInverse (a b : ℝ) (hb : b ≠ 0) (p : ℝ × ℝ) :
    hReverse a b (henon a b p) = p ∧ henon a b (hReverse a b p) = p := by
  rcases p with ⟨x,y⟩
  simp only [henon, hReverse, Prod.mk.injEq, mul_div_cancel_left₀ _ hb,
    mul_div_cancel₀ _ hb]
  exact ⟨⟨trivial, by ring⟩, by ring, trivial⟩

/-!
### Exercise 15.3 — What disappears at zero coupling?

For $`b=0`, prove $`H(x,y)=H(-x,y)` and show that the second output coordinate always vanishes.

*Hint.* Compare the squares of the two first inputs.

*Solution.* The first component depends on $`x` only through $`x^2`. Replacing $`x` by $`-x` leaves it unchanged. The second component is $`0\cdot x=0` for both inputs. Thus the images agree and lie on the horizontal axis.

*Reading note.* Taking $`x\ne0` gives distinct inputs with equal outputs. The nonzero assumption on $`b` in the inverse theorem is essential.
-/

theorem henonCollapse (a x y : ℝ) :
    henon a 0 (x,y) = henon a 0 (-x,y) ∧ (henon a 0 (x,y)).2 = 0 := by
  simp [henon]

/-!
### Theorem 15.4 — Where a point stays fixed

Prove $`H(x,y)=(x,y)` exactly when $`y=bx` and $`ax^2+(1-b)x=1`.

*Proof.* Equality of second components gives $`y=bx`. Substitute this into the first component equation $`1+y-ax^2=x`. Collecting the terms in $`x` gives $`ax^2+(1-b)x=1`.

Conversely the quadratic equation rearranges to $`1+bx-ax^2=x`. With $`y=bx` this verifies the first component, and the second already agrees.

*Reading note.* The reduction works even for $`a=0`. In that case the remaining scalar equation is linear or degenerate.
-/

theorem henon_fixed_iff (a b x y : ℝ) :
    henon a b (x, y) = (x, y) ↔ y = b * x ∧ a * x ^ 2 + (1 - b) * x = 1 := by
  simp only [henon, Prod.mk.injEq]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₂.symm, ?_⟩
    rw [← h₂] at h₁
    nlinarith
  · rintro ⟨rfl, h⟩
    exact ⟨by nlinarith, rfl⟩

/-!
### Lemma 15.5 — A discriminant identity

For real $`a,b,x`, put $`\Delta=(1-b)^2+4a`. Prove

$$`(2ax+1-b)^2-\Delta=4a(ax^2+(1-b)x-1).`

*Proof.* Expand the square into $`4a^2x^2+4a(1-b)x+(1-b)^2`. Subtracting $`\Delta` removes the final square and contributes $`-4a`. The remaining three terms all have the factor $`4a`, giving the required expression.

*Reading note.* At a fixed point the right side vanishes. The discriminant must then equal a real square.
-/

theorem henonSquare (a b x : ℝ) :
    (2 * a * x + (1 - b)) ^ 2 - ((1 - b) ^ 2 + 4 * a) =
      4 * a * (a * x ^ 2 + (1 - b) * x - 1) := by
  ring

/-!
### Theorem 15.6 — Testing existence by the discriminant

For $`a\ne0`, prove that $`H` has a real fixed point if and only if $`\Delta=(1-b)^2+4a\geq0`.

*Proof.* A fixed point satisfies the quadratic condition. The discriminant identity gives $`\Delta=(2ax+1-b)^2\geq0`.

Conversely take $`x=(\sqrt\Delta-(1-b))/(2a)` and $`y=bx`. Then $`2ax+1-b=\sqrt\Delta`. The identity shows $`4a(ax^2+(1-b)x-1)=0`. Since $`4a\ne0`, the quadratic condition follows, giving a fixed point.

*Reading note.* The nonzero hypothesis makes both the coordinate formula and the final cancellation valid.
-/

theorem henonRoots {a b : ℝ} (ha : a ≠ 0) :
    (∃ p, henon a b p = p) ↔ 0 ≤ (1 - b) ^ 2 + 4 * a := by
  constructor
  · rintro ⟨⟨x, y⟩, hp⟩
    have e := henonSquare a b x
    rw [((henon_fixed_iff a b x y).mp hp).2, sub_self, mul_zero] at e
    rw [← sub_eq_zero.mp e]
    exact sq_nonneg _
  · intro h
    let x := (Real.sqrt ((1 - b) ^ 2 + 4 * a) - (1 - b)) / (2 * a)
    refine ⟨(x, b * x), (henon_fixed_iff a b x _).mpr ⟨rfl, ?_⟩⟩
    have e := henonSquare a b x
    have t : 2 * a * x + (1 - b) = Real.sqrt ((1 - b) ^ 2 + 4 * a) := by
      unfold x
      rw [mul_div_cancel₀ _ (by positivity : 2 * a ≠ 0), sub_add_cancel]
    rw [t, Real.sq_sqrt h, sub_self] at e
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp e.symm).resolve_left (by positivity))

/-!
### Example 15.7 — Two steps by exact arithmetic

Take $`a=3/2`, $`b=1/2`. Show that $`(0,1/2)` maps to $`(3/2,0)` and then to $`(-19/8,3/4)`.

*Solution.* At the first step both terms involving $`x` vanish, giving $`(1+1/2,0)=(3/2,0)`. For the next step insert the two updated coordinates simultaneously.

$$`X=1-\tfrac32(\tfrac32)^2=1-\tfrac{27}{8}=-\tfrac{19}{8},`

$$`Y=\tfrac12\cdot\tfrac32=\tfrac34.`

These are the two coordinates of the second image.

*Reading note.* Updating the horizontal value before using it to compute the vertical one would change the iteration rule.
-/

theorem henonSample :
    henon (3 / 2) (1 / 2) (0,1 / 2) = (3 / 2,0) ∧
    henon (3 / 2) (1 / 2) (3 / 2,0) = (-19 / 8,3 / 4) := by
  norm_num [henon]

/-!
### Exercise 15.8 — A scalar recurrence with memory

Let $`p=H(x,y)` have horizontal coordinate $`p_1`. Prove that the horizontal coordinate of $`H(p)` equals $`1-ap_1^2+bx`.

*Hint.* Replace the vertical coordinate of $`p` by its value from the first update.

*Solution.* The horizontal component of $`H(p)` is $`1+p_2-ap_1^2`. From $`p=H(x,y)` we know that $`p_2=bx`. Substitution and rearrangement give $`1-ap_1^2+bx`.

Along an orbit the same identity reads $`x_{n+2}=1-ax_{n+1}^2+bx_n`.

*Reading note.* Two consecutive horizontal observations determine the next one. This scalar description remembers one earlier value.
-/

theorem henonDelay (a b x y : ℝ) :
    let p := henon a b (x,y)
    (henon a b p).1 = 1 - a * p.1 ^ 2 + b * x := by
  simp only [henon]
  ring

/-!
### Workshop 15.9 — Designing a two-cycle

Let $`b\ne1`, $`a=(1-b)^2` and $`u=1/(1-b)`. Prove that $`(0,bu)` and $`(u,0)` form a two-cycle of distinct points.

*Hint.* Use the identities $`(1-b)u=1` and $`au^2=1` in the two updates.

*Solution.* The first point maps to $`(1+bu,0)=(u,0)` since $`u-bu=1`. The second maps to $`(1-au^2,bu)=(0,bu)` since $`a` is the square of the reciprocal of $`u`.

The first coordinates are zero and $`u`. The latter cannot vanish because $`1-b\ne0`. Thus the points are distinct and the period is exactly two.

*Reading note.* The chosen parameter relation was designed to make the quadratic contribution cancel one at the second step.
-/

theorem henonTwoCycle (b : ℝ) (hb : b ≠ 1) :
    let a := (1 - b) ^ 2
    let u := (1 - b)⁻¹
    henon a b (0, b * u) = (u,0) ∧
    henon a b (u,0) = (0,b * u) ∧ (0,b * u) ≠ (u,0) := by
  have h : 1 - b ≠ 0 := sub_ne_zero.mpr hb.symm
  dsimp only [henon]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Prod.mk.injEq, mul_zero, zero_pow, sub_zero, and_true,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
    field_simp
    ring
  · simp [h]
  · exact fun e => (inv_ne_zero h) (congrArg Prod.fst e).symm

end Dynamics
