import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.RieszLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option doc.verso true

noncomputable section
namespace Operators

/-!
# Functional Analysis

Read each statement first. For a problem, pause at the hint and try to construct the argument. Each solution is followed by its formal proof.

*1.* Metrics and balls. *2.* Cauchy sequences and completeness. *3.* Contractions and fixed points. *4.* Normed spaces. *5.* The operator norm. *6.* Extending functionals. *7.* Baire and uniform boundedness. *8.* Open maps and closed graphs. *9.* Real inner products. *10.* Orthogonal projection. *11.* Riesz representation and adjoints. *12.* Self-adjoint operators and eigenvectors. *13.* Spectrum and resolvent. *14.* Compact operators. *15.* Unbounded diagonal operators. *16.* Two observables in the plane.
-/

/-!
## 1. Metrics and balls

A sensor reports a location within three metres of its true position. What does that tell us about the error in a distance measured from this location? The question makes sense on a road network, on a sphere, or in a plane. Its answer will use just the rules for comparing distances.

A metric on a set $`X` is a function $`d:X\times X\to\mathbb R` with $`d(x,y)\ge0`, with equality exactly when $`x=y`. It is symmetric and satisfies the triangle inequality $`d(x,z)\le d(x,y)+d(y,z)`. The pair $`(X,d)` is a metric space. Lean writes the distance as $`\mathrm{dist}`.

The open ball $`B(x,r)` consists of points $`y` with $`d(y,x)<r`. A set is open if each of its points is the centre of some positive radius ball contained in the set. We will see why every open ball meets this definition.

*Scope.* Arbitrary metric spaces. The interval calculation uses the usual real metric.
-/

/-!
### Lemma 1.1 — Moving one endpoint

For three points $`x,y,z` in a metric space prove

$$`|d(x,z)-d(y,z)|\le d(x,y).`

*Proof.* Keep $`z` fixed. The trip from $`x` to $`z` by way of $`y` bounds the direct distance from above. Subtracting $`d(y,z)` from both sides gives $`d(x,z)-d(y,z)\le d(x,y)`.

Now reverse the roles of the two starting points. The resulting inequality is $`d(y,z)-d(x,z)\le d(y,x)`. Symmetry identifies its right side with $`d(x,y)`. Together the bounds control both signs of the same difference, which is exactly the asserted absolute value estimate.

*Reading note.* Distance from a fixed landmark changes by at most the amount moved. This property is called being Lipschitz with constant one.
-/

section
variable {X : Type*} [MetricSpace X]

lemma distanceChange (x y z : X) :
    |dist x z - dist y z| ≤ dist x y := by
  apply abs_le.mpr
  constructor
  · have h := dist_triangle y x z
    rw [dist_comm y x] at h
    linarith
  · linarith [dist_triangle x y z]

/-!
### Theorem 1.2 — Room for a smaller ball

Suppose $`y\in B(x,r)`. Prove that $`s=r-d(y,x)` is positive and $`B(y,s)\subseteq B(x,r)`.

*Proof.* Membership gives $`d(y,x)<r`, so the proposed radius $`s` is strictly positive. Choose any $`z` in the smaller ball. A trip from $`z` through $`y` to $`x` has length less than $`s+d(y,x)`. More explicitly,

$$`d(z,x)\le d(z,y)+d(y,x)<s+d(y,x)=r.`

Thus $`z` is in the original ball. Since the only condition on $`z` was membership in $`B(y,s)`, this proves inclusion.

*Reading note.* The available radius shrinks as $`y` approaches the distance threshold. We need some positive radius at each point, and it may vary from point to point.
-/

theorem innerBall {x y : X} {r : ℝ} (h : y ∈ Metric.ball x r) :
    0 < r - dist y x ∧
    Metric.ball y (r - dist y x) ⊆ Metric.ball x r := by
  rw [Metric.mem_ball] at h
  refine ⟨sub_pos.mpr h, ?_⟩
  intro z hz
  rw [Metric.mem_ball] at hz ⊢
  linarith [dist_triangle z y x]

/-!
### Theorem 1.3 — Openness of a ball

For every centre $`x` and real radius $`r`, the set $`B(x,r)` is open.

*Proof.* We must find, for every $`y` in the set, a positive number $`\varepsilon` such that $`B(y,\varepsilon)` lies in the set. Apply the smaller ball construction to this particular $`y` and take $`\varepsilon=r-d(y,x)`. The two conclusions of that construction give exactly the required positivity and inclusion.

The argument begins with an arbitrary member of the ball. If $`r\le0`, no such member exists since distances are nonnegative. The defining condition for openness then holds vacuously.

*Reading note.* This is a useful way to prove openness in other problems. Turn a strict inequality at a point into an explicit tolerance for perturbing it.
-/

theorem ballOpenness (x : X) (r : ℝ) : IsOpen (Metric.ball x r) := by
  apply Metric.isOpen_iff.mpr
  intro y hy
  exact ⟨_, innerBall hy⟩

/-!
### Example 1.4 — Balls on the line

In $`\mathbb R` with its usual metric, determine exactly which $`y` belong to $`B(x,r)` for any real $`r`.

*Solution.* The usual distance from $`y` to $`x` is $`|y-x|`. Its strict upper bound $`r` is equivalent to the two inequalities $`-r<y-x` and $`y-x<r`. Adding $`x` to all three parts of this comparison gives

$$`x-r<y<x+r.`

Reversing the calculation shows that every point in this interval belongs to the ball. This also covers $`r=0` and negative $`r`, since then the two strict inequalities cannot hold simultaneously.

*Reading note.* For $`r>0` the two endpoints have distance exactly $`r`. Replacing the strict condition by a weak one includes them.
-/

theorem intervalBall (x r y : ℝ) :
    y ∈ Metric.ball x r ↔ x - r < y ∧ y < x + r := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-!
### Exercise 1.5 — Comparing two points in one ball

Let $`y,z\in B(x,r)`. Show $`d(y,z)<2r`.

*Hint.* A route through the centre splits the unknown distance into two controlled pieces.

*Solution.* Membership of $`y` gives $`d(y,x)<r`. Membership of $`z` gives $`d(z,x)<r`, and symmetry lets us use this as a bound for $`d(x,z)`. Apply the triangle inequality to the route from $`y` through $`x` to $`z`.

$$`d(y,z)\le d(y,x)+d(x,z)<r+r=2r.`

Both legs use the same upper bound, so the estimate makes no assumptions about how far apart the two points lie in any particular direction.

*Reading note.* The supremum over all such distances can still equal $`2r`. On the real line one may approach both endpoints of the interval from inside.
-/

theorem ballDiameter {x y z : X} {r : ℝ}
    (hy : y ∈ Metric.ball x r) (hz : z ∈ Metric.ball x r) :
    dist y z < 2 * r := by
  rw [Metric.mem_ball] at hy hz
  rw [dist_comm z x] at hz
  linarith [dist_triangle y x z]

/-!
### Exercise 1.6 — When two balls cannot meet

Assume $`r+s\le d(x,y)`. Show that the open balls $`B(x,r)` and $`B(y,s)` are disjoint.

*Hint.* Suppose $`z` belongs to both. Compare $`d(x,y)` with a path through $`z`.

*Solution.* A common point would give $`d(z,x)<r` and $`d(z,y)<s`. Symmetry and the triangle inequality now give

$$`d(x,y)\le d(z,x)+d(z,y)<r+s.`

This contradicts the hypothesis. Thus no point belongs to both balls, which is the meaning of disjointness.

*Reading note.* The equality case matters. On the real line the open balls of radius one about zero and two omit their shared endpoint one. Their closed counterparts both contain it.
-/

theorem separateBalls (x y : X) (r s : ℝ)
    (h : r + s ≤ dist x y) :
    Disjoint (Metric.ball x r) (Metric.ball y s) := by
  apply Set.disjoint_left.mpr
  intro z hx hy
  rw [Metric.mem_ball] at hx hy
  linarith [dist_triangle_left x y z]

/-!
### Workshop 1.7 — Two uncertain sensors

Locations $`x,y` are reported as $`a,b`. Bound the error of the reported distance by proving

$$`|d(x,y)-d(a,b)|\le d(x,a)+d(y,b).`

*Hint.* Compare both measurements with the intermediate distance $`d(a,y)`.

*Solution.* First move $`x` to $`a` while keeping $`y` fixed. The change in distance is bounded in absolute value by $`d(x,a)`. Next move $`y` to $`b` with $`a` fixed. By symmetry and the same lemma, the new change is bounded by $`d(y,b)`.

Add the upper estimates for the changes and separately add their lower estimates. The intermediate term $`d(a,y)` cancels in each sum. The two resulting bounds combine into the desired absolute value estimate.

*Reading note.* For location error limits three and five metres, the reported distance is accurate to within eight metres. No independence assumption on the errors is needed.
-/

theorem twoSensorError (x y a b : X) :
    |dist x y - dist a b| ≤ dist x a + dist y b := by
  have h := abs_le.mp (distanceChange x a y)
  have k := abs_le.mp (distanceChange y b a)
  rw [dist_comm y a, dist_comm b a] at k
  apply abs_le.mpr
  constructor <;> linarith
end

/-!
## 2. Cauchy sequences and completeness

A numerical procedure produces approximations $`u_0,u_1,\ldots` to an unknown answer. Testing their distances to that answer may be impossible. Testing how far apart two late approximations can be makes sense before we even know whether an answer exists.

A sequence in a metric space converges to $`x` if for each $`\varepsilon>0` there is an index $`N` such that $`d(u_n,x)<\varepsilon` for all $`n\ge N`. In Lean the filter at infinity describes these tails of the natural numbers, and the neighbourhood filter at $`x` describes the convergence target.

The sequence is Cauchy if for each $`\varepsilon>0` some $`N` satisfies $`d(u_m,u_n)<\varepsilon` for every $`m,n\ge N`. A metric space is complete if all its Cauchy sequences converge in that space. The real line is complete. A closed subset contains all limits of convergent sequences of its points.

*Scope.* Sequences indexed by natural numbers. Completeness is stated when needed.
-/

/-!
### Lemma 2.1 — Uniqueness of a limit

A sequence $`(u_n)` in a metric space converges to both $`x` and $`y`. Prove $`x=y`.

*Proof.* Suppose $`x\ne y`. Then $`r=d(x,y)/2` is positive. Convergence to $`x` supplies an index $`m` beyond which every term lies in $`B(x,r)`. Convergence to $`y` gives a possibly different index $`n` for $`B(y,r)`.

At $`k=\max(m,n)` both conditions apply. Therefore

$$`d(x,y)\le d(u_k,x)+d(u_k,y)<2r=d(x,y).`

This strict inequality is impossible, so the proposed limits coincide.

*Reading note.* Taking the larger threshold is a general way to enforce two eventual conditions on a single term.
-/

section
open Filter Topology
variable {X : Type*} [MetricSpace X] {u : ℕ → X} {x y : X}

lemma oneLimit (hx : Tendsto u atTop (𝓝 x))
    (hy : Tendsto u atTop (𝓝 y)) : x = y := by
  by_contra h
  have p := dist_pos.mpr h
  obtain ⟨m,hm⟩ := Metric.tendsto_atTop.mp hx _ (half_pos p)
  obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp hy _ (half_pos p)
  linarith [hm (max m n) (le_max_left _ _),
    hn (max m n) (le_max_right _ _), dist_triangle_left x y (u (max m n))]

/-!
### Theorem 2.2 — Convergence controls the whole tail

Every sequence converging in a metric space is Cauchy.

*Proof.* Suppose $`u_n\to x` and choose a tolerance $`\varepsilon>0`. Use convergence with $`\varepsilon/2` to choose $`N` such that $`d(u_n,x)<\varepsilon/2` whenever $`n\ge N`. Fix any $`m,n\ge N`. The same threshold works for both indices.

$$`d(u_m,u_n)\le d(u_m,x)+d(x,u_n)<\varepsilon.`

The final step uses symmetry of distance and the two half tolerances. We have found the required threshold without assuming anything about the order of $`m` and $`n` relative to each other.

*Reading note.* The converse is precisely where completeness becomes important. An ambient limit could be missing from the space being studied.
-/

theorem limitTail (hx : Tendsto u atTop (𝓝 x)) : CauchySeq u := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hp
  obtain ⟨N,h⟩ := Metric.tendsto_atTop.mp hx _ (half_pos hp)
  refine ⟨N, fun m hm n hn => ?_⟩
  have k := h n hn
  rw [dist_comm] at k
  linarith [h m hm, dist_triangle (u m) x (u n)]

/-!
### Example 2.3 — Vanishing reciprocals

Show that the real sequence $`u_n=1/(n+1)`, starting at $`n=0`, is Cauchy.

*Solution.* Fix $`\varepsilon>0`. The natural numbers have no upper bound in the reals, so choose $`N>1/\varepsilon`. For every $`n\ge N` we have $`0<1/(n+1)<\varepsilon`. Its distance to zero therefore lies below $`\varepsilon`.

This proves $`u_n\to0`, a real limit fact already available in Lean. Applying the theorem that every convergent sequence is Cauchy gives the desired uniform comparison of late terms.

*Reading note.* The shift by one makes every denominator positive, even at the initial index. The Cauchy condition itself only depends on the tail.
-/

theorem reciprocalTail : CauchySeq (fun n : ℕ => 1 / ((n : ℝ) + 1)) :=
  limitTail tendsto_one_div_add_atTop_nhds_zero_nat

/-!
### Exercise 2.4 — Comparing against one late term

Suppose that for each $`\varepsilon>0` there is an $`N` with $`d(u_n,u_N)<\varepsilon` for all $`n\ge N`. Prove $`(u_n)` is Cauchy.

*Hint.* Choose the anchor term using half the desired accuracy.

*Solution.* Let $`\eta>0`. Use the given hypothesis with $`\varepsilon=\eta/2` and keep its index $`N` fixed. For any $`m,n\ge N`, the distances from $`u_m` and $`u_n` to the same $`u_N` are both less than $`\eta/2`.

The triangle inequality through $`u_N` bounds $`d(u_m,u_n)` by their sum, which is strictly below $`\eta`. This is the Cauchy condition. Lean packages the argument as an equivalent metric criterion.

*Reading note.* The anchor may depend on the requested tolerance. There is no requirement that it be a limit.
-/

theorem oneAnchor (h : ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n ≥ N, dist (u n) (u N) < ε) : CauchySeq u :=
  Metric.cauchySeq_iff'.mpr h

/-!
### Exercise 2.5 — A convergent subsequence suffices

Suppose $`(u_n)` is Cauchy and $`u_{k(j)}\to x` for strictly increasing $`k:\mathbb N\to\mathbb N`. Prove $`u_n\to x`.

*Hint.* Choose one sufficiently late subsequence term that simultaneously lies in the controlled tail and near $`x`.

*Solution.* Fix $`\varepsilon>0`. Beyond a threshold $`N` any two terms have distance below $`\varepsilon/2`. Since $`k` is strictly increasing on natural numbers, $`k(j)\ge j`. Choose $`j\ge N` large enough that $`d(u_{k(j)},x)<\varepsilon/2`.

For every $`n\ge N` we obtain

$$`d(u_n,x)\le d(u_n,u_{k(j)})+d(u_{k(j)},x)<\varepsilon.`

Thus the whole sequence has the same limit as the subsequence.

*Reading note.* No ambient completeness is required. The subsequence already supplies a point of the space to use as the target.
-/

theorem recoverLimit (hu : CauchySeq u) {k : ℕ → ℕ}
    (hk : StrictMono k) (hx : Tendsto (u ∘ k) atTop (𝓝 x)) :
    Tendsto u atTop (𝓝 x) :=
  tendsto_nhds_of_cauchySeq_of_subseq hu hk.tendsto_atTop hx

/-!
### Theorem 2.6 — Staying inside a closed constraint

Let $`S` be a closed subset of a complete metric space $`X`. If a Cauchy sequence $`(u_n)` in $`X` satisfies $`u_n\in S` for every $`n`, then it converges to a point of $`S`.

*Proof.* First forget the constraint and work in $`X`. Completeness gives some $`a\in X` with $`u_n\to a`. If $`a` were outside $`S`, the open complement of $`S` would contain some positive radius ball about $`a`.

Convergence would then place all sufficiently late terms in that ball, contrary to membership in $`S`. Thus $`a\in S`, and we have the desired limit together with its constraint.

*Reading note.* The argument only uses eventual membership in $`S`. Any finite collection of initial exceptions can be ignored.
-/

theorem closedTail [CompleteSpace X] (hu : CauchySeq u)
    {s : Set X} (hs : IsClosed s) (h : ∀ n, u n ∈ s) :
    ∃ x ∈ s, Tendsto u atTop (𝓝 x) := by
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hu
  exact ⟨a, hs.mem_of_tendsto ha (Eventually.of_forall h), ha⟩

/-!
### Workshop 2.7 — Geometrically shrinking updates

In a complete metric space suppose $`d(u_n,u_{n+1})\le Cq^n` for every $`n` with real $`q<1`. Prove that the sequence has a unique limit.

*Hint.* Bound the distance between distant terms by adding all the intervening updates.

*Solution.* At $`n=0` the bound forces $`C\ge0`. If $`C=0`, consecutive distances vanish and the sequence is constant. Otherwise $`n=1` forces $`q\ge0`. For $`m>n`, repeated triangle inequalities give

$$`d(u_n,u_m)\le C\sum_{j=n}^{m-1}q^j\le \frac{Cq^n}{1-q}.`

The last expression tends to zero independently of $`m`. Symmetry covers $`m<n` and equal indices give zero distance. Hence the sequence is Cauchy. Completeness supplies its limit and the uniqueness lemma excludes a second one.

*Reading note.* A bound on the sum controls accumulated error. Individual steps tending to zero alone would give no such control.
-/

theorem geometricUpdates [CompleteSpace X] (C q : ℝ) (hq : q < 1)
    (h : ∀ n, dist (u n) (u (n+1)) ≤ C * q ^ n) :
    ∃! a, Tendsto u atTop (𝓝 a) := by
  have hu := cauchySeq_of_le_geometric q C hq h
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hu
  exact ⟨a,ha,fun b hb => oneLimit hb ha⟩
end

/-!
## 3. Contractions and fixed points

To solve $`x=x/2+1`, begin with zero and replace the current value by the right side. The first approximations are $`1`, $`3/2`, and $`7/4`. Each step halves the previous step. The same procedure can solve equations even when we cannot isolate the unknown by algebra.

A self-map $`T:X\to X` on a metric space is a contraction with factor $`q` if $`0\le q<1` and $`d(Tx,Ty)\le qd(x,y)` for all $`x,y`. A fixed point is a point $`p` with $`Tp=p`. We write $`T^0x=x` and $`T^{n+1}x=T(T^nx)`. These powers mean repeated application.

In Lean the factor is a nonnegative real number. The contraction hypothesis supplies both its strict upper bound and the distance estimate. We separate existence from uniqueness so we can identify the exact role of completeness.

*Scope.* Contractions on metric spaces. The existence theorem requires completeness.
-/

/-!
### Lemma 3.1 — Repeated shrinkage

For a contraction $`T` of factor $`q`, points $`x,y`, and every natural number $`n`, prove

$$`d(T^nx,T^ny)\le q^n d(x,y).`

*Proof.* At $`n=0` both sides equal $`d(x,y)`. Suppose the estimate holds at index $`n`. Apply the contraction inequality to the pair $`T^nx,T^ny`. This gives

$$`d(T^{n+1}x,T^{n+1}y)\le q\,d(T^nx,T^ny).`

Since $`q` is nonnegative, the induction hypothesis bounds the last expression by $`q q^n d(x,y)=q^{n+1}d(x,y)`. This proves the next step.

*Reading note.* Choosing $`y=Tx` turns this comparison of two starting points into an estimate of successive steps of a single iteration.
-/

section
open Filter Topology
variable {X : Type*} [MetricSpace X] {T : X → X} {q : NNReal}

lemma iteratedShrink (h : ContractingWith q T) (x y : X) (n : ℕ) :
    dist (T^[n] x) (T^[n] y) ≤ (q : ℝ) ^ n * dist x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine (h.dist_le_mul _ _).trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih q.property

/-!
### Theorem 3.2 — The residual bounds the error

Suppose $`Tp=p` for a contraction of factor $`q`. For any $`x` prove

$$`d(x,p)\le\frac{d(x,Tx)}{1-q}.`

*Proof.* Insert the computed point $`Tx` between the approximation and the solution. Since $`Tp=p`, the second leg can be estimated by contraction.

$$`d(x,p)\le d(x,Tx)+d(Tx,Tp)\le d(x,Tx)+qd(x,p).`

Subtract $`qd(x,p)` from both sides. The coefficient $`1-q` left on the unknown error is positive, so dividing preserves the inequality. Lean uses the metric residual estimate for a fixed point.

*Reading note.* The numerator can be measured by one extra evaluation of $`T`. When $`q` is close to one, a small residual may still allow significant error.
-/

theorem fixedResidual (h : ContractingWith q T)
    (x p : X) (hp : T p = p) :
    dist x p ≤ dist x (T x) / (1 - (q : ℝ)) :=
  h.dist_le_of_fixedPoint x hp

/-!
### Exercise 3.3 — Uniqueness before existence

A contraction $`T` has two fixed points $`x` and $`y`. Prove $`x=y` without assuming the space is complete.

*Hint.* Regard $`x` as an approximation to $`y`. How large is its residual?

*Solution.* Apply the residual estimate with target $`y` and trial point $`x`. The numerator is $`d(x,Tx)=d(x,x)=0`. Hence $`d(x,y)\le0`.

Nonnegativity of distance now forces $`d(x,y)=0`, which implies equality of the two points in a metric space. Every step involved points already known to belong to the space.

*Reading note.* Completeness will enter when we have to construct a point from an infinite sequence. It is unnecessary for comparing existing solutions.
-/

theorem fixedAgreement (h : ContractingWith q T)
    (x y : X) (hx : T x = x) (hy : T y = y) : x = y := by
  have k := fixedResidual h x y hy
  rw [hx, dist_self, zero_div] at k
  exact dist_eq_zero.mp (le_antisymm k dist_nonneg)

/-!
### Theorem 3.4 — The contraction principle

Let $`X` be complete and $`T:X\to X` a contraction. For every $`x\in X`, the iterates $`T^nx` converge to a fixed point $`p` of $`T`, and every fixed point equals $`p`.

*Proof.* Write $`u_n=T^nx`. Repeated shrinkage with starting points $`x,Tx` gives $`d(u_n,u_{n+1})\le q^nd(x,Tx)`. The geometric update theorem makes $`(u_n)` Cauchy, so there is a limit $`p` in $`X`.

Now $`d(Tu_n,Tp)\le qd(u_n,p)` tends to zero. But $`Tu_n=u_{n+1}` also converges to $`p`, since removing the first term does not affect a limit. Uniqueness of limits gives $`Tp=p`. Uniqueness of fixed points finishes the proof.

*Reading note.* Lean uses the contraction principle from the library. The starting value supplies the required evidence that $`X` is nonempty.
-/

theorem picardLimit [CompleteSpace X] (h : ContractingWith q T) (x : X) :
    ∃ p, T p = p ∧ Tendsto (fun n => T^[n] x) atTop (𝓝 p) ∧
    ∀ y, T y = y → y = p := by
  letI : Nonempty X := ⟨x⟩
  exact ⟨h.fixedPoint T, h.fixedPoint_isFixedPt,
    h.tendsto_iterate_fixedPoint x, fun _ hy => h.fixedPoint_unique hy⟩

/-!
### Example 3.5 — An affine iteration

For $`T(x)=x/2+1` on $`\mathbb R`, prove $`T^nx\to2` for every real starting value $`x`.

*Solution.* Adding one to both outputs leaves their distance unchanged. Factoring out the positive divisor gives

$$`|T(a)-T(b)|=|a/2-b/2|=\tfrac12|a-b|.`

Hence $`T` is a contraction with factor $`1/2`. The real line is complete, so its iterates converge to the unique fixed point. Direct substitution gives $`T(2)=2/2+1=2`. Uniqueness identifies the limit with two for every initial value.

*Reading note.* The calculation checks the fixed point and convergence separately. Merely solving the equation for a possible limit would leave convergence unproved.
-/

def halfShift (x : ℝ) := x / 2 + 1

theorem halfShiftLimit (x : ℝ) :
    Tendsto (fun n => halfShift^[n] x) atTop (𝓝 2) := by
  have h : ContractingWith (1/2) halfShift := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    unfold halfShift
    rw [dist_add_right, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div]
    norm_num
    linarith
  obtain ⟨p,_,hp,hu⟩ := picardLimit h x
  rwa [hu 2 (by norm_num [halfShift])]

/-!
### Exercise 3.6 — Stability under perturbations

Suppose $`T` is a contraction with factor $`q` and $`Tp=p`. Another map $`S` satisfies $`Sr=r` and $`d(Sr,Tr)\le\delta`. Prove $`d(r,p)\le\delta/(1-q)`.

*Hint.* Apply the residual estimate to $`T` at the fixed point of $`S`.

*Solution.* The fixed point identity for $`S` changes the known discrepancy into $`d(r,Tr)\le\delta`. Applying the residual bound for $`T` gives

$$`d(r,p)\le\frac{d(r,Tr)}{1-q}\le\frac{\delta}{1-q}.`

The last comparison uses positivity of $`1-q`. The argument uses information about $`S` only at $`r`, so it needs neither a contraction estimate nor a uniqueness result for $`S`.

*Reading note.* If a uniform error estimate holds at every point, it automatically applies at the possibly unknown $`r`.
-/

theorem perturbedFixed (h : ContractingWith q T) (S : X → X)
    (p r : X) (hp : T p = p) (hr : S r = r)
    (δ : ℝ) (he : dist (S r) (T r) ≤ δ) :
    dist r p ≤ δ / (1 - (q : ℝ)) := by
  rw [hr] at he
  exact (fixedResidual h r p hp).trans
    (div_le_div_of_nonneg_right he h.one_sub_K_pos.le)

/-!
### Workshop 3.7 — Certifying a stopping rule

A computation uses a contraction of factor $`1/2` with known existence of a fixed point $`p`. Prove that $`d(x,Tx)\le\varepsilon/2` certifies $`d(x,p)\le\varepsilon`.

*Hint.* Simplify the denominator of the residual estimate before comparing it with the requested accuracy.

*Solution.* At the current approximation $`x`, compute $`Tx` once. The residual $`d(x,Tx)` bounds the true error after division by $`1-1/2`. We obtain

$$`d(x,p)\le2d(x,Tx)\le2(\varepsilon/2)=\varepsilon.`

The first inequality uses the contraction factor and the existence of $`p`. The second is exactly the stopping condition. Thus the current approximation is already accurate enough whenever the test passes.

*Reading note.* For a tolerance of $`10^{-4}` one may stop when the step is at most $`5\cdot10^{-5}`. Numerical roundoff would need its own allowance.
-/

theorem stopAtHalf (h : ContractingWith (1/2) T)
    (x p : X) (hp : T p = p) (ε : ℝ)
    (hstep : dist x (T x) ≤ ε / 2) : dist x p ≤ ε := by
  have k := fixedResidual h x p hp
  norm_num at k
  linarith
end

/-!
## 4. Normed spaces

In a metric space we can compare two points. In a vector space we can also combine them. A norm links these operations and lets us predict the effect of translating a configuration, rescaling a signal or averaging two measurements.

A norm on a real vector space $`E` assigns each $`x` a number $`\|x\|\ge0` that vanishes exactly at zero. It satisfies $`\|ax\|=|a|\|x\|` and $`\|x+y\|\le\|x\|+\|y\|`. The induced metric is $`d(x,y)=\|x-y\|`. A normed space complete for this metric is called a Banach space.

A closed ball of radius $`r` about zero is the set $`\{x:\|x\|\le r\}`. The geometry of that ball depends on the chosen norm. We will examine a square ball and then prove that every norm ball about zero contains all line segments between its points.

*Scope.* Real normed spaces. No completeness or finite dimension is assumed.
-/

/-!
### Lemma 4.1 — Translation leaves distance unchanged

For $`x,y,z` in a normed space, prove $`d(x+z,y+z)=\|x-y\|`.

*Proof.* The induced metric measures the norm of the difference of its two arguments. Here the difference is

$$`(x+z)-(y+z)=x+z-y-z=x-y.`

We used commutativity of vector addition to cancel the two copies of the translation vector. Taking norms gives the required identity. Since $`\|x-y\|` equals $`d(x,y)`, a common translation preserves every pairwise distance.

*Reading note.* The identity lets us study distances by moving one point to zero. It also explains why the centre of a ball can often be removed from a calculation.
-/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
lemma normMetricShift (x y z : E) :
    dist (x + z) (y + z) = ‖x - y‖ := by
  rw [dist_add_right, dist_eq_norm]

/-!
### Theorem 4.2 — Rescaling distances

For a real scalar $`a` and vectors $`x,y`, show that $`d(ax,ay)=|a|d(x,y)`.

*Proof.* Express the left side in terms of the norm and factor out the scalar using distributivity. Absolute homogeneity then gives

$$`d(ax,ay)=\|ax-ay\|=\|a(x-y)\|=|a|\|x-y\|.`

The remaining norm is $`d(x,y)`. This reasoning includes $`a=0`, when both points become zero and both sides vanish. Negative scalars give the same distance multiplier as their positive opposites.

*Reading note.* For $`|a|<1` this operation is a contraction. The zero vector is its fixed point, regardless of completeness.
-/

theorem normMetricScale (a : ℝ) (x y : E) :
    dist (a • x) (a • y) = |a| * dist x y := by
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, dist_eq_norm]

/-!
### Example 4.3 — A square unit ball

Give $`\mathbb R^2` the maximum norm $`\|(x,y)\|=\max(|x|,|y|)`. Show that its closed unit ball about zero is precisely the square $`[-1,1]^2`.

*Solution.* Membership in this ball means distance at most one from zero. Subtracting zero leaves the original vector. Thus membership is equivalent to

$$`\max(|x|,|y|)\le1.`

A maximum is bounded above by one if and only if both arguments are bounded above by one. These two inequalities say exactly that each coordinate belongs to $`[-1,1]`. Lean equips a product of two normed spaces with this maximum norm.

*Reading note.* The corners $`(1,1)` and $`(-1,1)` and their midpoint $`(0,1)` all have norm one. The unit sphere can contain a whole segment.
-/

theorem squareBall (x y : ℝ) :
    (x,y) ∈ Metric.closedBall (0 : ℝ × ℝ) 1 ↔ |x| ≤ 1 ∧ |y| ≤ 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero,
    Prod.norm_def, max_le_iff]
  simp [Real.norm_eq_abs]

/-!
### Exercise 4.4 — Perturbing a vector

Prove that adding an error vector $`e` changes the norm of $`x` by at most $`\|e\|` in absolute value.

*Hint.* Compare $`x+e` and $`x` as distances from the origin.

*Solution.* The triangle inequality gives $`\|x+e\|-\|x\|\le\|e\|`. In the reverse direction, write $`x=(x+e)+(-e)` and use $`\|-e\|=\|e\|`. This yields $`\|x\|-\|x+e\|\le\|e\|`.

Combining both inequalities gives

$$`\big|\|x+e\|-\|x\|\big|\le\|e\|.`

Equivalently, the reverse triangle inequality applied directly to $`x+e` and $`x` leaves the norm of their difference on the right.

*Reading note.* The vector $`e` may point in any direction. The estimate needs only its size.
-/

omit [NormedSpace ℝ E] in
theorem normPerturbation (x e : E) :
    |‖x + e‖ - ‖x‖| ≤ ‖e‖ := by
  simpa using abs_norm_sub_norm_le (x + e) x

/-!
### Exercise 4.5 — Extracting a unit direction

Given a nonzero vector $`x`, prove that $`\|x\|^{-1}x` has norm one.

*Hint.* Show the normalizing scalar is positive before removing its absolute value.

*Solution.* Since $`x\ne0`, definiteness of the norm implies $`\|x\|>0`. Thus the real reciprocal of $`\|x\|` is positive. Homogeneity gives

$$`\big\|\|x\|^{-1}x\big\|=\big|\|x\|^{-1}\big|\|x\|=\|x\|^{-1}\|x\|=1.`

The final cancellation uses exactly the fact that $`\|x\|` is nonzero. We have produced a unit vector on the positive ray through $`x`.

*Reading note.* The zero vector has no unit direction. Multiplying it by any scalar always returns zero.
-/

theorem unitDirection (x : E) (hx : x ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
    (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-!
### Theorem 4.6 — Norm of a mixture

For $`x,y\in E` and $`0\le a\le1`, establish

$$`\|ax+(1-a)y\|\le a\|x\|+(1-a)\|y\|.`

*Proof.* Apply the triangle inequality to the two scaled vectors $`ax` and $`(1-a)y`. The resulting upper bound is $`\|ax\|+\|(1-a)y\|`. By homogeneity this equals

$$`|a|\|x\|+|1-a|\|y\|.`

The lower bound on $`a` makes the first coefficient nonnegative. The upper bound on $`a` does the same for $`1-a`. We may therefore remove both absolute values to obtain the desired estimate.

*Reading note.* The expression $`ax+(1-a)y` is called a convex combination. As $`a` runs from zero to one it traces the segment from $`y` to $`x`.
-/

theorem normMixture (x y : E) (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) :
    ‖a • x + (1 - a) • y‖ ≤ a * ‖x‖ + (1 - a) * ‖y‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ha, abs_of_nonneg (sub_nonneg.mpr hb)]

/-!
### Workshop 4.7 — Keeping mixtures inside a ball

A system permits inputs with norm at most $`r`. If $`\|x\|,\|y\|\le r` and $`0\le a\le1`, prove that the blended input $`ax+(1-a)y` is permitted.

*Hint.* Multiply the two known bounds by their respective weights before adding.

*Solution.* The norm of the blend is bounded by the corresponding mixture of the two norms. Because both coefficients are nonnegative, replacing each norm by $`r` preserves the inequality. Therefore

$$`\|ax+(1-a)y\|\le a\|x\|+(1-a)\|y\|\le ar+(1-a)r=r.`

This proves the requirement for every mixing parameter. In geometric terms the closed ball about zero is convex, meaning that the whole segment between any two of its points stays inside.

*Reading note.* At $`a=1/2` the result certifies the midpoint. Values outside $`[0,1]` extrapolate beyond a segment and can exceed the prescribed radius.
-/

theorem safeBlend (x y : E) (a r : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖a • x + (1 - a) • y‖ ≤ r := by
  refine (normMixture x y a ha hb).trans ?_
  have h := mul_le_mul_of_nonneg_left hx ha
  have k := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hb)
  linarith
end

/-!
## 5. The operator norm

An instrument acts linearly on its input. Testing it on one signal reveals how much it amplifies that signal. A guarantee valid for every input needs a single bound on the amplification ratio, including signals with very small magnitude.

Let $`E,F` be real normed spaces. A linear map $`T:E\to F` preserves addition and scalar multiplication. It is bounded when some $`C\ge0` satisfies $`\|Tx\|\le C\|x\|` for all $`x`. Its operator norm $`\|T\|` is the infimum of all such nonnegative bounds. A map is continuous at $`x` if for each $`\varepsilon>0` some $`\delta>0` forces $`d(Tx,Ty)<\varepsilon` whenever $`d(x,y)<\delta`.

Lean distinguishes linear maps from linear maps equipped with continuity. We first explain how a bound supplies continuity and then use the operator norm to control the effects of composition and measurement errors.

*Scope.* Bounded real linear maps. Neither input nor output space must be complete.
-/

/-!
### Theorem 5.1 — A bound gives continuity

Let $`T:E\to F` be linear. If a real $`C` satisfies $`\|Tx\|\le C\|x\|` for every $`x`, prove $`T` is continuous.

*Proof.* Put $`M=\max(C,0)+1`. Then $`M>0` and $`M\ge C`. Apply the assumed inequality to the difference $`x-y`. Linearity gives

$$`\|Tx-Ty\|=\|T(x-y)\|\le M\|x-y\|.`

For $`\varepsilon>0` take $`\delta=\varepsilon/M`. Whenever $`\|x-y\|<\delta`, the displayed estimate makes $`\|Tx-Ty\|<\varepsilon`. Thus $`T` is continuous at every point.

*Reading note.* Lean packages a bounded linear map into a continuous linear map using the chosen bound. Choosing $`M` strictly positive in the argument also handles the zero map.
-/

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem boundedLinearContinuous (T : E →ₗ[ℝ] F) (C : ℝ)
    (h : ∀ x, ‖T x‖ ≤ C * ‖x‖) : Continuous T :=
  (T.mkContinuous C h).continuous

/-!
### Theorem 5.2 — The least possible bound

For a continuous linear map $`T:E\to F` and $`C\ge0`, prove that $`\|T\|\le C` if and only if $`\|Tx\|\le C\|x\|` for every $`x`.

*Proof.* First recall why the admissible bounds form a nonempty set. Continuity at zero gives $`\delta>0` such that $`\|Tu\|<1` for $`\|u\|<\delta`. Taking $`u=\delta x/(2\|x\|)` for $`x\ne0` gives the bound $`2/\delta`. Zero is automatic.

For $`x\ne0` the ratio $`\|Tx\|/\|x\|` is a lower bound for all admissible constants, hence at most their infimum $`\|T\|`. Multiplying back gives $`\|Tx\|\le\|T\|\|x\|`. If $`\|T\|\le C` the required estimate follows.

Conversely any nonnegative $`C` satisfying that estimate belongs to the defining set, so its infimum is at most $`C`.

*Reading note.* The restriction $`C\ge0` includes the case where the domain consists of zero alone.
-/

theorem operatorCriterion (T : E →L[ℝ] F) (C : ℝ) (hc : 0 ≤ C) :
    ‖T‖ ≤ C ↔ ∀ x, ‖T x‖ ≤ C * ‖x‖ :=
  ⟨fun h x => (T.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg x)), T.opNorm_le_bound hc⟩

/-!
### Exercise 5.3 — Comparing outputs

Prove that a continuous linear operator $`T` satisfies $`d(Tx,Ty)\le\|T\|d(x,y)` for all $`x,y`.

*Hint.* Apply the operator bound at a single carefully chosen vector.

*Solution.* Write the output distance as the norm of the difference. Since $`T` is linear, $`Tx-Ty=T(x-y)`. The defining bound for the operator norm therefore gives

$$`d(Tx,Ty)=\|T(x-y)\|\le\|T\|\|x-y\|=\|T\|d(x,y).`

This estimate is uniform over the domain. The same factor works no matter where the pair of inputs lies.

*Reading note.* For a self-map with operator norm below one the estimate is the contraction inequality. The zero vector is then its unique fixed point.
-/

theorem operatorDistance (T : E →L[ℝ] F) (x y : E) :
    dist (T x) (T y) ≤ ‖T‖ * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact T.le_opNorm _

/-!
### Example 5.4 — Multiplication by three

Let $`T:\mathbb R\to\mathbb R` be $`T(x)=3x`. Compute its operator norm.

*Solution.* For all real $`x` we have $`|3x|=3|x|`. Thus three is an admissible bound and $`\|T\|\le3`. To show sharpness evaluate at the input one. The operator bound gives

$$`3=|T(1)|\le\|T\|\cdot|1|=\|T\|.`

These comparisons in opposite directions give $`\|T\|=3`. The code represents this map by scaling the identity operator.

*Reading note.* The upper bound must hold on every input. A single input suffices to rule out any smaller proposed bound when the estimate is attained there.
-/

theorem tripleNorm :
    ‖(3 : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ = 3 := by
  let T := (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  apply le_antisymm
  · apply (operatorCriterion T 3 (by norm_num)).mpr
    intro x
    norm_num [T, norm_smul]
  · have h := T.le_opNorm 1
    norm_num [T] at h
    exact h

/-!
### Theorem 5.5 — Cascading two operators

For continuous linear maps $`T:E\to F` and $`S:F\to G`, prove $`\|S\circ T\|\le\|S\|\|T\|`.

*Proof.* Choose an arbitrary $`x\in E`. First use the estimate for $`S` at the intermediate output $`Tx`. Then apply the estimate for $`T` at $`x`.

$$`\|S(Tx)\|\le\|S\|\|Tx\|\le\|S\|\|T\|\|x\|.`

The second comparison preserves order because $`\|S\|\ge0`. The product of the two norms is nonnegative, so it is an admissible bound on the composite. The least possible bound is therefore at most this product.

*Reading note.* Equality can fail if $`T` sends its outputs into directions on which $`S` has little effect.
-/

theorem operatorProduct (S : F →L[ℝ] G) (T : E →L[ℝ] F) :
    ‖S.comp T‖ ≤ ‖S‖ * ‖T‖ := by
  apply (operatorCriterion _ _ (mul_nonneg (norm_nonneg S)
    (norm_nonneg T))).mpr
  intro x
  rw [mul_assoc]
  exact (S.le_opNorm (T x)).trans
    (mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg S))

/-!
### Exercise 5.6 — A unit probe

Given a continuous linear map $`T:E\to F` and a vector $`x` with $`\|x\|=1`, prove $`\|Tx\|\le\|T\|`.

*Hint.* Use the bound defining the operator norm and simplify the input factor.

*Solution.* Apply $`\|Tz\|\le\|T\|\|z\|` at $`z=x`. The assumption on $`x` turns the right side into $`\|T\|\cdot1=\|T\|`. Thus the observed magnitude $`\|Tx\|` is a certified lower bound on the operator norm.

When searching for such a bound, any nonzero vector can be made into a unit probe by dividing it by its norm. This explains the role of normalization in estimates of amplification.

*Reading note.* A small response to one probe says little about the largest possible response on other inputs.
-/

theorem testVector (T : E →L[ℝ] F) (x : E) (hx : ‖x‖ = 1) :
    ‖T x‖ ≤ ‖T‖ := by
  simpa only [hx, mul_one] using T.le_opNorm x

/-!
### Workshop 5.7 — Two sources of error

A model uses operator $`T` at input $`y` while the actual system uses $`S` at $`x`. For continuous linear maps $`S,T:E\to F` prove

$$`\|Sx-Ty\|\le\|S\|\|x-y\|+\|S-T\|\|y\|.`

*Hint.* Insert $`Sy` as an intermediate output. Separate the input change from the operator change.

*Solution.* Write $`Sx-Ty=(Sx-Sy)+(Sy-Ty)`. The triangle inequality bounds its norm by the sum of the two norms. The first is $`\|S(x-y)\|`, which is at most $`\|S\|\|x-y\|` by the operator bound.

The second is $`\|(S-T)y\|`, bounded by $`\|S-T\|\|y\|`. Adding proves the estimate.

*Reading note.* The input magnitude in the second term matters. An error in the operator has a larger possible effect on larger inputs.
-/

theorem twoSourceError (S T : E →L[ℝ] F) (x y : E) :
    ‖S x - T y‖ ≤ ‖S‖ * ‖x - y‖ + ‖S - T‖ * ‖y‖ := by
  have h := S.le_opNorm (x - y)
  rw [map_sub] at h
  have k := (S - T).le_opNorm y
  calc
    _ = ‖(S x - S y) + (S y - T y)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h k)
end

/-!
## 6. Extending functionals

Suppose a measuring rule is defined only on a subspace of allowed test signals. Can it be extended to every signal without increasing the largest possible amplification? To see what is at stake, begin with a single direction and try to measure its full length by one linear reading.

Let $`E` be a real normed space. A continuous linear functional is a continuous linear map $`f:E\to\mathbb R`. Its norm is the operator norm. The set of these functionals, equipped with pointwise linear operations and this norm, is the continuous dual $`E^*`. A subspace $`M` is closed under addition and scalar multiplication and contains zero. We give it the norm inherited from $`E`.

A functional of norm one is norming for $`x` if $`f(x)=\|x\|`. We will use the Hahn–Banach extension theorem to find such functionals and to describe a norm entirely through scalar readings.

*Scope.* Real Hahn–Banach. No closedness of the subspace or completeness is needed.
-/

/-!
### Lemma 6.1 — A calibrated reading

Let $`f:E\to\mathbb R` be a continuous linear functional with $`\|f\|\le1`. Prove $`|f(x)|\le\|x\|` for every $`x`.

*Proof.* Use the operator norm criterion with the nonnegative constant one. Since $`\|f\|\le1`, we obtain $`\|f(x)\|\le1\cdot\|x\|`. On the real line the norm is the absolute value, so this is precisely

$$`|f(x)|\le\|x\|.`

This applies equally to negative and positive readings. For a fixed $`x`, the entire unit ball of the dual therefore gives readings inside the interval $`[-\|x\|,\|x\|]`.

*Reading note.* We next ask whether a functional can attain the upper endpoint of this interval for a prescribed nonzero vector.
-/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma functionalReading (f : E →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (x : E) :
    |f x| ≤ ‖x‖ := by
  have h := (operatorCriterion f 1 zero_le_one).mp hf x
  simpa only [Real.norm_eq_abs, one_mul] using h

/-!
### Theorem 6.2 — Extension with unchanged norm

For a subspace $`M\subseteq E` and $`f\in M^*` there exists $`g\in E^*` with $`g|_M=f` and $`\|g\|=\|f\|`.

*Proof.* Put $`p(x)=\|f\|\|x\|`. The operator bound gives $`|f|\le p` on $`M`. For a partial extension $`h` on $`D` with $`|h|\le p` and $`v\notin D`, seek a value $`c` satisfying for all $`u,w\in D`

$$`h(u)-p(u-v)\le c\le p(w+v)-h(w).`

Each lower bound is at most every upper bound since $`h(u+w)\le p(u+w)\le p(u-v)+p(w+v)`. Take the supremum of the lower bounds. Use $`u=-z/t` if $`t<0` and $`w=z/t` if $`t>0`. Rescaling yields $`h(z)+tc\le p(z+tv)`. Negating both inputs gives the opposite bound. Thus $`z+tv\mapsto h(z)+tc` extends the rule.

A chain of compatible extensions has its union as an upper bound. Zorn's lemma gives a maximal extension, necessarily defined on all $`E`. Domination gives $`\|g\|\le\|f\|` and restriction gives the reverse inequality. Lean invokes this library theorem.
-/

theorem extendReading (M : Submodule ℝ E) (f : M →L[ℝ] ℝ) :
    ∃ g : E →L[ℝ] ℝ, (∀ x : M, g x = f x) ∧ ‖g‖ = ‖f‖ :=
  Real.exists_extension_norm_eq M f

/-!
### Theorem 6.3 — A functional attaining the norm

For each nonzero $`x\in E` there is $`f\in E^*` with $`\|f\|=1` and $`f(x)=\|x\|`.

*Proof.* Start on the line $`M=\{tx:t\in\mathbb R\}`. As $`x\ne0`, its coefficient $`t` is unique. Define $`h(tx)=t\|x\|`. This rule is linear and

$$`|h(tx)|=|t|\|x\|=\|tx\|.`

Therefore $`\|h\|\le1`. Evaluation at $`x` forces $`\|h\|\ge1` because $`\|x\|>0`. By Hahn–Banach, $`h` extends with its norm unchanged. The extension $`f` retains the prescribed value at $`x`.

*Reading note.* The functional can depend on the vector. One linear rule cannot equal the norm on both $`x` and $`-x` when $`x` is nonzero.
-/

theorem normingReading (x : E) (hx : x ≠ 0) :
    ∃ f : E →L[ℝ] ℝ, ‖f‖ = 1 ∧ f x = ‖x‖ := by
  simpa using exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)

/-!
### Example 6.4 — Norming a negative number

For $`x<0` on the real line, show that $`f(t)=-t` has norm one and satisfies $`f(x)=|x|`.

*Solution.* Absolute value is unchanged by negation. Hence $`|f(t)|=|t|` for every $`t` and one is an admissible bound. Evaluating at the unit input one gives $`|f(1)|=1`, so the operator norm cannot be smaller.

We now use the sign of the prescribed point. Since $`x<0`, we have $`|x|=-x=f(x)`, as required.

*Reading note.* The identity functional also has norm one. At negative inputs it attains the lower endpoint of the allowed interval, while its negative attains the upper endpoint.
-/

theorem normingReal (x : ℝ) (hx : x < 0) :
    let f := -(ContinuousLinearMap.id ℝ ℝ)
    ‖f‖ = 1 ∧ f x = ‖x‖ := by
  let f := -(ContinuousLinearMap.id ℝ ℝ)
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · apply (operatorCriterion f 1 zero_le_one).mpr
    intro t
    simp [f]
  · have h := testVector f 1 norm_one
    simpa [f] using h
  · simp [Real.norm_eq_abs, abs_of_neg hx]

/-!
### Exercise 6.5 — Separating two vectors

Given distinct $`x,y\in E`, prove that some $`f\in E^*` satisfies $`\|f\|=1` and $`f(y)<f(x)`.

*Hint.* Apply the norming theorem to one vector constructed from the two given vectors.

*Solution.* Since $`x\ne y`, their difference $`x-y` is nonzero. Choose a norming functional for this difference. Its norm is one and

$$`f(x)-f(y)=f(x-y)=\|x-y\|>0.`

The first equality is linearity, the second is the prescribed value, and positivity follows from definiteness. The strict comparison is exactly $`f(y)<f(x)`.

*Reading note.* In particular, if every continuous linear functional takes equal values at two points, the points must coincide.
-/

theorem separateVectors (x y : E) (h : x ≠ y) :
    ∃ f : E →L[ℝ] ℝ, ‖f‖ = 1 ∧ f y < f x := by
  obtain ⟨f,hf,k⟩ := normingReading (x-y) (sub_ne_zero.mpr h)
  rw [map_sub] at k
  exact ⟨f,hf,sub_pos.mp (k.symm ▸ norm_pos_iff.mpr (sub_ne_zero.mpr h))⟩

/-!
### Exercise 6.6 — Recovering a ball from scalar tests

For $`r\ge0`, show $`\|x\|\le r` exactly when $`|f(x)|\le r` for every $`f\in E^*` with $`\|f\|\le1`.

*Hint.* Separate the case $`x=0`. Otherwise choose the test functional after seeing $`x`.

*Solution.* If $`\|x\|\le r`, the calibrated reading lemma gives $`|f(x)|\le\|x\|\le r` for every allowed functional.

Conversely, suppose all scalar tests pass. For $`x=0` the required inequality follows from $`r\ge0`. For $`x\ne0` choose a norming functional $`f`. Its norm equals one, so it is an admissible test. Hence

$$`\|x\|=\big|\|x\|\big|=|f(x)|\le r.`

*Reading note.* The universal quantifier is essential. Any one reading may miss a component lying in its kernel.
-/

theorem recoverNorm (x : E) (r : ℝ) (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ ∀ f : E →L[ℝ] ℝ, ‖f‖ ≤ 1 → |f x| ≤ r := by
  constructor
  · exact fun h f hf => (functionalReading f hf x).trans h
  · intro h
    by_cases hx : x = 0
    · simpa [hx] using hr
    obtain ⟨f,hf,k⟩ := normingReading x hx
    simpa only [k, abs_of_nonneg (norm_nonneg x)] using h f hf.le

/-!
### Workshop 6.7 — A linear lower estimate

Given $`x\ne0` and a perturbation $`y`, find a functional $`f` with $`\|f\|=1`, $`f(x)=\|x\|` and

$$`\|x+y\|\ge\|x\|+f(y).`

*Hint.* Choose the functional at the original vector. Evaluate it at the perturbed vector.

*Solution.* Select a norming functional for $`x`. The calibrated reading bound implies $`f(x+y)\le|f(x+y)|\le\|x+y\|`. Expanding by linearity gives

$$`\|x\|+f(y)=f(x)+f(y)=f(x+y)\le\|x+y\|.`

This single functional works for every perturbation $`y`, since its choice depended only on $`x`. At $`y=0` the estimate is an equality.

*Reading note.* At a unit vector $`x` the level set $`f=1` touches the closed unit ball. The entire ball lies in the half-space $`f\le1`.
-/

theorem supportEstimate (x y : E) (hx : x ≠ 0) :
    ∃ f : E →L[ℝ] ℝ, ‖f‖ = 1 ∧ f x = ‖x‖ ∧
      ‖x‖ + f y ≤ ‖x + y‖ := by
  obtain ⟨f,hf,k⟩ := normingReading x hx
  refine ⟨f,hf,k,?_⟩
  have h := (le_abs_self _).trans (functionalReading f hf.le (x+y))
  rwa [map_add, k] at h
end

/-!
## 7. Baire and uniform boundedness

A sequence of measuring devices produces a bounded string of readings on every fixed input. Could their gains still grow without limit if the worst input changes with the device? The answer for linear devices on a Banach space rests on finding a whole ball of inputs on which every reading obeys one bound.

Let $`E` be a real normed space, complete where specified, and $`F` another real normed space. A Banach space is a complete normed space. For each index $`i` in an arbitrary set $`I`, let $`T_i:E\to F` be continuous and linear. Its operator norm is the least nonnegative $`C` such that $`\|T_i x\|\le C\|x\|` for all $`x`. Pointwise boundedness allows a bound depending on $`x` for the values $`\|T_i x\|`. Uniform boundedness asks for one bound on all operator norms.

Write $`B(a,r)=\{z:\|z-a\|<r\}`. A set has nonempty interior when it contains such a ball with $`r>0`.

*Scope.* Real normed spaces. Completeness is needed on the input side.
-/

/-!
### Theorem 7.1 — A closed cover contains a ball

If a Banach space $`E` is covered by closed sets $`S_0,S_1,\ldots`, some $`S_n` contains $`B(a,r)` with $`r>0`.

*Proof.* Suppose every $`S_n` has empty interior. Every nonempty open ball then contains a point outside $`S_n`. Because its complement is open we can fit a smaller closed ball of positive radius around this point, entirely inside the original ball and disjoint from $`S_n`.

Start inside $`B(0,1)` and repeat in the interior of the previous closed ball. Require the radius at step $`n` to be at most $`2^{-n}`. The centers form a Cauchy sequence since all subsequent centers lie in the same shrinking ball. By completeness they converge. Each closed ball contains the limit, which therefore avoids every $`S_n`, contradicting the cover.

*Reading note.* Lean uses the closed-cover form of Baire's theorem and extracts a metric ball from the interior point.
-/

section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
theorem closedCoverBall [CompleteSpace E] (S : ℕ → Set E)
    (hc : ∀ n, IsClosed (S n)) (hu : ⋃ n, S n = Set.univ) :
    ∃ n a r, 0 < r ∧ Metric.ball a r ⊆ S n := by
  obtain ⟨n, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp ha)
  exact ⟨n, a, r, hr, h⟩

/-!
### Lemma 7.2 — Closed sets of safe inputs

For $`n\in\mathbb N`, define $`S_n=\{x:\|T_i x\|\le n\text{ for every }i\}`. Prove $`S_n` is closed.

*Proof.* Fix one instrument $`i`. The reading $`x\mapsto\|T_i x\|` is continuous because the operator and the norm are continuous. Its preimage of the closed ray $`(-\infty,n]` is therefore closed.

An input lies in $`S_n` exactly when it passes every one of these tests. This expresses $`S_n` as an intersection of closed sets. Its complement is a union of open sets and hence open, regardless of the size of $`I`.

*Reading note.* Keeping the endpoint $`n` is useful. A strict inequality would give open conditions and arbitrary intersections of open sets need not be open.
-/

def commonLevel (T : ι → E →L[ℝ] F) (n : ℕ) : Set E :=
  {x | ∀ i, ‖T i x‖ ≤ (n : ℝ)}

lemma commonClosed (T : ι → E →L[ℝ] F) (n : ℕ) :
    IsClosed (commonLevel T n) := by
  unfold commonLevel
  rw [Set.setOf_forall]
  exact isClosed_iInter fun i =>
    isClosed_le (T i).continuous.norm continuous_const

/-!
### Lemma 7.3 — Countably many thresholds suffice

Suppose each $`x` has some real bound $`M_x` with $`\|T_i x\|\le M_x` for every $`i`. Then the sets $`S_n` cover $`E`.

*Proof.* Choose an arbitrary $`x`. By the Archimedean property, some natural number $`n` exceeds $`M_x`. Every reading on this particular input is at most $`M_x`, hence at most $`n`. We have shown $`x\in S_n`, placing $`x` in the union.

The choice of $`n` is allowed to depend on $`x`. The available thresholds are the same countable list for every input, so the closed-cover theorem applies once the domain is complete.

*Reading note.* The countability condition in Baire's theorem concerns the thresholds. Even an uncountable family of operators gives just one closed set for each threshold.
-/

lemma commonCover (T : ι → E →L[ℝ] F)
    (h : ∀ x, ∃ M : ℝ, ∀ i, ‖T i x‖ ≤ M) :
    ⋃ n, commonLevel T n = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨M, hM⟩ := h x
  obtain ⟨n, hn⟩ := exists_nat_gt M
  exact Set.mem_iUnion.mpr ⟨n, fun i => (hM i).trans hn.le⟩

/-!
### Lemma 7.4 — Moving the ball to zero

Assume $`B(a,r)\subseteq S_n`. For $`\|z\|<r` prove $`\|T_i z\|\le 2n` for every $`i`.

*Proof.* Since $`\|z\|\ge0`, the strict inequality implies $`r>0`. Thus $`a` lies in the ball. Also $`\|(a+z)-a\|=\|z\|<r`, so the translated input $`a+z` lies there too. Both readings are bounded by $`n`.

$$`\|T_i z\|=\|T_i(a+z)-T_i a\|\le\|T_i(a+z)\|+\|T_i a\|\le 2n.`

The equality uses additivity and the inequality uses the triangle inequality. The new estimate holds on a ball centered where scalar multiplication can now be used directly.

*Reading note.* Bounding the readings separately costs a factor of two. We only need a finite common estimate.
-/

lemma centerBounds (T : ι → E →L[ℝ] F) {n : ℕ} {a : E} {r : ℝ}
    (h : Metric.ball a r ⊆ commonLevel T n)
    (z : E) (hz : ‖z‖ < r) (i : ι) : ‖T i z‖ ≤ 2 * n := by
  have ha := h (Metric.mem_ball_self ((norm_nonneg z).trans_lt hz)) i
  have hb : a + z ∈ Metric.ball a r := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have H := h hb i
  have e : T i z = T i (a + z) - T i a := by simp
  rw [e]
  exact (norm_sub_le _ _).trans (by linarith)

/-!
### Theorem 7.5 — Uniform boundedness

On a real Banach space $`E`, a pointwise bounded family of continuous linear maps into $`F` satisfies $`\|T_i\|\le C` for a common finite constant $`C`.

*Proof.* The closed sets $`S_n` cover $`E`, so one contains $`B(a,r)` with $`r>0`. After translation the readings on $`B(0,r)` are bounded by $`2n`. For any unit vector $`x`, the vector $`(r/2)x` lies strictly inside this ball. By homogeneity,

$$`(r/2)\|T_i x\|\le 2n.`

Divide by $`r/2`. This gives the common bound $`C=4n/r` on the unit sphere. For every nonzero input apply the bound to its normalization. The zero input maps to zero. This proves the operator norm bound even when $`E` has no unit vectors.
-/

theorem uniformOperators [CompleteSpace E] (T : ι → E →L[ℝ] F)
    (h : ∀ x, ∃ M : ℝ, ∀ i, ‖T i x‖ ≤ M) :
    ∃ C : ℝ, ∀ i, ‖T i‖ ≤ C := by
  obtain ⟨n, a, r, hr, hb⟩ :=
    closedCoverBall _ (commonClosed T) (commonCover T h)
  refine ⟨2 * n / (r / 2), fun i => ?_⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  have hz : ‖(r / 2) • x‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hx]
    linarith
  have e := centerBounds T hb _ hz i
  rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at e
  exact (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])

/-!
### Example 7.6 — A shrinking gain

For the real linear readings $`T_n x=x/(n+1)` show directly that $`\|T_n x\|\le\|x\|` for every real $`x` and natural $`n`.

*Solution.* The norm on the real line is absolute value. Since $`n+1` is positive, the norm of the quotient equals $`\|x\|/(n+1)`. The denominator is at least one, so dividing the nonnegative numerator by it can only decrease the result.

This supplies a pointwise bound $`M_x=\|x\|`. It also happens to be exactly the form of an operator estimate with constant one. At $`n=0` the reading reproduces the input, so the common gain cannot be reduced below one.

*Reading note.* A direct estimate can deliver a sharp constant. The existence argument through Baire's theorem has no reason to choose the largest possible ball.
-/

theorem shrinkingFamily (x : ℝ) (n : ℕ) :
    ‖x / ((n : ℝ) + 1)‖ ≤ ‖x‖ := by
  rw [norm_div, Real.norm_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)]
  apply div_le_self (norm_nonneg x)
  exact le_add_of_nonneg_left (Nat.cast_nonneg n)

/-!
### Exercise 7.7 — One input defeats all bounds

On a Banach space $`E`, suppose that for every $`C` some $`i` has $`\|T_i\|>C`. Find a single $`x` for which every real $`M` is exceeded by some $`\|T_i x\|`.

*Hint.* Negate the conclusion before choosing an index.

*Solution.* If no such input exists, every $`x` has a bound $`M` that no reading exceeds. The bound can depend on the input. This is precisely pointwise boundedness. The uniform boundedness theorem produces $`C` with $`\|T_i\|\le C` for all $`i`.

Now use the hypothesis at that particular $`C`. Its index satisfies both a strict lower bound and the opposite weak upper bound, a contradiction.

*Reading note.* A separate large reading at a different input for each index would give much less information. The witness $`x` here stays fixed.
-/

theorem badInput [CompleteSpace E] (T : ι → E →L[ℝ] F)
    (h : ∀ C : ℝ, ∃ i, C < ‖T i‖) :
    ∃ x, ∀ M : ℝ, ∃ i, M < ‖T i x‖ := by
  by_contra! h'
  obtain ⟨C, hC⟩ := uniformOperators T h'
  obtain ⟨i, hi⟩ := h C
  exact (hC i).not_gt hi

/-!
### Exercise 7.8 — Convergent readings

Let $`E` be Banach. Suppose $`T_n x\to f(x)` in $`F` for every $`x\in E`. Prove that the operator norms $`\|T_n\|` are bounded.

*Hint.* A convergent numerical sequence has a bounded range, including its initial terms.

*Solution.* Fix an input $`x`. Continuity of the norm gives $`\|T_n x\|\to\|f(x)\|`. Eventually the numerical sequence is below $`\|f(x)\|+1`. Increasing this number to cover the finitely many earlier values gives a bound for all $`n`.

Since the argument applies to each input, the family is pointwise bounded. Apply uniform boundedness to obtain a bound on the operator norms.

*Reading note.* Convergence can have a different starting index on each input. There is no need to make these indices agree.
-/

theorem strongBound [CompleteSpace E] (T : ℕ → E →L[ℝ] F) (f : E → F)
    (h : ∀ x, Filter.Tendsto (fun n => T n x) Filter.atTop (nhds (f x))) :
    ∃ C : ℝ, ∀ n, ‖T n‖ ≤ C := by
  apply uniformOperators
  intro x
  obtain ⟨M, hM⟩ := (h x).norm.bddAbove_range
  exact ⟨M, fun n => hM (Set.mem_range_self n)⟩

/-!
### Workshop 7.9 — Stability of a pointwise limit

Assume $`E` is Banach and $`T_n x\to f(x)` for every $`x`. Prove that some $`C` satisfies $`\|f(x)-f(y)\|\le C\|x-y\|` simultaneously for all $`x,y`.

*Hint.* Bound the difference before passing to the limit.

*Solution.* The preceding result gives $`C` with $`\|T_n\|\le C` for all $`n`. Choose any two inputs. Linearity and the operator norm estimate yield

$$`\|T_n x-T_n y\|=\|T_n(x-y)\|\le C\|x-y\|.`

The left side tends to $`\|f(x)-f(y)\|` by continuity of subtraction and norm. The closed ray ending at the fixed right side contains every term and hence the limit. The choice of $`C` preceded both inputs.

*Reading note.* This controls measurement errors in the limiting device without a rate of convergence.
-/

theorem limitStability [CompleteSpace E] (T : ℕ → E →L[ℝ] F) (f : E → F)
    (h : ∀ x, Filter.Tendsto (fun n => T n x) Filter.atTop (nhds (f x))) :
    ∃ C : ℝ, ∀ x y, ‖f x - f y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := strongBound T f h
  refine ⟨C, fun x y => ?_⟩
  apply le_of_tendsto ((h x).sub (h y)).norm
  apply Filter.Eventually.of_forall
  intro n
  change ‖T n x - T n y‖ ≤ _
  rw [← map_sub]
  exact (T n).le_of_opNorm_le_of_le (hC n) le_rfl
end

/-!
## 8. Open maps and closed graphs

Suppose every data vector $`y` comes from some input $`x` through a linear instrument $`T`. When the data change slightly, can we choose a small correction to the original input? Surjectivity gives a solution for each correction. Completeness supplies an estimate that works simultaneously at all scales.

Throughout, $`E,F` are real Banach spaces unless a weaker condition is specified. We write $`T:E\to F` for a continuous linear map. It is surjective if each $`y\in F` has at least one preimage. It is open if $`T(U)=\{Tx:x\in U\}` is open in $`F` for every open subset $`U` of $`E`. Use $`B(a,r)` for an open ball and a bar for closure, the set of all limits of sequences in a set.

For a linear rule $`S` whose continuity is in question, examine its graph $`\{(x,Sx):x\in E\}` in the product space with norm $`\|(x,y)\|=\max(\|x\|,\|y\|)`.

*Scope.* Real Banach spaces and everywhere-defined linear maps.
-/

/-!
### Lemma 8.1 — Cutting a residual in half

Suppose $`T:E\to F` is surjective and $`F` is complete. There exists $`C\ge0` such that each $`y` admits $`x` with $`\|Tx-y\|\le\|y\|/2` and $`\|x\|\le C\|y\|`.

*Proof.* The closed sets $`\overline{T(B(0,n))}` cover $`F` by surjectivity. Baire gives a ball $`B(a,r)` in one of them. For $`\|z\|<r`, approximate $`a+z` and $`a` separately by images of inputs of norm below $`n`. Subtraction places $`z` in $`\overline{T(B(0,2n))}`.

For $`y\ne0` take $`z=ry/(2\|y\|)`. Choose $`u` of norm below $`2n` with $`\|Tu-z\|<r/4`. Scaling $`u` by $`2\|y\|/r` gives the required $`x` with $`C=4n/r`. Use $`x=0` at zero.

*Reading note.* The domain need not be complete for this step.
-/

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace E] [CompleteSpace F]

omit [CompleteSpace E] in
theorem halfResidual (T : E →L[ℝ] F) (h : Function.Surjective T) :
    ∃ C ≥ (0 : ℝ), ∀ y, ∃ x,
      dist (T x) y ≤ 1 / 2 * ‖y‖ ∧ ‖x‖ ≤ C * ‖y‖ :=
  T.exists_approx_preimage_norm_le h

/-!
### Theorem 8.2 — From approximate to exact solutions

If $`T:E\to F` is surjective, some $`C>0` works for every $`y` in the conclusion $`Tx=y` and $`\|x\|\le C\|y\|` for at least one $`x`.

*Proof.* Begin with $`r_0=y`. Use the previous lemma with constant $`K` repeatedly. Choose $`x_j` with $`\|x_j\|\le K\|r_j\|` and put $`r_{j+1}=r_j-Tx_j`, so $`\|r_{j+1}\|\le\|r_j\|/2`. By induction $`\|r_j\|\le 2^{-j}\|y\|`.

Thus the sum of input norms is at most $`2K\|y\|`. The partial sums are Cauchy and completeness of $`E` supplies their limit $`x`. Applying $`T` to the sum through $`x_j` gives $`y-r_{j+1}` by cancellation. Continuity gives $`Tx=y` and the norm estimate passes to the limit. Take $`C=2K+1`.

*Reading note.* This proof chooses one small solution. Others can differ by arbitrary kernel elements.
-/

theorem controlledLift (T : E →L[ℝ] F) (h : Function.Surjective T) :
    ∃ C > (0 : ℝ), ∀ y, ∃ x, T x = y ∧ ‖x‖ ≤ C * ‖y‖ :=
  T.exists_preimage_norm_le h

/-!
### Theorem 8.3 — Open mapping

A surjective continuous linear map between Banach spaces sends every open set $`U` to an open set.

*Proof.* Pick $`y\in T(U)` and a corresponding $`x\in U`. Choose $`r>0` with $`B(x,r)\subseteq U`. Let $`C>0` be a constant for controlled preimages.

For a point $`w` with $`\|w-y\|<r/C`, solve $`Tv=w-y` with $`\|v\|\le C\|w-y\|<r`. Then $`x+v\in U` and $`T(x+v)=w`. We have put a ball of positive radius around $`y` inside $`T(U)`. This proves openness.

*Reading note.* The preimage estimate is applied to a difference of data. Applying it directly to $`w` would give no control of the distance from the original solution $`x`.
-/

theorem openBanach (T : E →L[ℝ] F) (h : Function.Surjective T)
    {U : Set E} (hu : IsOpen U) : IsOpen (T '' U) :=
  T.isOpenMap h U hu

/-!
### Corollary 8.4 — Bounded inverse

If a linear bijection $`T:E\to F` is continuous, then the inverse linear map $`T^{-1}:F\to E` is continuous.

*Proof.* Take an open set $`U` of $`E`. A point $`y` satisfies $`T^{-1}y\in U` exactly when it is the image of some point of $`U`. Indeed one implication uses $`T(T^{-1}y)=y`, the other uses $`T^{-1}(Tx)=x`.

The preimage of $`U` under the inverse is therefore $`T(U)`. By open mapping this is open in $`F`, and we have verified continuity. Since the inverse is linear, continuity is equivalent to boundedness.

*Reading note.* Lean starts with a linear equivalence, which carries the inverse and the two inverse identities. Continuity of the forward map is still a separate hypothesis.
-/

theorem inverseBanach (T : E ≃ₗ[ℝ] F) (h : Continuous T) :
    Continuous T.symm :=
  T.continuous_symm h

/-!
### Theorem 8.5 — Recognizing continuity from the graph

An everywhere-defined linear map $`S:E\to F` is continuous exactly when its graph $`G` is closed in $`E\times F`.

*Proof.* For continuous $`S`, the two maps $`(x,y)\mapsto y` and $`(x,y)\mapsto Sx` are continuous. Their equality set is closed since $`F` is a metric space. That equality set is $`G`.

Conversely a closed $`G` is a Banach space, being a closed subspace of a complete product. The first projection $`G\to E` is linear, continuous and bijective, since each $`x` has precisely one partner $`Sx`. Its inverse $`x\mapsto(x,Sx)` is continuous by bounded inverse. Composing with second projection proves continuity of $`S`.

*Reading note.* The assumption that $`S` is defined on all of $`E` ensures the projection is onto the given Banach space.
-/

theorem graphTest (T : E →ₗ[ℝ] F) :
    Continuous T ↔ IsClosed (T.graph : Set (E × F)) := by
  constructor
  · intro h
    change IsClosed {p : E × F | p.2 = T p.1}
    exact isClosed_eq continuous_snd (h.comp continuous_fst)
  · exact T.continuous_of_isClosed_graph

/-!
### Example 8.6 — A sharp lifting constant

For $`T:\mathbb R\to\mathbb R` given by $`Tx=3x`, solve $`Tx=y` and verify that the solution has norm $`\|y\|/3`.

*Solution.* Divide both sides by the nonzero scalar three. This gives $`x=y/3`, and multiplication by three recovers $`y` exactly. Taking norms gives

$$`\|x\|=|y/3|=|y|/|3|=\|y\|/3.`

Here every nonzero datum achieves the same ratio of input norm to output norm. For instance $`y=3` gives $`x=1` and rules out any constant smaller than $`1/3` in the estimate.

*Reading note.* The open unit interval maps to $`(-3,3)`. The factor controlling inverse lengths is the reciprocal of the factor by which the image expands.
-/

theorem tripleLift (y : ℝ) :
    ∃ x : ℝ, 3 * x = y ∧ ‖x‖ = ‖y‖ / 3 := by
  refine ⟨y / 3, by ring, ?_⟩
  norm_num [norm_div]

/-!
### Exercise 8.7 — Comparing two solutions

Suppose $`T` is bijective. Prove that some $`C>0` satisfies $`\|x-z\|\le C\|Tx-Tz\|` for all $`x,z`.

*Hint.* Apply the controlled preimage theorem to $`T(x-z)`. Which preimage can it choose?

*Solution.* Surjectivity supplies $`C`. For arbitrary $`x,z` use the theorem to obtain $`u` with $`Tu=T(x-z)` and $`\|u\|\le C\|T(x-z)\|`. Injectivity forces $`u=x-z`. Replacing $`u` by this value and expanding $`T(x-z)` gives the estimate.

*Reading note.* Both assumptions matter to the argument. Surjectivity gives a choice of small solution and injectivity identifies that choice with the difference we want to bound.
-/

theorem stableInverse (T : E →L[ℝ] F) (h : Function.Bijective T) :
    ∃ C > (0 : ℝ), ∀ x z, ‖x - z‖ ≤ C * ‖T x - T z‖ := by
  obtain ⟨C, hC, H⟩ := controlledLift T h.2
  refine ⟨C, hC, fun x z => ?_⟩
  rw [← map_sub]
  obtain ⟨u, hu, hb⟩ := H (T (x - z))
  rwa [h.1 hu] at hb

/-!
### Exercise 8.8 — Pulling back a dense set

If $`T` is surjective and $`S\subseteq F` is dense, show that $`T^{-1}(S)` is dense in $`E`.

*Hint.* A dense set meets every nonempty open set. Start with one in the domain.

*Solution.* Choose a nonempty open $`U\subseteq E`. Its image is open by open mapping and is nonempty because $`U` contains a point. Hence there exists $`y\in S\cap T(U)`. Choose $`x\in U` with $`Tx=y`. Then $`x` witnesses that $`U` meets $`T^{-1}(S)`.

This works for every such $`U`. Equivalently, the closure of the preimage is all of $`E`. Lean uses the identity $`\overline{T^{-1}(S)}=T^{-1}(\overline S)` for this continuous open map.

*Reading note.* A dense collection of data therefore has solutions arbitrarily near every input.
-/

theorem densePreimage (T : E →L[ℝ] F) (h : Function.Surjective T)
    {S : Set F} (hs : Dense S) : Dense (T ⁻¹' S) := by
  rw [dense_iff_closure_eq, T.closure_preimage h, hs.closure_eq]
  exact Set.preimage_univ

/-!
### Workshop 8.9 — An implicitly defined solver

Let $`A:F\to E` and $`B:E\to E` be continuous linear maps with $`A` injective. A linear solver $`S:E\to F` satisfies $`A(Sx)=Bx` at every input. Prove $`S` is continuous.

*Hint.* Describe the graph of $`S` using only $`A` and $`B`.

*Solution.* A pair $`(x,y)` with $`y=Sx` satisfies $`Ay=Bx`. Conversely, if $`Ay=Bx` then $`Ay=A(Sx)`, so injectivity gives $`y=Sx`. Thus

$$`G=\{(x,y):Ay=Bx\}.`

Both sides of the test depend continuously on the pair, so the equality set is closed. The closed graph theorem now gives continuity of the solver.

*Reading note.* The argument requires no inverse of $`A` defined on the whole data space. The hypothesis on $`S` already places the data $`Bx` in the range of $`A`.
-/

theorem implicitSolution (A : F →L[ℝ] E) (ha : Function.Injective A)
    (B : E →L[ℝ] E) (T : E →ₗ[ℝ] F) (h : ∀ x, A (T x) = B x) :
    Continuous T := by
  apply (graphTest T).mpr
  have H : (T.graph : Set (E × F)) =
      {p : E × F | A p.2 = B p.1} := by
    ext p
    change p ∈ T.graph ↔ A p.2 = B p.1
    rw [T.mem_graph_iff, ← h, ha.eq_iff]
  rw [H]
  exact isClosed_eq (A.continuous.comp continuous_snd)
    (B.continuous.comp continuous_fst)
end

/-!
## 9. Real inner products

Suppose all you can measure are lengths. Can you recover how much of one vector points along another? Form a parallelogram with the two vectors as adjacent sides and measure its diagonals. The difference of their squared lengths recovers the inner product, while their sum records the total squared length of the sides.

A real inner product on a vector space $`H` assigns a scalar $`\langle x,y\rangle` to each pair of vectors. It is linear in each variable and symmetric under exchange. It is positive definite, meaning $`\langle x,x\rangle\ge0` with equality only at $`x=0`. The associated norm satisfies $`\|x\|^2=\langle x,x\rangle`.

Two vectors are orthogonal when their inner product vanishes. A unit vector has norm one. A family of unit vectors is orthonormal if distinct members are orthogonal. We work directly from these rules. The identities hold even when Cauchy sequences in $`H` can fail to converge.

*Scope.* Real inner products. No assumption of completeness or finite dimension.
-/

/-!
### Lemma 9.1 — Squaring a sum

Show that $`\|x+y\|^2=\|x\|^2+2\langle x,y\rangle+\|y\|^2` for all $`x,y\in H`.

*Proof.* Write the left side as the inner product of $`x+y` with itself. Linearity in the first position gives $`\langle x,x+y\rangle+\langle y,x+y\rangle`. Now expand each term using linearity in the second position.

$$`\langle x,x\rangle+\langle x,y\rangle+\langle y,x\rangle+\langle y,y\rangle.`

The outside terms are squared norms. The two middle terms coincide by symmetry and hence sum to twice the same scalar.

*Reading note.* The familiar square expansion remains valid when ordinary multiplication of two vectors is replaced by an inner product. The output of that pairing is always a scalar.
-/

section
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma squareSum (x y : H) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left,
    inner_add_right, inner_add_right, real_inner_comm y x,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

/-!
### Theorem 9.2 — Polarization

Recover the real inner product using only norms by proving

$$`\langle x,y\rangle=\frac{\|x+y\|^2-\|x-y\|^2}{4}.`

*Proof.* Apply the square expansion once to $`x,y` and once to $`x,-y`. Negating $`y` leaves its squared norm unchanged and negates its inner product with $`x`. Subtract the second expansion from the first. The two individual squared lengths disappear. The remaining cross terms contribute $`2\langle x,y\rangle-(-2\langle x,y\rangle)=4\langle x,y\rangle`. Divide by four.

*Reading note.* Consequently two real inner products inducing the same norm must agree on every pair. The sign of the recovered number records which diagonal is longer.
-/

theorem recoverInner (x y : H) :
    ⟪x, y⟫ = (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2) / 4 := by
  rw [squareSum, norm_sub_sq_real]
  ring

/-!
### Theorem 9.3 — The parallelogram law

Prove that for every $`x,y` the sum of the squared diagonal lengths in their parallelogram equals the sum of the four squared side lengths.

$$`\|x+y\|^2+\|x-y\|^2=2(\|x\|^2+\|y\|^2).`

*Proof.* At the vertex where the sides $`x` and $`y` meet, the opposite vertex is $`x+y`. The other diagonal joins $`y` to $`x`, so its displacement is $`x-y`. Expand both squared lengths. Adding cancels the opposite terms $`2\langle x,y\rangle` and $`-2\langle x,y\rangle`. Each side length squared occurs twice, giving the identity.

*Reading note.* This supplies a necessary test for a proposed norm to come from an inner product. One pair violating the identity is enough to rule it out.
-/

theorem diagonalSquares (x y : H) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  rw [squareSum, norm_sub_sq_real]
  ring

/-!
### Theorem 9.4 — The squared Cauchy–Schwarz inequality

For all $`x,y` prove $`\langle x,y\rangle^2\le\|x\|^2\|y\|^2`.

*Proof.* If $`y=0` both sides vanish. Otherwise put $`c=\langle x,y\rangle/\|y\|^2`. Positivity of the squared length of the residual gives

$$`0\le \|x-cy\|^2=\|x\|^2-2c\langle x,y\rangle+c^2\|y\|^2.`

Substitute the definition of $`c`. The last two terms combine to $`-\langle x,y\rangle^2/\|y\|^2`. Multiply by the positive denominator and rearrange to obtain the claim.

*Reading note.* The coefficient $`c` makes the residual orthogonal to $`y`. Lean uses the inner-product inequality and rewrites both self-pairings as squared norms.
-/

theorem innerBound (x y : H) :
    ⟪x, y⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  simpa only [pow_two, real_inner_self_eq_norm_mul_norm] using
    real_inner_mul_inner_self_le x y

/-!
### Example 9.5 — Reading a pair of diagonals

The diagonals satisfy $`\|x+y\|=5` and $`\|x-y\|=3`. Compute the inner product of the sides.

*Solution.* Put the longer diagonal in the positive position of the polarization identity because it is the one represented by $`x+y`. Squaring and subtracting gives

$$`\langle x,y\rangle=(5^2-3^2)/4=(25-9)/4=4.`

Notice why the labels on the lengths matter. Reversing the direction of $`y` interchanges the lengths of the sum and difference, and reverses the sign of the inner product. The two lengths without their labels would determine only the absolute value.

*Reading note.* The numbers are consistent even on a line. As real vectors $`4` and $`1` have sum $`5` and difference $`3`.
-/

theorem readDiagonals (x y : H) (ha : ‖x + y‖ = 5)
    (hb : ‖x - y‖ = 3) : ⟪x, y⟫ = 4 := by
  rw [recoverInner, ha, hb]
  norm_num

/-!
### Exercise 9.6 — Detecting a right angle

Prove that $`\|x-y\|^2=\|x\|^2+\|y\|^2` holds exactly when $`\langle x,y\rangle=0`.

*Hint.* Apply the sum expansion with second vector $`-y` and isolate the cross term.

*Solution.* The squared difference is $`\|x\|^2+\|y\|^2-2\langle x,y\rangle`. If the proposed length equality holds, subtracting the individual squared lengths leaves $`-2\langle x,y\rangle=0`. Division by $`-2` gives orthogonality. Conversely, a zero inner product makes the cross term vanish, yielding the length equality.

*Reading note.* The statement includes the case of a zero side. Orthogonality is defined algebraically and therefore remains meaningful when a geometric angle is undefined.
-/

theorem rightAngle (x y : H) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 ↔ ⟪x, y⟫ = 0 := by
  rw [norm_sub_sq_real]
  constructor <;> intro h <;> linarith

/-!
### Exercise 9.7 — A test for equal sides

Prove that $`x+y` and $`x-y` are orthogonal exactly when $`\|x\|=\|y\|`.

*Hint.* Expand the inner product of the two diagonals. Match the terms in reverse order.

*Solution.* Bilinearity gives

$$`\langle x+y,x-y\rangle=\|x\|^2-\langle x,y\rangle+\langle y,x\rangle-\|y\|^2.`

The mixed terms cancel by symmetry. Thus the inner product vanishes exactly when the two squared lengths coincide. The lengths themselves are nonnegative, so equality of their squares is equivalent to equality of the lengths.

*Reading note.* An orthogonality test on the diagonals has become an equality test on the sides. No independence assumption on the two sides is needed.
-/

theorem rhombusTest (x y : H) :
    ⟪x + y, x - y⟫ = 0 ↔ ‖x‖ = ‖y‖ :=
  real_inner_add_sub_eq_zero_iff x y

/-!
### Workshop 9.8 — Two orthogonal measurements

For orthonormal $`u,v` and any $`x`, prove $`\langle x,u\rangle^2+\langle x,v\rangle^2\le\|x\|^2`.

*Hint.* Subtract the two measured components from $`x` and square the remaining norm.

*Solution.* Set $`a=\langle x,u\rangle`, $`b=\langle x,v\rangle`. In the square of $`x-au-bv`, the terms involving both $`u` and $`v` vanish by orthogonality. The squared terms from $`au` and $`bv` give $`a^2+b^2` because the vectors have length one. Pairing these components with $`x` contributes $`-2a^2-2b^2`. Therefore

$$`0\le\|x-au-bv\|^2=\|x\|^2-a^2-b^2,`

which gives the estimate. The gap is exactly the squared length left after the two measurements.
-/

theorem twoReadings (x u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ⟪u, v⟫ = 0) :
    ⟪x, u⟫ ^ 2 + ⟪x, v⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
  have E := real_inner_self_nonneg
    (x := x - ⟪x, u⟫ • u - ⟪x, v⟫ • v)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq x,
    real_inner_self_eq_norm_sq u, real_inner_self_eq_norm_sq v, hu, hv,
    real_inner_comm x u, real_inner_comm x v, real_inner_comm u v, h]
    at E
  linarith
end

/-!
## 10. Orthogonal projection

A measurement $`x` may contain components that no vector in a chosen model space $`M` can reproduce. Which part can we keep? The best fit is characterized by a residual perpendicular to every permissible change of the fit. This test leads to an exact accounting of how much error any other choice introduces.

Let $`H` be a real inner product space and $`M` a linear subspace complete in the inherited norm. For example, a closed subspace of a Hilbert space is complete because limits of its Cauchy sequences remain in the subspace. A Hilbert space is a complete inner product space. We write $`P_M x` for the orthogonal projection, regarded as a vector in $`H`. Its two defining properties are membership in $`M` and orthogonality of $`x-P_M x` to $`M`.

Completeness enters the existence argument. Uniqueness follows by subtracting two candidate fits. Their difference would belong to $`M` and be orthogonal to itself, forcing it to vanish.

*Scope.* Complete linear subspaces of real inner product spaces.
-/

/-!
### Theorem 10.1 — Finding the perpendicular foot

For every $`x` the projection $`p=P_M x` belongs to $`M` and satisfies $`\langle x-p,z\rangle=0` for every $`z\in M`.

*Proof.* Let $`d` be the infimum of $`\|x-y\|` over $`M`, which contains zero. Choose $`y_n\in M` with $`\|x-y_n\|\to d`. The midpoint of two candidates is in $`M`. Applying the parallelogram law to their residuals therefore gives

$$`\|y_n-y_m\|^2\le2\|x-y_n\|^2+2\|x-y_m\|^2-4d^2.`

The right side tends to zero. Completeness gives $`y_n\to p\in M`, with $`\|x-p\|=d`. For $`z\in M` minimize $`\|x-p-tz\|^2` over real $`t`. Its minimum occurs at zero, so its linear coefficient $`-2\langle x-p,z\rangle` must vanish.

*Reading note.* Lean uses the projection supplied by completeness. Uniqueness identifies it with this minimizing vector.
-/

section
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (M : Submodule ℝ H) [CompleteSpace M]

theorem perpendicularFoot (x : H) :
    M.starProjection x ∈ M ∧
    ∀ z ∈ M, ⟪x - M.starProjection x, z⟫ = 0 :=
  ⟨M.starProjection_apply_mem x, M.starProjection_inner_eq_zero x⟩

/-!
### Theorem 10.2 — The extra cost of a competing fit

For every $`y\in M` and $`p=P_M x`, prove

$$`\|x-y\|^2=\|x-p\|^2+\|p-y\|^2.`

*Proof.* Traverse the displacement from $`y` to $`x` through $`p`. This writes $`x-y=(x-p)+(p-y)`. Both $`p` and $`y` belong to the subspace, so $`p-y` belongs to it too. The residual $`x-p` is perpendicular to every vector in $`M` and thus to $`p-y`.

Apply the square expansion for an orthogonal pair and substitute back the original displacement. The second term is always nonnegative and measures the exact extra cost of using $`y`.

*Reading note.* The residual is perpendicular to the difference of the fits. A test against just one chosen vector in $`M` would usually be insufficient.
-/

theorem errorDecomposition (x y : H) (hy : y ∈ M) :
    ‖x - y‖ ^ 2 = ‖x - M.starProjection x‖ ^ 2 +
      ‖M.starProjection x - y‖ ^ 2 := by
  obtain ⟨hp, h⟩ := perpendicularFoot M x
  have e := norm_add_sq_eq_norm_sq_add_norm_sq_real
    (h _ (M.sub_mem hp hy))
  simpa only [sub_add_sub_cancel, pow_two] using e

/-!
### Corollary 10.3 — Uniqueness of the nearest point

For $`y\in M`, prove $`\|x-y\|\le\|x-P_M x\|` if and only if $`y=P_M x`.

*Proof.* Suppose the inequality holds and put $`p=P_M x`. Squaring preserves the inequality since both sides are nonnegative. Substitution of the error decomposition now gives

$$`\|x-p\|^2+\|p-y\|^2\le\|x-p\|^2.`

The second square is therefore nonpositive. Being also nonnegative it vanishes. A vector has norm zero only when it is zero, so $`p-y=0` and $`y=p`. In the reverse direction, substituting $`y=p` gives equality of the two errors.

*Reading note.* Two different vectors in the model space cannot tie for the minimum. Completeness guarantees that this minimum is attained.
-/

theorem uniqueFit (x y : H) (hy : y ∈ M) :
    ‖x - y‖ ≤ ‖x - M.starProjection x‖ ↔ y = M.starProjection x := by
  constructor
  · intro h
    have e : ‖M.starProjection x - y‖ ^ 2 = 0 := by
      nlinarith [errorDecomposition M x y hy, norm_nonneg (x - y),
        sq_nonneg ‖M.starProjection x - y‖]
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp e))).symm
  · rintro rfl
    exact le_rfl

/-!
### Example 10.4 — A fit displaced by four units

Suppose $`\|x-P_M x\|=3`. A competing fit $`y\in M` lies four units from $`P_M x`. Find $`\|x-y\|`.

*Solution.* The displacement within the model and the residual perpendicular to it have lengths four and three. By the error identity their squared lengths add.

$$`\|x-y\|^2=3^2+4^2=25.`

A norm is nonnegative, so the positive root gives $`\|x-y\|=5`. The increase in the norm itself is $`5-3=2`, whereas the squared error increases by $`25-9=16`.

*Reading note.* A bound obtained by adding lengths would only say the error is at most seven. Orthogonality gives an exact value and distinguishes the two loss scales.
-/

theorem errorFive (x y : H) (hy : y ∈ M)
    (h : ‖x - M.starProjection x‖ = 3)
    (k : ‖M.starProjection x - y‖ = 4) : ‖x - y‖ = 5 := by
  have e := errorDecomposition M x y hy
  rw [h, k] at e
  nlinarith [norm_nonneg (x - y)]

/-!
### Exercise 10.5 — Fitting a second time

Show that $`P_M(P_M x)=P_M x` for all $`x`.

*Hint.* What is the smallest possible error when the input already belongs to $`M`?

*Solution.* Put $`p=P_M x`. The first fit belongs to $`M`, so when the input is $`p` itself, the candidate $`p` is permissible and has zero error. No length can be smaller than zero. Uniqueness of the nearest point now gives $`P_M p=p`.

The proof can also be read from the perpendicularity test. The residual $`p-p=0` is orthogonal to every vector, so $`p` meets the two defining conditions for the projection of $`p`.

*Reading note.* An operator whose square equals itself is called idempotent.
-/

theorem secondFit (x : H) :
    M.starProjection (M.starProjection x) = M.starProjection x :=
  M.starProjection_eq_self_iff.mpr (M.starProjection_apply_mem x)

/-!
### Exercise 10.6 — Noise cannot grow under projection

Prove that $`\|P_M x-P_M y\|\le\|x-y\|` for all $`x,y`.

*Hint.* First consider a single input and the competitor zero. Then apply the resulting estimate to a difference.

*Solution.* For any $`w`, using the zero competitor gives $`\|w\|^2=\|w-P_Mw\|^2+\|P_Mw\|^2`. Thus $`\|P_M w\|\le\|w\|`.

The difference $`P_Mx-P_My` belongs to $`M`, and its residual for the input $`x-y` is $`(x-P_Mx)-(y-P_My)`. Both terms are orthogonal to $`M`. By uniqueness, $`P_Mx-P_My=P_M(x-y)`. Apply the single-input bound with $`w=x-y`.

*Reading note.* The argument for differences also works for arbitrary linear combinations, giving linearity of the projection used by Lean.
-/

theorem stableFit (x y : H) :
    ‖M.starProjection x - M.starProjection y‖ ≤ ‖x - y‖ := by
  rw [← map_sub]
  exact M.norm_starProjection_apply_le (x - y)

/-!
### Lemma 10.7 — Shifting the model component

Given $`y\in M`, prove $`P_M(x+y)=P_Mx+y`.

*Proof.* Additivity of the projection gives $`P_M(x+y)=P_Mx+P_My`. The second term is $`y`, since a vector already in the model is its own nearest point. Substitution gives the formula.

Geometrically, translating the input and candidate together by $`y` leaves the residual unchanged. Because both the old candidate and $`y` belong to $`M`, the translated candidate still belongs to $`M`. Its residual remains perpendicular to $`M`, confirming that this is the new projection.

*Reading note.* For a shift outside $`M` only its projected component is retained. The hypothesis on $`y` is what lets us keep the whole shift.
-/

theorem shiftFit (x y : H) (hy : y ∈ M) :
    M.starProjection (x + y) = M.starProjection x + y := by
  rw [map_add, M.starProjection_eq_self_iff.mpr hy]

/-!
### Workshop 10.8 — Fitting through a larger model

Suppose $`M\subseteq N` are complete subspaces. Show that $`P_M(P_Nx)=P_Mx`.

*Hint.* Test the proposed fit against $`w\in M` twice, using $`w\in N` as well.

*Solution.* Set $`p=P_M x`, $`q=P_N x`. We know $`p\in M`, so it remains to show that $`q-p` is perpendicular to every $`w\in M`. The smaller projection gives $`\langle x-p,w\rangle=0`. Since $`w\in N`, the larger one gives $`\langle x-q,w\rangle=0`.

Subtract these equations. The $`x` terms disappear and the result is $`\langle q-p,w\rangle=0`. Thus $`p` satisfies the defining conditions for the projection of $`q` onto $`M` and uniqueness identifies the two fits.

*Reading note.* The component discarded at the first stage was already perpendicular to the smaller model.
-/

theorem nestedFit (N : Submodule ℝ H) [CompleteSpace N] (h : M ≤ N)
    (x : H) : M.starProjection (N.starProjection x) = M.starProjection x := by
  apply M.eq_starProjection_of_mem_of_inner_eq_zero
    (M.starProjection_apply_mem x)
  intro w hw
  have hn := N.starProjection_inner_eq_zero x w (h hw)
  have hm := M.starProjection_inner_eq_zero x w hw
  rw [inner_sub_left] at hn hm ⊢
  linarith
end

/-!
## 11. Riesz representation and adjoints

A sensor returns one scalar from a vector input. If its response is linear and continuous, we can identify a single vector encoding all its readings. This converts the study of scalar outputs into the geometry of directions and perpendicular subspaces. Applying the construction to measurements of an operator's output gives its adjoint.

Let $`H,K` be real Hilbert spaces, with inner products written $`\langle\ ,\ \rangle`. A bounded linear functional is a continuous linear map $`f:H\to\mathbb R`. Its norm is the least nonnegative $`C` such that $`|f(x)|\le C\|x\|` for every $`x`. Its kernel consists of the vectors with zero reading.

Denote the representing vector of $`f` by $`r_f`. For a bounded linear operator $`A:H\to K`, the adjoint $`A^*:K\to H` moves the action of $`A` across an inner product. The order of the spaces in its type is crucial. A final application turns a vanishing adjoint measurement into a certificate for least squares.

*Scope.* Real Hilbert spaces. All functionals and operators here are continuous.
-/

/-!
### Theorem 11.1 — A vector for each functional

Every continuous linear functional $`f` on $`H` has a vector $`r_f` with $`\langle r_f,x\rangle=f(x)` for every $`x`.

*Proof.* For the zero functional take the zero vector. Otherwise choose $`u` with $`f(u)=1` by rescaling an input with nonzero reading. The kernel $`M` is closed by continuity, hence complete. Put $`v=u-P_Mu`. Then $`v` is perpendicular to $`M` and $`f(v)=1`, so $`v\ne0`.

For each $`x`, the vector $`x-f(x)v` lies in $`M`. Consequently

$$`0=\langle v,x-f(x)v\rangle=\langle v,x\rangle-f(x)\|v\|^2.`

Taking $`r_f=v/\|v\|^2` proves the formula.

*Reading note.* Lean obtains the vector by applying the inverse of the Riesz isometry from the Hilbert space to its continuous dual.
-/

section
open scoped RealInnerProductSpace
open ContinuousLinearMap
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [CompleteSpace K]

def represent (f : H →L[ℝ] ℝ) : H := (InnerProductSpace.toDual ℝ H).symm f

theorem rieszValue (f : H →L[ℝ] ℝ) (x : H) :
    ⟪represent f, x⟫ = f x :=
  InnerProductSpace.toDual_symm_apply

/-!
### Lemma 11.2 — Uniqueness by testing a difference

Suppose $`z` satisfies $`\langle z,x\rangle=f(x)` for all $`x`. Then $`z=r_f`.

*Proof.* Subtract the representation using $`r_f` from the one using $`z`. This gives $`\langle z-r_f,x\rangle=0` for every test vector. In particular we are free to choose $`x=z-r_f`. The resulting equation says $`\|z-r_f\|^2=0`, so $`z=r_f`.

This test also explains why an equality of scalar pairings can be promoted to equality of two vectors. One must have the equality for all test vectors, including their difference.

*Reading note.* The Lean proof invokes this separation property and uses the two readings of $`f` to discharge its hypothesis.
-/

theorem rieszUnique (f : H →L[ℝ] ℝ) (z : H)
    (h : ∀ x, ⟪z, x⟫ = f x) : z = represent f := by
  apply ext_inner_right ℝ
  intro x
  rw [h, rieszValue]

/-!
### Theorem 11.3 — The length of a sensor vector

The norm of the representing vector equals the operator norm of the functional, $`\|r_f\|=\|f\|`.

*Proof.* Cauchy–Schwarz gives $`|f(x)|=|\langle r_f,x\rangle|\le\|r_f\|\|x\|`. By minimality of the operator norm, $`\|f\|\le\|r_f\|`.

If $`r_f=0`, this already proves equality by nonnegativity. Otherwise use the unit input $`x=r_f/\|r_f\|`. Its reading is $`\langle r_f,r_f\rangle/\|r_f\|=\|r_f\|`. The operator norm bounds the absolute reading on every unit vector, giving the reverse inequality.

*Reading note.* A nonzero functional attains its norm on a unit vector pointing along its representative. Lean uses norm preservation of the inverse Riesz map.
-/

theorem rieszNorm (f : H →L[ℝ] ℝ) : ‖represent f‖ = ‖f‖ :=
  (InnerProductSpace.toDual ℝ H).symm.norm_map f

/-!
### Example 11.4 — A sensor on the line

Find the representing vector of the functional $`f:\mathbb R\to\mathbb R` given by $`f(x)=3x`.

*Solution.* In the usual real inner product on the line, $`\langle z,x\rangle=zx`. The representation condition therefore reads $`zx=3x` for every real $`x`. Testing at $`x=1` gives the only possible value $`z=3`.

To verify that this candidate works, take an arbitrary $`x` again. Then $`\langle 3,x\rangle=3x=f(x)`. By uniqueness the vector selected by the representation theorem equals three.

*Reading note.* Testing a single input suggested a candidate. The verification with arbitrary $`x` justifies its use as a representing vector.
-/

theorem tripleFunctional :
    represent ((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) = 3 := by
  symm
  apply rieszUnique
  intro x
  simp [mul_comm]

/-!
### Theorem 11.5 — Moving an operator across a pairing

Every bounded linear operator $`A:H\to K` has an adjoint satisfying $`\langle Ax,y\rangle=\langle x,A^*y\rangle`.

*Proof.* For fixed $`y` put $`f_y(x)=\langle Ax,y\rangle`. It is linear and bounded by $`\|A\|\|y\|\|x\|` in absolute value. Let $`A^*y` be its representing vector. Symmetry of the real inner product gives the displayed identity.

Linearity of $`f_y` in the parameter $`y` and uniqueness of representatives show that the assignment $`y\mapsto A^*y` respects every linear combination. Moreover $`\|A^*y\|=\|f_y\|\le\|A\|\|y\|`, proving continuity. Uniqueness follows by testing the identity against every $`x`.

*Reading note.* Lean denotes this bounded operator by the word adjoint. The input $`y` belongs to the output space of $`A`.
-/

theorem adjointValue (A : H →L[ℝ] K) (x : H) (y : K) :
    ⟪A x, y⟫ = ⟪x, adjoint A y⟫ :=
  (A.adjoint_inner_right x y).symm

/-!
### Exercise 11.6 — Taking the adjoint twice

Prove that $`(A^*)^*=A` for each bounded operator $`A:H\to K`.

*Hint.* Compare the two proposed outputs at $`x` by pairing each with an arbitrary $`y`.

*Solution.* For $`x\in H` and $`y\in K`, the defining identity for the adjoint of $`A^*` gives the first equality below, using symmetry to move it from the first position.

$$`\langle (A^*)^*x,y\rangle=\langle x,A^*y\rangle=\langle Ax,y\rangle.`

The second equality uses the adjoint of $`A`. Since this holds for every $`y`, separation in $`K` identifies $`(A^*)^*x` with $`Ax`. As $`x` was arbitrary the operators are equal.

*Reading note.* The second application of the adjoint returns the map to its original domain and codomain.
-/

theorem twiceAdjoint (A : H →L[ℝ] K) : adjoint (adjoint A) = A := by
  ext x
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left, adjoint_inner_right]

/-!
### Exercise 11.7 — Reversing two stages

If $`A:H\to K` and $`B:K\to H` are bounded linear maps, prove $`(BA)^*=A^*B^*`.

*Hint.* Starting from $`\langle B(Ay),x\rangle`, transfer one operator at a time.

*Solution.* Pair the left side applied to $`x` with any $`y\in H`. The adjoint identity successively gives

$$`\langle y,(BA)^*x\rangle=\langle B(Ay),x\rangle`

$$`{}=\langle Ay,B^*x\rangle=\langle y,A^*(B^*x)\rangle.`

Equality for every $`y` gives equality of the paired vectors and then equality of operators as $`x` varies.

*Reading note.* Check the spaces along the return trip. Starting at $`x\in H`, applying $`B^*` gives a vector of $`K`. Only then can we feed that vector to $`A^*`.
-/

theorem reverseAdjoints (A : H →L[ℝ] K) (B : K →L[ℝ] H) :
    adjoint (B.comp A) = (adjoint A).comp (adjoint B) := by
  ext x
  apply ext_inner_left ℝ
  intro y
  rw [adjoint_inner_right, comp_apply, comp_apply,
    adjoint_inner_right, adjoint_inner_right]

/-!
### Lemma 11.8 — Measuring the square of an output

For $`A:H\to K` prove $`\langle x,A^*Ax\rangle=\|Ax\|^2` for every $`x`.

*Proof.* The output $`Ax` belongs to $`K` and may therefore be used as the test vector $`y` in the adjoint identity. With this choice the right-hand slot of the pairing in $`H` is $`A^*(Ax)`. Moving the adjoint to the other side gives

$$`\langle x,A^*(Ax)\rangle=\langle Ax,Ax\rangle.`

The final expression is the squared norm of $`Ax` by the inner product rule.

*Reading note.* Thus this quadratic expression is always nonnegative and vanishes precisely when $`Ax=0`. Such a test is useful even if the two spaces have different dimensions.
-/

theorem gramSquare (A : H →L[ℝ] K) (x : H) :
    ⟪x, adjoint A (A x)⟫ = ‖A x‖ ^ 2 := by
  rw [adjoint_inner_right, real_inner_self_eq_norm_sq]

/-!
### Workshop 11.9 — Certifying a least-squares fit

Given data $`b\in K`, suppose $`x\in H` solves $`A^*(b-Ax)=0`. Prove for every $`z\in H` that

$$`\|b-Az\|^2=\|b-Ax\|^2+\|A(x-z)\|^2.`

*Hint.* Pair the normal equation with $`x-z`.

*Solution.* Write $`r=b-Ax`. Then $`\langle A(x-z),r\rangle=\langle x-z,A^*r\rangle=0`. The residual at $`z` equals $`r+A(x-z)` by linearity. These two summands are perpendicular, so their squared lengths add. This gives the identity.

*Reading note.* Every candidate $`z` incurs at least the squared error of $`x`. The argument certifies a proposed solution whenever the normal equation has one.
-/

theorem normalResidual (A : H →L[ℝ] K) (b : K) (x : H)
    (h : adjoint A (b - A x) = 0) (z : H) :
    ‖b - A z‖ ^ 2 = ‖b - A x‖ ^ 2 + ‖A (x - z)‖ ^ 2 := by
  have e : ⟪A (x - z), b - A x⟫ = 0 := by
    rw [adjointValue, h, inner_zero_right]
  have E := norm_add_sq_real (b - A x) (A (x - z))
  rw [real_inner_comm (A (x - z)), e, map_sub,
    sub_add_sub_cancel] at E
  rw [map_sub]
  linarith
end

/-!
## 12. Self-adjoint operators and eigenvectors

A linear system acts especially simply along a direction it merely stretches or reverses. What happens when two such directions have different stretch factors? A symmetry of the operator forces the directions to be perpendicular. In finite dimension the same symmetry supplies enough of them to describe every input.

Let $`A:H\to H` be a bounded linear operator on a real Hilbert space. Call it self-adjoint if $`A^*=A`. An eigenvector is a nonzero vector $`x` with $`Ax=ax` for some real number $`a`, its eigenvalue. The set of solutions of $`Ax=ax`, including zero, is the eigenspace for $`a`. Several proofs below use just the equation and remain valid for zero.

The quadratic form $`x\mapsto\langle Ax,x\rangle` measures the component of the output along a unit input. We call $`A` positive semidefinite here when it is self-adjoint and the form is nonnegative everywhere. The last problem investigates how a shift of the eigenvalues affects the size of a solution.

*Scope.* Real Hilbert spaces. The eigenbasis theorem assumes finite dimension.
-/

/-!
### Lemma 12.1 — A symmetry in the pairing

If $`A` is self-adjoint, then $`\langle Ax,y\rangle=\langle x,Ay\rangle` for all $`x,y`.

*Proof.* Start with the defining identity for the adjoint, which applies to every bounded linear map between Hilbert spaces. In this case source and target coincide, so both $`A` and $`A^*` act on $`H`. Transferring the action on the first input to the second gives

$$`\langle Ax,y\rangle=\langle x,A^*y\rangle.`

Self-adjointness says $`A^*y=Ay` at each input. Substitution proves the desired equality.

*Reading note.* This identity offers two ways to evaluate the same scalar. Taking $`x` and $`y` from different eigenspaces will expose two different multipliers of the same inner product.
-/

section
open scoped RealInnerProductSpace
open ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] (A : H →L[ℝ] H)

theorem swapAction (h : IsSelfAdjoint A) (x y : H) :
    ⟪A x, y⟫ = ⟪x, A y⟫ := by
  rw [adjointValue, isSelfAdjoint_iff'.mp h]

/-!
### Theorem 12.2 — Distinct modes are orthogonal

Suppose $`A` is self-adjoint, $`Ax=ax`, $`Ay=by` and $`a\ne b`. Prove $`\langle x,y\rangle=0`.

*Proof.* Evaluate $`\langle Ax,y\rangle` first using the equation for $`x`, then by symmetry of $`A` and the equation for $`y`.

$$`a\langle x,y\rangle=\langle Ax,y\rangle=\langle x,Ay\rangle=b\langle x,y\rangle.`

Subtract the last expression from the first and factor to obtain $`(a-b)\langle x,y\rangle=0`. Since the first factor is nonzero, the second factor vanishes.

*Reading note.* Equal eigenvalues would remove the decisive nonzero factor. For example, the identity operator has every nonzero vector as an eigenvector, including pairs with a nonzero inner product.
-/

theorem orthogonalModes (h : IsSelfAdjoint A) {x y : H} {a b : ℝ}
    (hx : A x = a • x) (hy : A y = b • y) (hab : a ≠ b) :
    ⟪x, y⟫ = 0 := by
  have e := swapAction A h x y
  rw [hx, hy, real_inner_smul_left, real_inner_smul_right] at e
  exact (mul_eq_zero.mp (show (a - b) * ⟪x, y⟫ = 0 by
    rw [sub_mul, e, sub_self])).resolve_left (sub_ne_zero.mpr hab)

/-!
### Lemma 12.3 — Preserving the perpendicular space

Suppose $`A` is self-adjoint and $`Ax=ax`. Show that $`\langle x,y\rangle=0` implies $`\langle x,Ay\rangle=0`.

*Proof.* Transfer $`A` to the first slot and substitute the known eigenvector equation.

$$`\langle x,Ay\rangle=\langle Ax,y\rangle=a\langle x,y\rangle=0.`

Thus the subspace $`x^\perp` of all vectors perpendicular to $`x` is invariant, meaning its image under $`A` lies inside the same subspace. This conclusion requires no eigenvector equation for $`y`.

*Reading note.* After finding one eigenvector we can restrict the operator to its perpendicular space. The same pairing identity continues to hold there, so the restricted operator remains symmetric.
-/

theorem invariantPlane (h : IsSelfAdjoint A) {x : H} {a : ℝ}
    (hx : A x = a • x) {y : H} (hy : ⟪x, y⟫ = 0) :
    ⟪x, A y⟫ = 0 := by
  rw [← swapAction A h, hx, real_inner_smul_left, hy, mul_zero]

/-!
### Example 12.4 — Two successive reversals

If $`Ax=-2x`, compute $`A(Ax)`.

*Solution.* Replace the inner occurrence $`Ax` by $`-2x`. By linearity, $`A(-2x)=-2Ax`. Substituting the same equation again gives

$$`A(Ax)=(-2)(-2)x=4x.`

Thus if $`x` is nonzero, a single application reverses its direction and doubles its length. Applying the operator again reverses the direction a second time and multiplies the original length by four.

*Reading note.* This calculation uses linearity alone. No orthogonality or completeness enters the argument, so the result remains valid even when the operator is asymmetric.
-/

omit [CompleteSpace H] in
theorem reflectedMode {x : H} (hx : A x = (-2 : ℝ) • x) :
    A (A x) = (4 : ℝ) • x := by
  rw [hx, map_smul, hx, smul_smul]
  norm_num

/-!
### Exercise 12.5 — Reading an eigenvalue

For a unit vector $`x` with $`Ax=ax`, prove that $`\langle Ax,x\rangle=a`.

*Hint.* Move the scalar outside the first slot and use the norm of $`x`.

*Solution.* Substitution of the eigenvector equation gives $`\langle ax,x\rangle`. By real linearity this is $`a\langle x,x\rangle=a\|x\|^2`. The unit length assumption reduces the last expression to $`a`.

This also explains the role of normalization. With an arbitrary nonzero eigenvector the same computation yields $`a\|x\|^2`. The quotient of the quadratic form by the squared norm recovers $`a` independently of the size of the eigenvector.

*Reading note.* One scalar measurement suffices once the eigenvector equation is known. A quadratic measurement alone cannot certify that equation.
-/

omit [CompleteSpace H] in
theorem energyReading {x : H} {a : ℝ} (hx : A x = a • x)
    (hu : ‖x‖ = 1) : ⟪A x, x⟫ = a := by
  rw [hx, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
  ring

/-!
### Exercise 12.6 — A sign restriction

Suppose $`\langle Az,z\rangle\ge0` for every $`z`. If a unit vector $`x` satisfies $`Ax=ax`, show $`a\ge0`.

*Hint.* Evaluate the global inequality on the unit eigenvector.

*Solution.* The hypothesis includes the choice $`z=x`. Thus $`\langle Ax,x\rangle` is nonnegative. By the unit eigenvector formula this number equals $`a`, so $`a` is nonnegative.

In particular a proposed negative eigenvalue with a unit eigenvector would immediately contradict the assumed inequality. Any nonzero eigenvector may be divided by its norm before applying this test, since scaling preserves its eigenvector equation.

*Reading note.* The sign test uses only the quadratic form hypothesis. Self-adjointness enters elsewhere to guarantee an orthonormal eigenbasis in finite dimension.
-/

omit [CompleteSpace H] in
theorem positiveMode {x : H} {a : ℝ} (hx : A x = a • x)
    (hu : ‖x‖ = 1) (hp : ∀ z, 0 ≤ ⟪A z, z⟫) : 0 ≤ a := by
  rw [← energyReading A hx hu]
  exact hp x

/-!
### Theorem 12.7 — An orthonormal eigenbasis

If $`H` has dimension $`n` and $`A` is self-adjoint, then an orthonormal basis $`e_1,\ldots,e_n` and real numbers $`d_i` exist with $`Ae_i=d_i e_i` for every $`i`.

*Proof.* Induct on $`n`, starting with the empty basis. In positive dimension the unit sphere is compact. The continuous function $`\langle Ax,x\rangle` attains a maximum $`d` there at $`u`. For $`v\perp u`, apply maximality to the normalization of $`u+tv`. After expansion this gives

$$`2t\langle Au,v\rangle+t^2(\langle Av,v\rangle-d\|v\|^2)\le0`

for every real $`t`. Small $`t` of both signs force $`\langle Au,v\rangle=0`. Taking $`v=Au-du`, which is perpendicular to $`u`, yields $`\|v\|^2=0`. Hence $`Au=du`. The invariant subspace $`u^\perp` has dimension $`n-1`. Apply induction there and adjoin $`u`.

*Reading note.* Lean obtains the basis and its list of eigenvalues from the finite-dimensional spectral theorem.
-/

theorem spectralFrame [FiniteDimensional ℝ H] (h : IsSelfAdjoint A)
    {n : ℕ} (hn : Module.finrank ℝ H = n) :
    ∃ (e : OrthonormalBasis (Fin n) ℝ H) (d : Fin n → ℝ),
      ∀ i, A (e i) = d i • e i := by
  have hs := isSelfAdjoint_iff_isSymmetric.mp h
  refine ⟨hs.eigenvectorBasis hn, hs.eigenvalues hn, fun i => ?_⟩
  exact hs.apply_eigenvectorBasis hn i

/-!
### Workshop 12.8 — Solving a shifted equation

Given $`Ax=ax` and a real shift $`t\ne a`, find $`z` with $`Az-tz=x`.

*Hint.* Look for a scalar multiple of $`x`. What is the multiplier of the shifted operator on that direction?

*Solution.* Set $`z=(a-t)^{-1}x`. Linearity gives $`Az=(a-t)^{-1}ax`. Subtracting $`tz` and collecting scalars yields

$$`Az-tz=(a-t)^{-1}(a-t)x=x.`

Cancellation is legal precisely because $`a-t` is nonzero. This calculation supplies a solution along the chosen direction regardless of the action on the other directions.

*Reading note.* A shift near $`a` produces a large factor $`1/|a-t|`. Invertibility on the whole space would require information about other directions too.
-/

omit [CompleteSpace H] in
theorem shiftedMode {x : H} {a t : ℝ} (hx : A x = a • x)
    (ht : a ≠ t) :
    let z := (a - t)⁻¹ • x
    A z - t • z = x := by
  dsimp only
  rw [map_smul, hx, smul_smul, smul_smul, ← sub_smul,
    mul_comm t, ← mul_sub, inv_mul_cancel₀ (sub_ne_zero.mpr ht), one_smul]
end

/-!
## 13. Spectrum and resolvent

Solving $`(\lambda I-T)x=y` uniformly for every $`y` calls for a bounded inverse. The question has an algebraic form useful even when there is no preferred basis. Work in a real unital Banach algebra $`A`, a complete normed real vector space with associative bilinear multiplication, identity $`1` and $`\|ab\|\leq\|a\|\|b\|`. Bounded operators on a real Banach space provide an example under composition.

A unit is an element with a two-sided multiplicative inverse. The real resolvent set $`\rho(a)` consists of scalars $`t` for which $`t1-a` is a unit. Its complement $`\sigma(a)` is the real spectrum. Whenever a norm estimate below assumes a normalized unit, this means $`\|1\|=1`. Compactness does not guarantee that the real spectrum is nonempty.

*Scope.* Real spectrum in a unital Banach algebra. Normalization is stated when used.
-/

/-!
### Lemma 13.1 — Testing zero

Prove that $`0\in\sigma(a)` exactly when $`a` is not invertible.

*Proof.* Substituting zero into $`t1-a` gives $`-a`. If $`b` is a two-sided inverse of $`a`, then $`-b` inverts $`-a` since both signs cancel. Repeating the argument with $`-a` gives the converse. Taking the negation of the unit condition proves the test.
-/

section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

lemma zeroTest (a : A) : (0 : ℝ) ∈ spectrum ℝ a ↔ ¬ IsUnit a :=
  spectrum.zero_mem_iff ℝ

/-!
### Example 13.2 — A scalar multiple of the identity

In a nontrivial algebra compute the spectrum of the scalar element $`s1`.

*Solution.* The shifted element is $`(t-s)1`. If $`t\ne s`, multiplication by $`(t-s)^{-1}1` gives the identity on either side. At $`t=s` the shifted element vanishes. Zero cannot have an inverse since multiplication by anything would still give zero, different from one. The spectrum is the singleton $`\{s\}`.
-/

theorem scalarSpectrum [Nontrivial A] (s : ℝ) :
    spectrum ℝ (algebraMap ℝ A s) = {s} :=
  spectrum.scalar_eq s

/-!
### Theorem 13.3 — Stability of inversion

Show that $`\rho(a)` is open in the real line.

*Proof.* Fix $`t\in\rho(a)` with inverse $`b=(t1-a)^{-1}`. A nearby shift factors as $`(t1-a)(1+hb)` for increment $`h`. Choose $`|h|` small enough that $`\|hb\|<1`.

The series $`\sum_{j\geq0}(-hb)^j` converges by comparison of its positive-degree terms with a geometric series and completeness. Multiplication on either side by $`1+hb` telescopes the partial sums, with remainder tending to zero. This supplies a two-sided inverse. The new shift is therefore a product of units throughout a neighborhood of $`t`.
-/

variable [CompleteSpace A]

theorem openResolvent (a : A) : IsOpen (resolventSet ℝ a) :=
  spectrum.isOpen_resolventSet a

/-!
### Exercise 13.4 — Limits of bad shifts

Show that $`\sigma(a)` is closed.

*Hint.* Identify its complement.

*Solution.* A number fails to be spectral exactly when its shift has a two-sided inverse. The nonspectral numbers are therefore the open resolvent set. A subset of the line is closed precisely when its complement is open. In particular every convergent sequence of real spectral values has a spectral limit.
-/

theorem closedSpectrum (a : A) : IsClosed (spectrum ℝ a) :=
  spectrum.isClosed a

/-!
### Theorem 13.5 — A forbidden exterior region

Assume the unit is normalized. If $`\|a\|<|t|`, show $`t\in\rho(a)`.

*Proof.* The strict inequality forces $`t\ne0`. Factor $`t1-a=t(1-t^{-1}a)`. The element $`u=t^{-1}a` has norm $`\|a\|/|t|<1`. The sum $`1+u+u^2+\cdots` converges in the algebra. Multiplication by $`1-u` from either side leaves the identity because the finite remainder $`u^{n+1}` tends to zero.

Multiplying that inverse by $`t^{-1}` gives the inverse of the original shift. This proof works in a noncommutative algebra since we only multiply powers of one element and scalars.
-/

theorem outsideSpectrum [NormOneClass A] (a : A) {t : ℝ}
    (h : ‖a‖ < ‖t‖) : t ∈ resolventSet ℝ a :=
  spectrum.mem_resolventSet_of_norm_lt h

/-!
### Exercise 13.6 — Compactness of the spectral set

Prove that the real spectrum of $`a` is compact, allowing an arbitrary norm of the unit.

*Hint.* Use closedness and bound large shifts with a convergent geometric series.

*Solution.* The spectrum is closed. For $`|t|>\|a\|\|1\|`, the geometric series argument applies in a nontrivial algebra since submultiplicativity gives $`\|1\|\geq1` there. Thus the spectrum lies in a bounded interval. A trivial algebra has empty spectrum since its sole element is also its unit. In either case closedness and boundedness in the real line imply compactness.
-/

theorem compactSpectrum (a : A) : IsCompact (spectrum ℝ a) :=
  spectrum.isCompact a

/-!
### Workshop 13.7 — Rejecting a reported spectral value

In an algebra with $`\|1\|=1`, an element $`a` has norm at most $`3`. Can a spectral value have absolute value at least $`4`?

*Hint.* Compare the spectral value with the norm before using the reported bounds.

*Solution.* Every spectral value has absolute value at most the norm. Otherwise the exterior region theorem would put it in the resolvent set. Chaining the bounds for the reported value gives $`4\leq |t|\leq\|a\|\leq3`, an impossibility. The test only excludes candidates outside the bound.
-/

theorem rejectShift [NormOneClass A] (a : A) (ha : ‖a‖ ≤ 3) (t : ℝ)
    (ht : 4 ≤ ‖t‖) : t ∉ spectrum ℝ a := by
  intro h
  have b := spectrum.norm_le_norm_of_mem h
  linarith
end

/-!
## 14. Compact operators

In finite dimensions the closure of a bounded set is compact. In infinite dimensions a bounded operator may send the unit ball onto a set that has no finite approximation at a given accuracy. When the target is complete, a linear map is compact exactly when the image of its unit ball admits such finite covers at every positive radius.

For real normed spaces $`E,F` we call a map compact near zero if it sends some neighborhood of zero into a compact subset of $`F`. A compact operator is a linear map with this property. By rescaling, each bounded set then has image contained in a compact set. A set is totally bounded if finitely many balls of any prescribed positive radius cover it. In a complete metric space this is equivalent to compactness of the closure. We use this criterion in the final workshop.

*Scope.* Real normed spaces. Completeness of the target enters the norm limit theorem.
-/

/-!
### Example 14.1 — The zero map

Prove the zero map $`E\to F` is compact.

*Solution.* Its image is contained in the singleton $`\{0\}`. Every open cover of that singleton has a member containing zero and thus a finite subcover. Take the whole domain as the neighborhood of zero. It maps into the chosen compact set, proving the claim.
-/

section
open Filter
open scoped Topology
variable {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem zeroCompact : IsCompactOperator (0 : E → F) :=
  isCompactOperator_zero

/-!
### Theorem 14.2 — Why compactness gives continuity

Let $`T:E\to F` be linear and compact. Prove it is continuous.

*Proof.* Some ball of radius $`r>0` around zero maps into a compact set. This set is bounded, so the norms of its points are bounded by some $`M>0`. For $`x\ne0`, the vector $`rx/(2\|x\|)` lies in the ball. Linearity and the bound give $`\|Tx\|\leq(2M/r)\|x\|`.

The same estimate holds at zero. Apply it to a difference of two inputs to obtain a global Lipschitz bound and therefore continuity.
-/

theorem compactContinuous (T : E →ₗ[ℝ] F) (h : IsCompactOperator T) :
    Continuous T :=
  h.continuous

/-!
### Lemma 14.3 — Adding compact operators

If $`S,T:E\to F` are compact linear maps, prove their pointwise sum is compact.

*Proof.* Take neighborhoods $`U,V` sent into compact sets $`K,L` by $`S,T` respectively. On the intersection $`U\cap V` both conditions hold. Hence the sum takes its values in $`\{k+l:k\in K,l\in L\}`. This set is compact because it is the image of the compact product $`K\times L` under continuous addition. The intersection is a neighborhood of zero.
-/

theorem compactPairSum (S T : E →L[ℝ] F) (hs : IsCompactOperator S)
    (ht : IsCompactOperator T) :
    IsCompactOperator (fun x => S x + T x) :=
  hs.add ht

/-!
### Exercise 14.4 — A bounded map before a compact one

Let $`S:E\to F` be bounded linear and $`T:F\to G` compact linear. Show $`T\circ S` is compact.

*Hint.* Pull the neighborhood for $`T` back through $`S`.

*Solution.* Choose a neighborhood $`U` of zero in $`F` with $`T(U)` contained in a compact $`K`. Since $`S` is continuous at zero and $`S(0)=0`, its preimage of $`U` is a neighborhood of zero in $`E`. Each point in that preimage is carried by $`T\circ S` into $`K`.
-/

theorem compactAfter (S : E →L[ℝ] F) (T : F →L[ℝ] G)
    (ht : IsCompactOperator T) : IsCompactOperator (T ∘ S) :=
  ht.comp_clm S

/-!
### Exercise 14.5 — A bounded map after a compact one

Suppose $`S:E\to F` is compact linear and $`T:F\to G` bounded linear. Prove $`T\circ S` is compact.

*Hint.* This time push the compact set forward.

*Solution.* For some neighborhood $`U` of zero, $`S(U)` is contained in a compact set $`K`. The continuous image $`T(K)` is compact, since pulling back any open cover of it gives an open cover of $`K` and a finite subcover pushes forward. Now $`(T\circ S)(U)` is contained in $`T(K)`, as required.
-/

theorem compactBefore (S : E →L[ℝ] F) (T : F →L[ℝ] G)
    (hs : IsCompactOperator S) : IsCompactOperator (T ∘ S) :=
  hs.clm_comp T

/-!
### Theorem 14.6 — A unit vector far from a model

For a closed proper subspace $`M` of $`E` and $`r<1`, find a unit vector outside $`M` whose distance from every $`y\in M` is at least $`r`.

*Proof.* Pick $`z` outside $`M`. Closedness gives positive distance $`d` from $`z` to $`M`. Choose $`m\in M` with $`\|z-m\|<d/s`, where $`\max(0,r)<s<1`. This is possible by the definition of infimum.

Put $`u=(z-m)/\|z-m\|`. It has norm one and cannot belong to $`M` since that would put $`z` in $`M`. For $`y\in M`, the point $`m+\|z-m\|y` belongs to $`M`. Consequently $`\|u-y\|\geq d/\|z-m\|>s>r`.
-/

theorem distantVector (M : Submodule ℝ E) (hc : IsClosed (M : Set E))
    (hp : ∃ z : E, z ∉ M) {r : ℝ} (hr : r < 1) :
    ∃ x ∉ M, ‖x‖ = 1 ∧ ∀ y ∈ M, r ≤ ‖x-y‖ :=
  riesz_lemma_of_lt_one hc hp hr

/-!
### Workshop 14.7 — Certifying a limit of approximations

Let $`F` be complete. Suppose compact operators $`T_n:E\to F` converge in operator norm to $`T`. Prove $`T` is compact.

*Hint.* Approximate the image of the entire unit ball by the image under a single $`T_n`.

*Solution.* Fix $`\varepsilon>0`. Choose $`n` with $`\|T_n-T\|<\varepsilon/2`. Compactness and scaling put the image of the unit ball under $`T_n` inside a compact set. Cover that set by finitely many balls of radius $`\varepsilon/2`.

For every input in the unit ball, the two outputs differ by less than $`\varepsilon/2`. The same centers with radius $`\varepsilon` thus cover the image under $`T`. This image is totally bounded. Its closure in the complete target is compact, as desired.
-/

theorem approximationLimit [CompleteSpace F] (T : E →L[ℝ] F)
    (U : ℕ → E →L[ℝ] F) (hu : ∀ n, IsCompactOperator (U n))
    (h : Tendsto U atTop (𝓝 T)) : IsCompactOperator T :=
  isCompactOperator_of_tendsto h (Eventually.of_forall hu)
end

/-!
## 15. Unbounded diagonal operators

Multiply the first coordinate of a sequence by one, the second by two and the third by three. Every coordinate operation is continuous. Can the collection of operations form a closed operator even though there is no common upper bound on the gains? The answer hinges on which inputs are allowed.

Work in $`c_0`, the space of real sequences $`x=(x_n)_{n\ge0}` tending to zero. Each such sequence is bounded, since its tail lies in $`[-1,1]` and its initial segment is finite. Use the supremum norm $`\|x\|_\infty=\sup_n|x_n|`. Define $`(Dx)_n=(n+1)x_n` and give the operator its maximal domain $`\mathcal D=\{x\in c_0:Dx\in c_0\}`.

A domain is dense if every vector can be approximated arbitrarily closely by vectors from the domain. An operator is closed when its graph is closed in the product of the ambient spaces. We express both properties directly through sequence coordinates, making explicit where uniform estimates and pointwise limits enter.

*Scope.* Real null sequences. Density and closedness are verified through coordinates.
-/

/-!
### Lemma 15.1 — Combining two inputs

For arbitrary real sequences $`x,y` and scalar $`a`, prove $`D(ax+y)=aDx+Dy` as sequences.

*Proof.* Equality of sequences means equality at every index. Fix $`n`. The combined input has entry $`ax_n+y_n`. Applying the prescribed multiplier to this entry gives

$$`(n+1)(ax_n+y_n)=a(n+1)x_n+(n+1)y_n.`

These are exactly the two terms in the $`n`th entry of $`aDx+Dy`. Since the calculation holds for each $`n`, the sequences agree.

*Reading note.* So far the formula makes sense even when the image grows without bound. Using it as an operator with outputs in $`c_0` requires the extra limit conditions in the domain.
-/

section
open Filter

def diagScale (x : ℕ → ℝ) (n : ℕ) := ((n : ℝ) + 1) * x n

def inDomain (x : ℕ → ℝ) :=
  Tendsto x atTop (nhds 0) ∧ Tendsto (diagScale x) atTop (nhds 0)

lemma diagLinear (x y : ℕ → ℝ) (a : ℝ) :
    diagScale (a • x + y) = a • diagScale x + diagScale y := by
  funext n
  simp only [diagScale, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-!
### Theorem 15.2 — Combining admissible inputs

If $`x,y\in\mathcal D` and $`a\in\mathbb R`, then $`ax+y\in\mathcal D`.

*Proof.* Membership gives four limits, one for each of $`x,y,Dx,Dy`. All four are zero. Continuity of multiplication by a fixed scalar and of addition shows that $`ax_n+y_n` tends to $`a\cdot0+0=0`.

By linearity, the output on this combination is $`aDx+Dy`. The same two limit laws applied to the two output sequences show it also tends to zero. Thus both conditions for membership in $`\mathcal D` hold.

*Reading note.* The zero sequence belongs to the domain since every coordinate remains zero. Closure under the displayed combinations therefore makes this a vector subspace.
-/

theorem diagDomainLinear (x y : ℕ → ℝ) (a : ℝ)
    (hx : inDomain x) (hy : inDomain y) :
    inDomain (a • x + y) := by
  unfold inDomain
  rw [diagLinear]
  constructor
  · simpa using (hx.1.const_smul a).add hy.1
  · simpa using (hx.2.const_smul a).add hy.2

/-!
### Lemma 15.3 — Cutting off a tail

For any real sequence $`x` and natural number $`k`, let $`x^{(k)}` retain the coordinates with $`n<k` and vanish at all $`n\ge k`. Then $`x^{(k)}\in\mathcal D`.

*Proof.* The truncation agrees with the constant zero sequence from index $`k` onward. This is sufficient for convergence to zero, regardless of its finitely many earlier values.

At each index $`n\ge k` the output entry is $`(n+1)\cdot0=0`. Thus the output is eventually zero as well, and both sequences meet the two limit requirements. The argument includes $`k=0`, when even the first input entry is discarded.

*Reading note.* Eventual equality with a convergent sequence preserves its limit. In Lean this rule is used once for the input and once for the output.
-/

def cutTail (x : ℕ → ℝ) (k n : ℕ) := if n < k then x n else 0

lemma cutDomain (x : ℕ → ℝ) (k : ℕ) : inDomain (cutTail x k) := by
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    simp [cutTail, not_lt.mpr hn]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    simp [diagScale, cutTail, not_lt.mpr hn]

/-!
### Theorem 15.4 — A dense domain

For every $`x\in c_0` and $`\varepsilon>0` find $`z\in\mathcal D` such that $`|x_n-z_n|\le\varepsilon/2` for all $`n`.

*Proof.* Since $`x_n\to0`, choose $`k` so that $`|x_n|<\varepsilon/2` whenever $`n\ge k`. Take $`z=x^{(k)}`, which belongs to the domain. In a retained coordinate the error is zero. In a discarded coordinate the error is $`|x_n|`, bounded by the chosen threshold.

This common bound for every $`n` gives $`\|x-z\|_\infty\le\varepsilon/2<\varepsilon`. Thus every positive-radius ball in $`c_0` around any input contains a domain vector.

*Reading note.* Choosing half the tolerance leaves room for taking a supremum. A strict bound on individual entries alone might become equality at the supremum.
-/

theorem denseDiagonal (x : ℕ → ℝ) (hx : Tendsto x atTop (nhds 0))
    {ε : ℝ} (he : 0 < ε) :
    ∃ z, inDomain z ∧ ∀ n, |x n - z n| ≤ ε / 2 := by
  obtain ⟨k, hk⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.1 hx) (ε / 2) (half_pos he))
  refine ⟨cutTail x k, cutDomain x k, fun n => ?_⟩
  by_cases hn : n < k
  · simpa [cutTail, hn] using (half_pos he).le
  · simpa [cutTail, hn, Real.dist_eq] using (hk n (le_of_not_gt hn)).le

/-!
### Example 15.5 — A missing input

Show that $`x_n=1/(n+1)` belongs to $`c_0` but lies outside $`\mathcal D`.

*Solution.* The reciprocal tends to zero. For any positive tolerance choose a natural number exceeding its reciprocal. At all larger indices the denominator $`n+1` is large enough that $`1/(n+1)` falls below the tolerance.

On the output side, every entry is $`(n+1)/(n+1)=1`. This constant sequence converges to one and cannot converge to zero by uniqueness of limits. The second requirement for domain membership therefore fails.

*Reading note.* The preceding density result applies even to this missing input. Its finite truncations converge to it in supremum norm while their images fail to converge in that norm.
-/

theorem reciprocalOutside :
    let x := fun n : ℕ => 1 / ((n : ℝ) + 1)
    Tendsto x atTop (nhds 0) ∧ ¬inDomain x := by
  refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, fun h => ?_⟩
  have H := h.2
  have e : diagScale (fun n => 1 / ((n : ℝ) + 1)) = fun _ => 1 := by
    funext n
    unfold diagScale
    field_simp
  rw [e] at H
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds H)

/-!
### Exercise 15.6 — Single-coordinate probes

Let $`e_k` have value one at index $`k` and zero elsewhere. Prove $`e_k\in\mathcal D` for every $`k`.

*Hint.* Choose a cutoff that retains the exceptional entry. Be careful about the strict inequality in the truncation.

*Solution.* Cut at $`k+1`. The exceptional coordinate $`k` survives because $`k<k+1`. At every different coordinate the original value is zero, so either retaining the coordinate or discarding it gives zero. This proves $`e_k^{(k+1)}=e_k`.

Every finite truncation belongs to the domain. Apply that result to the displayed equality to conclude that the probe is admissible.

*Reading note.* The cutoff $`k` itself would discard the entry of interest. The index convention starts at zero while the diagonal gains start at one.
-/

def spikeAt (k n : ℕ) : ℝ := if n = k then 1 else 0

theorem spikeDomain (k : ℕ) : inDomain (spikeAt k) := by
  have e : cutTail (spikeAt k) (k + 1) = spikeAt k := by
    funext n
    by_cases h : n = k
    · simp [cutTail, h]
    · simp [cutTail, spikeAt, h]
  rw [← e]
  exact cutDomain _ _

/-!
### Exercise 15.7 — No bounded gain

For any proposed real bound $`C`, find $`x\in\mathcal D` with $`|x_n|\le1` at every index and $`|(Dx)_k|>C` at some index $`k`.

*Hint.* Move a single-coordinate probe far enough along the diagonal.

*Solution.* Choose a natural number $`k>C`. The probe $`e_k` lies in the domain and has every absolute entry bounded by one. Its output at the active coordinate has absolute value $`|(k+1)\cdot1|=k+1>C`. This gives the required witness.

In supremum norm the input has norm one and the output has norm at least this large entry. Since the construction defeats every proposed bound, the diagonal operator is unbounded on its domain.

*Reading note.* Each probe has finite support. The failure of boundedness already occurs on that smaller subspace.
-/

theorem diagonalUnbounded (C : ℝ) :
    ∃ x, inDomain x ∧ (∀ n, |x n| ≤ 1) ∧ ∃ k, C < |diagScale x k| := by
  obtain ⟨k, hk⟩ := exists_nat_gt C
  refine ⟨spikeAt k, spikeDomain k, ?_, k, ?_⟩
  · intro n
    by_cases h : n = k <;> simp [spikeAt, h]
  · rw [diagScale, spikeAt, if_pos rfl, mul_one]
    exact lt_of_lt_of_le (by linarith : C < (k : ℝ) + 1) (le_abs_self _)

/-!
### Workshop 15.8 — A closed graph despite unbounded gain

Let $`x,y\in c_0`. Suppose $`u^{(j)}_n\to x_n` and $`(Du^{(j)})_n\to y_n` as $`j\to\infty` for each fixed $`n`. Prove $`x\in\mathcal D` and $`Dx=y`.

*Hint.* Fix the coordinate before taking the limit. The multiplier is constant in $`j`.

*Solution.* For fixed $`n`, continuity of multiplication gives $`(n+1)u^{(j)}_n\to(n+1)x_n`. The same sequence converges to $`y_n`. Uniqueness gives $`(Dx)_n=y_n`. This holds at every index, so $`Dx=y`. The prescribed limits of $`x_n,y_n` now give domain membership.

*Reading note.* Convergence in supremum norm implies each coordinate limit. Thus graph limits in $`c_0\times c_0` stay on the graph. The closed graph theorem for everywhere-defined operators does not apply to this proper domain.
-/

theorem diagonalGraph (u : ℕ → ℕ → ℝ) (x y : ℕ → ℝ)
    (hx : Tendsto x atTop (nhds 0)) (hy : Tendsto y atTop (nhds 0))
    (h : ∀ n, Tendsto (fun j => u j n) atTop (nhds (x n)))
    (g : ∀ n, Tendsto (fun j => diagScale (u j) n) atTop (nhds (y n))) :
    inDomain x ∧ diagScale x = y := by
  have e : diagScale x = y := by
    funext n
    exact tendsto_nhds_unique ((h n).const_mul ((n : ℝ) + 1)) (g n)
  exact ⟨⟨hx, e.symm ▸ hy⟩, e⟩
end

/-!
## 16. Two observables in the plane

Can a single state make two measurements simultaneously predictable? In a real two-dimensional model the answer can be read from two reflections. One reverses the second coordinate. The other exchanges the coordinates. Each has states with zero variance, yet the two variances always add up to one.

A state is a unit vector $`u=(a,b)` in the Euclidean plane, so $`a^2+b^2=1`. Write $`v\cdot w` for the ordinary dot product. An observable in this model is a real symmetric linear map $`A`. Define its mean $`\mu_A=u\cdot Au`, fluctuation $`v_A=Au-\mu_Au` and variance $`V_A=v_A\cdot v_A`. The variance measures the squared length of the part of the output left after removing the component along the state.

We compare $`Z(a,b)=(a,-b)` and $`X(a,b)=(b,a)`. The formulas use just real pairs. They describe a particular pair of two-state observables and illustrate how geometry imposes an uncertainty bound on their possible readings.

*Scope.* A real two-state model with the Euclidean dot product and symmetric observables.
-/

/-!
### Lemma 16.1 — Two symmetric reflections

Prove that $`Zu\cdot v=u\cdot Zv` and $`Xu\cdot v=u\cdot Xv` for all real pairs $`u,v`.

*Proof.* Write $`u=(a,b)` and $`v=(c,d)`. The first reflection changes the sign of the second coordinate, so both sides of the first identity equal $`ac-bd`.

For the second reflection, exchanging the coordinates of $`u` gives $`Xu\cdot v=bc+ad`. Exchanging the coordinates of $`v` gives $`u\cdot Xv=ad+bc`. The results agree by commutativity of addition. These are exactly the symmetry identities for the two real matrices.

*Reading note.* The fixed line of $`Z` is the horizontal axis. The fixed line of $`X` is the diagonal $`a=b`. Each formula is linear in the input coordinates.
-/

section

def planeDot (u v : ℝ × ℝ) := u.1 * v.1 + u.2 * v.2

def axisZ (u : ℝ × ℝ) := (u.1, -u.2)

def axisX (u : ℝ × ℝ) := (u.2, u.1)

theorem symmetricAxes (u v : ℝ × ℝ) :
    planeDot (axisZ u) v = planeDot u (axisZ v) ∧
    planeDot (axisX u) v = planeDot u (axisX v) := by
  simp only [axisZ, axisX, planeDot]
  constructor <;> ring

/-!
### Theorem 16.2 — Reversing the order of the reflections

Show that the two maps anticommute, meaning $`Z(Xu)=-X(Zu)` for every $`u`.

*Proof.* Start at $`u=(a,b)`. Exchanging the coordinates gives $`(b,a)`. Reversing the second coordinate then gives $`(b,-a)`. In the opposite order, the sign change gives $`(a,-b)` first. Exchanging coordinates now gives $`(-b,a)`.

These two outputs are negatives of each other coordinate by coordinate. Thus the two compositions differ by an overall factor of minus one.

*Reading note.* The compositions rotate the plane by a quarter turn in opposite directions. The identity concerns the linear maps before any measurement interpretation is assigned to their outputs.
-/

theorem incompatibleAxes (u : ℝ × ℝ) :
    axisZ (axisX u) = -axisX (axisZ u) := by
  ext <;> simp [axisZ, axisX]

/-!
### Theorem 16.3 — A circle of mean readings

For every unit state $`u`, show that $`\mu_Z^2+\mu_X^2=1`.

*Proof.* Taking the dot products with $`u=(a,b)` gives $`\mu_Z=a^2-b^2` and $`\mu_X=2ab`. Expand their squared sum.

$$`(a^2-b^2)^2+(2ab)^2=a^4+2a^2b^2+b^4=(a^2+b^2)^2.`

The right side equals one by normalization. Thus the ordered pair of mean readings lies on a unit circle. A mean of absolute value one for either reflection forces the other mean to vanish.

*Reading note.* The polynomial identity itself holds for every pair. The assumption of a unit state enters only when assigning radius one to the circle.
-/

def obsMean (A : ℝ × ℝ → ℝ × ℝ) (u : ℝ × ℝ) := planeDot u (A u)

theorem meanCircle (u : ℝ × ℝ) (h : planeDot u u = 1) :
    obsMean axisZ u ^ 2 + obsMean axisX u ^ 2 = 1 := by
  calc
    _ = planeDot u u ^ 2 := by
      unfold obsMean planeDot axisZ axisX
      ring
    _ = 1 := by rw [h, one_pow]

/-!
### Lemma 16.4 — Computing a variance from its mean

Suppose $`u\cdot u=1` and $`Au\cdot Au=1`. Prove $`V_A=1-\mu_A^2`.

*Proof.* The fluctuation is $`Au-\mu_Au`. Expanding its squared length yields

$$`V_A=Au\cdot Au-2\mu_A(u\cdot Au)+\mu_A^2(u\cdot u).`

The middle pairing is the mean itself. Both self-pairings are one, so this simplifies to $`1-2\mu_A^2+\mu_A^2=1-\mu_A^2`.

*Reading note.* Only the lengths of this input and its output are needed in the calculation. Both of our reflections preserve length at every input.
-/

def fluctuation (A : ℝ × ℝ → ℝ × ℝ) (u : ℝ × ℝ) :=
  A u - obsMean A u • u

def obsVar (A : ℝ × ℝ → ℝ × ℝ) (u : ℝ × ℝ) :=
  planeDot (fluctuation A u) (fluctuation A u)

lemma varianceReading (A : ℝ × ℝ → ℝ × ℝ) (u : ℝ × ℝ)
    (hu : planeDot u u = 1) (ha : planeDot (A u) (A u) = 1) :
    obsVar A u = 1 - obsMean A u ^ 2 := by
  calc
    _ = planeDot (A u) (A u) - 2 * obsMean A u ^ 2 +
        obsMean A u ^ 2 * planeDot u u := by
      simp only [obsVar, fluctuation, obsMean, planeDot,
        Prod.snd_sub, Prod.fst_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    _ = _ := by rw [hu, ha]; ring

/-!
### Example 16.5 — A perfectly predictable axis

Find $`V_Z` and $`V_X` at the state $`u=(1,0)`.

*Solution.* The first reflection fixes the state. Thus $`\mu_Z=u\cdot u=1`, and the fluctuation $`Zu-\mu_Zu` vanishes. Its squared length is zero.

The second reflection sends $`u` to $`(0,1)`, perpendicular to $`u`. Consequently $`\mu_X=0` and the whole output remains in the fluctuation. Its squared length equals one. Therefore

$$`V_Z=0,\qquad V_X=1.`

*Reading note.* This state exhibits the extreme split between the two variances. It also shows why a strictly positive lower bound on their product could not hold for all states in this model.
-/

theorem axisState :
    obsVar axisZ (1, 0) = 0 ∧ obsVar axisX (1, 0) = 1 := by
  norm_num [obsVar, fluctuation, obsMean, planeDot, axisZ, axisX]

/-!
### Exercise 16.6 — A fixed total uncertainty

Prove that $`V_Z+V_X=1` for every unit state.

*Hint.* Check the output lengths first, then use the circle of mean readings.

*Solution.* For $`u=(a,b)` the squared length of $`Zu` is $`a^2+(-b)^2=1`. That of $`Xu` is $`b^2+a^2=1`. The variance formula applies to both outputs.

$$`V_Z+V_X=(1-\mu_Z^2)+(1-\mu_X^2)=2-(\mu_Z^2+\mu_X^2).`

The circle identity makes the parenthesized sum one. The total variance is therefore one for every unit input, including the two coordinate directions and the diagonals.

*Reading note.* Decreasing either variance by a given amount forces an equal increase in the other.
-/

theorem totalUncertainty (u : ℝ × ℝ) (h : planeDot u u = 1) :
    obsVar axisZ u + obsVar axisX u = 1 := by
  have hz : planeDot (axisZ u) (axisZ u) = 1 := by
    simpa [planeDot, axisZ] using h
  have hx : planeDot (axisX u) (axisX u) = 1 := by
    simpa [planeDot, axisX, add_comm] using h
  rw [varianceReading _ _ h hz, varianceReading _ _ h hx]
  linarith [meanCircle u h]

/-!
### Exercise 16.7 — At least one large variance

Show that every unit state obeys $`V_Z\ge1/2` or $`V_X\ge1/2`.

*Hint.* Negate both alternatives and add the resulting inequalities.

*Solution.* Suppose there were a unit input for which both variances were strictly below one half. Adding those two strict inequalities would give $`V_Z+V_X<1`. But the sum is exactly one for every unit state, a contradiction.

This proves the claimed alternative. It allows equality on the boundary. If one variance is exactly one half, the fixed sum forces the other to equal one half as well.

*Reading note.* The conclusion applies to every unit direction, even though no single one of the two variances has a positive lower bound by itself.
-/

theorem varianceThreshold (u : ℝ × ℝ) (h : planeDot u u = 1) :
    1 / 2 ≤ obsVar axisZ u ∨ 1 / 2 ≤ obsVar axisX u := by
  by_contra! h'
  linarith [totalUncertainty u h]

/-!
### Workshop 16.8 — A covariance inequality

For any two observables $`A,B` in this model define their covariance at $`u` by $`v_A\cdot v_B`. Prove $`(v_A\cdot v_B)^2\le V_A V_B`.

*Hint.* Write the two fluctuations as coordinate pairs. Subtract the squared dot product from the product of squared lengths.

*Solution.* Put $`v_A=(a,b)` and $`v_B=(c,d)`. Expanding and cancelling like terms gives

$$`(a^2+b^2)(c^2+d^2)-(ac+bd)^2=(ad-bc)^2.`

The right side is a real square and hence nonnegative. Substituting the definitions of the variances and covariance gives the inequality.

*Reading note.* Lean proves the coordinate identity for the fluctuations of arbitrary maps. Its interpretation as a covariance bound uses the stated observable model.
-/

theorem covarianceBound (A B : ℝ × ℝ → ℝ × ℝ) (u : ℝ × ℝ) :
    planeDot (fluctuation A u) (fluctuation B u) ^ 2 ≤
      obsVar A u * obsVar B u := by
  let v := fluctuation A u
  let w := fluctuation B u
  change planeDot v w ^ 2 ≤ planeDot v v * planeDot w w
  unfold planeDot
  linarith [sq_nonneg (v.1 * w.2 - v.2 * w.1)]
end

end Operators
