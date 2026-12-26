-- Adapted and expanded from the third-year Lean formalizations in AItoBit/mathematics
-- at 18864285e68a6fa27bd9a294659cf79518f14324, Apache-2.0.
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathBooks.Operations

/-!
# Operations Research

A depot has a candidate shipping plan and a rival bids one dollar less. Can we tell
which proposal is optimal without enumerating every possible shipment? This course
builds short, independently checkable arguments about decisions.

Reading routes. For optimization follow Chapters 1 through 6. For uncertainty take
1, 7, 8, 9 and 10. For a workshop on certificates compare the equality tests in
2, 4, 5 and 9. Try to produce both a feasible decision and a bound on every rival.

Prerequisites. We use algebra, inequalities, finite sums and induction. Plans have
real-valued costs unless stated otherwise. A feasible plan satisfies every constraint.
An optimum is a feasible plan at least as good as every feasible rival. Maximize
rewards and minimize costs. Keep this direction in view when reading the inequalities.

## 1. Decisions under measurement error

A model consists here of a predicate F deciding feasibility and a score assigned to
each decision. Its score can differ from the actual reward. Suppose both scores
differ by at most ε at each feasible decision and the model has a maximizer x.

Theorem. No feasible rival earns more than the true reward of x plus twice ε.

Proof. For any feasible y increase its model score by ε to bound its true reward
above. Optimality lets us replace the model score at y by the one at x. Finally
the latter is at most the true reward at x plus another ε. Both comparisons matter.
-/

theorem reward_error {D : Type*} (F : D → Prop) (model actual : D → ℝ)
    (ε : ℝ) (err : ∀ y, F y → |actual y - model y| ≤ ε)
    (x : D) (hx : F x) (opt : ∀ y, F y → model y ≤ model x) :
    ∀ y, F y → actual y ≤ actual x + 2 * ε := by
  intro y hy
  linarith [(abs_le.mp (err y hy)).2, (abs_le.mp (err x hx)).1, opt y hy]

/-!
Exercise. Verify both error bounds, the model tie and the reward gap of twice ε
for two actual rewards −ε and ε with both model scores zero and ε nonnegative.

Hint. Give two feasible decisions identical model scores.

Solution. Both scores are zero. Award one decision −ε and the other ε.
Both errors have magnitude ε. Picking the first decision loses exactly twice ε.

Scope. This bound requires a common feasible set. A mistaken feasibility test can
exclude the actual winner altogether.
-/

theorem error_attained {ε : ℝ} (h : 0 ≤ ε) :
    |(-ε) - 0| ≤ ε ∧ |ε - 0| ≤ ε ∧ (0 : ℝ) ≤ 0 ∧ ε - (-ε) = 2 * ε := by
  simp [abs_of_nonneg h]
  ring

/-!
## 2. A production bound and its price

A workshop makes x small kits and y large ones. The two capacity constraints are
2x + y ≤ 8 and x + 2y ≤ 7. Revenue is 5x + 4y. A dual certificate assigns nonnegative
prices to capacities so their combined use covers the revenue of every product.

Lemma. The unused capacity, or slack, is exactly the nonnegative amount that turns
an inequality into an equality.

Proof. Given a ≤ b, take s = b − a. Conversely a + s = b with nonnegative s implies a ≤ b.
-/

theorem slack_equivalence (a b : ℝ) :
    a ≤ b ↔ ∃ s : ℝ, 0 ≤ s ∧ a + s = b := by
  constructor
  · intro h
    exact ⟨b - a, sub_nonneg.mpr h, by ring⟩
  · rintro ⟨s, hs, he⟩
    linarith

/-!
Theorem. The revenue is at most 23 even if negative production were allowed.
Among nonnegative plans only (3,2) attains 23.

Proof. Twice the first constraint plus the second gives 5x + 4y ≤ 23. Equality
forces both slacks to vanish because their prices are positive. Subtract the
two equalities to get x − y = 1, then substitute to obtain y = 2. The proposed
plan is nonnegative, meets both bounds and earns 23.
-/

theorem kit_bound {x y : ℝ} (a : 2*x + y ≤ 8) (b : x + 2*y ≤ 7) :
    5*x + 4*y ≤ 23 ∧ (5*x + 4*y = 23 → x = 3 ∧ y = 2) := by
  constructor
  · linarith
  · intro h
    constructor <;> linarith

theorem kit_plan :
    (0:ℝ) ≤ 3 ∧ (0:ℝ) ≤ 2 ∧ (2:ℝ)*3 + 2 = 8 ∧
    (3:ℝ) + 2*2 = 7 ∧ (5:ℝ)*3 + 4*2 = 23 := by norm_num

/-!
Workshop. Raise the first capacity by δ. When can the same prices certify an optimum?

Hint. Keep both constraints tight and solve again.

Solution. The intersection moves to (3 + 2δ/3, 2 − δ/3), nonnegative for δ between
−9/2 and 6. Revenue there is 23 + 2δ. The old weighted sum gives this very upper
bound for all rivals, so the first resource is worth two per extra unit on this interval.

Scope. We certify optimality throughout the stated interval. Prices beyond it need
a new feasibility check.
-/

theorem kit_price (δ : ℝ) (lo : -(9/2) ≤ δ) (hi : δ ≤ 6) :
    let x := 3 + 2*δ/3
    let y := 2 - δ/3
    0 ≤ x ∧ 0 ≤ y ∧ 2*x + y = 8 + δ ∧ x + 2*y = 7 ∧ 5*x + 4*y = 23 + 2*δ ∧
    ∀ u v : ℝ, 2*u + v ≤ 8 + δ → u + 2*v ≤ 7 → 5*u + 4*v ≤ 23 + 2*δ := by
  dsimp only
  refine ⟨by linarith, by linarith, by ring, by ring, by ring, ?_⟩
  intro u v ha hb
  linarith

/-!
## 3. Following an edge

In a simplex dictionary increasing one variable by t changes the basic variables
to bᵢ − aᵢt. Each must stay nonnegative. At t = 0 all bᵢ are nonnegative.

Theorem. If row r has the smallest ratio bᵣ/aᵣ among positive aᵢ, that ratio gives
a feasible step. Row r reaches zero and no larger step is feasible.

Proof. For positive aᵢ multiply the ratio inequality by aᵢ. For other rows a
nonnegative step can only increase their values. Row r now has zero slack.
Every feasible t satisfies aᵣt ≤ bᵣ, giving the claimed maximality.
-/

variable {I : Type*}

theorem minimum_ratio_step (a b : I → ℝ) (r : I) (hr : 0 < a r)
    (hb : ∀ i, 0 ≤ b i) (hmin : ∀ i, 0 < a i → b r / a r ≤ b i / a i) :
    (∀ i, 0 ≤ b i - a i * (b r / a r)) ∧
    b r - a r * (b r / a r) = 0 ∧
    (∀ t : ℝ, (∀ i, 0 ≤ b i - a i * t) → t ≤ b r / a r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : 0 < a i
    · have hh := (le_div_iff₀ hi).mp (hmin i hi)
      linarith only [hh]
    · have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (div_nonneg (hb r) hr.le)
      linarith only [hh, hb i]
  · rw [mul_div_cancel₀ _ hr.ne', sub_self]
  · intro t ht
    exact (le_div_iff₀ hr).mpr (by linarith only [ht r])

/-!
Lemma. If a finite dictionary objective is z plus a sum of nonpositive reduced
costs times nonnegative variables, the objective never exceeds z.

Proof. Each summand is nonpositive, so their sum is nonpositive. Add z.
-/

theorem reduced_cost_bound [Fintype I] (z : ℝ) (c x : I → ℝ)
    (hc : ∀ i, c i ≤ 0) (hx : ∀ i, 0 ≤ x i) :
    z + (∑ i, c i * x i) ≤ z := by
  have h : (∑ i, c i * x i) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hc i) (hx i)
  linarith

/-!
Exercise. Reverse the calculation for a dual step where slacks are cᵢ + t aᵢ.

Hint. Which sign of aᵢ limits movement now?

Solution. Only negative aᵢ limit the step. Compare cᵢ/(−aᵢ) on those rows.
At a minimizing row the new slack is zero. The other negative rows stay nonnegative
by the ratio comparison, while the remaining rows cannot decrease. The minimizing
row bounds every feasible step above.

Scope. These are local pivot tests. They allow ties and zero steps.
-/

theorem dual_simplex_ratio_step (a c : I → ℝ) (r : I)
    (ha : a r < 0) (hc : ∀ i, 0 ≤ c i)
    (hmin : ∀ i, a i < 0 → c r / (-a r) ≤ c i / (-a i)) :
    (∀ i, 0 ≤ c i + (c r / (-a r)) * a i) ∧
    c r + (c r / (-a r)) * a r = 0 ∧
    (∀ t : ℝ, (∀ i, 0 ≤ c i + t * a i) → t ≤ c r / (-a r)) := by
  have hr : 0 < -a r := neg_pos.mpr ha
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : a i < 0
    · have h := (le_div_iff₀ (neg_pos.mpr hi)).mp (hmin i hi)
      linarith only [h]
    · exact add_nonneg (hc i) (mul_nonneg (div_nonneg (hc r) hr.le) (le_of_not_gt hi))
  · have hh := div_mul_cancel₀ (c r) hr.ne'
    linarith only [hh]
  · intro t ht
    exact (le_div_iff₀ hr).mpr (by linarith only [ht r])

/-!
## 4. Shipments and networks

Consider two sources and two destinations. Shipping one unit on each of the
four routes costs 2, 5, 4 and 3 respectively in row order. Let the shipments be
a, b, c and d. Row totals are 4 and 6, column totals are 5 and 5.

Lemma. Under these balances total cost is 27 + 4b.

Proof. The first row gives a = 4 − b. The first column gives c = 1 + b,
and the second row gives d = 5 − b. Substitution yields the formula.
-/

theorem transport_identity {a b c d : ℝ}
    (r : a + b = 4) (s : c + d = 6) (t : a + c = 5) :
    2*a + 5*b + 4*c + 3*d = 27 + 4*b := by linarith

/-!
Exercise. Exhibit a cheapest feasible plan and certify it against all rivals.

Hint. Avoid the expensive upper-right route.

Solution. Set b to zero. The remaining entries are 4, 1 and 5, which meet
both column demands. Every rival has b nonnegative, so the identity bounds
its cost below by 27. The plan attains that cost.
-/

theorem transport_optimum :
    (4:ℝ) + 0 = 4 ∧ (1:ℝ) + 5 = 6 ∧ (4:ℝ) + 1 = 5 ∧ (0:ℝ) + 5 = 5 ∧
    (2:ℝ)*4 + 5*0 + 4*1 + 3*5 = 27 ∧
    ∀ a b c d : ℝ, 0 ≤ b → a + b = 4 → c + d = 6 → a + c = 5 →
      27 ≤ 2*a + 5*b + 4*c + 3*d := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro a b c d hb r s t
  rw [transport_identity r s t]
  linarith

/-!
Theorem. Give each vertex a potential. If each edge cost is at least the potential
increase along it, the cost of a path is at least the difference of endpoint potentials.

Proof. Encode a path by a list of subsequent vertices starting at u. The empty
path costs zero and ends at u. For the first edge add its bound to the inductive
bound for the suffix. The intermediate potential cancels.

Scope. Costs may be negative. The inequality is required on the traversed edges only.
-/

variable {V : Type*}

noncomputable def pathCost (c : V → V → ℝ) (u : V) : List V → ℝ
  | [] => 0
  | v :: vs => c u v + pathCost c v vs

def valid (c : V → V → ℝ) (p : V → ℝ) (u : V) : List V → Prop
  | [] => True
  | v :: vs => p v - p u ≤ c u v ∧ valid c p v vs

theorem path_bound (c : V → V → ℝ) (p : V → ℝ) (u : V) (vs : List V)
    (h : valid c p u vs) : p (vs.getLastD u) - p u ≤ pathCost c u vs := by
  induction vs generalizing u with
  | nil => simp [pathCost]
  | cons v vs ih =>
    rw [valid] at h
    rw [pathCost, List.getLastD_cons]
    linarith [h.1, ih v h.2]

/-!
## 5. Decisions in stages

A state s stores all information needed for future choices. Write step n s t c
when a move from s to t costs c and leaves n further decisions. A trajectory either
stops at zero cost when no decisions remain or takes one move and pays for the tail.
-/

inductive Trajectory {S : Type*} (step : ℕ → S → S → ℕ → Prop) :
    ℕ → S → ℕ → Prop
  | stop (s : S) : Trajectory step 0 s 0
  | advance {n : ℕ} {s t : S} {c tail : ℕ} :
      step n s t c → Trajectory step n t tail → Trajectory step (n + 1) s (c + tail)

/-!
Theorem. A proposed cost function vanishing at the terminal stage and bounded by
the first cost plus the proposed continuation cost for every allowed move gives
a lower bound on every complete trajectory.

Proof. Induct on the trajectory. The terminal assertion is the prescribed zero.
For an advance use the move inequality, then increase the continuation value to
the actual cost of the tail by induction.
-/

theorem bellman_lower_bound {S : Type*} {step : ℕ → S → S → ℕ → Prop}
    (value : ℕ → S → ℕ) (terminal : ∀ s, value 0 s = 0)
    (lower : ∀ n s t c, step n s t c → value (n + 1) s ≤ c + value n t)
    {n s cost} (path : Trajectory step n s cost) : value n s ≤ cost := by
  induction path with
  | stop s => rw [terminal]
  | @advance n s t c tail edge _ ih =>
    exact (lower n s t c edge).trans (Nat.add_le_add_left ih c)

/-!
Workshop. Show that a tight move at every nonterminal state makes the proposed
values attainable, again assuming zero terminal values.

Hint. Induct on the number of moves with the current state left arbitrary.

Solution. At zero moves stop. Otherwise take a tight move. Apply induction at
its destination and prepend the chosen move. Its equality gives the desired cost.

Scope. The two tests together establish optimality for finite horizons and natural
costs. Attainment alone gives only a feasible trajectory.
-/

theorem bellman_attainment {S : Type*} {step : ℕ → S → S → ℕ → Prop}
    (value : ℕ → S → ℕ) (terminal : ∀ s, value 0 s = 0)
    (tight : ∀ n s, ∃ t c, step n s t c ∧ value (n + 1) s = c + value n t)
    (n : ℕ) (s : S) : Trajectory step n s (value n s) := by
  induction n generalizing s with
  | zero => rw [terminal]; exact .stop s
  | succ n ih =>
    obtain ⟨t, c, edge, hv⟩ := tight n s
    rw [hv]
    exact .advance edge (ih t)

/-!
## 6. Switches, exclusions and search

Represent a decision by a Boolean. Its bit is one for true and zero for false.

Lemma. Requiring a to imply b is equivalent to ordering their bits. Mutual
exclusion is equivalent to the sum of the bits being at most one.

Proof. Of the four possible pairs, only true and false violate the order,
and only two true values violate the sum bound. These are precisely the
forbidden cases for implication and exclusion respectively.
-/

def bit (b : Bool) : ℕ := if b then 1 else 0

theorem contingent_iff (a b : Bool) :
    bit a ≤ bit b ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

theorem mutually_exclusive_iff (a b : Bool) :
    bit a + bit b ≤ 1 ↔ ¬ (a = true ∧ b = true) := by
  cases a <;> cases b <;> decide

/-!
Exercise. Encode a choice between two rational inequalities using one switch.
Suppose adding M to either right side makes its inequality true.

Hint. Let the switch and its complement multiply M in opposite rows.

Solution. If the first inequality holds, set the bit to zero. This preserves
the first row and relaxes the second. If the second holds, set the bit to one.
Conversely one of the multipliers is zero, so a feasible switch enforces at
least one original row.
-/

theorem either_or_bigM (lhs₁ rhs₁ lhs₂ rhs₂ M : ℚ)
    (h₁ : lhs₁ ≤ rhs₁ + M) (h₂ : lhs₂ ≤ rhs₂ + M) :
    (lhs₁ ≤ rhs₁ ∨ lhs₂ ≤ rhs₂) ↔
      ∃ y : Bool, lhs₁ ≤ rhs₁ + M * (bit y : ℚ) ∧
        lhs₂ ≤ rhs₂ + M * (1 - (bit y : ℚ)) := by
  constructor
  · rintro (h | h)
    · exact ⟨false, by simpa [bit] using h, by simpa [bit] using h₂⟩
    · exact ⟨true, by simpa [bit] using h₁, by simpa [bit] using h⟩
  · rintro ⟨y, hy₁, hy₂⟩
    cases y
    · exact Or.inl (by simpa [bit] using hy₁)
    · exact Or.inr (by simpa [bit] using hy₂)

/-!
Example. A search heuristic for minimization retains the smaller of its best
cost and the next trial. Appending a trial cannot worsen the result.

Proof. Run through the original list first. Folding the final one-element
list takes a single minimum with the new cost. This is bounded by the previous
best even when the new trial is worse.

Scope. Monotone improvement does not imply a globally optimal search result.
-/

def bestSoFar (initial : ℕ) (trials : List ℕ) : ℕ :=
  trials.foldl min initial

theorem bestSoFar_append (initial next : ℕ) (trials : List ℕ) :
    bestSoFar initial (trials ++ [next]) = min (bestSoFar initial trials) next := by
  simp [bestSoFar, List.foldl_append]

theorem bestSoFar_never_worsens (initial next : ℕ) (trials : List ℕ) :
    bestSoFar initial (trials ++ [next]) ≤ bestSoFar initial trials := by
  rw [bestSoFar_append]
  exact min_le_left _ _

/-!
## 7. Games and the price of information

A row player wins one unit on matching actions and loses one on a mismatch.
The players act independently. Write p and q for their respective probabilities
of the first action. Weight the four payoffs by their joint probabilities.

Theorem. The expected reward factors as (2p − 1)(2q − 1). Either player can
force expectation zero by using a fair coin. Thus the fair pair is an equilibrium.

Proof. Add the probabilities of the two matches and subtract those of the two
mismatches. Collect the terms in p and q to get the product. If either factor
vanishes so does the expected reward. In particular with one fair player the
other gains nothing from changing strategy.
-/

noncomputable def gain (p q : ℝ) :=
  p*q + (1-p)*(1-q) - p*(1-q) - (1-p)*q

theorem gain_factor (p q : ℝ) : gain p q = (2*p-1)*(2*q-1) := by
  unfold gain
  ring

theorem fair_pair (p q : ℝ) : gain p (1/2) = 0 ∧ gain (1/2) q = 0 := by
  rw [gain_factor, gain_factor]
  constructor <;> ring

/-!
Exercise. A project pays 6 in good weather and −4 otherwise. Doing nothing
pays zero. Give the investment threshold and bound the advantage of knowing
the weather in advance.

Hint. Write p for the chance of good weather. With perfect information invest
only in good weather.

Solution. The expected project reward is 10p − 4, nonnegative exactly when
p ≥ 2/5. Perfect information pays 6p. This dominates zero since p is nonnegative
and dominates 10p − 4 since p ≤ 1. Its advantage is at most 12/5. Below the
threshold use 6p ≤ 12/5, and above it use 4 − 4p ≤ 12/5.

Scope. These are one-period, risk-neutral decisions.
-/

theorem invest_threshold (p : ℝ) :
    0 ≤ 6*p - 4*(1-p) ↔ 2/5 ≤ p := by constructor <;> intro h <;> linarith

theorem information_value (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    0 ≤ 6*p - max 0 (10*p - 4) ∧ 6*p - max 0 (10*p - 4) ≤ 12/5 := by
  rcases le_total 0 (10*p - 4) with h | h
  · rw [max_eq_right h]
    constructor <;> linarith
  · rw [max_eq_left h]
    constructor <;> linarith

/-!
## 8. Repeated decisions and state probabilities

A machine is either running or down. Each period a running machine fails
with probability 1/5 and a down machine is repaired with probability 3/5.
The next state depends only on the present state. Such a process is called
a Markov chain. If p is the chance of running now, the next chance is
(4/5)p + (3/5)(1 − p) by conditioning on the current state.

Theorem. The update preserves the unit interval. Its unique fixed point is 3/4,
and after n periods the initial deviation from 3/4 is multiplied by (1/5) to
the power n.

Proof. The update is 3/5 + p/5, between 3/5 and 4/5 for a probability p.
Equating it to p gives 4p = 3. Subtracting 3/4 from the update divides the
previous deviation by five. At zero steps the factor is one. Multiplying it
by another fifth gives the induction step.
-/

noncomputable def running (p : ℝ) := 4/5*p + 3/5*(1-p)

theorem running_probability {p : ℝ} (h : 0 ≤ p) (k : p ≤ 1) :
    0 ≤ running p ∧ running p ≤ 1 := by
  unfold running
  constructor <;> linarith

theorem stationary (p : ℝ) : running p = p ↔ p = 3/4 := by
  unfold running
  constructor <;> intro h <;> linarith

theorem mixing (p : ℝ) (n : ℕ) :
    running^[n] p - 3/4 = (1/5 : ℝ)^n * (p - 3/4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    unfold running at *
    linear_combination ih / 5

/-!
Workshop. Suppose a controller receives reward r now and discounts a future
bound w by a factor β between zero and one. If every action satisfies
r + βw ≤ v, prove that a two-step policy starting from v earns at most v
including the discounted terminal bound.

Hint. Apply the second inequality inside the first with the correct sign.

Solution. Multiply the second bound by the nonnegative discount and add the
first reward. The combined expression is r₀ + βr₁ + β²w₂. The first
inequality bounds it by v. Only nonnegativity of β is used.

Scope. This is a finite policy bound along a given path. No infinite-horizon
limit is taken.
-/

theorem two_stage_bound {β r₀ r₁ v w₁ w₂ : ℝ} (hβ : 0 ≤ β)
    (a : r₀ + β*w₁ ≤ v) (b : r₁ + β*w₂ ≤ w₁) :
    r₀ + β*r₁ + β^2*w₂ ≤ v := by
  linarith only [a, mul_le_mul_of_nonneg_left b hβ]

/-!
## 9. Inventory and nonlinear costs

Demand is d units per time, each order costs K to place, the purchase price
is c per unit and holding costs h per unit per time. With batch size Q and
instant replenishment, d/Q orders are needed per unit time. Stock falls
linearly from Q to zero, with average Q/2. Define q as the positive square
root of 2dK/h.
-/

noncomputable def eoqCost (d K c h Q : ℝ) : ℝ :=
  d * K / Q + d * c + h * Q / 2

noncomputable def eoq (d K h : ℝ) : ℝ := Real.sqrt (2 * d * K / h)

/-!
Lemma. For positive d, K, h and Q the excess cost over ordering q is
h(Q − q)²/(2Q).

Proof. The purchase terms cancel. Substitute dK = hq²/2 into both remaining
costs. Multiplying their difference by 2Q gives h times q² + Q² − 2Qq.
Factor the square and divide by the positive 2Q.
-/

theorem eoq_cost_gap {d K h Q : ℝ} (hd : 0 < d) (hK : 0 < K)
    (hh : 0 < h) (hQ : 0 < Q) (c : ℝ) :
    eoqCost d K c h Q - eoqCost d K c h (eoq d K h) =
      h * (Q - eoq d K h) ^ 2 / (2 * Q) := by
  let q := eoq d K h
  have hr : 0 < 2 * d * K / h := by positivity
  have hq : 0 < q := Real.sqrt_pos.2 hr
  have hsq : q ^ 2 = 2 * d * K / h := Real.sq_sqrt hr.le
  have hbalance : h * q ^ 2 = 2 * d * K := by
    rw [hsq]
    field_simp
  change eoqCost d K c h Q - eoqCost d K c h q = h * (Q - q) ^ 2 / (2 * Q)
  unfold eoqCost
  field_simp
  linear_combination (Q - q) * hbalance

/-!
Exercise. Prove that q is the unique optimal positive batch, for any unit price.

Hint. Determine when the cost gap can be zero.

Solution. The denominator is positive and the square is nonnegative, so the gap
is nonnegative. It vanishes exactly when Q − q is zero because h is positive.
Substituting Q = q also gives equality immediately.

Scope. This calculation assumes a continuous batch size and no backorders.
-/

theorem eoq_unique_optimum {d K h Q : ℝ} (hd : 0 < d) (hK : 0 < K)
    (hh : 0 < h) (hQ : 0 < Q) (c : ℝ) :
    eoqCost d K c h (eoq d K h) ≤ eoqCost d K c h Q ∧
      (eoqCost d K c h Q = eoqCost d K c h (eoq d K h) ↔ Q = eoq d K h) := by
  have hgap := eoq_cost_gap hd hK hh hQ c
  constructor
  · have h : 0 ≤ h * (Q - eoq d K h) ^ 2 / (2 * Q) := by positivity
    linarith
  · constructor
    · intro he
      have hz : h * (Q - eoq d K h) ^ 2 / (2 * Q) = 0 := by linarith
      have hsq : (Q - eoq d K h) ^ 2 = 0 :=
        (mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right (by positivity))).resolve_left hh.ne'
      nlinarith
    · intro he
      rw [he]

/-!
## 10. Simulating a single server

A discrete simulation can represent the xth of m equal subintervals of the
unit interval by its midpoint (x + 1/2)/m. We use exact rational timestamps.

Lemma. For a natural index x below m the midpoint lies strictly between
the cell boundaries and strictly below one.

Proof. Since x is nonnegative, m is positive. Divide x < x + 1/2 < x + 1 by
m. The upper endpoint is at most one because x + 1 ≤ m.
-/

def intervalMidpoint (m x : ℕ) : ℚ := ((x : ℚ) + 1 / 2) / m

theorem interval_midpoint_bounds {m x : ℕ} (hx : x < m) :
    (x : ℚ) / m < intervalMidpoint m x ∧
      intervalMidpoint m x < ((x : ℚ) + 1) / m ∧ intervalMidpoint m x < 1 := by
  have hm : (0 : ℚ) < m := by exact_mod_cast (Nat.zero_lt_of_lt hx)
  have hxm : (x : ℚ) + 1 ≤ m := by exact_mod_cast hx
  unfold intervalMidpoint
  refine ⟨(div_lt_div_iff_of_pos_right hm).2 (by linarith),
    (div_lt_div_iff_of_pos_right hm).2 (by linarith), ?_⟩
  apply (div_lt_iff₀ hm).2
  linarith

/-!
Exercise. A customer arrives at time a and the server becomes available at
time b. Check the first-come, first-served start and derive the waiting time.

Hint. Consider which event occurs later.

Solution. Service starts at the maximum of a and b, which is at least both
times. If b ≤ a the wait is zero. Otherwise the wait is b − a. These cases
combine as the positive part of b − a.
-/

theorem fcfs_start_constraints (available arrival : ℚ) :
    arrival ≤ max arrival available ∧ available ≤ max arrival available :=
  ⟨le_max_left _ _, le_max_right _ _⟩

theorem fcfs_wait_identity (available arrival : ℚ) :
    max arrival available - arrival = max 0 (available - arrival) := by
  by_cases h : available ≤ arrival
  · rw [max_eq_left h, max_eq_left (by linarith)]
    ring
  · have ha : arrival ≤ available := le_of_not_ge h
    rw [max_eq_right ha, max_eq_right (by linarith)]

/-!
Example. Three customers arrive at 0, 1 and 5. Their service times are 3, 1 and 2.
Starting empty at time zero they finish at 3, 4 and 7, with total waiting time 2.

Proof. The first starts immediately. The second waits from 1 to 3, and the third
finds an idle server at 5. Add each service time to its start and sum the waits.

Scope. This verifies a deterministic trace. It estimates no stationary waiting-time law.
-/

theorem server_trace :
    let a := max (0:ℚ) 0
    let b := max 1 (a+3)
    let c := max 5 (b+1)
    a+3 = 3 ∧ b+1 = 4 ∧ c+2 = 7 ∧ a + (b-1) + (c-5) = 2 := by norm_num

end MathBooks.Operations
