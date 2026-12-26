import Std

namespace MathBooks.LinearOptimization

/-!
# Linear Optimization

A feasible plan respects every constraint. Its objective is the quantity we
want to maximize. An optimal plan is feasible and scores at least as highly
as every feasible competitor. A certificate is information another person can
use to check the claim without repeating the search.

We use rational coefficients and rational decisions. Variables may have
either sign unless an inequality restricts them. For the geometric route,
read lessons 1 through 5. For the certificate route, start with lesson 1,
continue through 4, then study 6 through 9. The final lessons put the
certificates to work on changes in resources and uncertain prices.
-/

/-!
## 1. Choosing a production plan

Two products use one hour each on a shared machine with four hours available.
Individual production limits are two units of the first product and three of
the second. Unit profits are three and two. Fractions of a unit are allowed.

Scope. All five inequalities matter, including the two lower bounds. We solve
this model globally before studying how to discover such a solution.
-/

def Plant (x y : Rat) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 4 ∧ x ≤ 2 ∧ y ≤ 3

def profit (x y : Rat) : Rat := 3*x + 2*y

/-!
Example. Producing two units of each product is feasible and earns ten.

Proof. Both amounts are nonnegative. They use all four hours, the first
amount meets its limit, and the second leaves one unit of spare capacity.
Revenue is six plus four.
-/

theorem plantCandidate : Plant 2 2 ∧ profit 2 2 = 10 := by
  unfold Plant profit
  grind

/-!
Theorem. No feasible plan earns more than ten.

Proof. Count machine time twice and the first product once more. This yields
exactly the profit. Twice the time limit plus the first production limit is
eight plus two, an upper bound attained by the example.
-/

theorem plantBound (x y : Rat) (h : Plant x y) : profit x y ≤ 10 := by
  unfold Plant at h
  unfold profit
  grind

/-!
Exercise. Could a different plan also earn ten?

Hint. Identify the two nonnegative contributions to lost profit.

Solution. The gap is twice the unused machine time plus the unused capacity
of the first product. To get zero both must vanish. Hence x is two and the
total is four, forcing y to be two as well. Conversely this pair earns ten.
-/

theorem plantUnique (x y : Rat) (h : Plant x y) :
    profit x y = 10 ↔ x = 2 ∧ y = 2 := by
  unfold Plant at h
  unfold profit
  grind

/-!
## 2. Turning a fitting problem into inequalities

Fit a single level t to two readings a and b. The worst absolute error is at
most r if each signed error lies between {lit}`-r` and r. This replaces a minimax
problem by minimizing r under four linear inequalities.

Scope. The readings are ordered {lit}`a ≤ b` when we construct the fit. Ties
are allowed. We do not need an explicit absolute value operation.
-/

def Covers (a b t r : Rat) : Prop :=
  a - t ≤ r ∧ t - a ≤ r ∧ b - t ≤ r ∧ t - b ≤ r

/-!
Lemma. Any feasible radius is at least half the separation of the readings.

Proof. Add the upper bounds on {lit}`b - t` and {lit}`t - a`. The fitted level
cancels, leaving {lit}`b - a ≤ 2r`.
-/

theorem radiusBound (a b t r : Rat) (h : Covers a b t r) : b - a ≤ 2*r := by
  unfold Covers at h
  grind

/-!
Theorem. The midpoint attains the smallest possible radius.

Proof. At the midpoint the two signed errors have opposite signs and magnitude
half the separation. Since the separation is nonnegative, the four inequalities
hold. Dividing the preceding lower bound by two rules out any smaller radius.
-/

theorem midpointOptimal (a b : Rat) (hab : a ≤ b) :
    Covers a b ((a+b)/2) ((b-a)/2) ∧
    ∀ t r, Covers a b t r → (b-a)/2 ≤ r := by
  constructor
  · unfold Covers
    grind
  · intro t r h
    have := radiusBound a b t r h
    grind

/-!
Workshop. Prove uniqueness of the fitted level, even for equal readings.

Hint. Inspect the two inequalities used to prove the lower bound.

Solution. At the optimal radius, the inequality involving b forces t to be
at least the midpoint. The one involving a bounds t above by that same number.
The two bounds coincide even when the interval has length zero.
-/

theorem midpointUnique (a b t : Rat) (h : Covers a b t ((b-a)/2)) :
    t = (a+b)/2 := by
  unfold Covers at h
  grind

/-!
## 3. Projecting away a variable

Fourier–Motzkin elimination removes an unknown by combining each lower bound
with each upper bound. The remaining inequalities describe exactly which
choices of the other variables can be extended to a full solution.

Scope. We eliminate one unknown with two lower and two upper bounds already
in solved form. These bounds may depend on the remaining variables.
-/

/-!
Lemma. If a number z lies above both a and b and below both c and d, each
lower bound is at most each upper bound.

Proof. For every pairing, insert z between the bounds and use transitivity.
There are two choices on each side, so we obtain four comparisons.
-/

theorem crossBounds (a b c d z : Rat) (h : a ≤ z ∧ b ≤ z ∧ z ≤ c ∧ z ≤ d) :
    a ≤ c ∧ a ≤ d ∧ b ≤ c ∧ b ≤ d := by
  grind

/-!
Theorem. The four comparisons are also sufficient to recover a feasible z.

Proof. Necessity follows from the lemma. For sufficiency choose the larger
lower bound. It dominates the other lower bound and both of its comparisons
with c and d appear among the four hypotheses.
-/

theorem eliminate (a b c d : Rat) :
    (∃ z, a ≤ z ∧ b ≤ z ∧ z ≤ c ∧ z ≤ d) ↔
      a ≤ c ∧ a ≤ d ∧ b ≤ c ∧ b ≤ d := by
  constructor
  · rintro ⟨z, h⟩
    exact crossBounds a b c d z h
  · intro h
    by_cases hab : a ≤ b
    · exact ⟨b, by grind⟩
    · exact ⟨a, by grind⟩

/-!
Exercise. Project {lit}`0 ≤ y`, {lit}`2 - x ≤ y`, {lit}`y ≤ 3` and {lit}`y ≤ 4 - x` onto
the x axis.

Hint. Some pairings impose no condition at all.

Solution. Comparing zero to the upper bounds gives a true inequality and
{lit}`x ≤ 4`. Comparing {lit}`2 - x` to them gives {lit}`-1 ≤ x` and the constant
comparison {lit}`2 ≤ 4`. Elimination proves that every x in this interval works.
-/

theorem projectedInterval (x : Rat) :
    (∃ y : Rat, 0 ≤ y ∧ 2-x ≤ y ∧ y ≤ 3 ∧ y ≤ 4-x) ↔ -1 ≤ x ∧ x ≤ 4 := by
  rw [eliminate]
  grind

/-!
## 4. Half-planes and convex combinations

A row records two coefficients and a capacity. Its load is the linear
expression obtained by multiplying each coefficient by its decision variable
and adding. A feasible point meets every row in a finite list. A convex
combination mixes two points with weights t and {lit}`1 - t` between zero and one.

Scope. The list may be empty and may contain duplicates. A nonnegativity
restriction such as {lit}`x ≥ 0` can be encoded as the row {lit}`-x ≤ 0`.
-/

structure Row where
  a : Rat
  b : Rat
  cap : Rat

def load (r : Row) (x y : Rat) : Rat := r.a*x + r.b*y

def Feasible (rows : List Row) (x y : Rat) : Prop :=
  ∀ r ∈ rows, load r x y ≤ r.cap

def mix (t u v : Rat) : Rat := t*u + (1-t)*v

/-!
Lemma. A row evaluates a mixture to the same mixture of its two loads.

Proof. Distribute each coefficient over its two weighted coordinates.
Collect terms multiplying t, then collect those multiplying {lit}`1 - t`.
This identity works for any t.
-/

theorem mixedLoad (r : Row) (t x y u v : Rat) :
    load r (mix t x u) (mix t y v) = mix t (load r x y) (load r u v) := by
  unfold mix load
  grind

/-!
Theorem. Every convex combination of two feasible points is feasible.

Proof. Fix a row. Multiply the first load bound by t and the second by
{lit}`1 - t`. Neither weight is negative, so both inequalities keep their direction.
The right sides sum to the original capacity and the left sides to the mixed
load. This holds for every row.
-/

theorem feasibleSegment (rows : List Row) (t x y u v : Rat)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (p : Feasible rows x y) (q : Feasible rows u v) :
    Feasible rows (mix t x u) (mix t y v) := by
  intro r hr
  rw [mixedLoad]
  have h₁ := Rat.mul_le_mul_of_nonneg_left (p r hr) ht
  have h₂ := Rat.mul_le_mul_of_nonneg_left (q r hr) (show 0 ≤ 1-t by grind)
  unfold mix
  grind

/-!
Workshop. Test whether the upper restriction on the mixing weight can be
dropped.

Hint. Try moving beyond a boundary point along the horizontal axis.

Solution. The single constraint {lit}`x ≤ 1` permits both one and zero. Mixing
them with weight two on the first gives two, violating the constraint.
-/

theorem extrapolationFails :
    let rows : List Row := [⟨1, 0, 1⟩]
    Feasible rows 1 0 ∧ Feasible rows 0 0 ∧ ¬Feasible rows (mix 2 1 0) 0 := by
  simp only [Feasible, List.mem_singleton, forall_eq, load, mix]
  grind

/-!
## 5. Tight constraints and vertices

A row is tight when its load reaches capacity. A face cut out by that row
consists of the feasible points where it is tight. To test whether a point is
a vertex we ask whether it can be the midpoint of two different feasible points.

Scope. We prove the midpoint property for a tight inequality and use it to
certify a particular vertex. We do not enumerate all vertices.
-/

/-!
Lemma. Two numbers at most c whose sum equals twice c must both equal c.

Proof. If the first fell short of c, the second would have to exceed c.
Thus the first equals c. Subtracting it leaves c for the second as well.
-/

theorem tightAverage (a b c : Rat) (ha : a ≤ c) (hb : b ≤ c)
    (h : a+b = 2*c) : a = c ∧ b = c := by
  grind

/-!
Theorem. If the midpoint of two feasible points lies on a specified face,
both endpoints belong to that face.

Proof. For the defining row, twice the midpoint load is the sum of the two
endpoint loads. Each endpoint satisfies the row bound. Applying the lemma
shows that both loads meet the capacity.
-/

theorem faceEndpoints (rows : List Row) (r : Row) (hr : r ∈ rows)
    (x y u v : Rat) (p : Feasible rows x y) (q : Feasible rows u v)
    (h : load r ((x+u)/2) ((y+v)/2) = r.cap) :
    load r x y = r.cap ∧ load r u v = r.cap := by
  apply tightAverage _ _ _ (p r hr) (q r hr)
  unfold load at *
  grind

/-!
Exercise. Certify the production optimum as a vertex using only the two
tight upper bounds.

Hint. First fix the first coordinate of each endpoint.

Solution. The two first coordinates sum to four and each is at most two,
so both equal two. Each endpoint now permits at most two units of the
second product. The second coordinates also sum to four and must equal two.
-/

theorem plantVertex (x y u v : Rat) (p : Plant x y) (q : Plant u v)
    (hx : (x+u)/2 = 2) (hy : (y+v)/2 = 2) :
    x = 2 ∧ y = 2 ∧ u = 2 ∧ v = 2 := by
  unfold Plant at *
  grind

/-!
## 6. Recession and unbounded profit

A direction is a pair of changes per unit step. A recession direction has
nonpositive load in every row. Starting at a feasible point, movement along
such a direction cannot use more of any constrained resource.

Scope. Unboundedness means that for every rational target a feasible plan
earns strictly more. We require both a feasible start and a direction of
strictly positive profit.
-/

def Recession (rows : List Row) (u v : Rat) : Prop :=
  ∀ r ∈ rows, load r u v ≤ 0

/-!
Lemma. A nonnegative step along a recession direction preserves feasibility.

Proof. The new load is the initial load plus the step times the directional
load. The added term is nonpositive. As the initial load was within capacity,
so is the new one.
-/

theorem feasibleRay (rows : List Row) (x y u v t : Rat)
    (p : Feasible rows x y) (d : Recession rows u v) (ht : 0 ≤ t) :
    Feasible rows (x + t*u) (y + t*v) := by
  intro r hr
  have hp := p r hr
  have hd := Rat.mul_le_mul_of_nonneg_left (d r hr) ht
  unfold load at hp hd ⊢
  grind

/-!
Theorem. A feasible starting point and a recession direction with positive
profit certify unboundedness.

Proof. For a target below the initial profit use the initial point. Otherwise
divide the shortfall plus one by the positive profit per step. The resulting
step is nonnegative, so the lemma applies. By linearity the new profit is
exactly one above the target.
-/

theorem unboundedProfit (rows : List Row) (x y u v : Rat)
    (p : Feasible rows x y) (d : Recession rows u v) (gain : 0 < profit u v) :
    ∀ goal : Rat, ∃ a b, Feasible rows a b ∧ goal < profit a b := by
  intro goal
  by_cases h : goal < profit x y
  · exact ⟨x, y, p, h⟩
  let t := (goal - profit x y + 1) / profit u v
  have he : t * profit u v = goal - profit x y + 1 :=
    Rat.div_mul_cancel (by grind)
  have ht : 0 ≤ t := by
    by_cases hn : t ≤ 0
    · have hprod := Rat.mul_le_mul_of_nonneg_right hn
        (show 0 ≤ profit u v by grind)
      grind
    · grind
  refine ⟨_, _, feasibleRay rows x y u v t p d ht, ?_⟩
  unfold profit at he ⊢
  grind

/-!
Workshop. Keep the lower bounds on both products but cap only the first at
two. Is profit still bounded?

Hint. Hold the first coordinate at zero.

Solution. The origin is feasible and the direction {lit}`(0, 1)` has loads zero,
minus one and zero. Its profit is two. The theorem supplies a feasible point
above every target.
-/

theorem missingCap :
    let rows : List Row := [⟨-1, 0, 0⟩, ⟨0, -1, 0⟩, ⟨1, 0, 2⟩]
    ∀ goal : Rat, ∃ a b, Feasible rows a b ∧ goal < profit a b := by
  apply unboundedProfit _ 0 0 0 1
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h <;> subst r <;> unfold load <;> dsimp <;> grind
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h <;> subst r <;> unfold load <;> dsimp <;> grind
  · unfold profit
    grind

/-!
## 7. Adding inequalities and pricing resources

A price assigns a nonnegative multiplier to each row. The total price of a
column is the sum of its entries times the row prices. The dot product of
capacities with prices is the cost of the available resources.

Scope. We allow any finite number of inequalities in two unrestricted
variables. Dual feasibility will therefore require exact matching of the
two objective coefficients.
-/

def total (w f : Row → Rat) : List Row → Rat
  | [] => 0
  | r :: rs => w r * f r + total w f rs

def Priced (rows : List Row) (w : Row → Rat) : Prop :=
  ∀ r ∈ rows, 0 ≤ w r

/-!
Lemma. The total price of all loads is the first column price times x plus
the second column price times y.

Proof. For an empty list both sides vanish. In the induction step distribute
the first row price over its load. Combine each term with the corresponding
column contribution from the remaining rows using the induction hypothesis.
-/

theorem columnTotals (rows : List Row) (w : Row → Rat) (x y : Rat) :
    total w (fun r => load r x y) rows =
      total w Row.a rows * x + total w Row.b rows * y := by
  induction rows with
  | nil => simp only [total]; grind
  | cons r rs ih =>
    simp only [total, ih]
    unfold load
    grind

/-!
Theorem. Nonnegative prices make the price of feasible loads at most the
price of capacities.

Proof. For an empty list the two sums agree. For a nonempty list multiply
the first inequality by its nonnegative price. Add the weighted bound from
the induction hypothesis for the remaining rows. The tail inherits both
feasibility and price nonnegativity.
-/

theorem weightedBound (rows : List Row) (w : Row → Rat) (x y : Rat)
    (p : Feasible rows x y) (hw : Priced rows w) :
    total w (fun r => load r x y) rows ≤ total w Row.cap rows := by
  induction rows with
  | nil => simp only [total]; grind
  | cons r rs ih =>
    have head := Rat.mul_le_mul_of_nonneg_left (p r (by simp)) (hw r (by simp))
    have tail := ih (fun s hs => p s (List.mem_cons_of_mem _ hs))
      (fun s hs => hw s (List.mem_cons_of_mem _ hs))
    simp only [total]
    grind

/-!
Exercise. Prove weak duality. If the total prices of the two columns match
the objective coefficients c and d, bound {lit}`c x + d y` for all feasible plans.

Hint. Eliminate the total price of loads between the two results.

Solution. The weighted bound limits the price of loads by the cost of
capacities. The column identity makes its left side the objective after
substitution of the two matching equations.
-/

theorem weakDuality (rows : List Row) (w : Row → Rat) (x y c d : Rat)
    (p : Feasible rows x y) (hw : Priced rows w)
    (ha : total w Row.a rows = c) (hb : total w Row.b rows = d) :
    c*x + d*y ≤ total w Row.cap rows := by
  have h := weightedBound rows w x y p hw
  rw [columnTotals, ha, hb] at h
  exact h

/-!
## 8. Certificates of inconsistency

Suppose we can add nonnegative multiples of the constraints so that the
decision variables disappear. Then only a numerical comparison remains.
A negative right side yields an immediate contradiction.

Scope. We prove that a Farkas certificate rules out feasibility and derive
the corresponding exclusion in the other direction. Existence of a
certificate for every infeasible system is a separate question.
-/

/-!
Theorem. A nonnegative price with zero column totals and negative capacity
total proves that no feasible point exists.

Proof. Use weak duality with both objective coefficients zero. If any feasible
point existed, the zero objective would be bounded by a negative number.
-/

theorem farkasExclusion (rows : List Row) (w : Row → Rat)
    (hw : Priced rows w) (ha : total w Row.a rows = 0)
    (hb : total w Row.b rows = 0) (hc : total w Row.cap rows < 0) :
    ¬∃ x y, Feasible rows x y := by
  rintro ⟨x, y, p⟩
  have := weakDuality rows w x y 0 0 p hw ha hb
  grind

/-!
Lemma. If a feasible point is known, every nonnegative price cancelling both
columns has nonnegative capacity total.

Proof. A negative total would invoke the exclusion theorem and contradict
the given point. The rational order leaves only a nonnegative total.
-/

theorem feasibleExclusion (rows : List Row) (x y : Rat) (p : Feasible rows x y)
    (w : Row → Rat) (hw : Priced rows w) (ha : total w Row.a rows = 0)
    (hb : total w Row.b rows = 0) : 0 ≤ total w Row.cap rows := by
  have hn : ¬total w Row.cap rows < 0 :=
    fun h => farkasExclusion rows w hw ha hb h ⟨x, y, p⟩
  grind

/-!
Workshop. A contract requires {lit}`x + y ≥ 6`, but the individual limits are
two and three. Produce a certificate.

Hint. Write all rows with upper bounds and try unit prices.

Solution. Add {lit}`x ≤ 2`, {lit}`y ≤ 3` and {lit}`-x - y ≤ -6`. The left sides cancel,
and the right sides sum to minus one. Unit prices meet all requirements,
so the contract cannot be fulfilled.
-/

theorem impossibleContract :
    let rows : List Row := [⟨1, 0, 2⟩, ⟨0, 1, 3⟩, ⟨-1, -1, -6⟩]
    ¬∃ x y, Feasible rows x y := by
  apply farkasExclusion _ (fun _ => 1)
  · intro r _
    grind
  all_goals simp only [total] <;> grind

/-!
## 9. Complementary slackness

Slack is capacity minus load. Weighted slack measures the cost of unused
resources. A point and a pricing are complementary when every row is either
free or fully used.

Scope. We characterize zero gap for a given feasible point and a given
nonnegative pricing. Column matching is needed only to interpret the gap
as the difference between dual cost and the objective.
-/

/-!
Lemma. At a single row with any price, the weighted load
equals the weighted capacity exactly when the price is zero or the row is
tight.

Proof. Subtract the weighted quantities and factor out the price. A product
of rationals is zero precisely when one factor vanishes. The second factor
vanishes exactly when load equals capacity.
-/

theorem rowEquality (w a b : Rat) :
    w*a = w*b ↔ w = 0 ∨ a = b := by
  have h := Rat.mul_eq_zero (a := w) (b := a-b)
  grind

/-!
Theorem. The total weighted load equals the cost of capacities if and only
if the pricing and the plan are complementary.

Proof. Proceed by induction on the list. An empty list satisfies both sides.
At the first row and on the tail the weighted loads are each bounded above
by their costs. Equality of the sums forces equality in both bounds. Apply
the single-row lemma and the induction hypothesis. Conversely, row equality
and equality on the tail give equality after addition.
-/

theorem complementary (rows : List Row) (w : Row → Rat) (x y : Rat)
    (p : Feasible rows x y) (hw : Priced rows w) :
    total w (fun r => load r x y) rows = total w Row.cap rows ↔
      ∀ r ∈ rows, w r = 0 ∨ load r x y = r.cap := by
  induction rows with
  | nil => simp [total]
  | cons r rs ih =>
    have pt : Feasible rs x y := fun s hs => p s (List.mem_cons_of_mem _ hs)
    have wt : Priced rs w := fun s hs => hw s (List.mem_cons_of_mem _ hs)
    have head := Rat.mul_le_mul_of_nonneg_left (p r (by simp)) (hw r (by simp))
    have tail := weightedBound rs w x y pt wt
    simp only [total, List.forall_mem_cons]
    rw [← rowEquality, ← ih pt wt]
    grind

/-!
Exercise. Deduce optimality for a complementary feasible plan with prices
matching the objective.

Hint. Compare another feasible point with the same prices.

Solution. Weak duality bounds the competing profit by capacity cost. By
complementarity that cost equals the proposed plan's weighted load.
The column identity and matching equations turn it into the proposed profit.
-/

theorem certifyOptimal (rows : List Row) (w : Row → Rat) (x y c d : Rat)
    (p : Feasible rows x y) (hw : Priced rows w)
    (ha : total w Row.a rows = c) (hb : total w Row.b rows = d)
    (hc : ∀ r ∈ rows, w r = 0 ∨ load r x y = r.cap) :
    ∀ u v, Feasible rows u v → c*u + d*v ≤ c*x + d*y := by
  intro u v q
  have eq := (complementary rows w x y p hw).mpr hc
  rw [columnTotals, ha, hb] at eq
  rw [eq]
  exact weakDuality rows w u v c d q hw ha hb

/-!
## 10. Two simplex pivots

A dictionary expresses some variables in terms of the others. At a basic
solution the free variables of the dictionary are set to zero. A pivot trades
one of them for a variable that hits zero as we move. In the production model
the three slacks are {lit}`4 - x - y`, {lit}`2 - x` and {lit}`3 - y`.

Scope. We carry out two feasible pivots on the production model and certify
the final objective bound. These steps illustrate a pivot rule on one input.
-/

/-!
Lemma. Starting from the origin with y held at zero, increasing x is feasible
up to and including two, with profit three times the step.

Proof. The step must be nonnegative and cannot exceed either four or two.
The smaller upper bound is two. Conversely every step in this interval meets
all constraints. Substitution of zero for y gives the profit formula.
-/

theorem firstPivot (t : Rat) :
    (Plant t 0 ↔ 0 ≤ t ∧ t ≤ 2) ∧ profit t 0 = 3*t := by
  unfold Plant profit
  grind

/-!
Theorem. At the endpoint of the first pivot, increasing y while keeping the
first product fixed allows a further step of two. Each unit adds two to profit.

Proof. The machine slack is now two and the second product limit is three.
Thus machine time runs out first. Substituting x equal to two leaves a
constant profit of six and a variable term twice the new step.
-/

theorem secondPivot (t : Rat) :
    (Plant 2 t ↔ 0 ≤ t ∧ t ≤ 2) ∧ profit 2 t = 6 + 2*t := by
  unfold Plant profit
  grind

/-!
Workshop. Use the final two zero slacks as the independent variables and
recover an optimality certificate from the objective row.

Hint. Write s for unused machine time and r for unused first-product capacity.

Solution. Solving for production gives {lit}`x = 2 - r` and {lit}`y = 2 + r - s`.
Substitute these expressions into profit to obtain {lit}`10 - r - 2s`. Both
slacks are nonnegative, so increasing either from zero cannot improve profit.
-/

theorem finalDictionary (x y r s : Rat) (p : Plant x y)
    (hr : r = 2-x) (hs : s = 4-x-y) :
    x = 2-r ∧ y = 2+r-s ∧ profit x y = 10-r-2*s ∧ profit x y ≤ 10 := by
  unfold Plant at p
  unfold profit
  grind

/-!
## 11. The value of another hour

Replace the time budget four by a variable h. A shadow price describes the
change in the optimal value per unit of extra resource while the same
constraints remain tight.

Scope. We determine the optimal value for all nonnegative rational budgets.
At transition points the adjacent formulas agree.
-/

def Budget (h x y : Rat) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ h ∧ x ≤ 2 ∧ y ≤ 3

def Best (h value : Rat) : Prop :=
  (∃ x y, Budget h x y ∧ profit x y = value) ∧
  ∀ x y, Budget h x y → profit x y ≤ value

/-!
Example. With at most two hours, the optimal value is three times the budget.

Proof. Each unit of either product earns at most three, hence the profit is
at most three times total time. Assign all available time to the first
product. Its limit is respected throughout this range and the bound is met.
-/

theorem scarce (h : Rat) (hl : 0 ≤ h) (hu : h ≤ 2) : Best h (3*h) := by
  refine ⟨⟨h, 0, ?_⟩, ?_⟩
  · unfold Budget profit
    grind
  · intro x y p
    unfold Budget at p
    unfold profit
    grind

/-!
Theorem. Between two and five hours the optimal value is {lit}`2h + 2`.

Proof. Double the time budget and add the first product limit to bound profit.
Fill the first product limit and allocate the remaining {lit}`h - 2` hours to the
second. This amount is between zero and three. The two tight constraints
make the bound exact.
-/

theorem intermediate (h : Rat) (hl : 2 ≤ h) (hu : h ≤ 5) : Best h (2*h + 2) := by
  refine ⟨⟨2, h-2, ?_⟩, ?_⟩
  · unfold Budget profit
    grind
  · intro x y p
    unfold Budget at p
    unfold profit
    grind

/-!
Exercise. Determine when additional hours stop providing value.

Hint. Ignore the shared machine for an upper bound.

Solution. The two individual limits yield profit at most six plus six.
Producing at both limits requires five hours, so from five hours onward
twelve is both attainable and optimal.
-/

theorem saturated (h : Rat) (hl : 5 ≤ h) : Best h 12 := by
  refine ⟨⟨2, 3, ?_⟩, ?_⟩
  · unfold Budget profit
    grind
  · intro x y p
    unfold Budget at p
    unfold profit
    grind

/-!
## 12. Protecting a plan against uncertainty

Suppose the first unit price is an unknown p between l and h. An exposure
x may be positive for inventory or negative for a short position. We want
an inequality {lit}`p x + y ≤ b` to hold for every admissible price.

Scope. One scalar coefficient varies over a closed interval. The decision is
fixed before the price becomes known.
-/

def Protected (l h x y b : Rat) : Prop :=
  ∀ p : Rat, l ≤ p → p ≤ h → p*x + y ≤ b

/-!
Lemma. With nonnegative exposure, checking the upper endpoint suffices.

Proof. Multiply the price bound {lit}`p ≤ h` by nonnegative x. Adding the fixed
term y preserves the comparison, so any upper bound at h holds at p.
-/

theorem protectLong (l h x y b : Rat) (hx : 0 ≤ x) (hh : h*x+y ≤ b) :
    Protected l h x y b := by
  intro p _ hp
  have := Rat.mul_le_mul_of_nonneg_left hp hx
  grind

/-!
Theorem. For either sign of exposure and an ordered interval, protection is
equivalent to checking just the two endpoint inequalities.

Proof. Protection includes both endpoints. Conversely use the upper endpoint
for a nonnegative exposure. For a negative exposure multiply {lit}`l ≤ p` by
{lit}`-x` and negate the result to obtain {lit}`p x ≤ l x`. The lower endpoint now
provides the required bound.
-/

theorem endpointTest (l h x y b : Rat) (hl : l ≤ h) :
    Protected l h x y b ↔ l*x+y ≤ b ∧ h*x+y ≤ b := by
  constructor
  · intro hp
    exact ⟨hp l (by grind) hl, hp h hl (by grind)⟩
  · rintro ⟨left, right⟩
    by_cases hx : 0 ≤ x
    · exact protectLong l h x y b hx right
    · intro p hp _
      have := Rat.mul_le_mul_of_nonneg_left hp (show 0 ≤ -x by grind)
      grind

/-!
Workshop. Can a nominal price test at the midpoint miss a violation?

Hint. Choose the price interval from minus one to one and a positive exposure.

Solution. With exposure two, fixed term zero and allowance one, the midpoint
price gives load zero. At the upper endpoint the load is two, which exceeds
the allowance. The nominal test accepts an unprotected plan.
-/

theorem nominalFails : (0 : Rat)*2+0 ≤ 1 ∧ ¬Protected (-1) 1 2 0 1 := by
  rw [endpointTest _ _ _ _ _ (by grind)]
  grind

/-!
## 13. A zero-sum game

Two players each choose heads or tails. The first earns one for matching and
loses one otherwise. Each independently chooses heads with probability p or q,
respectively. The first player seeks to maximize the expected payoff and the
second seeks to minimize it.

Scope. Probabilities are rational numbers in the unit interval. The algebraic
identities extend to arbitrary rationals. A guarantee is required against
every admissible strategy of the opponent.
-/

def payoff (p q : Rat) : Rat :=
  p*q + (1-p)*(1-q) - p*(1-q) - (1-p)*q

/-!
Lemma. Expected payoff factors as {lit}`(2p - 1)(2q - 1)`.

Proof. The two positive terms represent the matching outcomes. Subtract the
two mismatch probabilities and collect terms. The resulting expression is
{lit}`4pq - 2p - 2q + 1`, which factors as claimed.
-/

theorem biasProduct (p q : Rat) : payoff p q = (2*p-1)*(2*q-1) := by
  unfold payoff
  grind

/-!
Theorem. Fair play by either participant forces a zero payoff, giving
matching lower and upper guarantees.

Proof. Set either probability to one half in the product formula. Its factor
vanishes, independently of the opposing choice. Thus the first can guarantee
at least zero and the second can limit the first to at most zero.
-/

theorem fairSaddle (p q : Rat) : payoff (1/2) q = 0 ∧ payoff p (1/2) = 0 := by
  rw [biasProduct, biasProduct]
  grind

/-!
Exercise. Can a biased first player guarantee a nonnegative payoff?

Hint. The opponent can choose either pure strategy.

Solution. Against tails the payoff is {lit}`1 - 2p` and against heads it is
{lit}`2p - 1`. Both can be nonnegative only when p is one half. Conversely fair
play forces zero against every strategy by the previous theorem.
-/

theorem uniqueGuarantee (p : Rat) :
    (∀ q : Rat, 0 ≤ q → q ≤ 1 → 0 ≤ payoff p q) ↔ p = 1/2 := by
  constructor
  · intro h
    have low := h 0 (by grind) (by grind)
    have high := h 1 (by grind) (by grind)
    rw [biasProduct] at low high
    grind
  · intro h q _ _
    rw [h, (fairSaddle p q).1]
    grind

end MathBooks.LinearOptimization
