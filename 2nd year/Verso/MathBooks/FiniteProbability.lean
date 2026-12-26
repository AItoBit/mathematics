import Std

namespace MathBooks.FiniteProbability

/-!
# Probability

A finite experiment assigns weights to outcomes. Expectations turn
pointwise identities into statements about an entire experiment. Starting
with this single operation, we will derive rules for events, investigate
conditioning, and estimate the risk of large deviations.

For a first reading follow events through independence, then read the
random variable examples. For a route to concentration, start with the
weighted sum lemmas and follow the sections on moments and inequalities.
The final lessons study repeated random updates.

All weights and observations in this course are exact rational numbers.
An outcome space can have any size. A particular experiment uses a finite
list of weighted outcomes, with repetitions and zero weights allowed.
-/

/-!
## 1. Adding weighted observations

An observation assigns a number to each outcome. Each row of an experiment
records an outcome and a nonnegative weight. Multiply each observation by
its weight and add. Recursion on the list handles the empty case and then
one extra row at a time.

Scope. No normalization is required for these three rules. In the formal
type of a weight the first field is its value and the second field is the
proof that this value is nonnegative.
-/

abbrev Weight := {q : Rat // 0 ≤ q}

variable {Ω : Type}

def total : List (Ω × Weight) → (Ω → Rat) → Rat
  | [], _ => 0
  | (w, p) :: rows, X => p.val * X w + total rows X

/-!
Lemma. The total of a sum of observations is the sum of their totals.

Proof. For an empty list both sides are zero. With an extra row, distribute
its weight over the two observations. Split the remaining total by induction
and regroup terms according to the observation to which they belong.
-/

theorem totalAdd (rows : List (Ω × Weight)) (X Y : Ω → Rat) :
    total rows (fun w => X w + Y w) = total rows X + total rows Y := by
  induction rows with
  | nil => simp [total, Rat.add_zero]
  | cons row rows ih =>
    obtain ⟨w, p⟩ := row
    simp only [total, ih]
    grind

/-!
Lemma. Multiplying an observation by a constant multiplies its total by
the same constant.

Proof. The empty sum stays zero under scaling. For a nonempty list,
commute the constant past the first weight and apply induction to the tail.
Factor the constant out of the resulting sum.
-/

theorem totalScale (rows : List (Ω × Weight)) (a : Rat) (X : Ω → Rat) :
    total rows (fun w => a * X w) = a * total rows X := by
  induction rows with
  | nil => simp [total]
  | cons row rows ih =>
    obtain ⟨w, p⟩ := row
    simp only [total, ih]
    grind

/-!
Exercise. If the first observation never exceeds the second, compare
their weighted totals.

Hint. Which hypothesis lets you multiply the pointwise inequality
without reversing it?

Solution. Induct on the list. The totals on the empty list agree. For
the next outcome multiply the pointwise inequality by its nonnegative
weight and add the comparison already proved for the tail.
-/

theorem totalMono (rows : List (Ω × Weight)) {X Y : Ω → Rat}
    (h : ∀ w, X w ≤ Y w) : total rows X ≤ total rows Y := by
  induction rows with
  | nil => exact Rat.le_refl
  | cons row rows ih =>
    obtain ⟨w, p⟩ := row
    simp only [total]
    have first := Rat.mul_le_mul_of_nonneg_left (h w) p.property
    grind

/-!
## 2. Turning weights into a law

A probability law gives total one to the constant observation one.
The expectation or mean is the weighted total under that law. An event
is a yes or no test, represented by a Boolean function. Its indicator
pays one on success and zero on failure. The probability of the event
is the mean of this indicator.

Scope. We use only finite laws. A repeated outcome contributes once for
each row in which it appears.
-/

structure Law (Ω : Type) where
  rows : List (Ω × Weight)
  unit : total rows (fun _ => 1) = 1

abbrev Law.mean (P : Law Ω) := total P.rows

def indicator (A : Ω → Bool) (w : Ω) : Rat := if A w then 1 else 0

def Law.prob (P : Law Ω) (A : Ω → Bool) : Rat := P.mean (indicator A)

variable (P : Law Ω)

/-!
Lemma. The mean of a constant is that constant.

Proof. Express the observation as the constant times the observation
one. Pull the scalar outside the total and use normalization.
-/

theorem meanConstant (c : Rat) : P.mean (fun _ => c) = c := by
  have h := totalScale P.rows c (fun _ => 1)
  rw [P.unit] at h
  simpa [Law.mean] using h

/-!
Theorem. Every event has probability between zero and one inclusive.

Proof. For each outcome its indicator is either zero or one, so it is
bounded by the two constant observations. Apply monotonicity on each
side and evaluate both constant means.
-/

theorem bounds (A : Ω → Bool) : 0 ≤ P.prob A ∧ P.prob A ≤ 1 := by
  constructor
  · rw [← meanConstant P 0]
    apply totalMono
    intro w
    unfold indicator
    split <;> decide
  · rw [← meanConstant P 1]
    apply totalMono
    intro w
    unfold indicator
    split <;> decide

/-!
Example. A switch is on with weight one quarter and off with weight
three quarters. These weights define a normalized law.

Proof. The two products with the constant one sum to four quarters.
The empty tail adds zero.
-/

theorem switchMass :
    total [(true, ⟨1/4, by decide +kernel⟩), (false, ⟨3/4, by decide +kernel⟩)]
      (fun _ => 1) = 1 := by
  decide +kernel

def switchLaw : Law Bool := ⟨_, switchMass⟩

/-!
Exercise. The switch pays ten units when on and costs two when off.
Find the mean net payment.

Hint. A cost is a negative observation.

Solution. The first row contributes ten quarters, and the second
contributes negative six quarters. Their sum is one unit.
-/

theorem switchPayoff : switchLaw.mean (fun on => if on then 10 else -2) = 1 := by
  decide +kernel

/-!
## 3. Counting an overlap once

Complement reverses the answer to an event test. Union requires at least
one success, and intersection requires two. We write the intersection
test as {lit}`both A B`.

Scope. The events may overlap arbitrarily, including complete overlap.
-/

def both (A B : Ω → Bool) (w : Ω) := A w && B w

/-!
Lemma. The probability of a complement and that of the original event
sum to one.

Proof. At every outcome exactly one of the two indicators pays one.
Their sum is the constant one. Apply additivity and normalization.
-/

theorem complement (A : Ω → Bool) :
    P.prob (fun w => !A w) + P.prob A = 1 := by
  unfold Law.prob Law.mean
  rw [← totalAdd, ← P.unit]
  congr 1
  funext w
  cases h : A w <;> simp [indicator, h, Rat.add_zero, Rat.zero_add]

/-!
Theorem. Union probability plus intersection probability equals the
sum of the individual probabilities.

Proof. When neither event holds both counts are zero. For exactly one
success each side counts once. For two successes each side counts twice.
Take the mean of this pointwise identity.
-/

theorem inclusionExclusion (A B : Ω → Bool) :
    P.prob (fun w => A w || B w) + P.prob (both A B) = P.prob A + P.prob B := by
  unfold Law.prob Law.mean
  rw [← totalAdd, ← totalAdd]
  congr 1
  funext w
  cases ha : A w <;> cases hb : B w <;> simp [indicator, both, ha, hb, Rat.add_zero, Rat.zero_add]

/-!
Exercise. Bound the risk of at least one of two failures by the sum of
their individual risks.

Hint. What sign does the overlap term have?

Solution. The overlap probability is nonnegative. Dropping it from the
left side of the counting identity can only decrease that side.
-/

theorem unionBound (A B : Ω → Bool) :
    P.prob (fun w => A w || B w) ≤ P.prob A + P.prob B := by
  have h := inclusionExclusion P A B
  have e := (bounds P (both A B)).1
  grind

/-!
## 4. Conditioning and reversed evidence

The conditional probability of A given B is the mass of their intersection
divided by the mass of B. The event after the word given selects the rows
that remain possible.

Scope. Rational division in Lean is total. We interpret a conditional
probability only under a strictly positive conditioning mass.
-/

def Law.cond (P : Law Ω) (A B : Ω → Bool) : Rat :=
  P.prob (both A B) / P.prob B

/-!
Lemma. The conditional probability of A given B times the probability
of B equals the joint probability whenever B has positive probability.

Proof. Substitute the definition. The factor in the denominator is
nonzero by positivity, so multiplication cancels it.
-/

theorem productRule (A B : Ω → Bool) (hb : 0 < P.prob B) :
    P.cond A B * P.prob B = P.prob (both A B) :=
  Rat.div_mul_cancel (Rat.ne_of_gt hb)

/-!
Theorem. For events of positive probability, recover the probability of
A given B by multiplying the probability of B given A by the probability
of A and dividing by the probability of B.

Proof. The numerator becomes the probability of the intersection by
the product rule. Reversing the tests preserves that intersection at
every outcome. The remaining ratio is the required conditional probability.
-/

theorem bayes (A B : Ω → Bool) (ha : 0 < P.prob A) (_hb : 0 < P.prob B) :
    P.cond A B = P.cond B A * P.prob A / P.prob B := by
  have e : both B A = both A B := funext fun w => Bool.and_comm (B w) (A w)
  rw [productRule P B A ha, e]
  rfl

/-!
Workshop. Split the probability of A into two conditional contributions
according to whether B succeeds or fails. Assume both branches have
positive mass.

Hint. First check the identity with indicators on a single row.

Solution. The product rule replaces each contribution by a joint
probability. At every row exactly one branch is active, and that branch
contributes the indicator of A. Additivity returns the probability of A.
-/

theorem totalProbability (A B : Ω → Bool) (hb : 0 < P.prob B)
    (hc : 0 < P.prob (fun w => !B w)) :
    P.prob A = P.cond A B * P.prob B +
      P.cond A (fun w => !B w) * P.prob (fun w => !B w) := by
  rw [productRule P A B hb, productRule P A _ hc]
  unfold Law.prob Law.mean
  rw [← totalAdd]
  congr 1
  funext w
  cases h : B w <;> simp [indicator, both, h, Rat.add_zero, Rat.zero_add]

/-!
## 5. Independence

Two events are independent if the probability of their intersection
is the product of their probabilities. This definition still makes
sense for events of probability zero.

Scope. Independence is a property of the law as well as of the two
events. We test it for pairs.
-/

def Law.independent (P : Law Ω) (A B : Ω → Bool) : Prop :=
  P.prob (both A B) = P.prob A * P.prob B

/-!
Lemma. Independence is symmetric.

Proof. Switching the tests leaves their intersection unchanged. The
two scalar probabilities commute under multiplication.
-/

theorem symmetry (A B : Ω → Bool) (h : P.independent A B) :
    P.independent B A := by
  have e : both B A = both A B := funext fun w => Bool.and_comm (B w) (A w)
  unfold Law.independent
  rw [e, Rat.mul_comm]
  exact h

/-!
Theorem. Given a positive probability for B, independence is equivalent
to the conditional probability of A given B equalling its probability.

Proof. Factor the joint mass by independence and cancel the denominator.
In reverse multiply the conditional equation by the mass of B and use
the product rule.
-/

theorem unchanged (A B : Ω → Bool) (hb : 0 < P.prob B) :
    P.independent A B ↔ P.cond A B = P.prob A := by
  constructor
  · intro h
    unfold Law.cond
    rw [show P.prob (both A B) = _ from h]
    exact Rat.mul_div_cancel (Rat.ne_of_gt hb)
  · intro h
    unfold Law.independent
    rw [← productRule P A B hb, h]

/-!
Exercise. Classify all events independent of themselves.

Hint. Intersecting an event with itself leaves the event unchanged.

Solution. If its mass is p, independence says that p equals its square.
Move the left side to the right and factor as {lit}`p * (p - 1)`.
A product of rationals is zero precisely when a factor vanishes. Both
zero and one satisfy the original equation.
-/

theorem independentSelf (A : Ω → Bool) :
    P.independent A A ↔ P.prob A = 0 ∨ P.prob A = 1 := by
  have e : both A A = A := by funext w; simp [both]
  unfold Law.independent
  rw [e]
  constructor
  · intro h
    have z : P.prob A * (P.prob A - 1) = 0 := by grind
    rcases Rat.mul_eq_zero.mp z with z | z
    · exact Or.inl z
    · right; grind
  · rintro (h | h) <;> simp [h]

/-!
## 6. Random variables and their distributions

A random variable is a function from outcomes to values. Its distribution
is the law formed by replacing each outcome with its value and keeping
the weight. A test on values can equally well be made by computing the
value first on each original outcome.

Scope. Values may have any type. Repeated values keep their original rows,
which avoids choosing an ordering for the values.
-/

variable {V : Type}

def pushRows (X : Ω → V) (rows : List (Ω × Weight)) : List (V × Weight) :=
  rows.map (fun row => (X row.1, row.2))

/-!
Lemma. The weighted total of a function on the new rows is the weighted
total of its composition with the random variable on the old rows.

Proof. The totals vanish for empty lists. In both computations the first
term is the original weight times the function evaluated at the new
value. The remaining totals coincide by induction.
-/

theorem transfer (X : Ω → V) (rows : List (Ω × Weight)) (g : V → Rat) :
    total (pushRows X rows) g = total rows (fun w => g (X w)) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨w, p⟩ := row
    change p.val * g (X w) + total (pushRows X rows) g =
      p.val * g (X w) + total rows (fun u => g (X u))
    rw [ih]

/-!
Theorem. Replacing outcomes by values preserves normalization.

Proof. Transfer the constant function one. Composing with any random
variable leaves this function constant, so its original total is one.
-/

theorem pushMass (X : Ω → V) :
    total (pushRows X P.rows) (fun _ => 1) = 1 := by
  rw [transfer]
  exact P.unit

def Law.distribution (P : Law Ω) (X : Ω → V) : Law V :=
  ⟨pushRows X P.rows, pushMass P X⟩

/-!
Exercise. Show that testing a value under its distribution gives the
probability of the corresponding event in the original experiment.

Hint. Choose the function in the transfer lemma to pay zero or one.

Solution. The indicator of the test after computing the value is exactly
the composition of the test indicator with the random variable. Transfer
identifies the means of these two functions.
-/

theorem preimage (X : Ω → V) (A : V → Bool) :
    (P.distribution X).prob A = P.prob (fun w => A (X w)) :=
  transfer X P.rows (indicator A)

/-!
## 7. Means and squared error

To predict an observation X using a single number c, measure the cost by
the square of the difference. Variance is the mean cost incurred by using
the mean as predictor. The second moment is the mean of the square.

Scope. We consider rational predictors and finite laws. Every displayed
moment is a finite sum.
-/

def Law.cost (P : Law Ω) (X : Ω → Rat) (c : Rat) : Rat :=
  P.mean (fun w => (X w - c) * (X w - c))

def Law.variance (P : Law Ω) (X : Ω → Rat) : Rat := P.cost X (P.mean X)

/-!
Lemma. The mean squared error is the second moment minus twice the
predictor times the mean plus the square of the predictor.

Proof. Expand the square row by row. Split the expectation of the three
terms, pull out the coefficient of X, and evaluate the final constant.
-/

theorem expandCost (X : Ω → Rat) (c : Rat) :
    P.cost X c = P.mean (fun w => X w * X w) - 2 * c * P.mean X + c * c := by
  have e : (fun w => (X w - c) * (X w - c)) =
      (fun w => X w * X w + (-2 * c) * X w + c * c) := by
    funext w
    grind
  unfold Law.cost Law.mean
  rw [e, totalAdd, totalAdd, totalScale P.rows (-2 * c)]
  have k := meanConstant P (c * c)
  unfold Law.mean at k
  rw [k]
  grind

/-!
Theorem. Variance equals the second moment minus the square of the mean.

Proof. Substitute the mean for the predictor in the expansion. Two
negative copies and one positive copy of the square leave one negative
copy.
-/

theorem varianceFormula (X : Ω → Rat) :
    P.variance X = P.mean (fun w => X w * X w) - P.mean X * P.mean X := by
  unfold Law.variance
  rw [expandCost]
  grind

/-!
Workshop. Prove that predicting by the mean minimizes the mean squared
error among constant predictors.

Hint. Subtract the variance from the cost of predicting by c.

Solution. Substituting both formulas cancels the second moments. The
remaining difference is the square of c minus the mean, with subtraction
inside the square. A rational square is nonnegative, so the proposed
cost is at least the variance.
-/

theorem bestPrediction (X : Ω → Rat) (c : Rat) : P.variance X ≤ P.cost X c := by
  rw [varianceFormula, expandCost]
  have sq : 0 ≤ (c - P.mean X) * (c - P.mean X) := by
    by_cases h : 0 ≤ c - P.mean X
    · exact Rat.mul_nonneg h h
    · have h' : 0 ≤ -(c - P.mean X) := by grind
      have e := Rat.mul_nonneg h' h'
      grind
  grind

/-!
## 8. Two observations at once

The joint distribution records pairs of values. The covariance of two
numerical observations is the mean of their product minus the product of
their means. Observations are uncorrelated when their covariance is zero.

Scope. Both observations are made in the same experiment. The variance
identity does not require independence.
-/

def Law.cov (P : Law Ω) (X Y : Ω → Rat) : Rat :=
  P.mean (fun w => X w * Y w) - P.mean X * P.mean Y

/-!
Lemma. Covariance is symmetric.

Proof. Commuting the factors in each row preserves the product
observation. Commuting the two scalar means preserves their product too.
-/

theorem covarianceSymm (X Y : Ω → Rat) : P.cov X Y = P.cov Y X := by
  have e : (fun w => X w * Y w) = (fun w => Y w * X w) :=
    funext fun w => Rat.mul_comm _ _
  unfold Law.cov
  rw [e, Rat.mul_comm (P.mean X)]

/-!
Theorem. The variance of a sum equals the sum of the variances plus twice
the covariance.

Proof. Use the second moment formula. The square of the sum has two
individual squares and twice the product. The square of the summed means
has the same pattern. Subtracting pairs of corresponding terms gives
the two variances and twice the covariance.
-/

theorem varianceSum (X Y : Ω → Rat) :
    P.variance (fun w => X w + Y w) =
      P.variance X + P.variance Y + 2 * P.cov X Y := by
  have e : (fun w => (X w + Y w) * (X w + Y w)) =
      (fun w => X w * X w + Y w * Y w + 2 * (X w * Y w)) := by
    funext w
    grind
  rw [varianceFormula, varianceFormula, varianceFormula, e]
  unfold Law.cov Law.mean
  rw [totalAdd, totalAdd, totalScale P.rows 2, totalAdd]
  grind

/-!
Exercise. For two independent events prove that the variance of the
number of successes is the sum of the two indicator variances.

Hint. Multiply the indicators and examine the four possible outcomes.

Solution. The product pays one precisely when both events succeed.
Its mean is therefore their joint probability. Independence makes that
the product of the two means, so the covariance term vanishes.
-/

theorem independentCount (A B : Ω → Bool) (h : P.independent A B) :
    P.variance (fun w => indicator A w + indicator B w) =
      P.variance (indicator A) + P.variance (indicator B) := by
  have e : (fun w => indicator A w * indicator B w) = indicator (both A B) := by
    funext w
    cases ha : A w <;> cases hb : B w <;> simp [indicator, both, ha, hb]
  rw [varianceSum]
  unfold Law.cov
  unfold Law.independent Law.prob at h
  rw [e, h]
  grind

/-!
## 9. Conditional means

For a conditional mean on B, first set observations outside B to zero
by multiplying by the indicator. Average the result and divide by the
probability of B. Call this new number the local mean on B.

Scope. We split the sample space into two blocks, each of positive mass.
All conditional means use the corresponding positive divisor.
-/

def Law.localMean (P : Law Ω) (X : Ω → Rat) (B : Ω → Bool) : Rat :=
  P.mean (fun w => X w * indicator B w) / P.prob B

/-!
Lemma. Multiplying the local mean by its block probability gives the
original mean contribution from the block.

Proof. Substitute the defining ratio. Positive block probability permits
cancellation of its denominator.
-/

theorem block (X : Ω → Rat) (B : Ω → Bool) (h : 0 < P.prob B) :
    P.localMean X B * P.prob B = P.mean (fun w => X w * indicator B w) :=
  Rat.div_mul_cancel (Rat.ne_of_gt h)

/-!
Theorem. The overall mean is the weighted average of the two local
means, weighted by the two block probabilities.

Proof. Cancel the block denominators using the lemma. The sum of the
two masked observations is X on every row, since exactly one indicator
is one. Additivity gives the result.
-/

theorem tower (X : Ω → Rat) (B : Ω → Bool)
    (hb : 0 < P.prob B) (hc : 0 < P.prob (fun w => !B w)) :
    P.mean X = P.localMean X B * P.prob B +
      P.localMean X (fun w => !B w) * P.prob (fun w => !B w) := by
  rw [block P X B hb, block P X _ hc]
  unfold Law.mean
  rw [← totalAdd]
  congr 1
  funext w
  cases h : B w <;> simp [indicator, h, Rat.add_zero, Rat.zero_add]

/-!
Workshop. Suppose the two local means agree. Identify their common value.

Hint. What is the sum of the two weights in the theorem?

Solution. Replace the second local mean in the weighted average by
the first. Factor out the common mean. The probabilities of a block
and its complement add to one, so this mean equals the overall mean.
-/

theorem equalBlocks (X : Ω → Rat) (B : Ω → Bool)
    (hb : 0 < P.prob B) (hc : 0 < P.prob (fun w => !B w))
    (h : P.localMean X B = P.localMean X (fun w => !B w)) :
    P.mean X = P.localMean X B := by
  rw [tower P X B hb hc, ← h, ← Rat.mul_add, Rat.add_comm, complement]
  simp

/-!
## 10. Large values and rare events

A tail bound limits the probability of large observations using a simpler
average. The key is to replace the observation by a smaller one which
has a known mean on the event in question.

Scope. Thresholds are positive. Bounds are written after multiplication
by the threshold so every comparison uses exact rational operations.
-/

/-!
Lemma. A nonnegative observation which reaches at least t throughout
an event dominates t times its indicator, pointwise.

Proof. Inside the event the right side is t, so the threshold assumption
applies. Outside it the right side is zero, so nonnegativity suffices.
-/

theorem indicatorBound (X : Ω → Rat) (A : Ω → Bool) (t : Rat)
    (hx : ∀ w, 0 ≤ X w) (ha : ∀ w, A w = true → t ≤ X w) (w : Ω) :
    t * indicator A w ≤ X w := by
  cases h : A w with
  | false => simpa [indicator, h] using hx w
  | true => simpa [indicator, h] using ha w h

/-!
Theorem. Markov's inequality. For a nonnegative observation X, the
probability of reaching or exceeding t, multiplied by t, is at most
the mean of X.

Proof. Use the event determined by the threshold test. The pointwise
bound compares two observations, so the order is preserved by taking
means. Pull the scalar t outside the mean of the indicator.
-/

theorem markov (X : Ω → Rat) (t : Rat) (_ht : 0 < t) (hx : ∀ w, 0 ≤ X w) :
    t * P.prob (fun w => decide (t ≤ X w)) ≤ P.mean X := by
  unfold Law.prob Law.mean
  rw [← totalScale]
  apply totalMono
  apply indicatorBound _ _ _ hx
  intro w h
  exact of_decide_eq_true h

/-!
Exercise. Show that the inequality can be sharp by taking the switch
observation to be ten when on and zero when off, with threshold ten.

Hint. Compare the observation directly to ten times its success indicator.

Solution. The threshold is reached on the on row only. Both the mean and
the threshold times the tail probability are ten quarters.
-/

theorem sharpBound :
    10 * switchLaw.prob (fun w => decide ((10 : Rat) ≤ if w then 10 else 0)) =
      switchLaw.mean (fun w => if w then 10 else 0) := by
  decide +kernel

/-!
## 11. From variance to concentration

The deviation of X is its difference from its mean. Test for deviations
of size at least t by testing whether their squares reach the square of t.
This treats the upper and lower tails together.

Scope. The statement concerns the squared tail test. The common mean
of repeated measurements will be handled in the next lesson.
-/

def far (X : Ω → Rat) (c t : Rat) (w : Ω) : Bool :=
  decide (t * t ≤ (X w - c) * (X w - c))

/-!
Lemma. A rational square is nonnegative.

Proof. For a nonnegative input multiply two nonnegative factors. For a
negative input negate both factors first, since the two signs cancel.
-/

theorem squareNonnegative (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have e := Rat.mul_nonneg h' h'
    grind

/-!
Theorem. Chebyshev's inequality. The probability of a squared deviation
of at least t squared, times t squared, is at most the variance.

Proof. The observation given by squared deviation is nonnegative by
the lemma. Its mean is the variance by definition. Apply Markov's
inequality to this observation with positive threshold t squared.
-/

theorem chebyshev (X : Ω → Rat) (t : Rat) (ht : 0 < t) :
    (t * t) * P.prob (far X (P.mean X) t) ≤ P.variance X := by
  have pos := Rat.mul_lt_mul_of_pos_left ht ht
  rw [Rat.mul_zero] at pos
  exact markov P (fun w => (X w - P.mean X) * (X w - P.mean X))
    (t * t) pos (fun _ => squareNonnegative _)

/-!
Workshop. When variance is zero, show that every positive squared
deviation threshold has probability zero.

Hint. A positive probability would give a strictly positive product.

Solution. Chebyshev bounds the product by zero. If the probability were
positive, multiplying it by the positive threshold twice would contradict
this bound. The probability is nonnegative, so it equals zero.
-/

theorem zeroSpread (X : Ω → Rat) (h : P.variance X = 0)
    (t : Rat) (ht : 0 < t) : P.prob (far X (P.mean X) t) = 0 := by
  have b := chebyshev P X t ht
  rw [h] at b
  have nn := (bounds P (far X (P.mean X) t)).1
  by_cases hp : 0 < P.prob (far X (P.mean X) t)
  · have h₁ := Rat.mul_lt_mul_of_pos_left hp ht
    rw [Rat.mul_zero] at h₁
    have h₂ := Rat.mul_lt_mul_of_pos_left h₁ ht
    rw [Rat.mul_zero, ← Rat.mul_assoc] at h₂
    grind
  · grind

/-!
## 12. Repeated measurements

Let S be the sum of the first n observations of a sequence, starting at
index zero. We compare S to n times a common mean. The test for a deviation
of size t in the average is a deviation of size n times t in this sum.

Scope. This is a finite sample bound. The variance hypothesis requires
zero covariance of each new observation with the previous sum. No
distributional limit or infinite sequence of independent events is assumed.
-/

def partialSum (X : Nat → Ω → Rat) : Nat → Ω → Rat
  | 0 => fun _ => 0
  | n + 1 => fun w => partialSum X n w + X n w

/-!
Lemma. For observations with common mean m the mean of their first n
terms summed is n times m.

Proof. The empty sum has mean zero. Adding the next observation adds m
to the mean by linearity, giving the induction step.
-/

theorem sumMean (X : Nat → Ω → Rat) (m : Rat)
    (h : ∀ i, P.mean (X i) = m) (n : Nat) :
    P.mean (partialSum X n) = (n : Rat) * m := by
  induction n with
  | zero =>
    change P.mean (fun _ => 0) = (0 : Rat) * m
    rw [meanConstant, Rat.zero_mul]
  | succ n ih =>
    have e : P.mean (partialSum X (n+1)) =
        P.mean (partialSum X n) + P.mean (X n) := totalAdd P.rows _ _
    rw [e, ih, h]
    grind

/-!
Theorem. If every observation has variance v and covariance zero with
the preceding sum, the variance of the first n terms summed is n times v.

Proof. At zero both moments of the empty sum vanish. Apply the variance
of a sum formula to each new observation. Its covariance term vanishes
and its variance contributes exactly v at each step.
-/

theorem sumVariance (X : Nat → Ω → Rat) (v : Rat)
    (hv : ∀ i, P.variance (X i) = v)
    (hc : ∀ i, P.cov (partialSum X i) (X i) = 0) (n : Nat) :
    P.variance (partialSum X n) = (n : Rat) * v := by
  induction n with
  | zero =>
    change P.variance (fun _ => 0) = (0 : Rat) * v
    rw [varianceFormula, meanConstant, meanConstant]
    grind
  | succ n ih =>
    rw [partialSum, varianceSum, ih, hv, hc]
    grind

/-!
Exercise. Give a bound on the chance that the first n measurements
summed deviate from n times m by at least n times t in the squared test,
for positive n and t.

Hint. Use the two preceding identities to rewrite Chebyshev's inequality.

Solution. Use threshold n times t for the sum. The square of this
threshold multiplies the tail probability. The centre is n times m and
the variance on the right is n times v, as claimed.
-/

theorem sampleBound (X : Nat → Ω → Rat) (m v t : Rat) (n : Nat)
    (hn : 0 < (n : Rat)) (ht : 0 < t) (hm : ∀ i, P.mean (X i) = m)
    (hv : ∀ i, P.variance (X i) = v)
    (hc : ∀ i, P.cov (partialSum X i) (X i) = 0) :
    (n * t) * (n * t) * P.prob (far (partialSum X n) (n * m) (n * t)) ≤ n * v := by
  have pos := Rat.mul_lt_mul_of_pos_left ht hn
  rw [Rat.mul_zero] at pos
  have b := chebyshev P (partialSum X n) (n * t) pos
  rwa [sumMean P X m hm, sumVariance P X v hv hc] at b

/-!
## 13. Waiting for the first success

Imagine a sequence of trials. Conditional on surviving the first n trials
without a success, the next trial has failure probability q. This suggests
a recurrence for the surviving mass. Start with one and multiply by q
after each failure. The first success on trial n plus one has mass equal
to the surviving mass after n trials times one minus q.

Scope. We analyze the recurrence at finite horizons. Use q between zero
and one as a probability. The algebraic identities hold even for an
arbitrary rational q, and include both endpoints.
-/

def survival (q : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => survival q n * q

def successMass (q : Rat) (n : Nat) := survival q n * (1 - q)

def byTrial (q : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => byTrial q n + successMass q n

/-!
Lemma. The first success mass on a trial is the drop in survival mass
across that trial.

Proof. Expand the factor one minus q. The term containing q equals
survival after the trial by the recursion.
-/

theorem dropMass (q : Rat) (n : Nat) :
    successMass q n = survival q n - survival q (n + 1) := by
  rw [successMass, survival]
  grind

/-!
Theorem. The accumulated first success mass through n trials plus the
mass still waiting equals one.

Proof. Before the first trial the two quantities are zero and one.
At each step the new success mass is precisely the decrease in survival.
Their sum therefore stays unchanged.
-/

theorem finiteWaiting (q : Rat) (n : Nat) : byTrial q n + survival q n = 1 := by
  induction n with
  | zero => rw [byTrial, survival, Rat.zero_add]
  | succ n ih =>
    rw [byTrial, dropMass]
    grind

/-!
Workshop. Prove a multiplicative form of the memoryless property. The
mass surviving m plus n trials is the product of the two survival masses.

Hint. Induct on the number of additional trials.

Solution. With zero extra trials the second factor is one. Adding an
extra trial multiplies the previous mass by q. By induction the previous
mass splits into two factors, and associativity attaches q to the second
factor to give the next survival mass.
-/

theorem memoryless (q : Rat) (m n : Nat) :
    survival q (m + n) = survival q m * survival q n := by
  induction n with
  | zero => rw [Nat.add_zero, survival, Rat.mul_one]
  | succ n ih =>
    rw [Nat.add_succ, survival, ih, survival, Rat.mul_assoc]

/-!
## 14. Two-state Markov chains

A Markov update uses only the current state to select the next state.
From state zero move to one with probability a. From one move to zero
with probability b. If the current mass of one is x, its next mass comes
from entries from zero and stays in one. A stationary mass is unchanged
by the update.

Scope. Rates and starting masses lie in the closed unit interval. The
stationarity and difference identities also hold as polynomial formulas.
-/

def step (a b x : Rat) := (1 - x) * a + x * (1 - b)

def unitInterval (x : Rat) : Prop := 0 ≤ x ∧ x ≤ 1

/-!
Lemma. Valid transition rates carry a valid mass to a valid mass.

Proof. The new mass is the sum of two nonnegative products. Each is
bounded above by its starting mass, since the corresponding transition
probability is at most one. These two starting masses sum to one.
-/

theorem validStep {a b x : Rat} (ha : unitInterval a) (hb : unitInterval b)
    (hx : unitInterval x) : unitInterval (step a b x) := by
  unfold unitInterval at *
  have nx : 0 ≤ 1 - x := by grind
  have nb : 0 ≤ 1 - b := by grind
  have ub : 1 - b ≤ 1 := by grind
  have l := Rat.mul_nonneg nx ha.1
  have r := Rat.mul_nonneg hx.1 nb
  have s := Rat.mul_le_mul_of_nonneg_left ha.2 nx
  have t := Rat.mul_le_mul_of_nonneg_left ub hx.1
  unfold step
  grind

/-!
Theorem. A mass x is stationary exactly when the two directed flows
between states are equal.

Proof. Subtract the current mass from the updated mass. The difference
is the inflow from zero minus the outflow to zero. This vanishes exactly
when those flows agree.
-/

theorem balance (a b x : Rat) : step a b x = x ↔ (1 - x) * a = x * b := by
  unfold step
  constructor <;> intro h <;> grind

/-!
Exercise. Determine how one update changes the difference between two
starting masses.

Hint. Expand both expressions before subtracting.

Solution. The constant terms a cancel, leaving the coefficient one minus
a minus b multiplying the old difference. In particular the formula
also covers a zero coefficient.
-/

theorem stepDifference (a b x y : Rat) :
    step a b x - step a b y = (1 - a - b) * (x - y) := by
  unfold step
  grind

/-!
## 15. Designing a sampling rule

To sample a target law on two states, propose switching to the other
state. Suppose the target mass x of one is positive and at most one
half. Accept every proposal from one to zero, and accept a proposal from
zero to one with probability {lit}`x / (1 - x)`. This design balances the
two flows.

Scope. We establish stationarity and its uniqueness for this two-state
rule. Stationarity alone gives no convergence guarantee, as the last
example shows.
-/

/-!
Lemma. The proposed acceptance probability is in the unit interval.

Proof. The denominator is positive and the numerator lies between zero
and the denominator. Multiply the ratio by the denominator to recover x.
A negative ratio would give a negative product, and a ratio greater
than one would give a product greater than the denominator.
-/

theorem validRatio (x : Rat) (hx : 0 < x) (h : x ≤ 1 - x) :
    unitInterval (x / (1 - x)) := by
  have d : 0 < 1 - x := by grind
  have e : x / (1 - x) * (1 - x) = x := Rat.div_mul_cancel (Rat.ne_of_gt d)
  constructor
  · by_cases s : x / (1 - x) < 0
    · have c := Rat.mul_lt_mul_of_pos_left s d
      rw [Rat.mul_zero, Rat.mul_comm, e] at c
      grind
    · exact Rat.not_lt.mp s
  · by_cases s : 1 < x / (1 - x)
    · have c := Rat.mul_lt_mul_of_pos_left s d
      rw [Rat.mul_one, Rat.mul_comm, e] at c
      grind
    · exact Rat.not_lt.mp s

/-!
Theorem. The proposed rule preserves the target mass.

Proof. The incoming flow is one minus x multiplied by the acceptance
ratio. Since one minus x is positive, cancellation gives x. The outgoing
flow is x multiplied by one. Apply the balance equivalence.
-/

theorem targetStationary (x : Rat) (_hx : 0 < x) (h : x ≤ 1 - x) :
    step (x / (1 - x)) 1 x = x := by
  have d : 0 < 1 - x := by grind
  apply (balance _ _ _).mpr
  rw [Rat.mul_one, Rat.mul_comm]
  exact Rat.div_mul_cancel (Rat.ne_of_gt d)

/-!
Exercise. Show that this is the only stationary mass.

Hint. Subtract the two stationary equations using the previous lesson.

Solution. The difference between stationary masses equals its own
product by the negative acceptance ratio. Moving all terms to one side
gives the difference times one plus the ratio equal to zero. The latter
factor is strictly positive by the lemma, so the difference vanishes.
-/

theorem uniqueStationary (x y : Rat) (hx : 0 < x) (h : x ≤ 1 - x)
    (hy : step (x / (1 - x)) 1 y = y) : y = x := by
  have e := stepDifference (x / (1 - x)) 1 y x
  rw [hy, targetStationary x hx h] at e
  have nn := (validRatio x hx h).1
  have z : (y - x) * (1 + x / (1 - x)) = 0 := by grind
  rcases Rat.mul_eq_zero.mp z with hz | hz <;> grind

/-!
Example. At a target of one half both directions are always accepted.
Compute the first two updates starting with all mass on zero.

Proof. The acceptance ratio at one half is one. The first update moves
the full mass to state one. The second returns it to state zero. At mass one half
the inflow and outflow are equal, so this mass is stationary.
-/

theorem alternating :
    step 1 1 0 = 1 ∧ step 1 1 (step 1 1 0) = 0 ∧ step 1 1 (1/2) = 1/2 := by
  decide +kernel

/-!
Define the trajectory by applying the same update at every time,
starting at zero. Time is a natural number.
-/

def flipMass : Nat → Rat
  | 0 => 0
  | n+1 => step 1 1 (flipMass n)

/-!
Lemma. At each even time the mass is zero. At each odd time it is one.

Proof. The first pair follows from the initial condition and the first
update. If the current pair is zero and one, the next update returns
zero and the update after it returns one. This proves both formulas
by induction on the pair number.
-/

theorem evenOddMass (n : Nat) :
    flipMass (2*n) = 0 ∧ flipMass (2*n+1) = 1 := by
  induction n with
  | zero => exact ⟨rfl, alternating.1⟩
  | succ n ih =>
    have back : step 1 1 1 = 0 := by
      have h := alternating.2.1
      rwa [alternating.1] at h
    have e : flipMass (2*(n+1)) = 0 := by
      rw [show 2*(n+1) = 2*n+1+1 by omega, flipMass, ih.2, back]
    exact ⟨e, by rw [flipMass, e, alternating.1]⟩

/-!
Workshop. Prove that the trajectory has no rational limit. Convergence
to L means that for every positive tolerance all sufficiently late
values are strictly between L minus the tolerance and L plus it.

Hint. Choose a tolerance of one half and find two consecutive times
after any proposed cutoff.

Solution. If the cutoff is N, both twice N and twice N plus one are
late enough. Their masses are zero and one. For zero to lie in the open
interval, L must be less than one half. For one to lie in it, L must be
greater than one half. These inequalities contradict each other.
-/

theorem flipHasNoLimit :
    ¬ ∃ L : Rat, ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
       L - ε < flipMass n ∧ flipMass n < L + ε := by
  rintro ⟨L, h⟩
  obtain ⟨N, late⟩ := h (1/2) (by decide +kernel)
  have left := (late (2*N) (by omega)).1
  have right := (late (2*N+1) (by omega)).2
  rw [(evenOddMass N).1] at left
  rw [(evenOddMass N).2] at right
  grind

end MathBooks.FiniteProbability
