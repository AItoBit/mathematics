import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde

set_option doc.verso true

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology
namespace Chance


/-!
# Probability

Read each statement first. For a problem, pause at the hint and try to construct the argument. Each solution is followed by its formal proof.

*1.* A finite probability space. *2.* Combining events. *3.* Updating after evidence. *4.* What independence means. *5.* Sampling without replacement. *6.* Counting successes. *7.* Waiting for a first success. *8.* Poisson counts. *9.* Poisson processes. *10.* Payoffs and expected values. *11.* The cost of prediction. *12.* Joint laws and independence. *13.* Covariance and risk. *14.* Conditioning on a group. *15.* Moment generating functions. *16.* Area and cumulative probability. *17.* Moments of a rising density. *18.* Waiting for the first arrival. *19.* Quantiles and extremes. *20.* The normal curve. *21.* The gamma family. *22.* Bounding rare events. *23.* A weak law of large numbers. *24.* Finite Markov chains. *25.* Equilibrium and convergence. *26.* Reversible sampling. *27.* A walk between barriers.
-/

/-!
## 1. A finite probability space

A coin lands bright side up three times in five on average. A second coin always lands bright side up. Both descriptions use the words bright and dark. What distinguishes them mathematically is the mass assigned to each outcome.

Start with a finite set $`\Omega` of mutually exclusive, exhaustive outcomes. Give $`i` a real weight $`w_i\geq0`, with $`\sum_{i\in\Omega} w_i=1`. The pair is a probability law. An event $`A` is a subset of outcomes, and its probability is $`P(A)=\sum_{i\in A}w_i`. An empty sum equals zero. The same outcome can belong to many events.

In Lean, a type carries the possible outcomes. Fintype supplies a list without repetition of all its elements, and DecidableEq lets us test whether two outcomes agree. We write univ for all outcomes and m.pr A for the probability of $`A` under law $`m`.

*Scope.* Finite sample spaces with real weights. Outcomes of weight zero are allowed.
-/

/-!
### Theorem 1.1 — The sure event

Every finite probability law gives the whole sample space probability one.

*Proof.* The event $`\Omega` contains each outcome once. Substituting it into the definition of event probability produces the sum of all weights, exactly the sum constrained by normalization.

$$`P(\Omega)=\sum_{i\in\Omega}w_i=1.`

In Lean, the field total holds the evidence that the sum equals one. The two sides of the desired assertion reduce to the type of this evidence, so the proof can supply that field directly.

*Reading note.* A law is data together with proofs of its required properties. A collection of arbitrary scores becomes a candidate law only after the two checks on its weights.
-/

variable {Ω : Type} [Fintype Ω]

structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

def Law.pr (m : Law Ω) (A : Finset Ω) := ∑ i ∈ A, m.w i

theorem sure (m : Law Ω) : m.pr univ = 1 := m.total

/-!
### Lemma 1.2 — An empty event

For any finite probability law, $`P(\varnothing)=0`.

*Proof.* Write the probability as a sum. There is no $`i` with $`i\in\varnothing`, so there are no summands. A finite sum starts with the additive identity and adds each summand in turn. Here that procedure leaves the initial zero untouched.

This convention makes it possible to remove the last element of an event and still use the same summation rule at the next step. Lean applies the empty-sum rule after unfolding the definition of probability.

*Reading note.* A set with probability zero need not be empty. A model can assign weight zero to individual outcomes.
-/

lemma voidMass (m : Law Ω) : m.pr ∅ = 0 := by
  simp [Law.pr]

/-!
### Lemma 1.3 — Probability has a lower bound

For every event $`A`, $`0\leq P(A)`.

*Proof.* Enumerate the elements of $`A` in any order. Start a running total at zero. Each addition increases the total or leaves it unchanged because the weight of the element is nonnegative. By induction the final total is nonnegative as well.

$$`0\leq \sum_{i\in A}w_i.`

The finite-sum lemma used below asks for the bound on each index belonging to $`A`. The field pos gives the bound on every index, so no additional information about membership is necessary.

*Reading note.* Normalization plays no part in this argument. The same proof applies to a finite pile of unnormalized nonnegative weights.
-/

lemma massPos (m : Law Ω) (A : Finset Ω) : 0 ≤ m.pr A :=
  sum_nonneg fun i _ => m.pos i

/-!
### Theorem 1.4 — Enlarging an event

If $`A\subseteq B`, then $`P(A)\leq P(B)`.

*Proof.* Keep all the terms of the sum for $`A`. To obtain the sum for $`B`, append exactly the terms indexed by $`B\setminus A`. No original term disappears because of the inclusion, and no new term is counted twice.

$$`P(B)-P(A)=\sum_{i\in B\setminus A}w_i\geq0.`

The last comparison follows term by term. Lean's sum comparison takes an inclusion and a nonnegativity proof for each additional term. Both are available directly.

*Reading note.* Strict inclusion alone cannot force a strict increase. An additional outcome may have weight zero.
-/

theorem nested (m : Law Ω) {A B : Finset Ω} (h : A ⊆ B) :
    m.pr A ≤ m.pr B :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => m.pos i)

/-!
### Example 1.5 — A coin with unequal faces

Give bright probability $`3/5` and dark the remaining mass. Construct a valid law and evaluate the event consisting only of bright.

*Solution.* Use the Boolean values true for bright and false for dark. More generally, let $`p` lie between zero and one. Put weight $`p` at true and $`1-p` at false. The lower bound on $`p` handles the first weight and the upper bound handles the second. Their sum is one.

Now set $`p=3/5`. The event contains just the true outcome. Its sum has one term and equals $`3/5`.

*Reading note.* Keeping $`p` as a parameter in the construction also handles coins for which one of the two faces has probability zero.
-/

def coin (p : ℝ) (h : 0 ≤ p) (k : p ≤ 1) : Law Bool where
  w b := if b then p else 1 - p
  pos b := by cases b <;> simp [h, k]
  total := by simp

theorem biased : (coin (3/5) (by norm_num) (by norm_num)).pr {true}
    = 3/5 := by simp [Law.pr, coin]

/-!
### Exercise 1.6 — A ceiling for every event

Show that an event under a finite law can never have probability greater than one.

*Hint.* Which event contains every event, including itself?

*Solution.* Every element of $`A` belongs to the sample space by definition, giving $`A\subseteq\Omega`. The comparison theorem therefore gives $`P(A)\leq P(\Omega)`. The right side equals one by normalization. Chaining the inequality and equality gives the claim.

$$`0\leq P(A)\leq 1.`

The left inequality here recalls the earlier lemma. The code below proves the new upper bound.

*Reading note.* A useful check when counting is to test the largest possible event first. Even before computing its probability, every proposed answer must satisfy this ceiling.
-/

theorem massBound (m : Law Ω) (A : Finset Ω) : m.pr A ≤ 1 :=
  (nested m (subset_univ A)).trans_eq (sure m)

/-!
### Exercise 1.7 — Recovering the weights

Given the probability of each event, recover the original weight $`w_i` of a specified outcome $`i`.

*Hint.* Choose an event whose sum has only one summand.

*Solution.* Take the singleton $`\{i\}`. An index contributes to its sum precisely when it equals $`i`. Thus the sum reduces to one copy of the value at $`i`.

$$`P(\{i\})=\sum_{j\in\{i\}}w_j=w_i.`

This also works for an outcome with weight zero. No division or positivity assumption is needed to recover an individual weight.

*Reading note.* The indices are the outcomes. Equal numerical weights at two distinct indices still represent two separate contributions to a larger event.
-/

theorem atomic (m : Law Ω) (i : Ω) : m.pr {i} = m.w i := by
  simp [Law.pr]

/-!
### Workshop 1.8 — When counting is justified

A finite law assigns the same real weight $`c` to every outcome. Derive a probability formula for every event using only cardinalities.

*Hint.* Work out what normalization says about $`c` before dividing by the size of the sample space.

*Solution.* Put $`n=|\Omega|`. Summing the constant weight over $`\Omega` gives $`nc=1`. In particular $`n` cannot be zero, since that would give $`0=1`. For $`k=|A|`, summing over $`A` gives $`P(A)=kc`.

$$`nP(A)=nkc=k(nc)=k,\qquad P(A)=k/n.`

The formal proof first clears the now legitimate denominator. The cardinalities are cast into the real numbers so division retains fractional values.

*Reading note.* The hypothesis concerns the elementary outcomes you decide to count. Categories obtained by grouping unequal numbers of outcomes may have unequal probabilities.
-/

theorem uniformRule (m : Law Ω) (c : ℝ) (h : ∀ i, m.w i = c)
    (A : Finset Ω) : m.pr A = A.card / (Fintype.card Ω : ℝ) := by
  have H := m.total
  simp [h] at H
  have hp : (Fintype.card Ω : ℝ) ≠ 0 := by
    intro hz
    simp [hz] at H
  apply (eq_div_iff hp).2
  simp only [Law.pr, h, sum_const, nsmul_eq_mul]
  rw [mul_assoc, mul_comm c, H, mul_one]

/-!
## 2. Combining events

Two alarms share a power supply. A report lists the fraction of times each alarm rings. To find the fraction on which at least one rings, we need to account for simultaneous alarms. The same difficulty arises when counting students enrolled in two courses.

Write $`A\cup B` for outcomes belonging to either event or both, and $`A\cap B` for outcomes in both. The difference $`A\setminus B` contains the outcomes in $`A` that lie outside $`B`. The complement $`A^c` abbreviates $`\Omega\setminus A`. Two events are disjoint if their intersection is empty.

Imagine keeping one receipt for each contributing weight. Adding two probabilities can leave you with two receipts for one outcome. The identities in this chapter record exactly where to return the extra receipt. They work for any nonnegative weights with total one.

*Scope.* Two events under one finite law. No independence assumption.
-/

/-!
### Theorem 2.1 — Paying once for an overlap

For every pair of events,

$$`P(A\cup B)+P(A\cap B)=P(A)+P(B).`

*Proof.* Look at one outcome of weight $`w`. Outside both sets its contribution is zero on both sides. In exactly one set it contributes $`w` to the union and to exactly one summand on the right. In both sets it contributes $`w` twice on both sides, once to the union and once to the intersection on the left.

Every outcome contributes equally to both totals, so summing gives equality. The finite-sum identity in Lean packages precisely this counting argument.

*Reading note.* Subtracting the overlap gives the usual two-event inclusion and exclusion formula.
-/

section
variable [DecidableEq Ω]

theorem inclusion (m : Law Ω) (A B : Finset Ω) :
    m.pr (A ∪ B) + m.pr (A ∩ B) = m.pr A + m.pr B :=
  sum_union_inter

/-!
### Lemma 2.2 — Split an event by a test

For arbitrary $`A,B`, $`P(A\cap B)+P(A\setminus B)=P(A)`.

*Proof.* Take an outcome in $`A`. Membership in $`B` has exactly two possible answers. A yes assigns it to $`A\cap B`, while a no assigns it to $`A\setminus B`. The two assignments exclude one another and together account for all of $`A`.

Adding the weights in the two groups therefore adds every original weight exactly once. Outcomes in $`B` but outside $`A` contribute to neither group. This proves the claimed equality even if one of the two groups is empty.

*Reading note.* We will reuse this split when a test changes the distribution we see.
-/

lemma pieces (m : Law Ω) (A B : Finset Ω) :
    m.pr (A ∩ B) + m.pr (A \ B) = m.pr A := by
  unfold Law.pr
  have h : A \ (A ∩ B) = A \ B := by ext; simp
  rw [add_comm, ← h, sum_sdiff inter_subset_left]

/-!
### Theorem 2.3 — Complementation

For every event $`A`, the probability of its complement is $`1-P(A)`.

*Proof.* Apply the splitting identity with $`\Omega` as the event and $`A` as the test. The part inside the test is $`\Omega\cap A=A`, and the other part is $`\Omega\setminus A=A^c`. The sure event has probability one, so

$$`P(A)+P(A^c)=1.`

Subtract $`P(A)` from both sides. The proof uses real subtraction, and the previous upper bound guarantees the resulting value is nonnegative.

*Reading note.* Whenever the description of failure is shorter than that of success, consider counting failures first.
-/

theorem otherSide (m : Law Ω) (A : Finset Ω) :
    m.pr (univ \ A) = 1 - m.pr A := by
  have h := pieces m univ A
  rw [univ_inter, sure] at h
  linarith

/-!
### Example 2.4 — Two sensors

The probabilities that sensors $`A` and $`B` fire are $`3/5` and $`1/2`. Both fire with probability $`1/4`. Find the probability of at least one signal.

*Solution.* The separate rates total $`3/5+1/2=11/10`, which exceeds the probability of the entire space. The double signals account for the excess counting. Inclusion and exclusion requires removing one copy of their full probability.

$$`P(A\cup B)=\frac{12}{20}+\frac{10}{20}-\frac5{20}=\frac{17}{20}.`

The given intersection supplies the correction directly. Multiplying the marginal rates would introduce a new assumption about how the sensors interact.

*Reading note.* The answer lies above each individual rate and below one, as required by monotonicity.
-/

theorem overlapExample (m : Law Ω) (A B : Finset Ω)
    (a : m.pr A = 3/5) (b : m.pr B = 1/2)
    (c : m.pr (A ∩ B) = 1/4) : m.pr (A ∪ B) = 17/20 := by
  linarith [inclusion m A B]

/-!
### Exercise 2.5 — A safe upper estimate

Prove that $`P(A\cup B)\leq P(A)+P(B)` without knowing the intersection probability.

*Hint.* Start with the exact identity and check the sign of the correction.

*Solution.* Solve inclusion and exclusion for the union. This gives

$$`P(A\cup B)=P(A)+P(B)-P(A\cap B).`

The subtracted number is the probability of an event, hence is nonnegative. Dropping this subtraction can only increase the expression. The right side is therefore an upper bound regardless of the relationship between the events.

*Reading note.* A bound above one is still valid. The general upper bound of one will be more useful in that case.
-/

theorem unionBound (m : Law Ω) (A B : Finset Ω) :
    m.pr (A ∪ B) ≤ m.pr A + m.pr B := by
  linarith [inclusion m A B, massPos m (A ∩ B)]

/-!
### Exercise 2.6 — How little overlap is possible?

Derive the lower estimate $`P(A\cap B)\geq P(A)+P(B)-1`.

*Hint.* Instead of dropping the intersection, bound the union.

*Solution.* Rearrange the exact identity to isolate $`P(A\cap B)`. In the resulting difference, replacing $`P(A\cup B)` by a larger number can only reduce the result. The sure-event bound allows the replacement by one.

$$`P(A\cap B)=P(A)+P(B)-P(A\cup B)\geq P(A)+P(B)-1.`

All terms are real numbers, so the rearrangement remains valid even when the last expression is negative.

*Reading note.* For small marginal probabilities, the lower bound zero can give more information.
-/

theorem overlapFloor (m : Law Ω) (A B : Finset Ω) :
    m.pr A + m.pr B - 1 ≤ m.pr (A ∩ B) := by
  linarith [inclusion m A B, massBound m (A ∪ B)]

/-!
### Workshop 2.7 — A service guarantee

Two services are available on at least $`7/8` and $`4/5` of requests respectively, under a common distribution of requests. Prove that both are available on at least $`27/40` of requests.

*Hint.* Treat availability as an event. Do the data tell you whether the services fail independently?

*Solution.* Write $`A` and $`B` for availability. The intersection estimate uses only their two individual rates. Substituting lower bounds into terms with positive signs preserves the direction of the estimate.

$$`P(A\cap B)\geq P(A)+P(B)-1\geq \frac{35+32-40}{40}=\frac{27}{40}.`

This guarantees simultaneous service even when failures are related. Both rates must refer to the same experiment for the intersection to describe a single request.

*Reading note.* A change of denominator between the two reports could invalidate the model before any arithmetic begins.
-/

theorem sharedFault (m : Law Ω) (A B : Finset Ω)
    (a : 7/8 ≤ m.pr A) (b : 4/5 ≤ m.pr B) :
    27/40 ≤ m.pr (A ∩ B) := by
  linarith [overlapFloor m A B]

/-!
## 3. Updating after evidence

A sorting line handles boxes from two suppliers. One supplier sends fewer boxes but more of its boxes trigger a scanner. Among the flagged boxes, how much of the stream comes from that supplier? The denominator has changed from all boxes to just those with a flag.

For $`P(B)>0`, define $`P(A\mid B)=P(A\cap B)/P(B)`. Restrict attention to $`B` and scale its probability to one. In $`P(A\mid B)` read what follows the bar first. It describes the information you have. The event before the bar is what you want to predict.

Conditional probability is undefined here if the conditioning event has probability zero. Lean gives division a value even at zero. We state positive-denominator hypotheses wherever a ratio is used as a conditional probability and justify cancellation explicitly.

*Scope.* Finite laws. Use a conditional probability only with a positive denominator.
-/

/-!
### Lemma 3.1 — Rebuilding joint mass

If $`P(B)>0`, then $`P(A\mid B)P(B)=P(A\cap B)`.

*Proof.* Substitute the definition into the left-hand side. Write $`x=P(A\cap B)` and $`b=P(B)`. The product becomes $`(x/b)b`. As $`b>0`, we have $`b\ne0`. Its multiplicative inverse exists and the product reduces to $`x`.

Restoring the original notation gives the joint probability. Lean converts strict positivity into the nonzero condition required for division followed by multiplication.

*Reading note.* In a probability tree, the first edge selects a population and the second edge selects a fraction within it. Their product is a fraction of the original population.
-/

def Law.given (m : Law Ω) (A B : Finset Ω) :=
  m.pr (A ∩ B) / m.pr B

lemma rebuild (m : Law Ω) (A B : Finset Ω) (b : 0 < m.pr B) :
    m.given A B * m.pr B = m.pr (A ∩ B) :=
  div_mul_cancel₀ _ b.ne'

/-!
### Theorem 3.2 — A fraction of the new population

If $`P(B)>0`, then $`P(A\mid B)\leq1`.

*Proof.* Every outcome of $`A\cap B` belongs to $`B`. Monotonicity gives $`P(A\cap B)\leq P(B)`. Divide this inequality by the strictly positive quantity $`P(B)`. Its sign ensures that the inequality keeps the same direction.

$$`\frac{P(A\cap B)}{P(B)}\leq\frac{P(B)}{P(B)}=1.`

In the formal proof we clear the denominator first, which returns us to the original comparison of sets.

*Reading note.* If your computed conditional probability exceeds one, check that you have counted the joint event in the numerator.
-/

theorem conditionalBound (m : Law Ω) (A B : Finset Ω)
    (b : 0 < m.pr B) : m.given A B ≤ 1 := by
  apply (div_le_iff₀ b).2
  rw [one_mul]
  exact nested m inter_subset_right

/-!
### Theorem 3.3 — Bayes' rule

For $`P(A),P(B)>0`,

$$`P(B\mid A)=\frac{P(A\mid B)P(B)}{P(A)}.`

*Proof.* Both conditioning orders recover the same set of outcomes. Multiplying $`P(B\mid A)` by $`P(A)` gives $`P(B\cap A)`. Multiplying $`P(A\mid B)` by $`P(B)` gives $`P(A\cap B)`. Intersection is symmetric, so the two products agree.

Divide by the positive probability $`P(A)` to isolate the desired quantity. The denominator is the overall probability of seeing the evidence, including cases in which $`B` fails.

*Reading note.* The prior $`P(B)` weights how frequently the proposed explanation occurs before you see any evidence.
-/

theorem bayes (m : Law Ω) (A B : Finset Ω)
    (a : 0 < m.pr A) (b : 0 < m.pr B) :
    m.given B A = m.given A B * m.pr B / m.pr A := by
  rw [rebuild m A B b]
  exact (eq_div_iff a.ne').2 (by rw [rebuild m B A a, inter_comm])

/-!
### Theorem 3.4 — Total probability for a split

If $`B` and $`B^c` both have positive probability, then

$$`P(A)=P(A\mid B)P(B)+P(A\mid B^c)P(B^c).`

*Proof.* Divide the outcomes in $`A` according to whether $`B` occurs. The two parts are disjoint, and the second can be written as $`A\setminus B=A\cap B^c`. Their probabilities sum to $`P(A)` by the splitting lemma.

Use the multiplication rule on each part. Its hypotheses hold separately on the two sides. This gives the two products in the display.

*Reading note.* The coefficients are the population shares. Averaging the two conditional rates with equal weights is justified only under further conditions.
-/

theorem binaryTotal (m : Law Ω) (A B : Finset Ω)
    (b : 0 < m.pr B) (c : 0 < m.pr (univ \ B)) :
    m.pr A = m.given A B * m.pr B +
      m.given A (univ \ B) * m.pr (univ \ B) := by
  rw [rebuild m A B b, rebuild m A _ c]
  have e : A ∩ (univ \ B) = A \ B := by ext; simp
  rw [e, pieces]

/-!
### Example 3.5 — The scanner's workload

A supplier $`B` provides $`1/4` of the boxes. The scanner flags $`3/5` of its boxes and $`1/5` of all remaining boxes. Find the overall probability of a flag $`A`.

*Solution.* The remaining share is $`1-1/4=3/4`. Both shares are positive, so use total probability. The supplier contributes $`(3/5)(1/4)=3/20` of all boxes as flags. The rest contribute $`(1/5)(3/4)=3/20`.

$$`P(A)=\frac3{20}+\frac3{20}=\frac3{10}.`

The higher flag rate and smaller volume exactly offset one another in this example.

*Reading note.* Keep all contributions on a common scale. Each product here measures a fraction of the full incoming stream.
-/

theorem sortingLine (m : Law Ω) (A B : Finset Ω)
    (b : m.pr B = 1/4) (x : m.given A B = 3/5)
    (y : m.given A (univ \ B) = 1/5) : m.pr A = 3/10 := by
  have c := otherSide m B
  rw [binaryTotal m A B (by linarith) (by linarith), x, y, c, b]
  norm_num

/-!
### Exercise 3.6 — From flag to supplier

On the same line, $`P(A)=3/10`, $`P(B)=1/4` and $`P(A\mid B)=3/5`. What fraction of the flagged boxes come from $`B`?

*Hint.* The event after the conditional bar must describe the boxes already selected.

*Solution.* We want $`P(B\mid A)`. The numerator is the incoming fraction both flagged and supplied by $`B`. The multiplication rule gives $`(3/5)(1/4)=3/20`. The denominator is the total flagged fraction, $`3/10`.

$$`P(B\mid A)=\frac{3/20}{3/10}=\frac12.`

The two positive marginal probabilities justify applying Bayes' rule. The flag has raised the supplier's share from one quarter to one half.

*Reading note.* Reversing the bar changes the question even though both fractions count the same boxes in their numerators.
-/

theorem reverseLine (m : Law Ω) (A B : Finset Ω)
    (a : m.pr A = 3/10) (b : m.pr B = 1/4)
    (x : m.given A B = 3/5) : m.given B A = 1/2 := by
  rw [bayes m A B (by linarith) (by linarith), x, a, b]
  norm_num

/-!
### Exercise 3.7 — Evidence that forces an event

Suppose $`B\subseteq A` and $`P(B)>0`. Show that $`P(A\mid B)=1`.

*Hint.* Simplify the intersection before using any arithmetic.

*Solution.* Because $`B\subseteq A`, every outcome of $`B` is already in $`A`. Thus $`A\cap B=B`. Replacing the numerator by the probability of $`B` gives

$$`P(A\mid B)=P(B)/P(B)=1.`

The last equality uses positivity to exclude division by zero. The statement says nothing about the possible size of $`A` outside $`B`.

*Reading note.* A high conditional probability alone does not tell you how often the conditioning event occurs.
-/

theorem certainGiven (m : Law Ω) (A B : Finset Ω)
    (s : B ⊆ A) (b : 0 < m.pr B) : m.given A B = 1 := by
  rw [Law.given, inter_eq_right.mpr s, div_self b.ne']

/-!
### Workshop 3.8 — Comparing two explanations

Suppose $`A,B,C` have positive probabilities and $`P(A\mid C)>0`. Express the posterior ratio $`P(B\mid A)/P(C\mid A)` in terms of prior probabilities and likelihoods.

*Hint.* Write Bayes' rule twice and locate the common factor.

*Solution.* Substitute the two posterior expressions. Both have the same normalizing denominator $`P(A)`, which is positive. Cancel this common factor in the quotient and regroup the other terms.

$$`\frac{P(B\mid A)}{P(C\mid A)}=\frac{P(A\mid B)}{P(A\mid C)}\,\frac{P(B)}{P(C)}.`

The extra positivity assumption ensures that $`P(A\mid C)P(C)` is nonzero. No disjointness between $`B` and $`C` was used.

*Reading note.* When the explanations are complements, the ratio is the usual posterior odds.
-/

theorem updateOdds (m : Law Ω) (A B C : Finset Ω)
    (a : 0 < m.pr A) (b : 0 < m.pr B) (c : 0 < m.pr C)
    (d : 0 < m.given A C) :
    m.given B A / m.given C A =
    (m.given A B / m.given A C) * (m.pr B / m.pr C) := by
  rw [bayes m A B a b, bayes m A C a c]
  field_simp

/-!
## 4. What independence means

Two alarms can almost never ring together for very different reasons. Perhaps one blocks the other. Perhaps each simply rings very rarely. Comparing the joint rate with the product of the two individual rates separates these questions.

Events $`A` and $`B` are independent when $`P(A\cap B)=P(A)P(B)`. This definition also applies when one event has probability zero. Where conditioning is possible, we will prove that the definition means learning one event leaves the probability of the other unchanged.

For three events, pairwise independence means independence of each of the three pairs. Mutual independence also requires the probability of the triple intersection to equal the product of the three probabilities. A four-outcome experiment at the end of the chapter will separate these two definitions.

*Scope.* Independence of events. The last problem tests three events on four outcomes.
-/

/-!
### Lemma 4.1 — Symmetry of independence

If $`A` is independent of $`B`, then $`B` is independent of $`A`.

*Proof.* Start with the probability $`P(B\cap A)`. Intersection ignores order, so this is $`P(A\cap B)`. Independence in the given order lets us replace this number by $`P(A)P(B)`. Real multiplication is commutative, which gives $`P(B)P(A)`.

We have reached the defining equation in the reverse order. None of the steps used a denominator, so events of probability zero require no separate treatment.

*Reading note.* A statement about conditional probabilities may look asymmetric even when the underlying independence relation is symmetric.
-/

def Law.indep (m : Law Ω) (A B : Finset Ω) :=
  m.pr (A ∩ B) = m.pr A * m.pr B

theorem swapEvents (m : Law Ω) (A B : Finset Ω) (h : m.indep A B) :
    m.indep B A := by
  unfold Law.indep at *
  rw [inter_comm, h, mul_comm]

/-!
### Theorem 4.2 — The information test

For $`P(B)>0`, $`A` and $`B` are independent if and only if $`P(A\mid B)=P(A)`.

*Proof.* Substitute the ratio defining $`P(A\mid B)`. If the conditional probability equals the unconditional one, multiply by $`P(B)` to obtain $`P(A\cap B)=P(A)P(B)`. This is independence.

Conversely, starting from the product equality, divide by the positive number $`P(B)` to recover the conditional equality. Both directions are contained in the equivalence for division in the code.

*Reading note.* If $`P(B)=0`, use the product definition directly. The information test has no conditional interpretation in that case.
-/

theorem unchanged (m : Law Ω) (A B : Finset Ω) (b : 0 < m.pr B) :
    m.indep A B ↔ m.given A B = m.pr A :=
  (div_eq_iff b.ne').symm

/-!
### Theorem 4.3 — Flipping one event

Independence of $`A` and $`B` implies independence of $`A` and $`B^c`.

*Proof.* Split $`A` according to $`B`. The part outside $`B` is $`A\cap B^c`. Subtract the part inside $`B` and substitute independence.

$$`P(A\cap B^c)=P(A)-P(A)P(B)=P(A)(1-P(B)).`

The complement identity identifies the factor in parentheses as $`P(B^c)`. This is precisely the required product formula. Even when $`B` is certain, the argument involves no division by the mass of its complement.

*Reading note.* A failure indicator can replace a success indicator in this two-event independence calculation.
-/

theorem flipEvent (m : Law Ω) (A B : Finset Ω) (h : m.indep A B) :
    m.indep A (univ \ B) := by
  have e : A ∩ (univ \ B) = A \ B := by ext; simp
  unfold Law.indep at *
  rw [e, otherSide]
  linarith [pieces m A B]

/-!
### Example 4.4 — Two independent detectors

Independent detectors fire with probabilities $`2/5` and $`3/4`. Find the probability that at least one fires.

*Solution.* Write $`A` and $`B` for the firing events. Independence determines the overlap as $`(2/5)(3/4)=3/10`. The union formula counts each detector's probability and removes one copy of this overlap.

$$`P(A\cup B)=\frac{8+15-6}{20}=\frac{17}{20}.`

The two individual probabilities alone would have left the intersection unspecified. Here the independence assumption is exactly the missing piece of information.

*Reading note.* The same union probability can arise from different pairs of marginal rates. The union alone cannot identify independence.
-/

theorem independentRate (m : Law Ω) (A B : Finset Ω)
    (h : m.indep A B) (a : m.pr A = 2/5) (b : m.pr B = 3/4) :
    m.pr (A ∪ B) = 17/20 := by
  unfold Law.indep at h
  rw [a,b] at h
  linarith [inclusion m A B]

/-!
### Exercise 4.5 — Can an event ignore itself?

If $`A` is independent of itself, prove that its probability is zero or one.

*Hint.* Rewrite $`A\cap A` and move both sides to one side of the equation.

*Solution.* Put $`p=P(A)`. The intersection $`A\cap A` is just $`A`, so independence reads $`p=p^2`. Subtracting $`p` and factoring gives $`p(p-1)=0`.

A product of real numbers can vanish only if at least one factor vanishes. The first possibility gives $`p=0`. The second gives $`p-1=0`, hence $`p=1`. These exhaust the alternatives.

*Reading note.* This reasoning distinguishes probability one from logical certainty in a space that may contain outcomes of weight zero.
-/

theorem selfEvent (m : Law Ω) (A : Finset Ω) (h : m.indep A A) :
    m.pr A = 0 ∨ m.pr A = 1 := by
  unfold Law.indep at h
  rw [inter_self] at h
  have e : m.pr A * (m.pr A - 1) = 0 := by linarith
  exact (mul_eq_zero.mp e).imp_right sub_eq_zero.mp

/-!
### Exercise 4.6 — Disjoint events of positive mass

Prove that disjoint events of strictly positive probability cannot be independent.

*Hint.* Compare two expressions for the probability of the intersection.

*Solution.* Suppose the events were independent. Their intersection probability would equal the product of their individual probabilities. That product is strictly positive because both factors are strictly positive.

On the other hand, disjointness makes the intersection empty, and its probability is zero. The resulting equality of zero and a positive number is impossible. The assumption of independence therefore fails.

*Reading note.* Both strict inequalities matter. If one probability vanishes, this contradiction disappears.
-/

theorem exclusive (m : Law Ω) (A B : Finset Ω)
    (a : 0 < m.pr A) (b : 0 < m.pr B) (d : Disjoint A B) :
    ¬ m.indep A B := by
  intro h
  unfold Law.indep at h
  rw [disjoint_iff_inter_eq_empty.mp d, voidMass] at h
  exact (mul_pos a b).ne h

/-!
### Workshop 4.7 — A four-outcome trap

On four equally likely outcomes $`0,1,2,3`, set $`A=\{0,1\}`, $`B=\{0,2\}` and $`C=\{0,3\}`. Check all pairs and test mutual independence.

*Hint.* Compare the size of every pairwise intersection with that of the triple intersection.

*Solution.* Each event has probability $`2/4=1/2`. All three pairwise intersections equal $`\{0\}`, of probability $`1/4=(1/2)^2`. Thus every pair passes the product test.

The triple intersection is still $`\{0\}`. Its probability $`1/4` differs from $`(1/2)^3=1/8`. The three events fail the additional test for mutual independence.

*Reading note.* The four outcomes can encode two fair bits. Two individual bit tests and a parity test can share information invisible to each pair.
-/

def four : Law (Fin 4) where
  w _ := 1/4
  pos _ := by norm_num
  total := by norm_num

theorem parityTrap :
    four.indep {0,1} {0,2} ∧ four.indep {0,1} {0,3} ∧
    four.indep {0,2} {0,3} ∧
    four.pr ({0,1} ∩ {0,2} ∩ {0,3}) ≠
    four.pr {0,1} * four.pr {0,2} * four.pr {0,3} := by
  have pair : ∀ A : Finset (Fin 4), four.pr A = A.card * (1/4:ℝ) :=
    fun A => by simp [Law.pr, four]
  unfold Law.indep
  simp only [pair]
  norm_num [show ({0,1} : Finset (Fin 4)).card = 2 by decide,
    show ({0,2} : Finset (Fin 4)).card = 2 by decide,
    show ({0,3} : Finset (Fin 4)).card = 2 by decide,
    show ({0,1} ∩ {0,2} : Finset (Fin 4)) = {0} by decide,
    show ({0,1} ∩ {0,3} : Finset (Fin 4)) = {0} by decide,
    show ({0,2} ∩ {0,3} : Finset (Fin 4)) = {0} by decide,
    show ({0} ∩ {0,3} : Finset (Fin 4)) = {0} by decide]
end

/-!
## 5. Sampling without replacement

An inspector opens three sealed cases from a shipment of ten. Four contain fragile instruments. How likely is it that exactly one opened case contains such an instrument? Imagine marking the selected cases on a photograph. Their order of opening has disappeared, yet the photograph still answers the question.

In general let $`a` items be marked and $`b` unmarked, all individually distinguishable. Choose an unordered sample of $`n\le a+b` distinct items uniformly. Thus every set of size $`n` has probability $`1/\binom{a+b}{n}`. Write $`K` for the number of marks selected. Its law is called hypergeometric. Denote the probability of $`K=k` by $`H_{a,b,n}(k)`.

The symbol $`\binom{m}{j}` counts $`j`-element subsets of an $`m`-element set and equals zero if $`j>m`. There is one empty subset. These conventions let us keep impossible cases in a sum without changing its value.

*Scope.* Uniform subsets, with distinct items and $`0\le n\le a+b`.
-/

/-!
### Lemma 5.1 — Erasing order

For integers $`0\le k\le n`, express the number of unordered selections in factorials. Write $`n!=n(n-1)\cdots 1`, with $`0!=1`.

$$`\binom nk=\frac{n!}{k!(n-k)!}.`

*Proof.* Arrange all $`n` items in a row. There are $`n` choices for the first place, $`n-1` for the second and so on. The product gives $`n!` rows. Record the set of items occupying the first $`k` places.

Fix one possible record. Its members can occupy those first places in exactly $`k!` orders. Once that order is fixed, the unused items fill the remaining positions in $`(n-k)!` orders. Consequently every record occurs $`k!(n-k)!` times. Divide the total number of rows by this common multiplicity.

*Reading note.* The same reasoning works at $`k=0` and $`k=n`. In each case one block has exactly one possible ordering, the empty ordering.
-/

theorem sampleFactorial {n k : ℕ} (h : k ≤ n) :
    (n.choose k : ℝ) =
    (n.factorial : ℝ) / (k.factorial * ((n-k).factorial : ℝ)) :=
  Nat.cast_choose ℝ h

/-!
### Lemma 5.2 — Count the same sample twice

For all nonnegative integers $`a,b,n`, show that

$$`\sum_{k=0}^n\binom ak\binom b{n-k}=\binom{a+b}n.`

*Proof.* Count the size-$`n` subsets of a population split into two labelled groups. Forgetting the groups immediately gives the right side. To count while respecting the groups, decide how many members of the first group to take. For a fixed $`k`, any selection of $`k` of its members can be paired with any selection of $`n-k` members of the second group.

Taking the union maps each such pair to a sample. Intersecting the sample with the two groups recovers that pair uniquely. The product therefore counts each sample of that composition once. Summing over the disjoint compositions proves the identity.

*Reading note.* Even if $`n>a+b`, this counting identity holds. Both counts are then zero. A sampling probability would require a positive denominator.
-/

lemma splitSelection (a b n : ℕ) :
    ∑ k ∈ range (n+1), a.choose k * b.choose (n-k) =
      (a+b).choose n := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-!
### Theorem 5.3 — Locate the possible counts

Given a valid sample size $`n`, the mass $`H_{a,b,n}(k)` is positive precisely when $`k\le n`, $`k\le a` and $`n-k\le b`, for $`k` a natural number.

*Proof.* If $`k>n`, the count is impossible. Otherwise choose $`k` marked and $`n-k` unmarked items. The two selections recover the sample uniquely. Uniformity gives

$$`H_{a,b,n}(k)=\frac{\binom ak\binom b{n-k}}{\binom{a+b}n}.`

The denominator is positive because a sample of size $`n` exists. Both numerator factors are nonnegative counts, and each is positive exactly when its group has enough members. This gives both directions of the criterion.

*Reading note.* Lean subtracts natural numbers with a floor at zero. The explicit test $`k\le n` prevents an impossible count from being mistaken for a request for zero unmarked items.
-/

def hgMass (a b n k : ℕ) : ℝ :=
  if k ≤ n then
    (a.choose k : ℝ) * b.choose (n-k) / (a+b).choose n
  else 0

theorem hgSupport {a b n k : ℕ} (hn : n ≤ a+b) :
    0 < hgMass a b n k ↔ k ≤ n ∧ k ≤ a ∧ n-k ≤ b := by
  have hd : 0 < ((a+b).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos hn
  by_cases hk : k ≤ n
  · rw [hgMass, if_pos hk, lt_div_iff₀ hd, zero_mul]
    simp only [hk, true_and]
    norm_cast
    simp only [Nat.pos_iff_ne_zero, mul_ne_zero_iff, Nat.choose_ne_zero_iff]
  · simp [hgMass, hk]

/-!
### Theorem 5.4 — Account for every sample

For $`0\le n\le a+b`, the hypergeometric masses on $`0,\ldots,n` sum to one.

*Proof.* There is a single sample space for all the values of $`k`, so every fraction has the same denominator. Factor it out of the sum.

$$`\sum_{k=0}^n H_{a,b,n}(k)=\frac{\sum_{k=0}^n\binom ak\binom b{n-k}}{\binom{a+b}n}.`

The numerator is exactly the split count just proved. Replacing it by $`\binom{a+b}n` gives one because the sample-size hypothesis makes this integer positive. Every summand is nonnegative, being a count divided by that same positive integer.

*Reading note.* This also checks the empty sample. Its mass is concentrated at $`k=0`, even when the population itself is empty.
-/

theorem hgTotal {a b n : ℕ} (hn : n ≤ a+b) :
    ∑ k ∈ range (n+1), hgMass a b n k = 1 := by
  have den : 0 < ((a+b).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos hn
  calc
    _ = ∑ k ∈ range (n+1),
        (a.choose k : ℝ) * b.choose (n-k) / (a+b).choose n := by
      refine sum_congr rfl fun k hk => ?_
      rw [hgMass, if_pos (mem_range_succ_iff.mp hk)]
    _ = 1 := by
      rw [← sum_div, div_eq_iff den.ne', one_mul]
      exact_mod_cast splitSelection a b n

/-!
### Example 5.5 — Three cases from a shipment

Four of ten cases contain fragile instruments. An inspector selects three uniformly without replacement. Find the probability of opening exactly one fragile case.

*Solution.* The population has $`a=4` marked and $`b=6` unmarked cases. The inspector must select one from the marked group and two from the other group. There are four choices for that single marked case. For each choice there are $`6\cdot5/2=15` pairs of unmarked cases.

$$`H_{4,6,3}(1)=\frac{4\cdot15}{10\cdot9\cdot8/(3\cdot2)}=\frac{60}{120}=\frac12.`

The denominator counts all unordered triples. The numerator and denominator thus use the same convention about order.

*Reading note.* Multiplying the numerator by three for the position of the fragile case would mix ordered and unordered counts. The photograph in the opening problem already forgot that position.
-/

theorem hgBatch : hgMass 4 6 3 1 = 1/2 := by
  norm_num [hgMass, Nat.choose]

/-!
### Exercise 5.6 — When no marks are found

A lot contains $`a` marked items and $`b` unmarked items. Derive a single expression for the chance of finding no marks in $`n\le a+b` draws without replacement, allowing $`n>b`.

*Hint.* A successful sample lies entirely within one of the two groups.

*Solution.* To avoid marks, choose all $`n` items from the $`b` unmarked ones. Among the $`\binom{a+b}n` equally likely samples this gives

$$`H_{a,b,n}(0)=\frac{\binom bn}{\binom{a+b}n}.`

In the full formula the missing factor is $`\binom a0=1`, since there is just one way to select no marked items. For $`n>b` the numerator vanishes automatically. For $`n=0` it agrees with the denominator.

*Reading note.* The algebraic simplification in Lean holds even for an impossible sample size. Only valid sample sizes carry the stated probability interpretation.
-/

theorem hgAllClear (a b n : ℕ) :
    hgMass a b n 0 = (b.choose n : ℝ) / (a+b).choose n := by
  simp [hgMass]

/-!
### Exercise 5.7 — Swap the labels

For $`0\le k\le n\le a+b`, show that exchanging the names of the groups gives $`H_{a,b,n}(k)=H_{b,a,n}(n-k)`.

*Hint.* Track the same physical sample after recolouring all the labels.

*Solution.* Every sample has size $`n`. Thus exactly $`k` marked objects in the original labelling means exactly $`n-k` in the reversed labelling, and conversely. Changing the labels leaves the uniform distribution on subsets untouched.

Algebraically, on the right the chosen group sizes are $`n-k` and $`n-(n-k)=k`. The numerator is therefore $`\binom b{n-k}\binom ak`. The two factors have simply exchanged places. The total population is still $`a+b`.

*Reading note.* This symmetry is useful when one group is much smaller. It can turn a long lower-tail sum into a short calculation with the opposite colour and a complement.
-/

theorem hgExchange {n k : ℕ} (a b : ℕ) (hk : k ≤ n) :
    hgMass a b n k = hgMass b a n (n-k) := by
  rw [hgMass, hgMass, if_pos hk, if_pos (Nat.sub_le n k),
    Nat.sub_sub_self hk, add_comm b a, mul_comm]

/-!
### Workshop 5.8 — How success changes the next draw

In a random ordering of $`a\ge1` marked and $`b>0` unmarked items, the first item was marked. Compare the chance of a mark on the next draw with the original first-draw chance.

*Hint.* Compare the two fractions by cross multiplication. Determine the sign of each denominator first.

*Solution.* Given the first mark, the remaining population has $`a-1` marks among $`a+b-1` items. The next item is uniform among these remaining items. Compare $`(a-1)/(a+b-1)` with $`a/(a+b)`. The denominators are positive, and the difference of the cross products is

$$`a(a+b-1)-(a-1)(a+b)=b>0.`

The conditional chance is strictly smaller. Lean proves the fraction comparison even for real counts satisfying the same inequalities.

*Reading note.* The strictness uses the presence of unmarked items. It is the removal of one mark that creates this dependence between consecutive draws.
-/

theorem hgDepletion {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) :
    (a-1)/(a+b-1) < a/(a+b) := by
  have h : 0 < a+b-1 := by linarith
  have g : 0 < a+b := by linarith
  rw [div_lt_div_iff₀ h g]
  linarith

/-!
## 6. Counting successes

A sensor sends one report in each of four time slots. Each report is independently lost with probability $`1/4`. The positions of the losses matter to a network engineer, but a repair crew only asks how many reports went missing. How do we combine the probabilities of whole sequences into a distribution on counts?

A Bernoulli trial returns $`1` with probability $`p` and $`0` with probability $`1-p`, where $`0\le p\le1`. Call $`1` a success, even when it records a loss. For $`n` mutually independent trials with the same $`p`, let $`K` be their sum. Its law is binomial. Every string with $`k` successes has probability $`p^k(1-p)^{n-k}` by independence. Choosing their $`k` positions specifies the entire string.

Write $`B_{n,p}(k)=\binom nk p^k(1-p)^{n-k}` for $`0\le k\le n`, and set $`B_{n,p}(k)=0` for $`k>n`. A factor with exponent zero equals one, including at a boundary parameter. An empty set of required outcomes contributes no restriction.

*Scope.* Independent trials with a common $`p\in[0,1]`. Counts include zero.
-/

/-!
### Lemma 6.1 — Recover a single trial

For one trial, verify the two masses $`B_{1,p}(0)=1-p` and $`B_{1,p}(1)=p`.

*Proof.* The event $`K=0` requires the sole trial to fail. In the counting formula its success positions form the empty set, so $`\binom10=1`. The success factor has exponent zero and the failure factor has exponent one. Multiplying gives $`1-p`.

The event $`K=1` requires the sole trial to succeed. Its set of success positions is the full set and again there is exactly one choice. The factors now contribute $`p` and $`1`, respectively. These computations use only powers zero and one and remain valid at both endpoints of the parameter interval.

*Reading note.* This check catches a common reversal. If $`p` labels the probability of loss, a count of zero records a successful delivery.
-/

def binMass (p : ℝ) (n k : ℕ) : ℝ :=
  p^k * (1-p)^(n-k) * n.choose k

lemma binSingle (p : ℝ) :
    binMass p 1 0 = 1-p ∧ binMass p 1 1 = p := by
  simp [binMass]

/-!
### Theorem 6.2 — Impossible counts have zero mass

Assume $`0\le p\le1`. For every pair of natural numbers $`n,k`, the mass $`B_{n,p}(k)` is nonnegative. It vanishes whenever $`k>n`.

*Proof.* Both $`p` and $`1-p` are nonnegative. Raising either to a natural power preserves nonnegativity. The remaining factor is the number of $`k`-element subsets of an $`n`-element set, also nonnegative. This proves the first assertion by multiplication.

If $`k>n`, there is no such subset. The coefficient therefore vanishes, and multiplying it by the other factors gives zero. Lean uses natural subtraction for $`n-k`, so in this case its value is zero. The vanishing coefficient ensures that this convention introduces no spurious mass.

*Reading note.* The converse needs care. When $`p=0`, a positive success count is impossible even if there are enough trials to accommodate it.
-/

theorem binValid {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (n k : ℕ) :
    0 ≤ binMass p n k ∧ (n < k → binMass p n k = 0) := by
  constructor
  · have hq := sub_nonneg.mpr hu
    unfold binMass
    positivity
  · intro h
    simp [binMass, Nat.choose_eq_zero_of_lt h]

/-!
### Theorem 6.3 — The binomial sum

For every natural $`n` and real $`p`, the algebraic sum of the binomial weights from $`0` to $`n` is one.

*Proof.* Expand the product of $`n` identical factors $`p+(1-p)`. A term is obtained by choosing the first summand from some factors and the second from all others. If exactly $`k` factors supply the first summand, its value is $`p^k(1-p)^{n-k}`. There are $`\binom nk` choices yielding this contribution.

$$`\sum_{k=0}^n B_{n,p}(k)=\bigl(p+(1-p)\bigr)^n=1.`

The empty product also equals one. Lean reads the binomial theorem backwards to collect the sum into a power.

*Reading note.* Normalization alone is insufficient to identify a probability law. Allowing all real $`p` in this identity makes it clear why nonnegativity required a separate check.
-/

theorem binTotal (p : ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), binMass p n k = 1 := by
  unfold binMass
  rw [← add_pow, show p + (1-p) = 1 by ring, one_pow]

/-!
### Example 6.4 — Two missing reports

Four reports are independently lost with probability $`1/4` each. Compute the probability that exactly two reports are lost.

*Solution.* Label a loss by $`1`. A specific pattern, for example $`1001`, prescribes two losses and two deliveries. Independence gives it probability $`(1/4)^2(3/4)^2=9/256`. There are $`\binom42=6` ways to place the two loss symbols. The patterns are disjoint, so we add their probabilities.

$$`B_{4,1/4}(2)=6\left(\frac14\right)^2\left(\frac34\right)^2=\frac{27}{128}.`

The formula already includes losses in nonconsecutive time slots. No extra case for separated losses is needed.

*Reading note.* A common network outage could introduce dependence. A measured loss rate for each individual slot would then leave the joint pattern probabilities undetermined.
-/

theorem binSensor : binMass (1/4) 4 2 = 27/128 := by
  norm_num [binMass, Nat.choose]

/-!
### Exercise 6.5 — Count the failures instead

Show that $`B_{n,p}(k)=B_{n,1-p}(n-k)` whenever $`0\le k\le n`.

*Hint.* Replace each success symbol by a failure symbol and each failure by a success.

*Solution.* The same string records $`k` successes and $`n-k` failures. Exchanging the labels changes the success probability to $`1-p`. In the new expression the previous success factor is recovered because $`1-(1-p)=p` and $`n-(n-k)=k`.

$$`B_{n,1-p}(n-k)=\binom n{n-k}(1-p)^{n-k}p^k.`

Taking complements of subsets pairs each choice of $`n-k` positions with exactly one choice of $`k` positions. Thus the coefficient is $`\binom nk`. Exchanging the order of the two power factors proves the claim.

*Reading note.* At $`p=1/2` this comparison takes place within a single distribution. At other parameters it relates two differently labelled experiments.
-/

theorem binReversal (p : ℝ) {k n : ℕ} (h : k ≤ n) :
    binMass p n k = binMass (1-p) n (n-k) := by
  rw [binMass, binMass, Nat.sub_sub_self h, Nat.choose_symm h,
    sub_sub_cancel, mul_comm (p^k)]

/-!
### Lemma 6.6 — Mark a distinguished success

For natural $`n,k` prove the identity

$$`(k+1) B_{n+1,p}(k+1)=(n+1)p B_{n,p}(k).`

*Proof.* For $`k>n` both masses vanish. Otherwise count sets of $`k+1` positions equipped with one distinguished member. Choosing the set and then its special member gives $`(k+1)\binom{n+1}{k+1}`. Choosing that member first and taking the remaining positions from the other $`n` gives $`(n+1)\binom nk`. The two constructions describe exactly the same marked sets.

Multiply this equality by $`p^{k+1}(1-p)^{n-k}` and separate one factor of $`p` on the right. This produces the stated masses. The argument involves no division by $`p`.

*Reading note.* Weighting a probability by its count makes a string appear once for each way of marking one of its successes.
-/

theorem binShift (p : ℝ) (n k : ℕ) :
    ((k:ℝ)+1) * binMass p (n+1) (k+1) =
      ((n:ℝ)+1) * p * binMass p n k := by
  have h : ((n:ℝ)+1) * n.choose k =
      ((n+1).choose (k+1) : ℝ) * ((k:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  rw [binMass, binMass, Nat.add_sub_add_right, pow_succ]
  calc
    _ = ((n+1).choose (k+1) : ℝ) * ((k:ℝ)+1) *
        (p^k * p * (1-p)^(n-k)) := by ring
    _ = _ := by rw [← h]; ring

/-!
### Workshop 6.7 — Predict a workload

A team handles one task per success. Show directly from the mass function that the average workload in $`n` trials is $`\sum_{k=0}^n kB_{n,p}(k)=np`.

*Hint.* Discard the zero-count term. For a positive count, mark one success and apply the preceding lemma.

*Solution.* With zero trials the sum is zero. For $`n=m+1` trials, write the positive counts as $`j+1`, where $`0\le j\le m`. The marked-count identity gives

$$`\sum_{j=0}^m(j+1)B_{m+1,p}(j+1)=(m+1)p\sum_{j=0}^m B_{m,p}(j).`

The remaining sum is one by normalization. Hence the average is $`(m+1)p=np`.

*Reading note.* The mean can be fractional even when every observed workload is an integer. It is the probability-weighted average across possible workloads.
-/

theorem binFirstMoment (p : ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), (k:ℝ) * binMass p n k = n*p := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero,
      Nat.cast_succ, zero_mul, add_zero, binShift]
    rw [← mul_sum, binTotal, mul_one]

/-!
### Exercise 6.8 — At least one success

Find the probability of at least one success in $`n` independent trials of common success probability $`p`, including the case $`n=0`.

*Hint.* Which single count is missing from the event?

*Solution.* The counts $`1,\ldots,n` exhaust the requested event. Separate them from the zero term in the normalization identity.

$$`1=B_{n,p}(0)+\sum_{j=0}^{n-1}B_{n,p}(j+1).`

The first term is $`(1-p)^n` since no success positions need to be chosen. Subtracting gives $`1-(1-p)^n`. With no trials the positive-count sum is empty and the formula gives $`1-1=0`.

*Reading note.* For reliability calculations, read success as one backup device working. The answer depends on the assumption that failures occur independently.
-/

theorem binAtLeastOne (p : ℝ) (n : ℕ) :
    ∑ k ∈ range n, binMass p n (k+1) = 1 - (1-p)^n := by
  have h := binTotal p n
  rw [sum_range_succ'] at h
  have hz : binMass p n 0 = (1-p)^n := by simp [binMass]
  rw [hz] at h
  linarith

/-!
## 7. Waiting for a first success

A call goes through with probability $`p` on each attempt. A customer who has already made three unsuccessful calls wants to know whether the next few attempts now have better prospects. We need a distribution that keeps track of an unbounded waiting time.

Assume independent attempts, all with the same $`0<p\le1`. Write $`q=1-p` and let $`K` count the failures before the first success. The event $`K=k` requires $`k` initial failures followed immediately by a success. This gives geometric masses $`w_p(k)=q^k p` for $`k=0,1,\ldots`. The index of the successful attempt is $`K+1`.

We will prove these masses exhaust probability one. Before that proof, allow for the possibility of never succeeding. Write $`S_p(m)` for the probability of at least $`m` initial failures, including such an infinite wait. The first $`m` attempts have all failed precisely when none of the counts $`0,\ldots,m-1` occurred.

*Scope.* Count failures before success, with $`0<p\le1`.
-/

/-!
### Lemma 7.1 — Stop after a fixed budget

For $`m\ge0`, compute the probability of getting a success within the first $`m` attempts.

$$`\sum_{k=0}^{m-1} w_p(k)=1-(1-p)^m.`

*Proof.* Since $`p=1-q`, each mass equals $`q^k(1-q)=q^k-q^{k+1}`. On summing consecutive differences, every intermediate power cancels. The initial term $`q^0=1` survives at the left and $`-q^m` survives at the right.

If $`m=0` there is nothing to sum. The formula still gives zero. This argument proves a polynomial identity, so Lean needs no restriction on the real parameter for the calculation.

*Reading note.* The index $`k=m-1` represents success on attempt $`m`. Including $`k=m` would grant one extra attempt.
-/

def waitMass (p : ℝ) (k : ℕ) : ℝ := (1-p)^k * p

lemma waitPartial (p : ℝ) (m : ℕ) :
    ∑ k ∈ range m, waitMass p k = 1 - (1-p)^m := by
  unfold waitMass
  rw [← sum_mul]
  simpa only [sub_sub_cancel] using geom_sum_mul_neg (1-p) m

/-!
### Theorem 7.2 — Eventual success

For $`0<p\le1`, every $`w_p(k)` is nonnegative and $`\sum_{k=0}^\infty w_p(k)=1`.

*Proof.* The bounds give $`0\le q<1`, hence $`q^kp\ge0`. If $`q=0`, all positive powers vanish. Otherwise put $`c=1/q-1>0`. Expanding $`(1+c)^m` gives at least $`1+mc`, so $`0\le q^m\le1/(1+mc)` tends to zero.

The finite sum is $`1-q^m`. Its limit is therefore one. In Lean the geometric series has sum $`(1-q)^{-1}`. Multiplication by $`p=1-q` gives the same answer.

*Reading note.* The notation $`\mathrm{HasSum}` includes convergence. This matters at $`p=0`, where every finite waiting time has zero mass and the formula for a probability distribution fails.
-/

theorem waitTotal {p : ℝ} (hp : 0 < p) (hu : p ≤ 1) :
    (∀ k, 0 ≤ waitMass p k) ∧ HasSum (waitMass p) 1 := by
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hu
  have hlt : 1-p < 1 := by linarith
  constructor
  · intro k
    unfold waitMass
    positivity
  · have h := (hasSum_geometric_of_lt_one hq hlt).mul_right p
    rw [sub_sub_cancel, inv_mul_cancel₀ hp.ne'] at h
    exact h

/-!
### Theorem 7.3 — Read the tail from the budget

For $`m` a natural number, show that the probability of at least $`m` failures before success is $`S_p(m)=q^m`.

*Proof.* Exactly one of two events occurs. Either a success appears among the first $`m` attempts, or every one of those attempts fails. The former event is the disjoint union of $`K=k` for $`k=0,\ldots,m-1`. Subtracting its mass from one gives

$$`S_p(m)=1-\sum_{k=0}^{m-1}w_p(k)=1-(1-q^m)=q^m.`

For $`m=0` the condition places no restriction and $`S_p(0)=1`. This is a useful check on the direction and endpoint of the inequality.

*Reading note.* Here $`S_p(m)` denotes $`\Pr(K\ge m)`. Some authors use a strict inequality in the definition of a survival function, shifting the exponent by one.
-/

def geoTail (p : ℝ) (m : ℕ) : ℝ :=
  1 - ∑ k ∈ range m, waitMass p k

theorem waitSurvival (p : ℝ) (m : ℕ) :
    geoTail p m = (1-p)^m := by
  rw [geoTail, waitPartial, sub_sub_cancel]

/-!
### Theorem 7.4 — What past failures tell us

Let $`0<p<1`. Given $`m` initial failures, the probability of at least $`n` additional consecutive failures equals the original probability of $`n` initial failures.

*Proof.* The event of surviving $`m+n` attempts is contained in the event of surviving $`m`. Conditioning on the latter therefore divides the former probability by $`S_p(m)`. Since $`q>0`, this denominator is positive.

$$`\frac{S_p(m+n)}{S_p(m)}=\frac{q^{m+n}}{q^m}=\frac{q^m q^n}{q^m}=q^n=S_p(n).`

The strict upper bound on $`p` ensures that every conditioning event used here is possible. The power cancellation itself only requires $`p<1`.

*Reading note.* This property concerns future waiting. The calls already placed still count toward total cost.
-/

theorem waitForget {p : ℝ} (hu : p < 1) (m n : ℕ) :
    geoTail p (m+n) / geoTail p m = geoTail p n := by
  have h : 0 < (1-p)^m := pow_pos (sub_pos.mpr hu) m
  rw [waitSurvival, waitSurvival, waitSurvival, pow_add]
  exact mul_div_cancel_left₀ _ h.ne'

/-!
### Example 7.5 — A successful fourth call

Each call succeeds independently with probability $`1/5`. What is the probability that the first successful call is the fourth?

*Solution.* The variable counts failures. A first success on call four therefore means $`K=3`. The calls must follow one particular pattern, three failures and then one success. Each failure has probability $`4/5`, so the product is

$$`w_{1/5}(3)=\left(\frac45\right)^3\frac15=\frac{64}{625}.`

The mass $`w_{1/5}(4)` would instead require four unsuccessful calls before a successful fifth call. Writing the pattern down removes any ambiguity about the index.

*Reading note.* Exactly one success in four calls is a different event. That event permits the success to occur in any of four positions.
-/

theorem waitCall : waitMass (1/5) 3 = 64/625 := by
  norm_num [waitMass]

/-!
### Exercise 7.6 — Set a retry budget

For independent attempts with success probability $`1/2`, check whether six attempts or seven attempts bring the chance of no success down to at most $`1/100`.

*Hint.* Compare exact fractions using the survival formula. Rounding near the target can change the decision.

*Solution.* The chance of no success in $`m` calls is $`S_{1/2}(m)=2^{-m}`. With a budget of six this equals $`1/64`. With seven it equals $`1/128`.

$$`\frac1{64}>\frac1{100},\qquad \frac1{128}\le\frac1{100}.`

Thus seven attempts meet the target while six still leave too much risk. Lean checks both inequalities together using rational arithmetic over the real numbers.

*Reading note.* The budget counts the initial attempt. A system that reports the number of retries separately must reserve that first attempt as well.
-/

theorem waitDeadline :
    geoTail (1/2) 6 > 1/100 ∧ geoTail (1/2) 7 ≤ 1/100 := by
  norm_num [waitSurvival]

/-!
### Exercise 7.7 — Recognize the geometric tail

Suppose $`S` is a real sequence with $`S(0)=1` and $`S(i+j)=S(i)S(j)` for all nonnegative integers $`i,j`. Prove $`S(n)=S_{1-S(1)}(n)`, using the algebraic formula for the tail.

*Hint.* Specialize the functional equation to $`j=1`.

*Solution.* The formula for the tail on the right is $`[1-(1-S(1))]^n=S(1)^n`. At $`n=0`, this is one by the empty product convention, agreeing with the initial value.

Assume $`S(n)=S(1)^n`. Then $`S(n+1)=S(n)S(1)=S(1)^n S(1)=S(1)^{n+1}`. Induction now gives the identity for every natural index.

*Reading note.* The equation alone permits $`S(1)=1`, giving a constant sequence. To describe a finite geometric wait with total mass one, require $`0\le S(1)<1`.
-/

theorem waitCharacterize (S : ℕ → ℝ) (hz : S 0 = 1)
    (hm : ∀ i j, S (i+j) = S i * S j) (n : ℕ) :
    S n = geoTail (1 - S 1) n := by
  rw [waitSurvival, sub_sub_cancel]
  induction n with
  | zero => rw [pow_zero, hz]
  | succ n ih => rw [hm n 1, ih, pow_succ]

/-!
### Workshop 7.8 — How many failed calls should we expect?

Show that $`\sum_{k\ge0}k\,w_p(k)=(1-p)/p` for $`0<p\le1`.

*Hint.* In a square array put $`q^{i+j}` at position $`(i,j)`, starting at $`(0,0)`. Count cells on each diagonal.

*Solution.* The sum over $`0\le i,j\le m` is $`(\sum_{i=0}^m q^i)^2`, tending to $`1/p^2`. The triangle $`i+j\le m` contains the square of side $`\lfloor m/2\rfloor+1` and lies inside the larger square. Nonnegativity squeezes its sum to the same limit.

Diagonal $`i+j=d` contributes $`(d+1)q^d`. Multiplication of the limiting sum by $`pq` gives

$$`\sum_{k\ge1} k p q^k=pq/p^2=q/p.`

The missing zero term contributes nothing. Lean applies the corresponding weighted geometric series theorem.
-/

theorem waitMean {p : ℝ} (hp : 0 < p) (hu : p ≤ 1) :
    HasSum (fun k : ℕ => (k:ℝ) * waitMass p k) ((1-p)/p) := by
  have hq : ‖1-p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu)]
    linarith
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hq).mul_right p
  rw [sub_sub_cancel] at h
  convert h using 1
  · funext k
    unfold waitMass
    ring
  · field_simp

/-!
## 8. Poisson counts

A scanner records the number of tiny flaws on each sheet. Counts are nonnegative integers with no practical upper bound. How could we construct a model from a single number $`r` that will turn out to be the mean? An effective starting point is to make the weight at $`k+1` equal to the weight at $`k` multiplied by $`r/(k+1)`.

The resulting relative weights beginning at one are $`1,r,r^2/2!,r^3/3!,\ldots`. To turn them into probabilities use the exponential function, defined by $`e^x=\sum_{k\ge0}x^k/k!`. This series converges absolutely for every real $`x` because beyond $`k>2|x|` the magnitudes decrease at least as fast as a geometric progression with ratio $`1/2`.

The Poisson distribution of parameter $`r\ge0` assigns mass $`P_r(k)=e^{-r}r^k/k!` to $`k`. We check that the factor $`e^{-r}` is correct, then ask what happens when two scanners produce independent counts.

*Scope.* A Poisson parameter is nonnegative. Some series identities extend to all reals.
-/

/-!
### Lemma 8.1 — Check the signs

For $`r\ge0` and every natural $`k`, the Poisson weight $`P_r(k)` is nonnegative.

*Proof.* First recall why the exponential is positive. Multiplying its two absolutely convergent series and grouping by total degree gives

$$`e^x e^y=\sum_{n\ge0}\sum_{k=0}^n\frac{x^k y^{n-k}}{k!(n-k)!}`

$$`=\sum_{n\ge0}\frac{(x+y)^n}{n!}=e^{x+y}.`

The inner equality is the binomial theorem divided by $`n!`. Absolute convergence allows the grouping since the corresponding product with $`|x|,|y|` is finite. Thus $`e^{-r}e^r=e^0=1`, and $`e^r` is positive by its series for $`r\ge0`.

Finally $`r^k` is nonnegative and $`k!` is positive. Multiplying their quotient by the positive exponential proves the sign claim.

*Reading note.* When $`r=0`, the convention $`0^0=1` gives all the mass to the zero count.
-/

def poisMass (r : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-r) * (r^k / k.factorial)

lemma poisSign {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ poisMass r k := by
  unfold poisMass
  positivity

/-!
### Theorem 8.2 — Normalize an infinite support

Prove that the series of Poisson weights converges to one. The series identity holds even for real $`r` of either sign.

*Proof.* The common factor $`e^{-r}` is independent of the count. The other factors are exactly the terms of the absolutely convergent exponential series. Multiply each finite partial sum by this constant and take the limit.

$$`\sum_{k=0}^{\infty} P_r(k)=e^{-r}\sum_{k=0}^\infty \frac{r^k}{k!}=e^{-r}e^r=e^0=1.`

Here the penultimate step uses the addition law of the exponential. The proof in Lean first establishes convergence with the specified sum, then simplifies the sum by that addition law.

*Reading note.* For a negative $`r` the odd powers change sign. The identity still holds algebraically, but such weights cannot serve as probabilities.
-/

theorem poisTotal (r : ℝ) : HasSum (poisMass r) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp r).mul_left
    (Real.exp (-r))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero] at h
  exact h

/-!
### Lemma 8.3 — Move by one count

For every natural $`k`, prove $`(k+1)P_r(k+1)=rP_r(k)`.

*Proof.* Substitute the definition at index $`k+1`. Separate the last factor in the factorial and one factor of the power.

$$`(k+1)e^{-r}\frac{r^{k+1}}{(k+1)!}`

$$`=(k+1)e^{-r}\frac{r^k r}{(k+1)k!}=rP_r(k).`

The cancelled factor is a positive integer because the index $`k` starts at zero. No cancellation of $`r` occurs, so the recurrence remains true even at $`r=0`.

*Reading note.* Starting with $`P_r(0)=e^{-r}`, the recurrence generates adjacent entries without computing large factorials. When implementing it, a very small starting value can still cause numerical underflow.
-/

lemma poisStep (r : ℝ) (k : ℕ) :
    ((k:ℝ)+1) * poisMass r (k+1) = r * poisMass r k := by
  simp only [poisMass, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, pow_succ]
  have h : (0:ℝ) < k.factorial := by positivity
  field_simp

/-!
### Lemma 8.4 — Separate a fixed total

For $`0\le k\le n`, establish the factorization

$$`P_r(k)P_s(n-k)=\frac{e^{-(r+s)}}{n!}\binom nk r^k s^{n-k}.`

*Proof.* Insert the two masses. The exponential factors depend only on $`r` and $`s` and multiply to $`e^{-(r+s)}`. The remaining denominator is $`k!(n-k)!`. Multiply its reciprocal by $`n!/n!`, which equals one since the factorial is positive.

$$`\frac{1}{k!(n-k)!}=\frac1{n!}\,\frac{n!}{k!(n-k)!}=\frac1{n!}\binom nk .`

Combining these factors gives the desired expression. The hypothesis on $`k` justifies the factorial formula for the coefficient.

*Reading note.* This form is particularly useful when $`n` stays fixed while $`k` varies. Only the binomial term and the two powers change from one split to the next.
-/

theorem poisPair {k n : ℕ} (hk : k ≤ n) (r s : ℝ) :
    poisMass r k * poisMass s (n-k) =
      Real.exp (-(r+s)) / n.factorial *
      (r^k * s^(n-k) * n.choose k) := by
  rw [poisMass, poisMass, neg_add, Real.exp_add, Nat.cast_choose ℝ hk]
  have h : (0:ℝ) < n.factorial := by positivity
  field_simp

/-!
### Theorem 8.5 — Add independent Poisson counts

Two independent counts have masses $`P_r` and $`P_s`, with $`r,s\ge0`. Prove the convolution identity giving their total count mass $`P_{r+s}(n)`.

*Proof.* If the first count is $`k`, the second must be $`n-k`. These cases are disjoint, and the joint mass in each case is the product by independence. Factor each product using the preceding lemma.

$$`\sum_{k=0}^n P_r(k)P_s(n-k)=\frac{e^{-(r+s)}}{n!}\sum_{k=0}^n\binom nk r^k s^{n-k}.`

The last sum is $`(r+s)^n` by the binomial theorem. Substituting it gives $`P_{r+s}(n)`. Lean verifies the entire convolution identity for the two mass functions.

*Reading note.* Independence enters when writing the joint mass as a product. The algebra of that product needs no extra probability assumptions.
-/

theorem poisConvolution (r s : ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), poisMass r k * poisMass s (n-k) =
      poisMass (r+s) n := by
  calc
    _ = ∑ k ∈ range (n+1), Real.exp (-(r+s)) / n.factorial *
        (r^k * s^(n-k) * n.choose k) :=
      sum_congr rfl fun k hk => poisPair (mem_range_succ_iff.mp hk) r s
    _ = _ := by
      rw [← mul_sum, ← add_pow, poisMass]
      ring

/-!
### Example 8.6 — Two flaws on a sheet

A scanner's count on one sheet follows the Poisson law of parameter three. Find the probability of exactly two recorded flaws.

*Solution.* The input to the mass function is $`k=2`. Keep the parameter separate, since it controls the entire distribution. Substitute $`r=3` in the exponential and in the power, then evaluate the factorial at the observed count.

$$`P_3(2)=e^{-3}\frac{3^2}{2!}=\frac92 e^{-3}.`

The coefficient $`9/2` exceeds one, but it multiplies the normalizing factor. The final product is one nonnegative term in a sum equal to one, so it is a valid probability.

*Reading note.* This question concerns one specified count. For at most two flaws the zero and one terms would have to be included as well.
-/

theorem poisScanner : poisMass 3 2 = 9/2 * Real.exp (-3) := by
  norm_num [poisMass, Nat.factorial]
  ring

/-!
### Exercise 8.7 — Adjacent counts can tie

If the parameter is a positive integer $`m+1`, prove that the counts $`m` and $`m+1` have equal mass.

*Hint.* In the adjacent-count identity choose the smaller of the two counts for the index.

*Solution.* Put $`r=m+1` and $`k=m` into the recursion. It becomes

$$`(m+1)P_{m+1}(m+1)=(m+1)P_{m+1}(m).`

Since $`m` is a natural number, $`m+1` is strictly positive. Cancelling this factor gives the claim, including the first case $`m=0`.

*Reading note.* Equal masses at two specified positions are a local comparison. To identify a most likely count in general one must also compare with other positions.
-/

theorem poisTie (m : ℕ) :
    poisMass ((m:ℝ)+1) (m+1) = poisMass ((m:ℝ)+1) m := by
  have h : (m:ℝ)+1 ≠ 0 := by positivity
  exact mul_left_cancel₀ h (poisStep ((m:ℝ)+1) m)

/-!
### Exercise 8.8 — A device with space for one event

A buffer accepts one event in a window and loses any further events. If the count is Poisson with parameter $`r\ge0`, compute the chance that the buffer loses at least one event.

*Hint.* Identify the counts for which no event is lost.

*Solution.* The buffer fits every arrival exactly when the count is zero or one. These two events are disjoint. Since $`0!=1!=1`, their respective masses are $`e^{-r}` and $`re^{-r}`. Taking the complement yields

$$`1-\bigl(P_r(0)+P_r(1)\bigr)=1-(1+r)e^{-r}.`

This formula remains valid at $`r=0`, when the empty interval has probability one. In Lean, simplifying the two small factorials reduces the calculation to a distributive identity.

*Reading note.* Losing at least one event is a yes-or-no outcome. The expected number lost would instead weight larger counts by their excess over capacity.
-/

theorem poisExcess (r : ℝ) :
    1 - (poisMass r 0 + poisMass r 1) =
      1 - (1+r)*Real.exp (-r) := by
  simp [poisMass]
  ring

/-!
### Workshop 8.9 — Interpret the parameter

Prove that for a Poisson count of parameter $`r`, the mean $`\sum_{k\ge0}kP_r(k)` exists and equals $`r`.

*Hint.* Omit the zero term, replace $`k` by $`j+1`, and apply the one-step recursion before passing to the limit.

*Solution.* The initial contribution is $`0P_r(0)=0`. For every finite cutoff $`m+1`, the weighted terms from one up to that cutoff satisfy

$$`\sum_{j=0}^{m}(j+1)P_r(j+1)=r\sum_{j=0}^{m}P_r(j).`

The sum on the right tends to one before multiplication by $`r`. Consequently the weighted sum converges to $`r`. Restoring the zero term leaves the limit unchanged.

*Reading note.* This proves convergence along with the numerical value. The argument avoids any exchange of infinite sums or differentiation of an infinite series.
-/

theorem poisMean (r : ℝ) :
    HasSum (fun k : ℕ => (k:ℝ) * poisMass r k) r := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, Nat.cast_zero, zero_mul, sub_zero,
    Nat.cast_add, Nat.cast_one, poisStep]
  simpa only [mul_one] using (poisTotal r).mul_left r

/-!
## 9. Poisson processes

At a monitoring station, arrivals are timestamped, then grouped into intervals. Yesterday the operator reported only a total count for four hours. How much can we infer about the first hour? To answer we need a rule connecting counts on different windows.

A homogeneous Poisson process of rate $`a\ge0` starts with count zero. The count on an interval $`(s,s+t]` of length $`t\ge0` has mass $`C_a(t,k)=P_{at}(k)`, using the Poisson law from the preceding chapter. Counts on any finite collection of disjoint intervals are mutually independent. Counts add when adjacent intervals are joined. The half-open convention assigns each boundary arrival to just one interval.

We take these properties as model assumptions and work with the resulting mass functions. Let $`B_{n,p}(k)` denote the binomial mass for $`k` successes in $`n` independent trials of success probability $`p`. It will describe both the locations of events across two windows and a random selection of events within one window.

*Scope.* Specified increment laws, with no construction of the underlying process.
-/

/-!
### Lemma 9.1 — An empty window

For an interval of length $`t` in a process of rate $`a`, prove $`C_a(t,0)=e^{-at}`.

*Proof.* The parameter of the count law on the interval is the product of rate and duration. Insert this parameter into the Poisson mass at zero.

$$`C_a(t,0)=e^{-at}\frac{(at)^0}{0!}=e^{-at}.`

Both the zeroth power and the empty factorial equal one. This remains true if $`a=0` or $`t=0`, so either boundary gives a quiet interval with probability one.

*Reading note.* A rate carries units of events per unit time. The duration must be in the matching unit before using this formula. Changing hours to minutes in just one factor changes the model.
-/

def clockMass (a t : ℝ) (k : ℕ) : ℝ := poisMass (a*t) k

lemma clockQuiet (a t : ℝ) :
    clockMass a t 0 = Real.exp (-(a*t)) := by
  simp [clockMass, poisMass]

/-!
### Theorem 9.2 — Join adjacent intervals

For durations $`u,v\ge0` and rate $`a\ge0`, prove that convolution of the two increment laws gives the count law for duration $`u+v`.

$$`\sum_{k=0}^n C_a(u,k)C_a(v,n-k)=C_a(u+v,n).`

*Proof.* Exactly $`n` arrivals across both windows means $`k` arrivals in the first and $`n-k` in the second for one possible value of $`k`. Independence of the increments gives the product on the left for that split.

The two Poisson parameters are $`au` and $`av`. Their convolution has parameter $`au+av` by the independent-sum formula. Distributivity rewrites this as $`a(u+v)`, which defines the law on the right.

*Reading note.* The calculation checks consistency between fine and coarse time windows. It says nothing about the independence of overlapping windows.
-/

theorem clockJoin (a u v : ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), clockMass a u k * clockMass a v (n-k)
      = clockMass a (u+v) n := by
  unfold clockMass
  rw [mul_add, poisConvolution]

/-!
### Theorem 9.3 — Waiting after a quiet period

Given zero arrivals during the first $`u` units of time, show that the conditional probability of zero arrivals during the next $`v` is $`e^{-av}`.

*Proof.* Both quiet periods occur exactly when the entire interval of duration $`u+v` is quiet. The conditioning probability $`e^{-au}` is strictly positive at every finite $`u`. Conditional probability therefore gives the ratio

$$`\frac{C_a(u+v,0)}{C_a(u,0)}=\frac{e^{-au}e^{-av}}{e^{-au}}=e^{-av}=C_a(v,0).`

The middle factorization uses distributivity and the addition law of the exponential. The cancellation explains why the elapsed duration drops out of the result.

*Reading note.* For a positive rate this is the survival form of exponential waiting. It parallels the geometric calculation, now with time measured continuously.
-/

theorem clockNoMemory (a u v : ℝ) :
    clockMass a (u+v) 0 / clockMass a u 0 = clockMass a v 0 := by
  simp only [clockQuiet, mul_add, neg_add, Real.exp_add]
  exact mul_div_cancel_left₀ _ (Real.exp_ne_zero _)

/-!
### Lemma 9.4 — Factor a random split

For $`0\le k\le n`, split a parameter $`r` in proportions $`p` and $`1-p`. Prove

$$`P_{rp}(k)P_{r(1-p)}(n-k)=P_r(n)B_{n,p}(k).`

*Proof.* Use the fixed-total factorization for the two Poisson masses. Their parameters sum to $`r`, so the common factor is $`e^{-r}/n!`. Separate the powers in the remaining term.

$$`(rp)^k[r(1-p)]^{n-k}=r^n p^k(1-p)^{n-k}.`

This uses $`k+(n-k)=n`. Multiplying $`r^n` by the common factor gives $`P_r(n)`. The binomial coefficient left from the factorials completes $`B_{n,p}(k)`.

*Reading note.* No division by a probability occurs here. The factorization survives even when the proposed total has probability zero.
-/

theorem clockSplitPair (r p : ℝ) {k n : ℕ} (h : k ≤ n) :
    poisMass (r*p) k * poisMass (r*(1-p)) (n-k) =
      poisMass r n * binMass p n k := by
  rw [poisPair h, show r*p + r*(1-p) = r by ring,
    mul_pow, mul_pow, poisMass, binMass]
  have hr : r^k * r^(n-k) = r^n := by
    rw [← pow_add, Nat.add_sub_of_le h]
  calc
    _ = Real.exp (-r) / n.factorial * (r^k * r^(n-k)) *
        (p^k * (1-p)^(n-k) * n.choose k) := by ring
    _ = _ := by rw [hr]; ring

/-!
### Theorem 9.5 — Given the total, where were the arrivals?

Assume $`a>0`, $`u,v\ge0`, $`u+v>0`. Given $`n` arrivals over adjacent windows of lengths $`u,v`, prove that the first count has mass $`B_{n,u/(u+v)}(k)` for $`0\le k\le n`.

*Proof.* Write $`r=a(u+v)` and $`p=u/(u+v)`. Then $`rp=au` and $`r(1-p)=av`. The joint event of first count $`k` and total $`n` requires second count $`n-k`. By independent increments its probability is $`P_{rp}(k)P_{r(1-p)}(n-k)`.

The split lemma turns this into $`P_r(n)B_{n,p}(k)`. As $`r>0`, the total mass $`P_r(n)` is positive. Division by that mass gives the claim.

*Reading note.* The unknown rate cancels. Only the relative lengths of the windows remain.
-/

theorem clockGivenTotal {a u v : ℝ} (ha : 0 < a) (_hu : 0 ≤ u)
    (_hv : 0 ≤ v) (ht : 0 < u+v) {k n : ℕ} (hk : k ≤ n) :
    clockMass a u k * clockMass a v (n-k) / clockMass a (u+v) n =
      binMass (u/(u+v)) n k := by
  have hd : 0 < clockMass a (u+v) n := by
    unfold clockMass poisMass
    positivity
  rw [div_eq_iff hd.ne', mul_comm (binMass _ _ _)]
  have he := clockSplitPair (a*(u+v)) (u/(u+v)) hk
  have h₁ : a*(u+v)*(u/(u+v)) = a*u := by field_simp
  have h₂ : a*(u+v)*(1-u/(u+v)) = a*v := by field_simp; ring
  rw [h₁, h₂] at he
  exact he

/-!
### Example 9.6 — The first hour of four

A station records arrivals at rate two per hour under the homogeneous Poisson model. Given three arrivals during four hours, compute the probability that precisely one came during the first hour.

*Solution.* The first window has length one and the second has length three. A first count of one together with the total of three forces a second count of two. Use the conditional law with $`p=1/(1+3)`.

$$`\frac{C_2(1,1)C_2(3,2)}{C_2(4,3)}=B_{3,1/4}(1)=3\cdot\frac14\left(\frac34\right)^2=\frac{27}{64}.`

The coefficient three counts the ways to assign one of the three arrivals to the shorter interval under that binomial law.

*Reading note.* The denominator is essential. The numerator alone gives the probability of both specified counts before we learn the total.
-/

theorem clockQuarter :
    clockMass 2 1 1 * clockMass 2 3 2 / clockMass 2 (1+3) 3 =
      27/64 := by
  rw [clockGivenTotal (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide : 1 ≤ 3)]
  norm_num [binMass, Nat.choose]

/-!
### Exercise 9.7 — Combine two arrival streams

Two independent Poisson streams of rates $`a` and $`b` are observed for duration $`t`. Find the mass at $`n` for the combined count.

*Hint.* Use the same observation time in both parameters.

*Solution.* The combined count is the sum of the two counts. For each split $`k,n-k`, independence across streams gives the product $`C_a(t,k)C_b(t,n-k)`. Summing these disjoint cases and using the Poisson convolution formula yields

$$`\sum_{k=0}^n C_a(t,k)C_b(t,n-k)=P_{at+bt}(n)=C_{a+b}(t,n).`

The last equality uses $`at+bt=(a+b)t`.

*Reading note.* This calculation identifies the distribution of the combined count in a single window. The full process definition also requires independence across disjoint windows.
-/

theorem clockSuperpose (a b t : ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), clockMass a t k * clockMass b t (n-k)
      = clockMass (a+b) t n := by
  unfold clockMass
  rw [add_mul, poisConvolution]

/-!
### Exercise 9.8 — Compare two quiet probabilities

For a fixed $`t>0`, prove $`C_a(t,0)<C_b(t,0)` if and only if $`a>b`.

*Hint.* Use strict monotonicity of the exponential and keep track of the negative sign.

*Solution.* Replace each quiet probability by the exponential of the corresponding negative parameter. Since the exponential is strictly increasing, $`e^{-at}<e^{-bt}` is equivalent to $`-at<-bt`. Multiplication by $`-1` reverses this inequality, giving $`at>bt`.

The common duration is strictly positive, so dividing through by $`t` preserves the direction and gives $`a>b`. All transformations were equivalences, proving the converse at the same time.

*Reading note.* A zero-length monitoring window is uninformative. Every rate gives quiet probability one in that case, so the strict comparison would fail.
-/

theorem clockRateBound {a b t : ℝ} (ht : 0 < t) :
    clockMass a t 0 < clockMass b t 0 ↔ b < a := by
  rw [clockQuiet, clockQuiet, Real.exp_lt_exp, neg_lt_neg_iff,
    mul_lt_mul_iff_left₀ ht]

/-!
### Workshop 9.9 — Keep a random fraction of events

In a window with Poisson parameter $`r\ge0`, independently keep each arrival with probability $`p\in[0,1]`. Given the count, the decisions are independent Bernoulli trials. Prove the retained count has mass $`P_{rp}(i)`.

*Hint.* Fix $`i` and sum over the possible numbers $`j` discarded.

*Solution.* For $`i` retained and $`j` discarded, the original total must be $`i+j`. The joint mass is therefore $`P_r(i+j)B_{i+j,p}(i)`. Apply the split lemma to rewrite it as $`P_{rp}(i)P_{r(1-p)}(j)`.

The first factor stays fixed while the second sums to one over $`j\ge0`. This gives the retained mass and proves that the marginal series converges.

*Reading note.* The argument includes $`p=0` and $`p=1` because it never conditions on a particular retention outcome.
-/

theorem clockThinning (r p : ℝ) (i : ℕ) :
    HasSum (fun j => poisMass r (i+j) * binMass p (i+j) i)
      (poisMass (r*p) i) := by
  have h := (poisTotal (r*(1-p))).mul_left (poisMass (r*p) i)
  rw [mul_one] at h
  convert h using 1
  funext j
  have hs := clockSplitPair r p (Nat.le_add_right i j)
  rw [Nat.add_sub_cancel_left] at hs
  exact hs.symm

/-!
## 10. Payoffs and expected values

A machine charges a fee or pays a reward after observing the outcome of an experiment. A random variable is a function $`X` that assigns a value to each outcome. The function itself is fixed. Uncertainty enters through the outcome that will be selected.

For a real payoff on our finite space, the expectation or mean is $`E[X]=\sum_i w_i X(i)`. Values may be negative. A different description groups the outcomes that give the same reading $`t`. Their combined weight $`p_X(t)=P(X=t)` is the probability mass function of $`X`.

We will show that both descriptions give the same answer for a transformed payoff $`g(X)`. Sometimes a more useful description cuts a complicated reward into many simple ones. This is especially effective when counting how many events occur.

*Scope.* Finite sums over outcomes or values. Expectations may include losses.
-/

/-!
### Lemma 10.1 — A fixed payment

A payment of $`c` on every outcome has mean $`c`, for any real $`c`.

*Proof.* Substitute the fixed value into the weighted sum. Every term contains the same factor $`c`. Moving this factor outside gives

$$`E[c]=\sum_i w_i c=\left(\sum_i w_i\right)c=1\cdot c=c.`

The normalization of the weights is what keeps a fixed payment unchanged. The proof does not compare the payment with zero, so a fixed loss works equally well.

*Reading note.* This is a useful test of a proposed averaging rule. If a constant changes under averaging, first check whether the weights actually sum to one.
-/

def Law.avg (m : Law Ω) (X : Ω → ℝ) := ∑ i, m.w i * X i

lemma avgConst (m : Law Ω) (c : ℝ) : m.avg (fun _ => c) = c := by
  rw [Law.avg, ← sum_mul, m.total, one_mul]

/-!
### Theorem 10.2 — Combining rewards

For any two real payoffs on the same finite space, $`E[X+Y]=E[X]+E[Y]`.

*Proof.* On outcome $`i`, the combined reward is $`X(i)+Y(i)`. Multiply it by $`w_i` and distribute. Each resulting piece has the same weight that the corresponding variable would have received separately.

$$`\sum_i w_i(X(i)+Y(i))=\sum_i w_i X(i)+\sum_i w_iY(i).`

Finite sums allow this rearrangement without any convergence argument. Both sides use the same outcomes and their original weights. This proves additivity even for payoffs that move together.

*Reading note.* Independence is unnecessary. The distinction between adding payoffs and multiplying payoffs will matter when studying covariance.
-/

theorem avgAdd (m : Law Ω) (X Y : Ω → ℝ) :
    m.avg (fun i => X i + Y i) = m.avg X + m.avg Y := by
  simp [Law.avg, mul_add, sum_add_distrib]

/-!
### Theorem 10.3 — Changing the unit

If $`c` is any fixed real number, then $`E[cX]=cE[X]`.

*Proof.* The left side assigns the term $`w_i(cX(i))` to outcome $`i`. Reorder the two real factors $`w_i` and $`c` so that this becomes $`c(w_iX(i))`. This is exactly the term obtained when multiplying the entire original sum by $`c`.

Summing these termwise equalities proves the result. Negative $`c` reverses the sign of a payoff, but the equality uses only distributivity and commutativity and so survives the sign change.

*Reading note.* Unlike shifting a payment by a fee, changing its unit multiplies every value by the same conversion factor.
-/

theorem avgScale (m : Law Ω) (c : ℝ) (X : Ω → ℝ) :
    m.avg (fun i => c * X i) = c * m.avg X := by
  unfold Law.avg
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

/-!
### Theorem 10.4 — Grouping by the observed value

For a finite-valued $`X` with value set $`T` and any $`g:T\to\mathbb R`, show that

$$`E[g(X)]=\sum_{t\in T}p_X(t)g(t).`

*Proof.* Expand $`p_X(t)` on the right as a sum over all outcomes satisfying $`X(i)=t`. Distribute $`g(t)` inside. For a fixed $`i`, the only inner contribution that survives across the different $`t` is $`w_i g(X(i))`.

Interchanging the two finite summations therefore leaves exactly the defining sum for the left side. Values that $`X` never attains contribute zero.

*Reading note.* This identity is often called LOTUS. It lets us compute a transformed mean without deriving the distribution of the transformed variable.
-/

def Law.pmf {T : Type} [DecidableEq T] (m : Law Ω)
    (X : Ω → T) (t : T) := m.pr (univ.filter fun i => X i = t)

theorem regroup {T : Type} [Fintype T] [DecidableEq T]
    (m : Law Ω) (X : Ω → T) (g : T → ℝ) :
    m.avg (fun i => g (X i)) = ∑ t, m.pmf X t * g t := by
  simp only [Law.avg, Law.pmf, Law.pr, sum_mul, sum_filter]
  rw [sum_comm (s := (univ : Finset T))]
  simp

/-!
### Example 10.5 — A contract with a downside

A contract pays $`8` with probability $`2/5` and loses $`2` otherwise. Find its expected net payment.

*Solution.* The probability of the loss is the remaining $`3/5`. Use the gain as the value at true and the loss as the value at false. Their two weighted contributions are $`16/5` and $`-6/5`.

$$`E[X]=\frac25\cdot8+\frac35\cdot(-2)=2.`

The answer is a weighted balance of the two possible payments. Neither of the actual payments equals that balance.

*Reading note.* Write losses with their sign before taking an expectation. Replacing the loss by its magnitude would answer a different question about the size of the transaction.
-/

theorem twoFees : (coin (2/5) (by norm_num) (by norm_num)).avg
    (fun b => if b then 8 else -2) = 2 := by
  norm_num [Law.avg, coin]

/-!
### Exercise 10.6 — Does grouping lose mass?

For a variable $`X` taking values in a finite set $`T`, prove $`\sum_{t\in T}p_X(t)=1`.

*Hint.* In the grouping formula choose a reward that ignores the observed value.

*Solution.* Let $`g` be constantly one on $`T`. Then $`g(X(i))=1` for every outcome, and the expectation of the constant payment is one. On the other side of the grouping formula, each term becomes $`p_X(t)\cdot1=p_X(t)`.

Equating the two descriptions proves normalization. Several original outcomes may yield the same observed value. All of their mass is carried into that one term, which explains why grouping creates no loss.

*Reading note.* This is the basic construction of the law of a random variable from the law on outcomes.
-/

theorem pmfTotal {T : Type} [Fintype T] [DecidableEq T]
    (m : Law Ω) (X : Ω → T) : ∑ t, m.pmf X t = 1 := by
  simpa [avgConst] using (regroup m X (fun _ => 1)).symm

/-!
### Exercise 10.7 — A probability as a payment

The indicator $`1_A` is one on $`A` and zero elsewhere. Prove $`E[1_A]=P(A)`.

*Hint.* Separate the terms of the defining sum by membership in $`A`.

*Solution.* If $`i\notin A`, its summand is $`w_i\cdot0=0` and can be dropped. For $`i\in A` the summand is $`w_i\cdot1=w_i`. Thus the remaining contributions add up to

$$`E[1_A]=\sum_{i\in A}w_i=P(A).`

No division is involved. Both the empty event and the entire space are covered by the same calculation.

*Reading note.* An indicator lets us translate a question about events into an algebraic question about random variables.
-/

theorem indicatorAvg [DecidableEq Ω] (m : Law Ω) (A : Finset Ω) :
    m.avg (fun i => if i ∈ A then 1 else 0) = m.pr A := by
  simp [Law.avg, Law.pr]

/-!
### Workshop 10.8 — Counting overlapping successes

A finite family of checks has success events $`A_j`. Prove that the expected number of checks passed equals the sum of their individual success probabilities, even when some checks coincide.

*Hint.* Count the successes on a single outcome before taking an average.

*Solution.* On outcome $`i`, each successful check contributes one to $`N(i)=\sum_j1_{A_j}(i)`. Take the weighted average and interchange the two finite sums.

$$`E[N]=\sum_j\sum_i w_i1_{A_j}(i)=\sum_jP(A_j).`

The indicator identity gives the last equality. The outer sum runs over the checks, so even two checks with the same success event contribute separately when they both pass.

*Reading note.* A union answers whether any check passes. The sum of indicators records how many pass, which is why overlap is welcome here.
-/

theorem countAvg {T : Type} [Fintype T] [DecidableEq Ω]
    (m : Law Ω) (A : T → Finset Ω) :
    m.avg (fun i => ∑ j, if i ∈ A j then 1 else 0) =
      ∑ j, m.pr (A j) := by
  simp_rw [← indicatorAvg m, Law.avg, mul_sum]
  rw [sum_comm]

/-!
## 11. The cost of prediction

A contract with average payment two may still produce a large loss on a particular trial. We need a way to describe the scale of the fluctuations. Simply averaging signed deviations can hide large positive and negative errors through cancellation.

For a finite real random variable $`X` let $`\mu=E[X]`. Its variance is $`V(X)=E[(X-\mu)^2]`. This is the average squared error of the constant prediction $`\mu`. The second raw moment is $`E[X^2]`. The standard deviation is the nonnegative square root of the variance.

We will obtain one formula for the error at every possible prediction $`c`. It will supply an efficient computation of variance and tell us why the mean is an especially useful prediction when squared errors are costly.

*Scope.* Finite real payoffs. Variance uses the probability weights of the law.
-/

/-!
### Lemma 11.1 — Squared errors cannot cancel

For every finite real random variable $`X`, $`V(X)\geq0`.

*Proof.* For outcome $`i`, subtracting the mean may give a negative number. Squaring it yields a nonnegative real number whatever the sign. Multiplying by the nonnegative weight $`w_i` preserves that property.

$$`V(X)=\sum_i w_i(X(i)-E[X])^2\geq0.`

The sum of finitely many nonnegative terms is nonnegative. The proof still applies if a weight vanishes or a prediction happens to be exact.

*Reading note.* This gives the sign condition needed to regard the positive square root, or zero in the degenerate case, as a measure of spread.
-/

def Law.variance (m : Law Ω) (X : Ω → ℝ) :=
  m.avg (fun i => (X i - m.avg X)^2)

lemma spreadPos (m : Law Ω) (X : Ω → ℝ) : 0 ≤ m.variance X :=
  sum_nonneg fun i _ => mul_nonneg (m.pos i) (sq_nonneg _)

/-!
### Lemma 11.2 — Subtracting a forecast

Any two real variables satisfy $`E[X-Y]=E[X]-E[Y]`.

*Proof.* In the weighted sum for $`X-Y`, distribute the weight over the subtraction. The contribution at $`i` is $`w_iX(i)-w_iY(i)`. Collecting the first terms across all outcomes gives $`E[X]`. Collecting the second terms gives $`E[Y]`, with the minus sign retained.

Since both sums are finite, subtracting after summation and summing the differences produce the same result. Neither forecast needs to be constant for this identity.

*Reading note.* In particular the forecast can be based on an observation, a possibility we will use for grouped data.
-/

theorem avgSub (m : Law Ω) (X Y : Ω → ℝ) :
    m.avg (fun i => X i - Y i) = m.avg X - m.avg Y := by
  simp [Law.avg, mul_sub, sum_sub_distrib]

/-!
### Theorem 11.3 — Error around an arbitrary center

Compute the mean squared error for any fixed real prediction $`c`.

$$`E[(X-c)^2]=E[X^2]-2cE[X]+c^2.`

*Proof.* First work with a single value $`x` and expand $`(x-c)^2=x^2-2cx+c^2`. Substitute $`X(i)` for $`x`. This gives equality of the two functions on the outcome space, before taking any averages.

Now use additivity and subtraction to average the three terms separately. The coefficient $`2c` comes outside the expectation and the constant $`c^2` remains unchanged. This proves the formula.

*Reading note.* Keeping the center arbitrary lets one calculation handle every constant predictor.
-/

theorem shiftSquare (m : Law Ω) (X : Ω → ℝ) (c : ℝ) :
    m.avg (fun i => (X i - c)^2) =
      m.avg (fun i => X i ^ 2) - 2*c*m.avg X + c^2 := by
  have e : (fun i => (X i - c)^2) =
      fun i => X i^2 - 2*c*X i + c^2 := by funext i; ring
  rw [e, avgAdd, avgSub, avgScale, avgConst]

/-!
### Theorem 11.4 — The computational variance formula

Prove $`V(X)=E[X^2]-(E[X])^2`.

*Proof.* Set $`c=\mu=E[X]` in the error formula. The left side becomes the variance by definition. The last two terms on the right simplify to $`-2\mu\mu+\mu^2=-\mu^2`.

$$`V(X)=E[X^2]-2\mu^2+\mu^2=E[X^2]-\mu^2.`

The formal proof rewrites with the general error calculation and then normalizes the polynomial. In exact arithmetic both expressions agree without approximation.

*Reading note.* Keep track of which operation happens first. Squaring before averaging and squaring after averaging play distinct roles.
-/

theorem secondMoment (m : Law Ω) (X : Ω → ℝ) :
    m.variance X = m.avg (fun i => X i ^ 2) - (m.avg X)^2 := by
  rw [Law.variance, shiftSquare]
  ring

/-!
### Example 11.5 — Revisiting the contract

A payment is $`8` with probability $`2/5` and $`-2` otherwise. Calculate its variance.

*Solution.* The weighted mean is $`(2/5)8+(3/5)(-2)=2`. Subtract that value from the two payments. Their deviations are $`6` and $`-4`, so the squared errors are $`36` and $`16`.

$$`V(X)=\frac25\cdot36+\frac35\cdot16=\frac{120}{5}=24.`

Each squared error uses the same outcome weight as the original payment. This is a direct evaluation of the definition, which is also the route followed below.

*Reading note.* The result is measured in squared payment units. Taking a square root restores the original unit.
-/

theorem feeRisk : (coin (2/5) (by norm_num) (by norm_num)).variance
    (fun b => if b then 8 else -2) = 24 := by
  norm_num [Law.variance, Law.avg, coin]

/-!
### Exercise 11.6 — The risk of an indicator

If $`P(A)=p`, prove that $`V(1_A)=p(1-p)`.

*Hint.* Which of the possible values of $`1_A` change when squared?

*Solution.* Both possible values, zero and one, are fixed by squaring. Hence the square of the indicator is the indicator itself. Its first and second raw moments both equal $`P(A)`.

Substitute these two moments into the computational formula. The result is $`p-p^2=p(1-p)`. The code simplifies the two branches of the conditional expression and then uses the indicator expectation twice.

*Reading note.* A binary outcome can only have a mean between zero and one. The formula therefore has the required nonnegative sign.
-/

theorem eventRisk [DecidableEq Ω] (m : Law Ω) (A : Finset Ω) :
    m.variance (fun i => if i ∈ A then 1 else 0) =
      m.pr A * (1 - m.pr A) := by
  rw [secondMoment]
  simp only [ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0),
    indicatorAvg]
  ring

/-!
### Exercise 11.7 — Rescaling and shifting

Prove that for fixed real $`a,b`, $`V(aX+b)=a^2V(X)`.

*Hint.* Compute the new mean before you square anything.

*Solution.* By linearity the transformed mean is $`aE[X]+b`. On any outcome, subtract this value from $`aX(i)+b`. The offsets cancel, leaving $`a(X(i)-E[X])`. Squaring gives $`a^2(X(i)-E[X])^2`.

Take expectations and pull out the constant $`a^2`. The remaining term is precisely $`V(X)`. The argument includes negative scales as well as a zero scale.

*Reading note.* Changing the origin leaves the spread alone. Changing the unit affects the numerical variance quadratically.
-/

theorem affineRisk (m : Law Ω) (X : Ω → ℝ) (a b : ℝ) :
    m.variance (fun i => a*X i + b) = a^2 * m.variance X := by
  unfold Law.variance
  rw [avgAdd, avgScale, avgConst, ← avgScale m (a^2)]
  congr 1
  funext i
  ring

/-!
### Workshop 11.8 — Choosing a constant forecast

A forecaster must announce a constant before seeing the outcome. Prove that the mean achieves the smallest expected squared error among such announcements.

*Hint.* Subtract the variance from the cost of predicting $`c` and try to recognize a square.

*Solution.* Write $`\mu=E[X]`. Subtract the computational expression for variance from the error around an arbitrary center. The two second moments cancel.

$$`E[(X-c)^2]-V(X)=\mu^2-2c\mu+c^2=(\mu-c)^2.`

This quantity is nonnegative for every real $`c`. Predicting $`\mu` incurs exactly $`V(X)` by definition, so no constant has smaller cost. Lean uses the same nonnegative square to prove the inequality.

*Reading note.* The choice of loss function matters. The argument here relies specifically on squaring the prediction error.
-/

theorem leastSquares (m : Law Ω) (X : Ω → ℝ) (c : ℝ) :
    m.variance X ≤ m.avg (fun i => (X i - c)^2) := by
  rw [secondMoment, shiftSquare]
  nlinarith [sq_nonneg (m.avg X - c)]

/-!
## 12. Joint laws and independence

Two sensors inspect the same parts. Each flags half the parts. Can we conclude that a quarter of the parts trigger both? If the sensors respond to the same defect, the overlap might be much larger. The two individual flag rates leave out the pairing of the readings.

On a finite probability space let $`X` take values in $`A` and $`Y` in $`B`, both finite. The joint mass $`p(x,y)=P(X=x,Y=y)` fills a table with rows indexed by $`x` and columns by $`y`. Its marginal laws are the distributions $`p_X` and $`p_Y` of the two readings considered separately.

Call the readings independent if every cell satisfies $`p(x,y)=p_X(x)p_Y(y)`. We will connect this condition to a different experiment. Choose a real score for each reading, multiply the two scores, then take the mean. When does this yield the product of the two separate means?

*Scope.* Two finite-valued variables on one finite probability space.
-/

/-!
### Theorem 12.1 — Average a score from the table

For any function $`f:A\times B\to\mathbb R`, compute the expected score $`f(X,Y)` using the joint law.

$$`E[f(X,Y)]=\sum_{x\in A}\sum_{y\in B}p(x,y)f(x,y).`

*Proof.* Regard the ordered pair $`Z=(X,Y)` as a single variable with values in the product set. All outcomes giving $`Z=(x,y)` contribute the same score $`f(x,y)`. Their combined weight is precisely the joint mass $`p(x,y)`.

Apply the grouping formula to $`Z`. Its sum runs over the pairs in $`A\times B`. Listing the first coordinate and then all possibilities for the second visits every pair exactly once, giving the double sum.

*Reading note.* Even a score on a cell of zero mass may be chosen freely. Multiplication by its mass makes its contribution zero.
-/

section
variable {A B : Type} [DecidableEq A] [DecidableEq B]

def Law.jmass (m : Law Ω) (X : Ω → A) (Y : Ω → B) (x : A) (y : B) :=
  m.pmf (fun i => (X i, Y i)) (x, y)

theorem jointMean [Fintype A] [Fintype B]
    (m : Law Ω) (X : Ω → A) (Y : Ω → B) (f : A → B → ℝ) :
    m.avg (fun i => f (X i) (Y i)) =
      ∑ x, ∑ y, m.jmass X Y x y * f x y := by
  have h := regroup m (fun i => (X i, Y i)) (fun z => f z.1 z.2)
  rw [Fintype.sum_prod_type] at h
  exact h

/-!
### Lemma 12.2 — Testing one reading

For any possible reading $`x`, the expected score for paying one when $`X=x` and zero otherwise is $`p_X(x)`.

*Proof.* Write the payment on outcome $`i` as $`\mathbf{1}_{X(i)=x}`. Its contribution to the mean is $`w_i` if the reading matches $`x` and zero otherwise. Summing and dropping the zero terms yields

$$`E[\mathbf{1}_{X=x}]=\sum_{i:X(i)=x}w_i=P(X=x)=p_X(x).`

If the reading never occurs, the restricted sum has no terms and the payment is always zero. The formula still holds.

*Reading note.* We can apply the same test to a variable whose value is an ordered pair. In that case the payment picks out a single cell of a joint distribution.
-/

theorem pointTest (m : Law Ω) (X : Ω → A) (x : A) :
    m.avg (fun i => if X i = x then 1 else 0) = m.pmf X x := by
  simp [Law.avg, Law.pmf, Law.pr, sum_filter]

/-!
### Theorem 12.3 — Recovering a row total

For every $`x\in A`, the sum of the joint masses along row $`x` is $`p_X(x)`.

*Proof.* Select the score $`f(u,v)=\mathbf{1}_{u=x}`. Its mean is $`p_X(x)` by the single-reading test because the second reading does not influence this payment. Apply the double-sum formula to the same score and sum over $`u` first.

$$`\sum_{v\in B}\sum_{u\in A}p(u,v)\mathbf{1}_{u=x}=\sum_{v\in B}p(x,v).`

Indeed, within each column only the entry in row $`x` can contribute. Comparing the two evaluations of the same mean proves the claim.

*Reading note.* Marginalizing over the second coordinate keeps the first coordinate fixed. Conditioning on the second coordinate would require selecting a column and normalizing it.
-/

theorem rowMarginal [Fintype A] [Fintype B]
    (m : Law Ω) (X : Ω → A) (Y : Ω → B) (x : A) :
    ∑ y, m.jmass X Y x y = m.pmf X x := by
  have h := jointMean m X Y (fun u _ => if u = x then 1 else 0)
  rw [sum_comm] at h
  simpa [pointTest] using h.symm

/-!
### Exercise 12.4 — Reading down a column

For each $`y\in B`, prove that $`\sum_{x\in A}p(x,y)=p_Y(y)`.

*Hint.* Find a score that pays one on the desired column, regardless of the row.

*Solution.* Choose $`f(u,v)=\mathbf{1}_{v=y}`. The single-reading test gives expected score $`p_Y(y)`. In the table formula, fix a row $`u` and sum across its columns.

$$`\sum_{v\in B}p(u,v)\mathbf{1}_{v=y}=p(u,y).`

Summing these surviving entries over the rows gives the total of column $`y`. Since this computation uses the same score as the single-reading test, that total equals $`p_Y(y)`.

*Reading note.* The row and column formulas work for rectangular tables of any finite dimensions. Their derivations use no factorization of the entries.
-/

theorem columnMarginal [Fintype A] [Fintype B]
    (m : Law Ω) (X : Ω → A) (Y : Ω → B) (y : B) :
    ∑ x, m.jmass X Y x y = m.pmf Y y := by
  have h := jointMean m X Y (fun _ v => if v = y then 1 else 0)
  simpa [pointTest] using h.symm

/-!
### Example 12.5 — Two sensors on one part

In the order $`0,1` for both readings, the sensors have joint mass table

$$`\begin{pmatrix}3/8&1/8\\1/8&3/8\end{pmatrix}.`

Find the two individual flag probabilities and the probability that both sensors flag a part.

*Solution.* The entries are nonnegative and their sum is $`(3+1+1+3)/8=1`. The first sensor flags a part in the second row, with total $`1/8+3/8=1/2`. The second sensor flags it in the second column, also with total $`1/8+3/8=1/2`.

Both flags occur in exactly one cell, the lower right, whose probability is $`3/8`. No other entry contributes to this intersection.

*Reading note.* In Lean, each outcome is a pair of booleans. The coordinate projections return the two readings, with true representing a flag.
-/

def flagTable : Law (Bool × Bool) where
  w z := if z.1 = z.2 then 3/8 else 1/8
  pos z := by split <;> norm_num
  total := by norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

theorem flagMasses :
    flagTable.pmf Prod.fst true = 1/2 ∧
    flagTable.pmf Prod.snd true = 1/2 ∧
    flagTable.jmass Prod.fst Prod.snd true true = 3/8 := by
  norm_num [Law.jmass, Law.pmf, Law.pr, flagTable, sum_filter,
    Fintype.sum_prod_type, Fintype.sum_bool]

/-!
### Theorem 12.6 — Products of independent scores

Suppose $`X` and $`Y` are independent. For arbitrary real scores $`g` on $`A` and $`h` on $`B`, prove

$$`E[g(X)h(Y)]=E[g(X)]E[h(Y)].`

*Proof.* Evaluate the joint score by the table formula. Independence replaces each $`p(x,y)` by $`p_X(x)p_Y(y)`. Regroup the factors in each summand to give

$$`\sum_x\sum_y \big(p_X(x)g(x)\big)\big(p_Y(y)h(y)\big).`

For each $`x` the first factor is constant in $`y`. The sum of the second factors is $`E[h(Y)]`, independent of $`x`. Finally the remaining sum over $`x` is $`E[g(X)]`. This proves the claimed product.

*Reading note.* The proof never divides by a marginal mass. Rows and columns of total zero present no exception.
-/

def Law.indepVars (m : Law Ω) (X : Ω → A) (Y : Ω → B) : Prop :=
  ∀ x y, m.jmass X Y x y = m.pmf X x * m.pmf Y y

theorem jointFactor [Fintype A] [Fintype B]
    (m : Law Ω) (X : Ω → A) (Y : Ω → B)
    (hi : m.indepVars X Y) (g : A → ℝ) (h : B → ℝ) :
    m.avg (fun i => g (X i) * h (Y i)) =
      m.avg (fun i => g (X i)) * m.avg (fun i => h (Y i)) := by
  rw [jointMean m X Y (fun x y => g x * h y), regroup m X g, regroup m Y h]
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [hi]
  ring

/-!
### Exercise 12.7 — Detecting dependence from one cell

For the sensor table with diagonal entries $`3/8` and off-diagonal entries $`1/8`, decide whether the two readings are independent.

*Hint.* Independence makes a prediction for each cell. Test the cell where both sensors report a flag.

*Solution.* If the readings were independent, the joint mass at $`(1,1)` would be the product of the two flag probabilities. The individual rates computed from the table are both $`1/2`, so the predicted joint mass would be

$$`p_X(1)p_Y(1)=\tfrac12\cdot\tfrac12=\tfrac14.`

The actual joint mass is $`3/8`. Since $`1/4\ne3/8`, the product condition fails for this cell. The two readings are dependent.

*Reading note.* A single failed cell refutes independence. A single matching cell does not establish the full condition for general tables.
-/

theorem flagDependence : ¬ flagTable.indepVars Prod.fst Prod.snd := by
  intro h
  obtain ⟨hx, hy, hxy⟩ := flagMasses
  have q := h true true
  rw [hxy, hx, hy] at q
  norm_num at q

/-!
### Lemma 12.8 — Testing a pair of readings

For any pair $`(x,y)`, prove

$$`E[\mathbf{1}_{X=x}\mathbf{1}_{Y=y}]=p(x,y).`

*Proof.* At each outcome there are two tests. If both succeed, the two indicators multiply to one. If either fails, at least one factor is zero, so the product vanishes. Thus their product is exactly the indicator of the paired reading $`(X,Y)=(x,y)`.

Apply the single-reading test to the variable $`(X,Y)` taking values in $`A\times B`. Its probability mass at $`(x,y)` is $`p(x,y)` by definition, proving the result.

*Reading note.* This identity uses the numerical values of the indicators and holds whether or not the two readings are independent. Replacing the mean of their product by a product of means would require another argument.
-/

theorem cellTest (m : Law Ω) (X : Ω → A) (Y : Ω → B) (x : A) (y : B) :
    m.avg (fun i => (if X i = x then 1 else 0) *
      (if Y i = y then 1 else 0)) = m.jmass X Y x y := by
  rw [Law.jmass, ← pointTest]
  congr 1
  funext i
  by_cases hx : X i = x <;> by_cases hy : Y i = y <;> simp [hx, hy]

/-!
### Theorem 12.9 — A converse using all scores

Suppose $`E[g(X)h(Y)]=E[g(X)]E[h(Y)]` for every real score $`g` on $`A` and every real score $`h` on $`B`. Then $`X` and $`Y` are independent.

*Proof.* Fix arbitrary $`x\in A` and $`y\in B`. Choose $`g(u)=\mathbf{1}_{u=x}` and $`h(v)=\mathbf{1}_{v=y}`. The paired test identifies the left side with $`p(x,y)`. The two single tests identify the right side with $`p_X(x)p_Y(y)`. Thus

$$`p(x,y)=p_X(x)p_Y(y).`

This holds for every pair because our hypothesis allowed us to choose new scores for each pair. The definition of independence now applies.

*Reading note.* The universal quantifier is essential to this proof. Knowing that one chosen product of scores has the desired mean would leave the other tests unchecked.
-/

theorem testsIndep (m : Law Ω) (X : Ω → A) (Y : Ω → B)
    (ht : ∀ (g : A → ℝ) (h : B → ℝ),
      m.avg (fun i => g (X i) * h (Y i)) =
        m.avg (fun i => g (X i)) * m.avg (fun i => h (Y i))) :
    m.indepVars X Y := by
  intro x y
  have q := ht (fun u => if u = x then 1 else 0)
    (fun v => if v = y then 1 else 0)
  rwa [cellTest, pointTest, pointTest] at q

/-!
### Workshop 12.10 — Separate processing of measurements

Suppose $`X` and $`Y` are independent. Each sensor replaces its own measurement by a code from a finite set. For any deterministic coding rules $`u` and $`v`, show that $`u(X)` and $`v(Y)` are independent.

*Hint.* Apply the converse criterion. A score on a coded output also determines a score on the original input.

*Solution.* Let $`g` and $`h` be arbitrary real scores on the new code sets. The corresponding scores on the original readings are $`g\circ u` and $`h\circ v`. Product factorization for the independent inputs gives

$$`E[g(u(X))h(v(Y))]=E[g(u(X))]E[h(v(Y))].`

This holds for all output scores, so the converse criterion proves independence of the coded outputs. The proof allows many raw values to share one code.

*Reading note.* The processing must be separate. If both devices report the same nonconstant binary input, then the two resulting readings can agree perfectly.
-/

theorem indepReadouts [Fintype A] [Fintype B] {C D : Type}
    [DecidableEq C] [DecidableEq D] (m : Law Ω) (X : Ω → A) (Y : Ω → B)
    (hi : m.indepVars X Y) (u : A → C) (v : B → D) :
    m.indepVars (u ∘ X) (v ∘ Y) := by
  apply testsIndep
  intro g h
  exact jointFactor m X Y hi (g ∘ u) (h ∘ v)
end

/-!
## 13. Covariance and risk

Two projects may have the same individual risks and quite different effects on a portfolio. If one tends to gain when the other loses, their total can be steadier than either project would suggest. To see the effect algebraically we need an average of products.

For real variables on a common finite probability space, define the covariance by $`C(X,Y)=E[XY]-E[X]E[Y]`. The product $`XY` is taken outcome by outcome. The variables are uncorrelated when their covariance is zero. Variance remains $`V(X)=E[(X-E[X])^2]`.

Our main calculation expands the square of a sum. The term involving both payoffs determines exactly how the result departs from adding separate variances. We will then turn this calculation around and ask how much of one payoff to combine with another.

*Scope.* Finite real payoffs. Uncorrelatedness means zero covariance.
-/

/-!
### Lemma 13.1 — Pairing a variable with itself

Prove that $`C(X,X)=V(X)`.

*Proof.* Replacing both arguments in the definition by the same variable gives the product $`X(i)X(i)` on each outcome. This is $`X(i)^2`. The product of means becomes $`(E[X])^2`.

$$`C(X,X)=E[X^2]-(E[X])^2=V(X).`

The last equality is the computational variance formula. In Lean the two expressions become identical once we expand the two squares as products.

*Reading note.* This is a useful check on any formula for covariance. Feeding it identical arguments should recover a nonnegative variance.
-/

def Law.cov (m : Law Ω) (X Y : Ω → ℝ) :=
  m.avg (fun i => X i * Y i) - m.avg X * m.avg Y

lemma covSelf (m : Law Ω) (X : Ω → ℝ) :
    m.cov X X = m.variance X := by
  simp only [secondMoment, Law.cov, sq]

/-!
### Lemma 13.2 — Exchanging the two payoffs

For any two finite real variables, $`C(X,Y)=C(Y,X)`.

*Proof.* The variables $`XY` and $`YX` agree on every outcome since multiplication of real numbers commutes. Their averages therefore agree. The two products $`E[X]E[Y]` and $`E[Y]E[X]` are also equal by the same algebraic rule.

Subtracting these equal quantities in the defining expression for covariance proves symmetry. There is no assumption on the signs of the variables or their means.

*Reading note.* A covariance measures joint behavior. Its symmetry means it cannot distinguish which variable, if either, should be treated as a cause.
-/

lemma covSwap (m : Law Ω) (X Y : Ω → ℝ) :
    m.cov X Y = m.cov Y X := by
  unfold Law.cov
  simp_rw [mul_comm (X _), mul_comm (m.avg X)]

/-!
### Corollary 13.3 — From independence to zero covariance

Let $`X` and $`Y` be independent readings in finite sets $`A` and $`B`. For real scores $`g` on $`A` and $`h` on $`B`, prove that $`C(g(X),h(Y))=0`.

*Proof.* Expand the covariance. Its first term is the average of $`g(X)h(Y)`. By independence the cell probability for a pair of readings is a product of the two marginal probabilities. The joint factorization theorem therefore gives

$$`E[g(X)h(Y)]=E[g(X)]E[h(Y)].`

The expression on the right is exactly the second term in the covariance. Subtracting it leaves zero, independently of the signs or sizes of the two score functions.

*Reading note.* Independence supplies the product identity for every choice of scores. A single covariance calculation tests just one choice.
-/

theorem indepScoreCov {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (m : Law Ω)
    (X : Ω → A) (Y : Ω → B) (hi : m.indepVars X Y)
    (g : A → ℝ) (h : B → ℝ) :
    m.cov (g ∘ X) (h ∘ Y) = 0 :=
  sub_eq_zero.mpr (jointFactor m X Y hi g h)

/-!
### Theorem 13.4 — Variance of a sum

For arbitrary $`X,Y` on a common finite space,

$$`V(X+Y)=V(X)+V(Y)+2C(X,Y).`

*Proof.* Write the variance as the difference between the second moment and the square of the mean. Expanding the first expression gives $`E[X^2]+E[Y^2]+2E[XY]` by linearity. The second gives $`(E[X])^2+(E[Y])^2+2E[X]E[Y]`.

Subtract and collect the two pairs involving just one variable. They give $`V(X)` and $`V(Y)`. The remaining difference is twice the covariance. This accounts for all terms of both squares.

*Reading note.* Dropping the cross term is justified once its value is known to be zero.
-/

theorem riskSum (m : Law Ω) (X Y : Ω → ℝ) :
    m.variance (fun i => X i + Y i) =
      m.variance X + m.variance Y + 2 * m.cov X Y := by
  have h : (fun i => (X i + Y i)^2) =
      fun i => X i^2 + Y i^2 + 2*(X i*Y i) := by funext i; ring
  rw [secondMoment, secondMoment, secondMoment, h, avgAdd,
    avgAdd, avgAdd, avgScale, Law.cov]
  ring

/-!
### Example 13.5 — Two copies of one signal

A measuring system sends the same reading $`X` twice. Find the variance of the sum of the two received values.

*Solution.* The two inputs to the sum are the same function of the outcome. The sum formula therefore contains two copies of $`V(X)` and the additional term $`2C(X,X)`. The self-covariance identity turns that last term into another two copies.

$$`V(X+X)=V(X)+V(X)+2V(X)=4V(X).`

The equality holds even for a deterministic reading. It also agrees with the scaling rule applied to the single reading multiplied by two.

*Reading note.* Treating duplicates as fresh measurements can produce an unjustified gain in apparent precision.
-/

theorem sameSignal (m : Law Ω) (X : Ω → ℝ) :
    m.variance (fun i => X i + X i) = 4 * m.variance X := by
  rw [riskSum, covSelf]
  ring

/-!
### Exercise 13.6 — Reading dependence from indicators

Show that $`C(1_A,1_B)=P(A\cap B)-P(A)P(B)`.

*Hint.* On which outcomes does the product of two indicators equal one?

*Solution.* When both events occur, the product of indicators is one. If either fails, a factor vanishes. Hence $`1_A1_B=1_{A\cap B}` pointwise. Taking expectations gives the probability of the intersection.

The two other averages in the covariance formula reduce separately to $`P(A)` and $`P(B)`. Insert these three values to obtain the displayed expression. The formal proof checks the four possible truth assignments to the event memberships.

*Reading note.* For indicators the difference appearing here is exactly the error in the independence product formula.
-/

theorem eventCov [DecidableEq Ω] (m : Law Ω) (A B : Finset Ω) :
    m.cov (fun i => if i ∈ A then 1 else 0)
      (fun i => if i ∈ B then 1 else 0) =
      m.pr (A ∩ B) - m.pr A * m.pr B := by
  rw [Law.cov, indicatorAvg, indicatorAvg, ← indicatorAvg m (A ∩ B)]
  congr 2
  funext i
  by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp [a,b]

/-!
### Exercise 13.7 — Partial cancellation

Two payoffs have variances $`9` and $`4`, with covariance $`-3`. What is the variance of their sum?

*Hint.* The coefficient of the covariance comes from the two cross products in a square.

*Solution.* Substitute the three values into the variance-of-a-sum identity. The two individual variances total $`13`. The joint contribution is $`2(-3)=-6`, leaving

$$`V(X+Y)=9+4+2(-3)=7.`

The negative sign reduces the variance below the sum of the separate variances. Taking the absolute value of the covariance would reverse this conclusion.

*Reading note.* Variances are nonnegative, whereas a covariance can have either sign. Keep the signs visible when combining payoffs.
-/

theorem cancelRisk (m : Law Ω) (X Y : Ω → ℝ)
    (a : m.variance X = 9) (b : m.variance Y = 4)
    (c : m.cov X Y = -3) :
    m.variance (fun i => X i + Y i) = 7 := by
  rw [riskSum, a, b, c]
  norm_num

/-!
### Theorem 13.8 — A variable position size

Express the variance of $`aX+Y` as a polynomial in the real position size $`a`.

$$`V(aX+Y)=a^2V(X)+2aC(X,Y)+V(Y).`

*Proof.* Use the sum formula with $`aX` as its first argument. The affine scaling result gives $`V(aX)=a^2V(X)`. For the cross term, associativity and linearity give

$$`C(aX,Y)=aE[XY]-aE[X]E[Y]=aC(X,Y).`

Substitution into the sum formula produces the claimed polynomial. Its leading coefficient is nonnegative because it is a variance.

*Reading note.* The two effects of changing a position size are different. Its own variance scales quadratically and the cross term scales linearly.
-/

theorem portfolio (m : Law Ω) (X Y : Ω → ℝ) (a : ℝ) :
    m.variance (fun i => a*X i + Y i) =
    a^2 * m.variance X + m.variance Y + 2*a*m.cov X Y := by
  have h := affineRisk m X a 0
  simp only [add_zero] at h
  have e : m.cov (fun i => a*X i) Y = a * m.cov X Y := by
    simp only [Law.cov, mul_assoc, avgScale, mul_sub]
  rw [riskSum, h, e]
  ring

/-!
### Theorem 13.9 — How large can covariance be?

Let $`V(X)>0`. Prove $`C(X,Y)^2\leq V(X)V(Y)`.

*Hint.* Use nonnegativity of variance at the minimum of the risk polynomial.

*Proof.* Write $`c=C(X,Y)` and $`v=V(X)`. The variance of $`aX+Y` is nonnegative for every real $`a`. Choose $`a=-c/v`, which is well defined because $`v` is strictly positive.

$$`0\leq v(-c/v)^2+2(-c/v)c+V(Y)=V(Y)-c^2/v.`

Multiplying through by $`v` preserves the inequality and gives the result. In the formal argument we first reduce the polynomial to a single quotient and then clear the positive denominator.

*Reading note.* When both variances are positive, the correlation coefficient is $`C(X,Y)/\sqrt{V(X)V(Y)}`. The bound explains the scale in this definition.
-/

theorem covarianceBound (m : Law Ω) (X Y : Ω → ℝ)
    (v : 0 < m.variance X) :
    m.cov X Y ^ 2 ≤ m.variance X * m.variance Y := by
  have p := spreadPos m (fun i => -m.cov X Y / m.variance X * X i + Y i)
  rw [portfolio] at p
  field_simp at p
  nlinarith

/-!
### Workshop 13.10 — Choosing a hedge

Assume $`V(X)>0`. Show that choosing $`a_*=-C(X,Y)/V(X)` minimizes $`V(aX+Y)` over all real $`a`.

*Hint.* Compare an arbitrary position with the proposed one by subtraction. Clear the positive variance.

*Solution.* Put $`v=V(X)` and $`c=C(X,Y)`. The risk polynomial at $`a` is $`va^2+2ca+V(Y)`. At $`-c/v` its value is $`V(Y)-c^2/v`. Their difference is

$$`va^2+2ca+c^2/v=(av+c)^2/v\geq0.`

The numerator is a square and the denominator is positive. No alternative real position has smaller variance. Lean clears the denominator using exactly that sign condition.

*Reading note.* The optimization criterion is variance alone. Adding a target mean or a restriction on allowed positions would change the problem.
-/

theorem optimalHedge (m : Law Ω) (X Y : Ω → ℝ)
    (v : 0 < m.variance X) (a : ℝ) :
    m.variance (fun i => -m.cov X Y / m.variance X * X i + Y i) ≤
    m.variance (fun i => a*X i + Y i) := by
  rw [portfolio, portfolio]
  field_simp
  nlinarith [sq_nonneg (a * m.variance X + m.cov X Y)]

/-!
## 14. Conditioning on a group

Suppose production alternates between two machines. A measurement inspected without its machine label mixes two sources of variation. Pieces differ even on the same machine, and the machines may be centered at different target values.

Choose a label $`t` in a finite set $`T` with law $`p`. Within that label draw an outcome $`i` with law $`q_t`. The model assigns the pair mass $`p_tq_t(i)`. Its marginal weight at $`i` is $`m_i=\sum_t p_tq_t(i)`. Write $`E_p`, $`E_{q_t}` and $`E_m` for the corresponding weighted means.

For a payoff $`X(i)` the conditional mean is the function $`\mu_t=E_{q_t}[X]` of the observed label. This construction specifies even the components of zero weight. Those choices can affect the function there but disappear in averages over labels.

*Scope.* Finite mixtures with specified within-group laws, including zero-weight groups.
-/

/-!
### Lemma 14.1 — Accounting for all the mass

For any law $`p` on the labels and family of laws $`q_t` on the outcomes, the mixture weights sum to one.

*Proof.* Add the proposed weights over $`i`. Because both sets are finite, sum first by labels instead of by outcomes. The factor $`p_t` is constant over a given group.

$$`\sum_i\sum_t p_tq_t(i)=\sum_t p_t\sum_i q_t(i)=\sum_t p_t=1.`

The first simplification uses the normalization of every component. The last uses the normalization of the mixing law. For the construction on the following page, each individual summand is also nonnegative as a product of nonnegative weights.

*Reading note.* Take care to apply each normalization over its own index. The component law sums to one over outcomes.
-/

variable {T : Type} [Fintype T]

lemma mixTotal (p : Law T) (q : T → Law Ω) :
    ∑ i, p.avg (fun t => (q t).w i) = 1 := by
  unfold Law.avg
  rw [sum_comm]
  simp_rw [← mul_sum, Law.total, mul_one]
  exact p.total

/-!
### Theorem 14.2 — Averaging in stages

The mixture is a probability law, and its mean is the mean of the conditional means.

$$`E_m[X]=E_p[t\mapsto E_{q_t}[X]].`

*Proof.* Every mixture weight is a finite sum of nonnegative products. The previous lemma supplies normalization. Now expand the mixture average of $`X`. Each contribution is $`p_tq_t(i)X(i)`. Sum over $`i` first for a fixed $`t`.

$$`\sum_i\sum_t p_tq_t(i)X(i)=\sum_t p_t\left(\sum_i q_t(i)X(i)\right).`

The inner expression is $`\mu_t`. Averaging these values with the label weights gives the asserted equality.

*Reading note.* A simple average of the group means would give each group equal influence even when its share is small.
-/

def Law.mix (p : Law T) (q : T → Law Ω) : Law Ω where
  w i := p.avg (fun t => (q t).w i)
  pos i := sum_nonneg fun t _ => mul_nonneg (p.pos t) ((q t).pos i)
  total := mixTotal p q

theorem tower (p : Law T) (q : T → Law Ω) (X : Ω → ℝ) :
    (p.mix q).avg X = p.avg (fun t => (q t).avg X) := by
  simp only [Law.mix, Law.avg, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-!
### Theorem 14.3 — The two sources of variation

For the finite mixture and $`\mu_t=E_{q_t}[X]`, prove

$$`V_m(X)=E_p[t\mapsto V_{q_t}(X)]+V_p(\mu).`

*Proof.* Expand the first term on the right. It becomes $`E_p[t\mapsto E_{q_t}[X^2]]-E_p[\mu^2]`. Expand the second as $`E_p[\mu^2]-(E_p[\mu])^2`. The terms involving $`E_p[\mu^2]` cancel.

Apply the tower property to $`X^2` and to $`X`. The surviving expression is $`E_m[X^2]-(E_m[X])^2`. By the computational formula this is the variance of the original mixture.

*Reading note.* Within-group spread and variation of group means contribute separately. Both contributions use the same mixing weights.
-/

theorem totalVariance (p : Law T) (q : T → Law Ω) (X : Ω → ℝ) :
    (p.mix q).variance X = p.avg (fun t => (q t).variance X) +
      p.variance (fun t => (q t).avg X) := by
  simp_rw [secondMoment]
  rw [tower, tower, avgSub]
  ring

/-!
### Example 14.4 — An invisible switch

A fair switch chooses a coin with probability of success $`3/4` or a coin with probability $`1/4`. Compute the mean of the success indicator when the switch setting is hidden.

*Solution.* Conditional on a setting, the mean of the indicator equals the success probability of its coin. The two settings have equal probability. By the tower identity the requested mean is

$$`\frac12\cdot\frac34+\frac12\cdot\frac14=\frac12.`

The formal definition assigns the higher rate to true and the lower rate to false. The payoff itself is one on a success and zero on a failure.

*Reading note.* The observed success rate conceals the difference between the two mechanisms. Conditional means retain that information.
-/

def switchLaw (b : Bool) : Law Bool :=
  if b then coin (3/4) (by norm_num) (by norm_num)
  else coin (1/4) (by norm_num) (by norm_num)

def fair : Law Bool := coin (1/2) (by norm_num) (by norm_num)

theorem switchMean :
    (fair.mix switchLaw).avg (fun i => if i then 1 else 0) = 1/2 := by
  rw [tower]
  norm_num [fair, switchLaw, coin, Law.avg]

/-!
### Exercise 14.5 — A ceiling on explained variance

Prove $`V_p(\mu)\leq V_m(X)`.

*Hint.* What is the sign of each term in the average within-group variance?

*Solution.* The total variance identity writes the difference $`V_m(X)-V_p(\mu)` as the weighted sum of $`V_{q_t}(X)` over $`t`. Every component variance is nonnegative by the squared-error argument. Every weight $`p_t` is nonnegative as well.

Thus the difference is a sum of nonnegative products and cannot be negative. Moving the between-group term back to the other side gives the desired bound.

*Reading note.* Aggregating the data to their group means removes within-group variability. Keep the original label weights in that comparison.
-/

theorem betweenBound (p : Law T) (q : T → Law Ω) (X : Ω → ℝ) :
    p.variance (fun t => (q t).avg X) ≤ (p.mix q).variance X := by
  rw [totalVariance]
  exact le_add_of_nonneg_left
    (sum_nonneg fun t _ => mul_nonneg (p.pos t) (spreadPos _ _))

/-!
### Exercise 14.6 — What the switch explains

In the fair-switch model, find the variance across settings of the conditional mean of the success indicator.

*Hint.* Work with the two conditional success rates as the values of a new random variable.

*Solution.* The new variable takes values $`3/4` and $`1/4`, each with probability $`1/2`. Its mean is $`1/2`. The two deviations are $`1/4` and $`-1/4`. Both squared deviations are $`1/16`, so the weighted mean is

$$`\frac12\cdot\frac1{16}+\frac12\cdot\frac1{16}=\frac1{16}.`

This computation uses the distribution of the label. The actual success indicator takes different values, zero and one.

*Reading note.* Identify the variable being squared before expanding any variance in a conditional problem.
-/

theorem switchBetween :
    fair.variance (fun b =>
      (switchLaw b).avg (fun i => if i then 1 else 0)) = 1/16 := by
  norm_num [Law.variance, fair, switchLaw, coin, Law.avg]

/-!
### Workshop 14.7 — Predicting with a label

Given a label, a predictor announces $`g(t)`. Show that the conditional mean minimizes the overall mean squared error over all functions $`g` on the labels.

*Hint.* Apply the constant-prediction theorem one group at a time.

*Solution.* Inside group $`t` the prediction $`g(t)` is a constant. The least-squares inequality for the law $`q_t` gives

$$`V_{q_t}(X)\leq E_{q_t}[(X-g(t))^2].`

Multiply by $`p_t\geq0` and sum over all labels. The right side becomes the overall prediction error. Choosing $`g(t)=\mu_t` attains the left side in each group by the definition of variance. Thus the bound describes the cost of the proposed predictor.

*Reading note.* Any change to a prediction on a label of probability zero leaves the overall objective unchanged.
-/

theorem groupPrediction (p : Law T) (q : T → Law Ω)
    (X : Ω → ℝ) (g : T → ℝ) :
    p.avg (fun t => (q t).variance X) ≤
    p.avg (fun t => (q t).avg (fun i => (X i - g t)^2)) :=
  sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
    (leastSquares (q t) X (g t)) (p.pos t)

/-!
## 15. Moment generating functions

Consider a fair game that pays one unit on heads and loses one unit on tails. Its mean is zero, just like a game that always pays zero. A curve can reveal a distinction missed by a single average. At a positive setting $`t` the curve gives large positive outcomes more weight, and at a negative setting it emphasizes large negative outcomes.

For a real random variable $`X`, its moment generating function is $`M_X(t)=E[e^{tX}]` wherever this expectation exists and is finite. The $`k`th raw moment is $`E[X^k]`. We will recover these moments by repeatedly differentiating the same curve and reading its derivatives at zero.

First work with a finite probability law, where all sums have finitely many smooth terms. We use the elementary rules of differential calculus, including the chain rule and $`(e^x)'=e^x`. For an infinite support the defining series needs a convergence argument. Our closing calculation provides one explicitly.

*Scope.* All derivatives here use finite laws. The Poisson series is summed separately.
-/

/-!
### Lemma 15.1 — A common point on every curve

For any real payoff $`X` on a finite probability space, prove $`M_X(0)=1`.

*Proof.* Fix one outcome $`i`. At $`t=0` its exponential contribution becomes $`e^{0\cdot X(i)}=e^0=1`, regardless of the sign or size of $`X(i)`. The weighted sum at this setting is consequently

$$`M_X(0)=\sum_i w_i e^{0\cdot X(i)}=\sum_i w_i=1.`

Equivalently, it is the expectation of the constant payoff one. This is the form recognized by Lean after simplification of the exponential.

*Reading note.* A proposed transform that misses this common point cannot be the moment generating function of a probability law. Passing the test alone gives little information about the spread.
-/

def Law.momentGen (m : Law Ω) (X : Ω → ℝ) (t : ℝ) :=
  m.avg (fun i => Real.exp (t * X i))

lemma mgOrigin (m : Law Ω) (X : Ω → ℝ) :
    m.momentGen X 0 = 1 := by
  simp [Law.momentGen, avgConst]

/-!
### Theorem 15.2 — Each derivative contributes a factor

On a finite space put $`G_k(t)=E[X^k e^{tX}]`. For each integer $`k\ge0` and real $`t`, show that $`G_k` is differentiable at $`t` and $`G_k'(t)=G_{k+1}(t)`.

*Proof.* Hold the outcome $`i` fixed and write $`x=X(i)`. The coefficient $`w_i x^k` is constant with respect to $`t`. Differentiating the exponential by the chain rule gives

$$`\frac{d}{dt}\bigl(w_i x^k e^{tx}\bigr)=w_i x^k e^{tx}x=w_i x^{k+1}e^{tx}.`

Every term has this derivative. The derivative of the finite sum is their sum, which is exactly $`G_{k+1}(t)`.

*Reading note.* In Lean, $`\mathrm{HasDerivAt}` specifies the derivative and proves that it exists. This matters because the derivative operator by itself has a default value where differentiation fails.
-/

def Law.mgTerm (m : Law Ω) (X : Ω → ℝ) (k : ℕ) (t : ℝ) :=
  ∑ i, m.w i * X i ^ k * Real.exp (t * X i)

theorem mgStep (m : Law Ω) (X : Ω → ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (m.mgTerm X k) (m.mgTerm X (k+1) t) t := by
  unfold Law.mgTerm
  apply HasDerivAt.fun_sum
  intro i _
  have h := ((hasDerivAt_id' t).mul_const (X i)).exp.const_mul
    (m.w i * X i ^ k)
  convert h using 1
  ring

/-!
### Theorem 15.3 — All derivative orders at once

Write $`D^0f=f` and $`D^{k+1}f=(D^kf)'`. For a finite-law payoff $`X`, show that $`D^kM_X=G_k` as functions on the entire real line.

*Proof.* When $`k=0`, the extra power in $`G_0` is $`X^0=1` at every outcome. This leaves $`E[e^{tX}]`, exactly $`M_X(t)`. The base case therefore holds at all real arguments.

Assume $`D^kM_X=G_k`. Differentiating this function equality and using the preceding derivative result gives

$$`D^{k+1}M_X=(G_k)'=G_{k+1}.`

The derivative exists at every real point, so these pointwise equalities yield the next function equality. Induction completes the proof.

*Reading note.* An equality only at $`t=0` cannot be differentiated this way. Retaining the entire function until the final step is what makes induction possible.
-/

def mgDiff (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n+1 => deriv (mgDiff f n)

theorem mgAll (m : Law Ω) (X : Ω → ℝ) (k : ℕ) :
    mgDiff (m.momentGen X) k = m.mgTerm X k := by
  induction k with
  | zero =>
    funext t
    simp [mgDiff, Law.momentGen, Law.mgTerm, Law.avg]
  | succ k ih =>
    rw [mgDiff, ih]
    exact funext fun t => (mgStep m X k t).deriv

/-!
### Theorem 15.4 — Read off a raw moment

For every nonnegative integer $`k` and any finite-law payoff $`X`, prove $`D^kM_X(0)=E[X^k]`.

*Proof.* The previous theorem identifies the entire derivative as the weighted exponential sum $`G_k`. Only now set $`t=0`. Each exponential equals one, so

$$`D^kM_X(0)=\sum_i w_i X(i)^k e^{0\cdot X(i)}=\sum_i w_i X(i)^k=E[X^k].`

The order $`k=0` recovers normalization. At order one this gives the mean, and at order two it gives the mean of the square.

*Reading note.* The second derivative returns a raw moment. To recover the average squared distance from the mean one must also use the first derivative.
-/

theorem mgRead (m : Law Ω) (X : Ω → ℝ) (k : ℕ) :
    mgDiff (m.momentGen X) k 0 = m.avg (fun i => X i ^ k) := by
  rw [mgAll]
  simp [Law.mgTerm, Law.avg]

/-!
### Corollary 15.5 — Recover the variance

Express the variance of a finite-law payoff $`X` using the first two derivatives of its moment generating function.

*Proof.* The computational variance formula separates the second moment and the square of the first moment. Each can now be read from the same curve at the same argument.

$$`V(X)=E[X^2]-E[X]^2=M_X''(0)-\bigl(M_X'(0)\bigr)^2.`

In the first term the derivative operation is performed twice before evaluation. In the second term we first evaluate a single derivative, then square that real number. The distinction accounts for the subtraction of the squared mean.

*Reading note.* For a centered payoff the slope at zero vanishes. In that case the second derivative at the origin gives the entire variance.
-/

theorem mgSpread (m : Law Ω) (X : Ω → ℝ) :
    m.variance X = deriv (deriv (m.momentGen X)) 0 -
      (deriv (m.momentGen X) 0)^2 := by
  change _ = mgDiff (m.momentGen X) 2 0 -
    (mgDiff (m.momentGen X) 1 0)^2
  rw [mgRead, mgRead, secondMoment]
  simp

/-!
### Example 15.6 — A fair game of signs

A fair coin pays $`+1` on heads and $`-1` on tails. Find the moment generating function for this payoff.

*Solution.* At a fixed argument $`t`, the payoff on heads contributes $`e^{t\cdot1}=e^t` and the payoff on tails contributes $`e^{t(-1)}=e^{-t}`. The two outcome probabilities are both $`1/2`. Weighting by these probabilities gives

$$`M_X(t)=\frac12 e^t+\frac12 e^{-t}=\frac{e^t+e^{-t}}2.`

Replacing $`t` by $`-t` exchanges the two terms. The curve has the same left-right symmetry as the payoff distribution.

*Reading note.* In the opening game the slope at zero reflects the cancellation between equal gains and losses. The bending of the curve records the variation that survives this cancellation.
-/

theorem mgSign (t : ℝ) :
    (coin (1/2) (by norm_num) (by norm_num)).momentGen
      (fun b => if b then 1 else -1) t =
    (Real.exp t + Real.exp (-t))/2 := by
  simp [Law.momentGen, Law.avg, coin]
  ring

/-!
### Exercise 15.7 — Change the unit and the origin

Let $`X` have a finite law. For real constants $`a,b` and real argument $`t`, find the transform of $`aX+b` in terms of $`M_X`.

*Hint.* Separate the part of the exponent that has no dependence on the outcome.

*Solution.* Expand the exponent as $`t(aX+b)=tb+(at)X`. Applying the addition law of the exponential gives $`e^{t(aX+b)}=e^{tb}e^{(at)X}` at each outcome.

The multiplier $`e^{tb}` is constant. By linearity it can be pulled through the expectation, leaving

$$`M_{aX+b}(t)=e^{tb}E[e^{(at)X}]=e^{tb}M_X(at).`

This derivation uses no division, so it includes the constant case $`a=0`.

*Reading note.* A shift of the random variable produces a multiplier outside the transform. A rescaling changes the argument inside it.
-/

theorem mgAffine (m : Law Ω) (X : Ω → ℝ) (a b t : ℝ) :
    m.momentGen (fun i => a*X i + b) t =
      Real.exp (t*b) * m.momentGen X (a*t) := by
  unfold Law.momentGen
  rw [← avgScale]
  congr 1
  funext i
  rw [← Real.exp_add]
  congr 1
  ring

/-!
### Exercise 15.8 — Collect the binomial powers

For a binomial count of $`n` trials with success probability $`p`, show $`M_X(t)=(pe^t+1-p)^n` for every real $`t`.

*Hint.* Put $`e^{tk}` into the same power as $`p^k`.

*Solution.* At count $`k` the weight of the exponential is $`B_{n,p}(k)e^{tk}`. Use $`e^{tk}=(e^t)^k` to combine the count-dependent factors into a single power.

$$`M_X(t)=\sum_{k=0}^n\binom nk (pe^t)^k(1-p)^{n-k}.`

This is the binomial theorem applied to $`pe^t` and $`1-p`. Their sum raised to the $`n`th power therefore gives the transform. For $`n=0` the product is empty and the answer is one.

*Reading note.* The algebra also works for arbitrary real $`p`, although the count model requires $`p` in the unit interval.
-/

theorem mgBinomial (p t : ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), binMass p n k * Real.exp (t*k) =
      (p * Real.exp t + (1-p))^n := by
  rw [add_pow]
  apply sum_congr rfl
  intro k _
  rw [binMass, mul_comm t, Real.exp_nat_mul, mul_pow]
  ring

/-!
### Workshop 15.9 — Sum an infinite transform

For a Poisson count with parameter $`r\ge0`, prove that the defining series of $`M_X(t)` converges for every real $`t` and compute its sum.

*Hint.* Combine $`r^k` with $`e^{tk}` before using the exponential series.

*Solution.* The $`k`th contribution is $`e^{-r}(re^t)^k/k!`. The parameter $`re^t` is a fixed real number at a chosen $`t`. The exponential series converges absolutely at this argument, so

$$`M_X(t)=e^{-r}\sum_{k=0}^\infty\frac{(re^t)^k}{k!}=e^{-r}e^{re^t}=e^{r(e^t-1)}.`

Lean proves convergence to the stated value by matching each summand with the convergent exponential series scaled by $`e^{-r}`.

*Reading note.* This calculation establishes the transform directly. The finite-sum differentiation proof would need additional justification before being applied to an infinite series.
-/

theorem mgPoisson (r t : ℝ) :
    HasSum (fun k : ℕ => poisMass r k * Real.exp (t*k))
      (Real.exp (r * (Real.exp t - 1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp
    (r * Real.exp t)).mul_left (Real.exp (-r))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add,
    show -r + r * Real.exp t = r * (Real.exp t - 1) by ring] at h
  apply h.congr_fun
  intro k
  rw [poisMass, mul_pow, mul_comm t, Real.exp_nat_mul]
  ring

/-!
## 16. Area and cumulative probability

A shuttle arrives at a time chosen uniformly between minute 2 and minute 8. What chance do you have of seeing it during a two-minute visit? The useful unit is probability per minute. Multiply by a length of time to get a probability.

On a support interval $`[a,b]` with $`a<b`, a density is a nonnegative integrable function $`f` of total area one. The model assigns $`\int_u^v f(t)\,dt` to a window $`(u,v]` inside the support. Endpoints carry zero mass. Extend the density by zero outside the support when computing probabilities over the whole line.

The cumulative distribution function, or CDF, is $`F(x)=P(X\le x)`. It equals zero before $`a`, equals $`A_f(a,x)=\int_a^x f(t)\,dt` inside the support, and equals one after $`b`. We use ordinary single-variable calculus. Lean uses oriented integrals, so reversing the endpoints changes the sign. Use ordered endpoints for probabilities.

*Scope.* Cumulative areas on finite intervals. Probability windows stay inside the support.
-/

/-!
### Lemma 16.1 — Recovering a window from two readings

Let $`f` be continuous on the real line. For real $`a,u,v` the accumulated area obeys

$$`A_f(a,v)-A_f(a,u)=\int_u^v f(t)\,dt.`

*Proof.* Place a cut at $`u` in the integral from $`a` to $`v`. Continuity gives integrability on both pieces, so additivity of oriented integrals gives

$$`A_f(a,v)=A_f(a,u)+A_f(u,v).`

Subtract the area up to $`u`. If the points are out of order, portions traversed in both directions cancel. This is why the analytic identity needs no order hypothesis.

*Reading note.* When $`a\le u\le v` lie in a density's support, the difference reads $`P(u<X\le v)=F(v)-F(u)`. A continuous formula for the density on the support can be extended continuously for the calculation alone.
-/

def areaFrom (f : ℝ → ℝ) (a x : ℝ) := ∫ t in a..x, f t

lemma area_window (f : ℝ → ℝ) (hf : Continuous f) (a u v : ℝ) :
    areaFrom f a v - areaFrom f a u = ∫ t in u..v, f t := by
  unfold areaFrom
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable a u) (hf.intervalIntegrable u v)
  linarith

/-!
### Theorem 16.2 — Why cumulative area cannot fall

Suppose $`f` is continuous on the line and nonnegative on $`[u,v]`, where $`u\le v`. Show that $`A_f(a,u)\le A_f(a,v)` for every starting point $`a`.

*Proof.* The comparison concerns the new strip of area, so it suffices to study $`A_f(a,v)-A_f(a,u)`. The window lemma identifies this difference with an integral over $`[u,v]`. Its integrand is nonnegative throughout that interval. Lower sums are therefore nonnegative, and their limit is nonnegative as well.

Translating the inequality on the difference back to one between the original areas gives the result. If $`u=v`, the strip has width zero. If $`f` vanishes throughout the strip, it has height zero. Either situation permits equality.

*Reading note.* A horizontal stretch of a CDF can span many input values. This is one reason ordinary inverse functions need care in probability.
-/

theorem area_order (f : ℝ → ℝ) (hf : Continuous f)
    (a u v : ℝ) (huv : u ≤ v)
    (hn : ∀ t ∈ Set.Icc u v, 0 ≤ f t) :
    areaFrom f a u ≤ areaFrom f a v := by
  apply sub_nonneg.mp
  rw [area_window f hf]
  exact intervalIntegral.integral_nonneg huv hn

/-!
### Theorem 16.3 — Density as a local slope

For a continuous $`f` and a fixed origin $`a`, the derivative of $`x\mapsto A_f(a,x)` at $`b` equals $`f(b)`.

*Proof.* For a nonzero increment $`h`, the window identity turns the difference quotient into an average,

$$`\frac{A_f(a,b+h)-A_f(a,b)}{h}=\frac1h\int_b^{b+h}f(t)\,dt.`

Given $`\varepsilon>0`, continuity makes $`|f(t)-f(b)|<\varepsilon` throughout a small neighborhood of $`b`. For sufficiently small $`|h|`, averaging over that short interval changes $`f(b)` by at most $`\varepsilon`. For negative $`h` the two signs cancel. The quotient tends to $`f(b)`, as the fundamental theorem of calculus asserts.

*Reading note.* For a bounded support, apply this calculation at interior points. A jump to zero in the density at an endpoint may leave a corner in the CDF.
-/

theorem area_slope (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) :
    HasDerivAt (areaFrom f a) (f b) b := by
  exact intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable a b)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

/-!
### Theorem 16.4 — What uniformity buys

A uniform law on $`[a,b]`, $`a<b`, assigns constant density $`1/(b-a)`. Prove that its area on the whole interval is one and that the constant extension has area $`(v-u)/(b-a)` from $`u` to $`v`. For a probability window take $`a\le u\le v\le b`.

*Proof.* The integral of a constant is that constant multiplied by the signed length of the interval. Integrating over the full support gives $`(b-a)/(b-a)`. The strict inequality $`a<b` makes the denominator positive, so the ratio equals one. The same constant over the smaller window gives the second formula.

For $`a\le u\le v\le b`, the window length lies between zero and the full length. The resulting ratio is thus a probability. The integral equality also holds for arbitrary endpoints because the integrand in the formula is the constant extension.

*Reading note.* Durations measured in seconds instead of minutes rescale both lengths by the same factor. Their ratio stays fixed.
-/

theorem uniform_areas (a b u v : ℝ) (hab : a < b) :
    (∫ _t in a..b, 1 / (b - a)) = 1 ∧
    (∫ _t in u..v, 1 / (b - a)) = (v - u) / (b - a) := by
  have hn := (sub_pos.mpr hab).ne'
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  constructor
  · field_simp
  · ring

/-!
### Example 16.5 — A short visit to the stop

A shuttle arrives uniformly between minutes 2 and 8. Compute the probability that the arrival falls between minutes 3 and 5.

*Solution.* The support has length $`8-2=6` minutes. All minutes have the same density, so its value is $`1/6` per minute. The observation window fits entirely in the support. The area formula gives

$$`\int_3^5\frac{1}{8-2}\,dt=\frac{5-3}{8-2}=\frac13.`

The window includes one third of the available time. It makes no difference whether a sighting at exactly minute 3 counts, since a single instant has zero area under a bounded density.

*Reading note.* The length calculation concerns the arrival instant. Seeing a shuttle that was already waiting at the stop would require an additional assumption about how long it remains there.
-/

theorem shuttle_window :
    (∫ _t in (3 : ℝ)..5, 1 / ((8 : ℝ) - 2)) = 1 / 3 := by
  rw [(uniform_areas 2 8 3 5 (by norm_num)).2]
  norm_num

/-!
### Exercise 16.6 — A density taller than one

A uniform timer runs for at most a quarter of a second, starting at zero. Calculate its constant density and verify that the mass of its first tenth of a second is $`2/5`.

*Hint.* A rectangle of width $`1/4` must still have area one.

*Solution.* Write $`c` for the height in inverse seconds. The equation $`c/4=1` fixes $`c=4`. This positive height gives a valid density on the support. The tenth of a second lies within the first quarter, so we can use the same height over that shorter interval.

$$`\int_0^{1/10}4\,dt=4\cdot\frac1{10}=\frac25.`

A large height simply indicates that probability is concentrated within a short time. Even with this height, integrating over the longest allowed interval gives exactly one.

*Reading note.* The numerical height depends on the unit of time. The probability of the physical event is independent of that choice.
-/

theorem short_timer :
    1 / ((1 : ℝ) / 4) = 4 ∧
    (∫ _t in (0 : ℝ)..(1 / 10), (4 : ℝ)) = 2 / 5 := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-!
### Exercise 16.7 — Designing a window of prescribed mass

For $`a<b` and $`0\le p\le1`, set $`q=a+p(b-a)`. Prove that $`q` lies in $`[a,b]` and that the uniform area up to $`q` is $`p`.

*Hint.* Compare $`p(b-a)` with both zero and $`b-a` before dividing.

*Solution.* Multiplying $`0\le p\le1` by the positive width $`b-a` gives $`0\le p(b-a)\le b-a`. Adding $`a` shows the target endpoint is inside the support, including the extreme choices $`p=0` and $`p=1`.

The interval from $`a` to $`q` has length $`p(b-a)`. Divide this by the full width, cancel the nonzero factor $`b-a`, and the result is $`p`.

*Reading note.* This reverses an ordinary probability calculation. Given a desired fraction of arrivals, you can now set a deadline that captures that fraction.
-/

theorem uniform_cut (a b p : ℝ) (hab : a < b)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    a + p * (b - a) ∈ Set.Icc a b ∧
    (∫ _t in a..(a + p * (b - a)), 1 / (b - a)) = p := by
  have h := sub_pos.mpr hab
  constructor
  · exact ⟨le_add_of_nonneg_right (mul_nonneg hp h.le),
      by nlinarith⟩
  · rw [(uniform_areas a b a _ hab).2, add_sub_cancel_left]
    exact mul_div_cancel_right₀ p h.ne'

/-!
### Workshop 16.8 — The shuttle is late

Return to the shuttle on $`[2,8]`. At minute 4 you learn it has yet to arrive. Find the conditional probability of an arrival by minute 5, writing both probabilities as integrals.

*Hint.* The denominator is the area still possible at minute 4. Intersect the target event with that information for the numerator.

*Solution.* Let $`T` be the arrival time. The information is $`T>4`, with probability $`(8-4)/6=2/3>0`. The part of $`T\le5` consistent with the information is $`4<T\le5`, with probability $`(5-4)/6=1/6`.

$$`P(T\le5\mid T>4)=\frac{\int_4^5(1/6)\,dt}{\int_4^8(1/6)\,dt}=\frac14.`

In effect, the new sample space consists of four minutes of equal density. Exactly one of these minutes counts as a success.

*Reading note.* Forgetting the intersection would put already excluded arrivals back into the numerator. The updated support is a useful check on any conditional calculation.
-/

theorem shuttle_update :
    0 < (∫ _t in (4 : ℝ)..8, (1 : ℝ) / 6) ∧
    (∫ _t in (4 : ℝ)..5, (1 : ℝ) / 6) /
      (∫ _t in (4 : ℝ)..8, (1 : ℝ) / 6) = 1 / 4 := by
  norm_num [intervalIntegral.integral_const, smul_eq_mul]

/-!
## 17. Moments of a rising density

Suppose later completion times are more likely than earlier ones. Measure time as a fraction of a shift and let the density grow linearly from zero. The resulting triangle makes it possible to compare a typical completion time with the midpoint of the shift.

We study the density $`f(x)=2x` for $`0\le x\le1`, zero elsewhere. For an integrable payoff $`g` we use the weighted average $`E[g(X)]=\int_0^1 g(x)f(x)\,dx`. The $`n`th raw moment $`m_n` is this average with $`g(x)=x^n`, where $`n` is a nonnegative integer. The mean is $`\mu=m_1`.

The mean squared error of a constant prediction $`c` is $`E[(X-c)^2]`. At $`c=\mu` it is called the variance. To evaluate the error we will expand the quadratic, use linearity of the integral and then minimize a polynomial. All integrands involved are continuous on the closed interval, so their integrals exist.

*Scope.* The rising triangular law on $`[0,1]`. Raw moments include order zero.
-/

/-!
### Lemma 17.1 — Fixing the slope

Show that the area of $`x\mapsto kx` on $`[0,1]` is one exactly when $`k=2`. Verify that the resulting function is nonnegative on its support.

*Proof.* Pull the slope $`k` out of the integral. The remaining area is the area of a right triangle of base and height one, or the difference of the antiderivative $`x^2/2` at the endpoints. Hence

$$`\int_0^1 kx\,dx=k\left(\frac{1^2}2-\frac{0^2}2\right)=\frac k2.`

Setting this equal to one forces $`k=2`, and substituting that value indeed gives area one. For every $`x` in the support, $`x\ge0`, so $`2x\ge0` as required.

*Reading note.* Both checks matter. An integral of one by itself would allow cancellation between positive and negative pieces.
-/

lemma rising_slope (k : ℝ) :
    ((∫ x in (0 : ℝ)..1, k * x) = 1 ↔ k = 2) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 2 * x) := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  constructor
  · norm_num
    constructor <;> intro h <;> linarith
  · intro x hx
    exact mul_nonneg (by norm_num) hx.1

/-!
### Theorem 17.2 — The area grows quadratically

Evaluate the signed area of $`2x` from $`u` to $`v`. Deduce the cumulative area from zero to $`v`.

*Proof.* Start with the antiderivative of $`x`, which is $`x^2/2`. Doubling it gives an antiderivative of $`2x`, so evaluating at the upper and lower boundaries gives

$$`\int_u^v 2x\,dx=2\frac{v^2-u^2}{2}=v^2-u^2.`

Substituting $`u=0` yields $`v^2`. Both integral identities hold for real endpoints. Inside the support of the rising density, $`0\le v\le1`, the cumulative area gives the CDF $`F(v)=v^2`.

*Reading note.* Squaring a number between zero and one reduces it. The model puts less mass below an interior cutoff than a uniform distribution on the same interval.
-/

theorem rising_area (u v : ℝ) :
    (∫ x in u..v, 2 * x) = v ^ 2 - u ^ 2 ∧
    (∫ x in (0 : ℝ)..v, 2 * x) = v ^ 2 := by
  constructor <;>
    rw [intervalIntegral.integral_const_mul, integral_id] <;> ring

/-!
### Theorem 17.3 — One formula for every raw moment

For every integer $`n\ge0`, prove that the rising density has raw moment $`m_n=2/(n+2)`.

*Proof.* Multiply the payoff $`x^n` by its density weight $`2x` before integrating. The extra factor of $`x` increases the exponent by one. Another increase comes from taking an antiderivative,

$$`m_n=\int_0^1 2x^{n+1}\,dx=\left[\frac{2x^{n+2}}{n+2}\right]_0^1.`

Since $`n+2>0`, the denominator is nonzero and the lower endpoint contributes zero. The upper endpoint contributes $`2/(n+2)`. At order zero the answer is one, in agreement with total probability.

*Reading note.* In Lean, the exponent is a natural number. Its appearance as a denominator requires conversion to a real number. Keeping the two roles distinct prevents accidental integer division.
-/

def risingMoment (n : ℕ) :=
  ∫ x in (0 : ℝ)..1, x ^ n * (2 * x)

theorem rising_moment (n : ℕ) :
    risingMoment n = 2 / ((n : ℝ) + 2) := by
  unfold risingMoment
  have he : ∀ x : ℝ, x ^ n * (2 * x) = 2 * x ^ (n + 1) := by
    intro x
    rw [pow_succ]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
    Nat.cast_add, Nat.cast_one]
  ring

/-!
### Example 17.4 — Two summaries of the shift

Compute the mean and second moment of the completion time as fractions of a shift and its square, respectively.

*Solution.* The mean is the order-one moment, so insert $`n=1` into the general formula. The expected square is the order-two moment, so use $`n=2` separately.

$$`E[X]=\frac{2}{1+2}=\frac23,\qquad E[X^2]=\frac{2}{2+2}=\frac12.`

The mean lies to the right of the midpoint, which agrees with a density that increases toward the end of the shift. The second moment is smaller than the first because $`x^2\le x` throughout the support.

*Reading note.* The square of the mean would be $`4/9`. Its gap from the second moment measures the variation lost when replacing all observations by their mean.
-/

theorem rising_summaries :
    risingMoment 1 = 2 / 3 ∧ risingMoment 2 = 1 / 2 := by
  norm_num [rising_moment]

/-!
### Exercise 17.5 — When does completion occur?

Given that completion occurs in the second half of a shift, find the probability that it occurs in the final quarter.

*Hint.* The final quarter is contained in the second half. Use their areas as numerator and denominator.

*Solution.* The cumulative function on the support is $`F(x)=x^2`. Measure each interval by subtracting the cumulative area at its left boundary from one. The second half has probability $`1-1/4=3/4`, so conditioning is valid. The final quarter has probability $`1-9/16=7/16`.

$$`P(X>3/4\mid X>1/2)=\frac{7/16}{3/4}=\frac7{12}.`

The last quarter occupies half the available time, yet it receives more than half the remaining probability. The density puts more weight near the end.

*Reading note.* The weights after conditioning are proportional to the original heights. Discarding the first half leaves an increasing density.
-/

theorem rising_late :
    0 < (∫ x in (1 / 2 : ℝ)..1, 2 * x) ∧
    (∫ x in (3 / 4 : ℝ)..1, 2 * x) /
      (∫ x in (1 / 2 : ℝ)..1, 2 * x) = 7 / 12 := by
  rw [(rising_area _ _).1, (rising_area _ _).1]
  norm_num

/-!
### Lemma 17.6 — Expanding the prediction error

For a real prediction $`c`, show that the weighted mean squared error $`R(c)=\int_0^1(x-c)^2\,2x\,dx` equals $`m_2-2c\,m_1+c^2m_0`.

*Proof.* Expand $`(x-c)^2=x^2-2cx+c^2`. Multiplying by the same weight $`2x` in every term gives a sum of three weighted monomials. Each is continuous on the unit interval, so linearity permits splitting the integral.

$$`R(c)=\int_0^1 x^2(2x)\,dx-2c\int_0^1 x(2x)\,dx+c^2\int_0^1 2x\,dx.`

Move each coefficient outside its integral. The remaining powers are precisely $`2,1,0`, in that order. The final constant term carries the full probability weight.

*Reading note.* The code groups the subtraction first. Each application of linearity needs the corresponding integrability facts.
-/

def risingRisk (c : ℝ) := ∫ x in (0 : ℝ)..1, (x - c)^2 * (2 * x)

lemma rising_risk_expand (c : ℝ) :
    risingRisk c = risingMoment 2 - 2*c*risingMoment 1 +
      c^2*risingMoment 0 := by
  unfold risingRisk risingMoment
  have hc : ∀ f : ℝ → ℝ, Continuous f →
      IntervalIntegrable f volume 0 1 :=
    fun _ h => h.intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hc _ (by fun_prop))
      (hc _ (by fun_prop)),
    ← intervalIntegral.integral_add (hc _ (by fun_prop))
      (hc _ (by fun_prop))]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp
  ring

/-!
### Exercise 17.7 — Separating variance and bias

Prove that $`R(c)=1/18+(c-2/3)^2` for every real $`c`, and compute the variance of the completion time.

*Hint.* Substitute the three raw moments into the previous expansion. Complete the square.

*Solution.* The raw moments of orders zero, one and two are $`1`, $`2/3` and $`1/2`. Substitute them to obtain $`R(c)=1/2-4c/3+c^2`. The linear term tells us to center the square at $`2/3`.

$$`R(c)=\left(c^2-\frac43c+\frac49\right)+\left(\frac12-\frac49\right).`

The first parenthesis equals $`(c-2/3)^2` and the second equals $`1/18`. At the mean $`c=2/3` the square disappears. By definition the remaining error, $`1/18`, is the variance.

*Reading note.* The constant term measures variation inherent in the model. The added square measures the cost of shifting the forecast away from the mean.
-/

theorem rising_variance (c : ℝ) :
    risingRisk c = 1 / 18 + (c - 2 / 3)^2 ∧
    risingRisk (2 / 3) = 1 / 18 := by
  simp only [rising_risk_expand, rising_moment]
  norm_num
  ring

/-!
### Workshop 17.8 — Choosing a single forecast

A scheduler must announce one completion time before any observations. Under squared loss, prove that the mean $`2/3` minimizes the expected loss over all real predictions and that no other prediction ties it.

*Hint.* Compare any candidate directly with $`2/3` by subtracting their risks.

*Solution.* For any proposed time $`c`, the excess expected loss above the mean forecast is the square $`(c-2/3)^2`. A real square is nonnegative. It follows that $`R(2/3)\le R(c)` across the entire real line.

To understand ties, set the difference equal to zero. A real square vanishes precisely when its base vanishes. Hence a tie requires $`c-2/3=0`, or $`c=2/3`. Conversely that choice certainly ties itself.

*Reading note.* The optimal forecast depends on the loss criterion. Here the algebra behind the square is exactly what selects the mean. The physical restriction to a time within the shift leaves the optimum feasible.
-/

theorem rising_best (c : ℝ) :
    risingRisk (2 / 3) ≤ risingRisk c ∧
    (risingRisk c = risingRisk (2 / 3) ↔ c = 2 / 3) := by
  obtain ⟨h, hm⟩ := rising_variance c
  rw [hm, h]
  constructor
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [add_eq_left, sq_eq_zero_iff, sub_eq_zero]

/-!
## 18. Waiting for the first arrival

A request has been sitting in a queue for ten seconds. Does that make a reply in the next second more likely? The answer depends on the waiting-time law. We will build a model in which the elapsed time tells us nothing about the remaining wait.

For a rate $`r>0` per unit of time, define the exponential density by $`f_r(x)=r e^{-rx}` for $`x>0` and zero otherwise. The survival function $`S_r(t)=P(T>t)` records the remaining area $`\int_t^\infty f_r(x)\,dx` for $`t\ge0`. The CDF at these times is $`1-S_r(t)`. A median is a point where this continuous CDF equals $`1/2`.

In Lean the symbol for an open upper ray is $`\mathrm{Ioi}`. Integration over such a ray includes no artificial upper cutoff. We use a formula for the positive-time branch of the density inside these integrals. Whenever a formula is used as a waiting probability, the threshold is nonnegative.

*Scope.* Rates are positive. Density and survival formulas concern positive-time waits.
-/

/-!
### Theorem 18.1 — The remaining area

For $`r>0` compute the integral of $`r e^{-rx}` from $`t` to infinity. For $`t\ge0` this gives $`S_r(t)`.

*Proof.* Differentiate $`-e^{-rx}` with respect to $`x`. The two negative signs cancel and the chain rule supplies the factor $`r`, so the derivative is the desired density formula. Up to any finite $`B>t` the area is

$$`\int_t^B r e^{-rx}\,dx=e^{-rt}-e^{-rB}.`

Because $`r` is strictly positive, the exponent $`-rB` tends to minus infinity as $`B` grows. The second term therefore tends to zero, leaving $`e^{-rt}`. The integral calculation itself works for any finite real $`t`.

*Reading note.* A zero rate would destroy the limiting argument. A negative threshold would extend the integrand past its intended support.
-/

def waitHeight (r x : ℝ) := r * Real.exp (-r * x)

def waitTail (r t : ℝ) := ∫ x in Set.Ioi t, waitHeight r x

theorem wait_tail (r t : ℝ) (hr : 0 < r) :
    waitTail r t = Real.exp (-r * t) := by
  unfold waitTail waitHeight
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hr)]
  field_simp

/-!
### Corollary 18.2 — Checking the exponential law

For a positive rate, prove that the density formula is positive throughout the positive ray and has total mass one there.

*Proof.* Every exponential of a real number is strictly positive. Its product with the positive rate remains positive at every time on the ray. To find the total mass it suffices to set the threshold equal to zero in the tail formula.

$$`\int_0^\infty r e^{-rx}\,dx=e^{-r\cdot0}=e^0=1.`

These two facts validate the probability model. The value given to the density at the single endpoint zero has no effect on any area.

*Reading note.* Changing the rate simultaneously changes the vertical multiplier and the speed of decay. The cancellation in the total integral explains why both changes are necessary.
-/

theorem wait_law (r : ℝ) (hr : 0 < r) :
    (∀ x ∈ Set.Ioi (0 : ℝ), 0 < waitHeight r x) ∧
    waitTail r 0 = 1 := by
  constructor
  · intro x _
    exact mul_pos hr (Real.exp_pos _)
  · rw [wait_tail r 0 hr, mul_zero, Real.exp_zero]

/-!
### Theorem 18.3 — Elapsed time leaves the same law

Show that $`S_r(s)>0` and $`S_r(s+t)/S_r(s)=S_r(t)` for $`r>0` and $`s,t\ge0`. The integral identity extends to the positive-branch formula at arbitrary real lower limits.

*Proof.* For the waiting-time interpretation, $`T>s+t` implies $`T>s`. Hence the conditional chance of waiting at least another $`t` units, in the strict sense $`T>s+t`, is the indicated ratio. Its denominator is a positive exponential. The exponent in the numerator splits into two parts,

$$`\frac{e^{-r(s+t)}}{e^{-rs}}=\frac{e^{-rs}e^{-rt}}{e^{-rs}}=e^{-rt}.`

This equals the original chance of waiting longer than $`t` starting from time zero. Only the exact integral formula and the exponential addition law enter the algebra.

*Reading note.* A model for components that wear out may fail this identity. Checking whether elapsed time changes the residual distribution is a way to challenge the exponential assumption.
-/

theorem wait_memoryless (r s t : ℝ) (hr : 0 < r) :
    0 < waitTail r s ∧ waitTail r (s + t) / waitTail r s =
      waitTail r t := by
  simp only [wait_tail r _ hr, mul_add, Real.exp_add]
  exact ⟨Real.exp_pos _, mul_div_cancel_left₀ _ (Real.exp_ne_zero _)⟩

/-!
### Example 18.4 — A deadline met half the time

Find a nonnegative median for an exponential waiting time with positive rate $`r`.

*Solution.* A median $`m` must satisfy $`1-S_r(m)=1/2`, equivalently $`e^{-rm}=1/2`. Taking natural logarithms suggests $`m=(\log 2)/r`. This time is positive because $`2>1` and the rate is positive.

$$`S_r\left(\frac{\log 2}{r}\right)=e^{-\log 2}=\frac1{e^{\log 2}}=\frac12.`

The last equality uses positivity of $`2` to invert the logarithm. Since the survival probability is half, its complement is also half, which verifies the proposed deadline.

*Reading note.* The units work out directly. A dimensionless logarithm divided by a rate has the units of time.
-/

theorem wait_median (r : ℝ) (hr : 0 < r) :
    0 < Real.log 2 / r ∧ waitTail r (Real.log 2 / r) = 1 / 2 := by
  constructor
  · exact div_pos (Real.log_pos (by norm_num)) hr
  · rw [wait_tail r _ hr, neg_mul, mul_div_cancel₀ _ hr.ne',
      Real.exp_neg, Real.exp_log (by norm_num)]
    exact (one_div _).symm

/-!
### Lemma 18.5 — Why factorials appear in waiting times

For a unit-rate exponential wait and a nonnegative integer $`n`, prove that the raw moment $`\int_0^\infty e^{-x}x^n\,dx` equals $`n!`.

*Proof.* Call the integral $`I_n`. At $`n=0`, the exponential tail formula gives $`I_0=1`. For $`n\ge1` integrate by parts on $`[0,B]`, differentiating $`x^n` and integrating $`e^{-x}`. The lower boundary term vanishes and the upper one is $`-B^n e^{-B}`. It tends to zero since $`e^B\ge B^{n+1}/(n+1)!` for $`B>0` by the exponential series.

Passing to the limit yields $`I_n=nI_{n-1}`. Starting from one, this recurrence gives $`I_n=n!` and also proves convergence by induction.

*Reading note.* Lean uses the same integral under its usual name, $`\Gamma(n+1)`. The library's factorial identity supplies the recurrence calculation.
-/

lemma unit_wait_moment (n : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ n) =
      (n.factorial : ℝ) := by
  rw [← Real.Gamma_nat_eq_factorial,
    Real.Gamma_eq_integral (by positivity), add_sub_cancel_right]
  simp only [Real.rpow_natCast]

/-!
### Exercise 18.6 — Rate versus mean duration

Evaluate the mean $`\int_0^\infty x f_r(x)\,dx` for any positive rate $`r`.

*Hint.* Replace $`rx` by a new coordinate $`u`. Track the factor from $`dx`.

*Solution.* Put $`u=rx`. Since $`r>0`, the positive ray maps onto itself in the same order. The original integrand $`x r e^{-rx}` becomes $`u e^{-u}`, while the length element $`dx` becomes $`du/r`. Thus

$$`\int_0^\infty x r e^{-rx}\,dx=\frac1r\int_0^\infty e^{-u}u\,du=\frac{1!}{r}=\frac1r.`

The unit-rate moment lemma establishes the convergence and value of the remaining integral. The inverse dependence on rate shows how to select a rate from a target average waiting time.

*Reading note.* A rate of two per hour corresponds to a mean wait of half an hour. Confusing the two parameters reverses the effect of speeding up the service.
-/

theorem wait_mean (r : ℝ) (hr : 0 < r) :
    (∫ x in Set.Ioi (0 : ℝ), x * waitHeight r x) = 1 / r := by
  have h := integral_comp_mul_left_Ioi
    (fun u : ℝ => Real.exp (-u) * u ^ 1) 0 hr
  rw [mul_zero, unit_wait_moment] at h
  have he : ∀ x : ℝ, x * waitHeight r x =
      Real.exp (-(r*x)) * (r*x)^1 := by
    intro x
    unfold waitHeight
    rw [neg_mul]
    ring
  simp_rw [he]
  simpa [smul_eq_mul, one_div] using h

/-!
### Exercise 18.7 — The moment generating function

For real $`z<r` and $`r>0`, evaluate and prove positivity of $`M(z)=E[e^{zT}]` for an exponential wait of rate $`r`.

*Hint.* Combine both exponentials first. Which sign on the combined exponent guarantees convergence?

*Solution.* Insert the density and use the addition law for exponents. The integrand simplifies to $`r e^{(z-r)x}`. The hypothesis $`z<r` guarantees a negative coefficient of $`x`, so this is integrable over the positive ray. Integrating gives

$$`M(z)=r\left[\frac{e^{(z-r)x}}{z-r}\right]_0^\infty=-\frac r{z-r}=\frac r{r-z}.`

The quotient is positive since $`r>0` and $`r-z>0`. At $`z=0` the expression reduces to one, as required for the average of the constant payoff $`e^0`.

*Reading note.* The restriction on $`z` is essential. Right at $`z=r` the two exponentials cancel and leave a positive constant over an infinite interval.
-/

theorem wait_mgf (r z : ℝ) (hr : 0 < r) (hz : z < r) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (z*x) * waitHeight r x) =
      r / (r - z) ∧ 0 < r / (r - z) := by
  have he : ∀ x : ℝ, Real.exp (z*x) * waitHeight r x =
      r * Real.exp ((z-r)*x) := by
    intro x
    unfold waitHeight
    rw [sub_eq_add_neg, add_mul, Real.exp_add]
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_exp_mul_Ioi (sub_neg.mpr hz),
    mul_zero, Real.exp_zero, ← neg_sub r z, neg_div_neg_eq]
  exact ⟨by ring, div_pos hr (sub_pos.mpr hz)⟩

/-!
### Workshop 18.8 — First response from two servers

Two servers have positive exponential rates $`r,q`. At a fixed time $`t\ge0`, suppose the individual survival probabilities are $`S_r(t),S_q(t)` and the two survival events are independent. Prove that the first response has survival probability $`S_{r+q}(t)`.

*Hint.* Write the event that the smaller of two response times exceeds the threshold as an intersection.

*Solution.* Let $`X` and $`Y` be the response times. A first response later than $`t` means that both times exceed $`t`. By the stated independence, the probability of this intersection is the product of the marginal tails.

$$`P(\min(X,Y)>t)=e^{-rt}e^{-qt}=e^{-(r+q)t}.`

Since $`r+q>0`, the last exponential is the survival function at the combined rate. Repeating this argument for every nonnegative $`t` identifies the law when independence holds at every threshold.

*Reading note.* The code accepts an event evaluator $`P`. It needs only the two marginal readings and their factorization at the chosen threshold.
-/

theorem wait_race {Ω : Type*} (P : Set Ω → ℝ) (X Y : Ω → ℝ)
    (r q t : ℝ) (hr : 0 < r) (hq : 0 < q)
    (hx : P {w | t < X w} = waitTail r t)
    (hy : P {w | t < Y w} = waitTail q t)
    (hi : P ({w | t < X w} ∩ {w | t < Y w}) =
      P {w | t < X w} * P {w | t < Y w}) :
    P {w | t < min (X w) (Y w)} = waitTail (r+q) t := by
  have he : {w | t < min (X w) (Y w)} =
      {w | t < X w} ∩ {w | t < Y w} := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, lt_min_iff]
  rw [he, hi, hx, hy, wait_tail r t hr, wait_tail q t hq,
    wait_tail (r+q) t (add_pos hr hq), ← Real.exp_add]
  congr 1
  ring

/-!
## 19. Quantiles and extremes

Can a single uniform draw do the job of two? To sample the later of two independent uniform times we can either take a maximum or apply a square root to one draw. The outputs need only agree in distribution. They can differ on every run of a simulation.

Write $`P` for the rule that assigns probabilities to the events being considered. For a real random variable $`X` on an outcome space $`\Omega`, write $`F_X(t)=P(\{\omega:X(\omega)\le t\})`. A unit uniform variable takes values in $`[0,1]` and has $`F_U(t)=t` there. Two variables with identical CDFs have the same distribution in the sense used here.

For a strictly increasing CDF on its support, a quantile $`Q(p)` is the point where $`F(Q(p))=p`, when it exists. We restrict inverses to their stated intervals. An order statistic is an observation in a sorted sample. Its smallest and largest members are the minimum and maximum.

*Scope.* CDF calculations use only the event probabilities stated in each result.
-/

/-!
### Theorem 19.1 — Moving a threshold through a function

Let $`X` take values in an interval $`I`. If $`g` is strictly increasing on $`I` and $`t\in I`, then $`F_{g(X)}(g(t))=F_X(t)`. The same identity holds for any set $`I` on which the strict increase holds.

*Proof.* Fix one outcome $`\omega` and write $`x=X(\omega)`. Both $`x` and $`t` belong to $`I`. If $`x\le t`, either $`x=t` and the function values coincide, or $`x<t` and strict increase gives $`g(x)<g(t)`.

Conversely, $`g(x)\le g(t)` rules out $`x>t`, since strict increase would give the reverse strict inequality. Thus the events agree at every outcome. Applying the same probability rule to equal events gives equal CDF readings.

*Reading note.* Strict increase is what excludes a plateau that could lump observations above $`t` into the transformed event. No differentiability or density is needed.
-/

def reading {Ω : Type*} (P : Set Ω → ℝ) (X : Ω → ℝ) (t : ℝ) :=
  P {w | X w ≤ t}

theorem reading_increasing {Ω : Type*} (P : Set Ω → ℝ)
    (X : Ω → ℝ) (I : Set ℝ) (hX : ∀ w, X w ∈ I)
    (g : ℝ → ℝ) (hg : StrictMonoOn g I) (t : ℝ) (ht : t ∈ I) :
    reading P (fun w => g (X w)) (g t) = reading P X t := by
  unfold reading
  congr 1
  ext w
  exact hg.le_iff_le (hX w) ht

/-!
### Lemma 19.2 — Reversing the quadratic CDF

On the unit interval the quadratic CDF $`F(x)=x^2` has inverse $`Q(p)=\sqrt p`. Verify both inverse identities and that $`Q` stays inside the interval.

*Proof.* Start with $`p\in[0,1]`. The nonnegative square root is at least zero, and monotonicity of the square root gives $`\sqrt p\le\sqrt1=1`. The defining equation of the square root then gives $`F(Q(p))=(\sqrt p)^2=p`.

For the other direction, take $`x\in[0,1]`. The nonnegative square root of $`x^2` is $`|x|`, which is $`x` on this support. Consequently $`Q(F(x))=x`. Both calculations include the endpoints.

*Reading note.* Restricting the domain is crucial. On the whole line, $`x^2` cannot distinguish values of opposite sign. Its positive inverse would lose that information.
-/

lemma quadratic_inverse (p x : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt p ∈ Set.Icc (0 : ℝ) 1 ∧
    Real.sqrt p ^ 2 = p ∧ Real.sqrt (x ^ 2) = x := by
  refine ⟨⟨Real.sqrt_nonneg _, ?_⟩,
    Real.sq_sqrt hp.1, Real.sqrt_sq hx.1⟩
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hp.2

/-!
### Theorem 19.3 — Sampling the rising law

Suppose $`F_U(u)=u` throughout $`[0,1]`. Show that the transformed variable $`Y=\sqrt{U}` has $`F_Y(t)=t^2` throughout the same interval.

*Proof.* Fix $`0\le t\le1`. Because $`t` is nonnegative, the square root comparison $`\sqrt{U}\le t` is equivalent to $`U\le t^2` for nonnegative inputs. Lean's real square root assigns zero to negative inputs, so the comparison also holds with its total convention.

The threshold $`t^2` lies between zero and one. The uniform CDF rule can therefore be used at that point.

$$`F_Y(t)=P(U\le t^2)=t^2.`

This is exactly the CDF of the rising density on its support. The usual simulation starts with a draw in $`[0,1]`.

*Reading note.* The map $`u\mapsto\sqrt u` stretches the lower part of the interval. More output values land near one, where the target density is highest.
-/

theorem reading_root {Ω : Type*} (P : Set Ω → ℝ) (U : Ω → ℝ)
    (hu : ∀ u ∈ Set.Icc (0 : ℝ) 1, reading P U u = u)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    reading P (fun w => Real.sqrt (U w)) t = t^2 := by
  have ht2 : t^2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, by simpa using pow_le_pow_left₀ ht.1 ht.2 2⟩
  rw [← hu (t^2) ht2]
  unfold reading
  congr 1
  ext w
  exact Real.sqrt_le_left ht.1

/-!
### Theorem 19.4 — The last of two observations

Fix a real threshold $`t`. If the events $`X\le t` and $`Y\le t` are independent, prove that the CDF of $`\max(X,Y)` at $`t` equals $`F_X(t)F_Y(t)`.

*Proof.* For the later observation to occur by time $`t`, each of the two observations must occur by that time. Conversely, if both occur by $`t`, their maximum does too. Therefore

$$`\{\max(X,Y)\le t\}=\{X\le t\}\cap\{Y\le t\}.`

Apply the probability rule to this equality. The stated independence converts the intersection probability to the product of the two individual probabilities. By the definition of the CDF, those factors are $`F_X(t)` and $`F_Y(t)`.

*Reading note.* This calculation requires independence of just the two events at the given threshold. Full independence of the variables gives this factorization simultaneously for every threshold.
-/

theorem reading_max {Ω : Type*} (P : Set Ω → ℝ)
    (X Y : Ω → ℝ) (t : ℝ)
    (hi : P ({w | X w ≤ t} ∩ {w | Y w ≤ t}) =
      reading P X t * reading P Y t) :
    reading P (fun w => max (X w) (Y w)) t =
      reading P X t * reading P Y t := by
  rw [← hi]
  unfold reading
  congr 1
  ext w
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, max_le_iff]

/-!
### Example 19.5 — Two ways to generate the same CDF

Take two unit uniform draws $`U,V` with factorization of their lower events at a threshold $`t\in[0,1]`. Compare the CDFs of $`\max(U,V)` and $`\sqrt U` at $`t`.

*Solution.* Apply the maximum formula. The two marginal CDFs both read $`t`, so the maximum has probability $`t\cdot t=t^2` of falling below or at the given threshold. On the other hand, the square-root sampling theorem gives the same reading $`t^2` from the first draw alone.

No independence between the two outputs is needed to compare their CDFs. They even share the draw $`U`. When the factorization holds at every threshold in the interval, their CDFs agree there, and both are supported in $`[0,1]` for unit uniform draws.

*Reading note.* If your simulation needs the original observations as well as their maximum, retaining the actual pair matters. Equal marginal CDFs give no guarantee of identical joint behavior.
-/

theorem reading_two_methods {Ω : Type*} (P : Set Ω → ℝ)
    (U V : Ω → ℝ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hu : ∀ u ∈ Set.Icc (0 : ℝ) 1, reading P U u = u)
    (hv : reading P V t = t)
    (hi : P ({w | U w ≤ t} ∩ {w | V w ≤ t}) =
      reading P U t * reading P V t) :
    reading P (fun w => max (U w) (V w)) t =
      reading P (fun w => Real.sqrt (U w)) t := by
  rw [reading_max P U V t hi, reading_root P U hu t ht,
    hu t ht, hv, sq]

/-!
### Exercise 19.6 — Uniformizing a sample

Suppose $`0\le X(\omega)\le1` for every outcome and $`F_X(t)=t^2` on $`[0,1]`. Prove $`F_{X^2}(u)=u` there.

*Hint.* Reverse the threshold comparison using the positive square root. Check which interval contains that root.

*Solution.* Fix $`u\in[0,1]`. The inverse calculation gives $`\sqrt u\in[0,1]` and $`(\sqrt u)^2=u`. Since $`X` is nonnegative, $`X^2\le u` is equivalent to $`X\le\sqrt u`. We can therefore evaluate the transformed CDF through the original one,

$$`F_{X^2}(u)=F_X(\sqrt u)=(\sqrt u)^2=u.`

This recovers the unit uniform CDF. The method is a concrete instance of applying a distribution's own continuous CDF to a sample from that distribution.

*Reading note.* The support condition supplies the correct branch. Allowing negative observations would require checking a lower bound as well as the upper bound.
-/

theorem reading_square {Ω : Type*} (P : Set Ω → ℝ) (X : Ω → ℝ)
    (hx : ∀ w, X w ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, reading P X t = t^2)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    reading P (fun w => X w ^ 2) u = u := by
  obtain ⟨hr, hs, _⟩ := quadratic_inverse u u hu hu
  have he : {w | X w ^ 2 ≤ u} = {w | X w ≤ Real.sqrt u} := by
    ext w
    change X w ^ 2 ≤ u ↔ X w ≤ Real.sqrt u
    rw [← Real.sqrt_le_sqrt_iff hu.1, Real.sqrt_sq (hx w).1]
  unfold reading at *
  rw [he, hf _ hr, hs]

/-!
### Exercise 19.7 — A minimum by inclusion and exclusion

At a threshold $`t`, set $`A=\{X\le t\}` and $`B=\{Y\le t\}`. Suppose $`P(A)=P(B)=t`, the events are independent, and the probability rule satisfies inclusion and exclusion on this pair. Find $`F_{\min(X,Y)}(t)`.

*Hint.* A small minimum requires at least one small observation. Convert this into a union of events.

*Solution.* The minimum lies at or below $`t` exactly when at least one of the values lies at or below $`t`. The event is therefore $`A\cup B`. Counting the individual events includes the outcomes in $`A\cap B` twice. Subtract their probability once,

$$`F_{\min(X,Y)}(t)=P(A)+P(B)-P(A\cap B)=2t-t^2.`

The last equality uses independence to replace $`P(A\cap B)` by $`t^2`. Both marginal readings are taken at this one threshold.

*Reading note.* For two independent unit uniform draws the calculation applies at every $`t` between zero and one. The minimum favors earlier values, as expected.
-/

theorem reading_min {Ω : Type*} (P : Set Ω → ℝ)
    (X Y : Ω → ℝ) (t : ℝ)
    (hx : reading P X t = t) (hy : reading P Y t = t)
    (hi : P ({w | X w ≤ t} ∩ {w | Y w ≤ t}) =
      reading P X t * reading P Y t)
    (ha : P ({w | X w ≤ t} ∪ {w | Y w ≤ t}) =
      reading P X t + reading P Y t -
      P ({w | X w ≤ t} ∩ {w | Y w ≤ t})) :
    reading P (fun w => min (X w) (Y w)) t = 2*t - t^2 := by
  have he : {w | min (X w) (Y w) ≤ t} =
      {w | X w ≤ t} ∪ {w | Y w ≤ t} := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_union, min_le_iff]
  unfold reading
  rw [he, ha, hi, hx, hy]
  ring

/-!
### Lemma 19.8 — From two averages to a mean gap

Let $`A` and $`B` be integrable real variables on a common probability space. Suppose their expectations are $`a` and $`b`, respectively. Prove that $`E[B-A]=b-a`.

*Proof.* The bound $`|B-A|\le |B|+|A|` shows that the difference is integrable. The two averages therefore can be taken separately. Write $`\nu` for the common probability measure. By linearity of the integral,

$$`\int_\Omega (B-A)\,d\nu=\int_\Omega B\,d\nu-\int_\Omega A\,d\nu=b-a.`

The argument only needs that both variables be integrable with respect to the same measure. It applies without change to any such measure, as stated in the formal version.

*Reading note.* When $`A` and $`B` are the minimum and maximum of two times in the unit interval, they are bounded and hence integrable. Their gap is their range.
-/

lemma mean_finish_gap {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (A B : Ω → ℝ) (a b : ℝ)
    (ha : Integrable A ν) (hb : Integrable B ν)
    (hA : (∫ w, A w ∂ν) = a) (hB : (∫ w, B w ∂ν) = b) :
    Integrable (fun w => B w - A w) ν ∧
    (∫ w, B w - A w ∂ν) = b - a := by
  refine ⟨hb.sub ha, ?_⟩
  rw [integral_sub hb ha, hA, hB]

/-!
### Workshop 19.9 — How far apart are two finishes?

Suppose the earlier of two finishes has density $`2(1-x)` and the later has density $`2x` on $`[0,1]`. Compute their means and the expected gap using linearity of expectation.

*Hint.* Compute the mean of the earlier finish by integrating $`2x-2x^2`. The later finish follows the rising law.

*Solution.* The earlier finish has mean $`\int_0^1(2x-2x^2)\,dx=1-2/3=1/3`. For the later finish, the mean is $`\int_0^1 2x^2\,dx=2/3`. The random gap is the later time minus the earlier one. Linearity gives

$$`E[\text{gap}]=E[\text{later}]-E[\text{earlier}]=\frac23-\frac13=\frac13.`

Both variables are bounded, so the expectations exist. Their dependence causes no difficulty for a difference of means.

*Reading note.* Lean evaluates the two density integrals and their difference. The preceding lemma justifies the subtraction. The two densities are the derivatives of the CDFs for independent unit uniform times.
-/

def earlyMean := ∫ x in (0 : ℝ)..1, x * (2 * (1 - x))

theorem finish_gap :
    earlyMean = 1/3 ∧ risingMoment 1 = 2/3 ∧
    risingMoment 1 - earlyMean = 1/3 := by
  have he : earlyMean = 1/3 := by
    unfold earlyMean
    have hex : ∀ x : ℝ, x * (2 * (1 - x)) = 2*x - 2*x^2 :=
      fun x => by ring
    simp_rw [hex]
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  rw [he, rising_summaries.1]
  norm_num

/-!
## 20. The normal curve

A sensor returns errors of both signs. A model symmetric about zero treats equally large positive and negative errors alike. The normal curve adds a specific rule for how quickly the density falls as the error moves away from its center.

Define $`\phi(x)=e^{-x^2/2}/\sqrt{2\pi}` on the entire real line. The standard normal CDF is $`\Phi(t)=\int_{-\infty}^t\phi(x)\,dx`. A normal density with location $`\mu` and scale $`\sigma>0` is $`g_{\mu,\sigma}(x)=\phi((x-\mu)/\sigma)/\sigma`. A standardized reading $`z=(x-\mu)/\sigma` expresses displacement from the center in units of scale.

We will prove normalization and compute moments without a table of numerical values. The first calculation uses the double integral of a nonnegative function and polar coordinates. In coordinates $`x=r\cos\theta`, $`y=r\sin\theta`, a small radial step $`dr` sweeps a sector of arc length $`r\,d\theta`, giving the area element $`r\,dr\,d\theta`.

*Scope.* Normal densities on the whole line. The location is real and the scale positive.
-/

/-!
### Theorem 20.1 — The constant under the square root

Show that $`\phi` is everywhere positive and $`\int_{\mathbb R}\phi(x)\,dx=1`.

*Proof.* Write $`I=\int_{\mathbb R}e^{-x^2/2}\,dx`. Squaring and using the product integral for nonnegative functions turns $`I^2` into an integral of $`e^{-(x^2+y^2)/2}` over the plane. In polar coordinates this becomes

$$`I^2=\int_0^{2\pi}\!\int_0^\infty r e^{-r^2/2}\,dr\,d\theta=2\pi.`

Indeed, $`-e^{-r^2/2}` rises from $`-1` to zero, and its derivative is the inner integrand. This calculation also establishes finiteness. The positive root gives $`I=\sqrt{2\pi}`, so division by this constant normalizes the curve. Positivity follows from the numerator and denominator separately.

*Reading note.* Lean invokes the Gaussian integral with coefficient $`1/2`. Its library proof supplies the analytic change of variables.
-/

def bell (x : ℝ) :=
  Real.exp (-(1/2 : ℝ) * x^2) / Real.sqrt (2 * Real.pi)

theorem bell_law :
    (∀ x, 0 < bell x) ∧ (∫ x : ℝ, bell x) = 1 := by
  have hc : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  constructor
  · intro x
    exact div_pos (Real.exp_pos _) hc
  · unfold bell
    rw [integral_div, integral_gaussian,
      show Real.pi / (1 / 2) = 2 * Real.pi by ring, div_self hc.ne']

/-!
### Lemma 20.2 — Every polynomial moment exists

For every nonnegative integer $`n`, the function $`x\mapsto x^n\phi(x)` is absolutely integrable over the real line.

*Proof.* On a bounded interval the function is continuous. For $`|x|\ge1`, the exponential series at $`x^2/2` bounds $`e^{x^2/2}` below by its term of order $`n+1`. Taking reciprocals gives

$$`|x|^n e^{-x^2/2}\le 2^{n+1}(n+1)!\,|x|^{-n-2}.`

The exponent on the right is at most $`-2`, so both tails have finite area. The positive normalizing constant does not affect convergence. This proves absolute integrability for every stated order.

*Reading note.* This check makes later subtractions of integrals legitimate. Lean specializes a more general integrability result for real powers to a natural exponent.
-/

lemma bell_integrable (n : ℕ) :
    Integrable (fun x : ℝ => x^n * bell x) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq
    (b := (1/2 : ℝ)) (by norm_num) (s := (n : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simpa only [Real.rpow_natCast, bell, ← mul_div_assoc]
    using h.div_const (Real.sqrt (2 * Real.pi))

/-!
### Theorem 20.3 — Reflecting a tail

Prove that $`\phi(-x)=\phi(x)` and that $`\Phi(-x)=1-\Phi(x)` for every real $`x`.

*Proof.* The square of $`-x` is $`x^2`, making the two values of the density equal. In the area to the left of $`-x`, substitute $`u=-t`. This exchanges the direction of integration and takes the left region to the right of $`x`,

$$`\Phi(-x)=\int_x^\infty\phi(-u)\,du=\int_x^\infty\phi(u)\,du.`

The two regions split the full unit area. The shared boundary point has zero mass. Subtracting the left area $`\Phi(x)` from one yields the right area.

*Reading note.* The CDF has a reflection identity involving the complement. It is the density itself that takes equal values at opposite arguments.
-/

def bellCDF (x : ℝ) := ∫ t in Set.Iic x, bell t

theorem bell_reflect (x : ℝ) :
    bell (-x) = bell x ∧ bellCDF (-x) = 1 - bellCDF x := by
  have he : ∀ t, bell (-t) = bell t :=
    fun t => by simp only [bell, neg_sq]
  have hi : Integrable bell := by simpa using bell_integrable 0
  have hs := integral_add_compl (s := Set.Iic x) measurableSet_Iic hi
  rw [Set.compl_Iic, bell_law.2] at hs
  refine ⟨he x, ?_⟩
  unfold bellCDF
  rw [← integral_comp_neg_Ioi x bell]
  simp_rw [he]
  linarith

/-!
### Example 20.4 — Splitting at the center

Show that a standard normal reading is at or below zero with probability $`1/2`.

*Solution.* Use the reflection identity at the one point that stays fixed under reflection. Since $`-0=0`, the equation becomes

$$`\Phi(0)=1-\Phi(0).`

Adding $`\Phi(0)` to both sides gives $`2\Phi(0)=1`. Division by two gives the desired probability. In particular zero is a median. The calculation never needs an elementary antiderivative of the density.

*Reading note.* This is a useful check on a numerical CDF routine. The value at zero is exact by symmetry even when the remaining entries are calculated by approximation.
-/

theorem bell_median : bellCDF 0 = 1 / 2 := by
  have h := (bell_reflect 0).2
  rw [neg_zero] at h
  linarith

/-!
### Theorem 20.5 — How the bell slopes

Show that the derivative of the standard normal density at any real $`x` equals $`-x\phi(x)`.

*Proof.* Differentiate the exponent first. The derivative of $`-x^2/2` is $`-x`. The chain rule says the derivative of its exponential is the same exponential multiplied by this inner derivative. The denominator is independent of $`x`, so

$$`\phi'(x)=\frac{e^{-x^2/2}(-x)}{\sqrt{2\pi}}=-x\phi(x).`

Since the density is positive, the sign of the slope follows the sign of $`-x`. The curve rises up to zero and falls after zero. Precisely at zero the slope vanishes.

*Reading note.* Expressing the derivative in terms of the density makes a moment integral accessible by integration by parts.
-/

theorem bell_deriv (x : ℝ) :
    HasDerivAt bell (-x * bell x) x := by
  have h := ((((hasDerivAt_id' x).fun_pow 2).const_mul
    (-(1/2 : ℝ))).exp).div_const (Real.sqrt (2 * Real.pi))
  unfold bell
  convert h using 1
  norm_num
  ring

/-!
### Exercise 20.6 — Is the median also the mean?

Evaluate the first moment of a standard normal variable and compare it with the median found above.

*Hint.* Reflect the integral of $`x\phi(x)` using $`x\mapsto -x`. Check absolute integrability before cancelling.

*Solution.* The integrability lemma at order one ensures the mean $`m=\int_{\mathbb R}x\phi(x)\,dx` is well defined. Reflection preserves length on the real line and changes the sign of $`x`, while leaving the density unchanged. Consequently

$$`m=\int_{\mathbb R}(-x)\phi(-x)\,dx=-\int_{\mathbb R}x\phi(x)\,dx=-m.`

The only real number equal to its negative is zero. This agrees with the median.

*Reading note.* Symmetry alone would allow an undefined mean if the two tails each carried an infinite first absolute moment. Existence was a separate step.
-/

theorem bell_mean :
    Integrable (fun x : ℝ => x * bell x) ∧
    (∫ x : ℝ, x * bell x) = 0 := by
  refine ⟨by simpa using bell_integrable 1, ?_⟩
  have h := integral_neg_eq_self (fun x : ℝ => x * bell x) volume
  simp only [fun t => (bell_reflect t).1, neg_mul, integral_neg] at h
  linarith

/-!
### Exercise 20.7 — The unit variance

Prove that the second moment of the standard normal law is one. Since its mean is zero, this is its variance.

*Hint.* Differentiate $`x\phi(x)`, then integrate the derivative over the whole line.

*Solution.* The product rule and the slope formula give $`(x\phi(x))'=\phi(x)-x^2\phi(x)`. Each term on the right is absolutely integrable. The boundary expression $`x\phi(x)` tends to zero at both ends by the exponential estimate used for the first moment.

$$`0=\int_{\mathbb R}\bigl(\phi(x)-x^2\phi(x)\bigr)\,dx=1-E[X^2].`

Rearrangement gives $`E[X^2]=1`. Centering at the already established mean of zero leaves this square unchanged.

*Reading note.* Lean uses a whole-line fundamental theorem for an integrable function with integrable derivative. These hypotheses justify the vanishing boundary contribution.
-/

theorem bell_second : (∫ x : ℝ, x^2 * bell x) = 1 := by
  have h0 : Integrable bell := by simpa using bell_integrable 0
  have h2 := bell_integrable 2
  have hd : ∀ x : ℝ, HasDerivAt (fun u => u * bell u)
      (bell x - x^2 * bell x) x := by
    intro x
    convert (hasDerivAt_id' x).fun_mul (bell_deriv x) using 1
    ring
  have h := integral_eq_zero_of_hasDerivAt_of_integrable
    (f' := fun x => bell x - x^2 * bell x) hd
    (h0.sub h2) bell_mean.1
  rw [integral_sub h0 h2, bell_law.2] at h
  linarith

/-!
### Theorem 20.8 — Changing the center and scale

For any real $`\mu` and $`\sigma>0`, show that $`g_{\mu,\sigma}(x)=\phi((x-\mu)/\sigma)/\sigma` is positive everywhere and has total mass one.

*Proof.* Both the standard density and the scale are positive. Translation $`y=x-\mu` preserves length, while rescaling $`z=y/\sigma` gives $`dy=\sigma\,dz`. Since the scale is positive, the orientation is preserved. Thus

$$`\int_{\mathbb R} g_{\mu,\sigma}(x)\,dx=\frac1{\sigma}\int_{\mathbb R}\phi(z)\sigma\,dz=1.`

The same factor that stretches the horizontal axis must divide the vertical height. The change in area from one operation cancels the other exactly.

*Reading note.* A general change of variables uses an absolute value for the scale. The positive-scale convention lets us remove it here.
-/

def shiftedBell (m s x : ℝ) := bell ((x - m) / s) / s

theorem shifted_bell_law (m s : ℝ) (hs : 0 < s) :
    (∀ x, 0 < shiftedBell m s x) ∧
    (∫ x : ℝ, shiftedBell m s x) = 1 := by
  refine ⟨fun x => div_pos (bell_law.1 _) hs, ?_⟩
  unfold shiftedBell
  rw [integral_div,
    integral_sub_right_eq_self (fun y : ℝ => bell (y/s)) m,
    Measure.integral_comp_div bell s, abs_of_pos hs, smul_eq_mul,
    bell_law.2, mul_one, div_self hs.ne']

/-!
### Theorem 20.9 — Standardizing an interval

Show that integrating $`g_{\mu,\sigma}` from $`a` to $`b` with $`\sigma>0` gives the standard normal area from $`(a-\mu)/\sigma` to $`(b-\mu)/\sigma`.

*Proof.* Follow both endpoints through the two changes of coordinate. Translation subtracts the same $`\mu` from each. Dividing by the positive scale preserves the order of the endpoints. The differential supplies a compensating factor $`\sigma`, hence

$$`\int_a^b g_{\mu,\sigma}(x)\,dx=\int_{(a-\mu)/\sigma}^{(b-\mu)/\sigma}\phi(z)\,dz.`

With $`a\le b` the integrals represent probabilities. With reversed endpoints both oriented integrals change sign together.

*Reading note.* Shifting and scaling the limits in different ways would spoil this identity. Work out the two standardized endpoints before consulting a CDF table.
-/

theorem bell_window (m s a b : ℝ) (hs : 0 < s) :
    (∫ x in a..b, shiftedBell m s x) =
    ∫ z in ((a-m)/s)..((b-m)/s), bell z := by
  unfold shiftedBell
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_right
      (fun y : ℝ => bell (y/s)) m,
    intervalIntegral.integral_comp_div bell hs.ne', smul_eq_mul,
    mul_div_cancel_left₀ _ hs.ne']

/-!
### Example 20.10 — A sensor with an offset

A sensor reading has normal density with location 20 and scale 3. Express the probability of falling between 14 and 23 as a standard normal integral.

*Solution.* The lower endpoint lies $`14-20=-6` units from the center. Dividing by the scale turns this into a standardized value of $`-2`. The upper endpoint lies $`23-20=3` units above the center, corresponding to $`1`.

$$`P(14<X\le23)=\int_{14}^{23}g_{20,3}(x)\,dx=\int_{-2}^1\phi(z)\,dz.`

The positive scale ensures the ordered window remains ordered. The standardized interval includes more of the negative half of the curve than of the positive half.

*Reading note.* An exact integral is often a useful answer. It keeps the model and the endpoints explicit until a particular numerical tolerance is chosen.
-/

theorem sensor_window :
    (∫ x in (14 : ℝ)..23, shiftedBell 20 3 x) =
    ∫ z in (-2 : ℝ)..1, bell z := by
  rw [bell_window 20 3 14 23 (by norm_num)]
  norm_num

/-!
### Workshop 20.11 — Exponential weighting of errors

For a standard normal $`X`, evaluate the moment generating function $`E[e^{tX}]` for every real $`t`.

*Hint.* Complete the square in $`tx-x^2/2`. Identify a translate of a density inside the integral.

*Solution.* Combine the two exponentials. The identity $`tx-x^2/2=t^2/2-(x-t)^2/2` gives the factorization

$$`e^{tx}\phi(x)=e^{t^2/2}\phi(x-t).`

The first factor is independent of $`x`. The second is a translated standard density and has integral one. Therefore the weighted integral exists at every real $`t` and equals $`e^{t^2/2}`.

*Reading note.* Completing the square has a probabilistic interpretation. After dividing the weighted density by its total mass, what remains is the same bell shifted by $`t`.
-/

theorem bell_mgf (t : ℝ) :
    (∫ x : ℝ, Real.exp (t*x) * bell x) = Real.exp (t^2 / 2) := by
  have he : ∀ x : ℝ, Real.exp (t*x) * bell x =
      Real.exp (t^2/2) * bell (x-t) := by
    intro x
    unfold bell
    rw [← mul_div_assoc, ← mul_div_assoc, ← Real.exp_add,
      ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_sub_right_eq_self bell,
    bell_law.2, mul_one]

/-!
## 21. The gamma family

The exponential density puts its highest values close to zero. A process that takes several stages to complete may have a much smaller chance of finishing immediately. Multiplying the exponential curve by a positive power of time gives a way to model that delay.

For a shape parameter $`\alpha>0` define Euler's gamma integral $`\Gamma(\alpha)=\int_0^\infty e^{-x}x^{\alpha-1}\,dx`. The unit-rate gamma model has density $`g_\alpha(x)=e^{-x}x^{\alpha-1}/\Gamma(\alpha)` on $`x>0`, with zero mass elsewhere. The familiar unit-rate exponential occurs at shape one. Positive real powers of a positive base are interpreted through $`x^s=e^{s\log x}`.

We will see how to compute an entire range of moments with one integral. Negative orders are especially informative because they give high weight to observations close to zero. Lean uses real exponents for these moments and natural exponents for ordinary polynomial powers.

*Scope.* Positive gamma shapes at unit rate. Integrals use the open positive ray.
-/

/-!
### Lemma 21.1 — Convergence at both ends

For every $`\alpha>0`, show that $`e^{-x}x^{\alpha-1}` is integrable over $`x>0` and its integral $`\Gamma(\alpha)` is strictly positive.

*Proof.* On $`0<x\le1` the integrand is at most $`x^{\alpha-1}`. This power has integral $`1/\alpha` there because its exponent exceeds $`-1`. For the other end, choose a positive integer $`n>\alpha`. The exponential series gives $`e^x\ge x^n/n!` for $`x\ge1`. Thus

$$`e^{-x}x^{\alpha-1}\le n!\,x^{\alpha-1-n}.`

The exponent on the right is strictly less than $`-1`, so the tail converges. Finally the integrand is continuous and positive on $`[1,2]`, hence contributes strictly positive area.

*Reading note.* The two estimates address different risks. Rapid decay at infinity alone cannot settle integrability at zero.
-/

lemma gamma_kernel (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x^(a-1))
      (Set.Ioi 0) volume ∧ 0 < Real.Gamma a :=
  ⟨Real.GammaIntegral_convergent ha, Real.Gamma_pos_of_pos ha⟩

/-!
### Theorem 21.2 — Normalizing the gamma density

Show that $`g_\alpha(x)` is positive on the positive ray and has total integral one whenever $`\alpha>0`.

*Proof.* The exponential and the real power are both positive for $`x>0`. By the convergence lemma the denominator is finite and strictly positive. Dividing by it therefore preserves the sign. Since the denominator is independent of the integration variable,

$$`\int_0^\infty g_\alpha(x)\,dx=\frac{\int_0^\infty e^{-x}x^{\alpha-1}\,dx}{\Gamma(\alpha)}=1.`

The last equality uses the defining integral of the gamma function and its nonzero value. In particular we may use the density to take weighted averages.

*Reading note.* When the shape is between zero and one, the height grows without bound near zero. The first estimate in the convergence proof explains why its area remains finite.
-/

def gammaHeight (a x : ℝ) :=
  Real.exp (-x) * x^(a-1) / Real.Gamma a

theorem gamma_law (a : ℝ) (ha : 0 < a) :
    (∀ x ∈ Set.Ioi (0 : ℝ), 0 < gammaHeight a x) ∧
    (∫ x in Set.Ioi (0 : ℝ), gammaHeight a x) = 1 := by
  have hp := (gamma_kernel a ha).2
  constructor
  · intro x hx
    exact div_pos (mul_pos (Real.exp_pos _)
      (Real.rpow_pos_of_pos hx _)) hp
  · unfold gammaHeight
    rw [integral_div, ← Real.Gamma_eq_integral ha, div_self hp.ne']

/-!
### Theorem 21.3 — A shift in the shape computes moments

For real $`s` with $`\alpha+s>0` and $`\alpha>0`, show that the moment of order $`s` of a gamma variable with shape $`\alpha` equals $`\Gamma(\alpha+s)/\Gamma(\alpha)` and is positive.

*Proof.* Multiply the density by $`x^s`. For $`x>0` the product rule for real powers gives $`x^s x^{\alpha-1}=x^{\alpha+s-1}`. Hence

$$`E[X^s]=\frac1{\Gamma(\alpha)}\int_0^\infty e^{-x}x^{\alpha+s-1}\,dx.`

This is precisely the gamma integral with its argument shifted by $`s`. Its convergence follows from the condition on $`\alpha+s`. Both gamma factors are positive, so their ratio is positive.

*Reading note.* Integer orders, square roots and some reciprocal powers all use this same computation. Keep the two shape parameters separate until after evaluating the integral.
-/

def gammaMoment (a s : ℝ) :=
  ∫ x in Set.Ioi (0 : ℝ), x^s * gammaHeight a x

theorem gamma_moment (a s : ℝ) (ha : 0 < a) (hs : 0 < a+s) :
    gammaMoment a s = Real.Gamma (a+s) / Real.Gamma a ∧
    0 < gammaMoment a s := by
  have he : gammaMoment a s = Real.Gamma (a+s) / Real.Gamma a := by
    rw [Real.Gamma_eq_integral hs, ← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change 0 < x at hx
    dsimp [gammaHeight]
    rw [show a+s-1 = s+(a-1) by ring, Real.rpow_add hx]
    ring
  exact ⟨he, he.symm ▸ div_pos (Real.Gamma_pos_of_pos hs)
    (Real.Gamma_pos_of_pos ha)⟩

/-!
### Lemma 21.4 — Advancing the shape by one

Prove $`\Gamma(\alpha+1)=\alpha\Gamma(\alpha)` for every $`\alpha>0`.

*Proof.* In the integral of $`e^{-x}x^\alpha`, differentiate $`x^\alpha` and integrate $`e^{-x}`. For $`0<\delta<B`, integration by parts gives

$$`\int_\delta^B e^{-x}x^\alpha\,dx=[-e^{-x}x^\alpha]_\delta^B+\alpha\int_\delta^B e^{-x}x^{\alpha-1}\,dx.`

The lower boundary term tends to zero as $`\delta` decreases to zero because $`\alpha>0`. At the upper boundary, choose an integer $`n>\alpha` and use $`B^\alpha e^{-B}\le n!B^{\alpha-n}`, which tends to zero. Both integrals converge by the kernel lemma. Taking the two limits proves the formula.

*Reading note.* Lean applies the library recurrence on positive arguments. At integer shapes, repeating this step reduces the gamma integral to a factorial.
-/

lemma gamma_step (a : ℝ) (ha : 0 < a) :
    Real.Gamma (a + 1) = a * Real.Gamma a :=
  Real.Gamma_add_one ha.ne'

/-!
### Example 21.5 — Two successive shapes

Write down explicit unit-rate gamma density formulas for shapes two and three on the positive ray.

*Solution.* The base integral $`\Gamma(1)=\int_0^\infty e^{-x}\,dx` is one. The recurrence then gives $`\Gamma(2)=1\cdot\Gamma(1)=1` and $`\Gamma(3)=2\cdot\Gamma(2)=2`. Inserting these normalizers and reducing the powers gives

$$`g_2(x)=e^{-x}x,\qquad g_3(x)=\frac{e^{-x}x^2}{2}.`

Each step introduces another power of time in the numerator. The normalizing constant changes along with it. These particular integer-shape gamma distributions are also called Erlang distributions.

*Reading note.* The ratio $`g_3(x)/g_2(x)=x/2` tells us where the curves cross for positive $`x`. To the left of two, the smaller shape has the higher density.
-/

theorem gamma_two_three (x : ℝ) :
    gammaHeight 2 x = Real.exp (-x) * x ∧
    gammaHeight 3 x = Real.exp (-x) * x^2 / 2 := by
  norm_num [gammaHeight, Real.rpow_two]

/-!
### Exercise 21.6 — When mean and variance coincide

Compute the first and second raw moments for a positive shape $`\alpha`. Show that their variance combination $`E[X^2]-E[X]^2` equals $`\alpha`.

*Hint.* Apply the shape recurrence once to the first moment and twice to the second.

*Solution.* The shift formula at order one gives $`\Gamma(\alpha+1)/\Gamma(\alpha)=\alpha`. At order two the recurrence first takes the numerator down to $`(\alpha+1)\Gamma(\alpha+1)` and then to $`(\alpha+1)\alpha\Gamma(\alpha)`. The nonzero factor $`\Gamma(\alpha)` cancels.

$$`E[X^2]-E[X]^2=(\alpha+1)\alpha-\alpha^2=\alpha.`

The variance and the mean have equal numerical values here because the time scale has been fixed. Rescaling the unit of time changes the two summaries differently.

*Reading note.* The order-two input to the moment function is a real exponent, which agrees with an ordinary square on the positive ray.
-/

theorem gamma_summaries (a : ℝ) (ha : 0 < a) :
    gammaMoment a 1 = a ∧ gammaMoment a 2 = (a+1)*a ∧
    gammaMoment a 2 - gammaMoment a 1 ^ 2 = a := by
  have hp := (gamma_kernel a ha).2.ne'
  have h1 := (gamma_moment a 1 ha (by linarith)).1
  have h2 := (gamma_moment a 2 ha (by linarith)).1
  rw [gamma_step a ha, mul_div_cancel_right₀ _ hp] at h1
  rw [show a+2 = a+1+1 by ring, gamma_step _ (by linarith),
    gamma_step a ha, ← mul_assoc, mul_div_cancel_right₀ _ hp] at h2
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  ring

/-!
### Exercise 21.7 — The expected reciprocal

For $`\alpha>1` compute the average reciprocal $`E[X^{-1}]` of a unit-rate gamma variable.

*Hint.* Shift the shape down one unit. Apply the recurrence starting at that smaller shape.

*Solution.* The condition $`\alpha>1` ensures $`\alpha-1>0`, so the order $`-1` moment is within range. The moment formula gives $`\Gamma(\alpha-1)/\Gamma(\alpha)`. Now use the recurrence in the denominator,

$$`E[X^{-1}]=\frac{\Gamma(\alpha-1)}{(\alpha-1)\Gamma(\alpha-1)}=\frac1{\alpha-1}.`

The gamma factor cancelled here is positive at the reduced shape. This accounts for the stricter lower bound on the shape than for the ordinary mean.

*Reading note.* The reciprocal of the mean would give $`1/\alpha`. Averaging a nonlinear function requires applying it to observations before averaging.
-/

theorem gamma_reciprocal (a : ℝ) (ha : 1 < a) :
    gammaMoment a (-1) = 1 / (a - 1) := by
  have h : 0 < a-1 := by linarith
  have hp := (gamma_kernel _ h).2.ne'
  have he := gamma_step (a-1) h
  rw [sub_add_cancel] at he
  rw [(gamma_moment a (-1) (by linarith) (by linarith)).1,
    ← sub_eq_add_neg, he]
  field_simp

/-!
### Workshop 21.8 — A two-stage deadline

A time to completion has the unit-rate shape-two gamma density. Prove that the chance of waiting beyond a nonnegative deadline $`t` is $`(1+t)e^{-t}`.

*Hint.* Look for an antiderivative of $`xe^{-x}` of the form $`(a+bx)e^{-x}`.

*Solution.* Differentiate $`G(x)=-(1+x)e^{-x}`. The product rule gives $`-e^{-x}+(1+x)e^{-x}=xe^{-x}`, exactly the shape-two density. Integrating from $`t` to a finite deadline $`B` gives $`G(B)-G(t)`.

Both $`e^{-B}` and $`Be^{-B}` vanish at infinity, for example by comparison with the quadratic term of $`e^B`. Therefore $`G(B)` tends to zero, leaving $`-G(t)=(1+t)e^{-t}`.

*Reading note.* The extra factor $`1+t` distinguishes this survival curve from the unit-rate exponential. The problem assumes a shape-two model for total time.
-/

theorem gamma_two_tail (t : ℝ) (ht : 0 ≤ t) :
    (∫ x in Set.Ioi t, gammaHeight 2 x) =
    (1+t)*Real.exp (-t) := by
  let G := fun x : ℝ => -((1+x)*Real.exp (-x))
  have hd : ∀ x ∈ Set.Ici t, HasDerivAt G (gammaHeight 2 x) x := by
    intro x _
    have hi := hasDerivAt_id' x
    rw [(gamma_two_three x).1]
    convert ((hi.const_add 1).fun_mul hi.neg.exp).neg using 1
    simp only [Pi.neg_apply]
    ring
  have hl : Tendsto G atTop (𝓝 0) := by
    simpa [G, add_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.add
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).neg
  have hp : ∀ x ∈ Set.Ioi t, 0 ≤ gammaHeight 2 x :=
    fun x hx => ((gamma_law 2 (by norm_num)).1 x (ht.trans_lt hx)).le
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl]
  simp [G]

/-!
## 22. Bounding rare events

A queue manager knows the mean delay but has no reliable histogram. Can a single number limit the fraction of exceptionally long waits? A large delay consumes part of a fixed average. If too many delays cross a threshold, their contribution alone exceeds that average.

For a threshold $`a>0`, write $`P(X\geq a)` for the total weight of outcomes with $`X(i)\geq a`. We include equality at the boundary. For a real center $`c`, the two-sided event $`|X-c|\geq a` can be treated by looking at a nonnegative squared distance.

First we prove a one-sided estimate for nonnegative variables. Then we square a centered variable to obtain a two-sided estimate that also works for signed measurements. Finally we test how much these inequalities can tell us with limited data.

*Scope.* Finite laws, inclusive thresholds and strictly positive tolerances.
-/

/-!
### Lemma 22.1 — Comparing averages

If $`X(i)\leq Y(i)` for every outcome $`i`, show that $`E[X]\leq E[Y]`.

*Proof.* Fix one outcome. Multiplication by $`w_i` preserves the inequality since $`w_i\geq0`. The new terms satisfy $`w_i X(i)\leq w_iY(i)`. Sum these inequalities over the common outcome space.

$$`\sum_i w_i X(i)\leq\sum_i w_i Y(i).`

The two sums are exactly the stated means. The signs of the payoffs themselves were immaterial, since the sign restriction applies only to the common multiplier.

*Reading note.* A pointwise comparison can be easier to establish than a comparison of distributions. Here it immediately gives a comparison of means.
-/

lemma avgMono (m : Law Ω) (X Y : Ω → ℝ) (h : ∀ i, X i ≤ Y i) :
    m.avg X ≤ m.avg Y :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (m.pos i)

/-!
### Theorem 22.2 — Markov's inequality

If $`X(i)\geq0` for every outcome and $`a>0`, then

$$`P(X\geq a)\leq E[X]/a.`

*Proof.* On the threshold event, replace the actual value of $`X` by $`a`. Off that event, replace it by zero. Neither replacement increases the value. Thus $`a1_{\{X\geq a\}}\leq X` pointwise.

Averaging the lower variable gives $`aP(X\geq a)`, bounded above by $`E[X]`. Divide by $`a>0`. Lean implements the two comparisons directly inside the weighted sum after clearing that denominator.

*Reading note.* A negative value outside the event could offset large positive values. Nonnegativity prevents such cancellation.
-/

def Law.tail (m : Law Ω) (X : Ω → ℝ) (a : ℝ) :=
  m.pr (univ.filter fun i => a ≤ X i)

theorem markovBound (m : Law Ω) (X : Ω → ℝ) (h : ∀ i, 0 ≤ X i)
    {a : ℝ} (ha : 0 < a) : m.tail X a ≤ m.avg X / a := by
  apply (le_div_iff₀ ha).2
  unfold Law.tail Law.pr Law.avg
  rw [sum_mul, sum_filter]
  refine sum_le_sum fun i _ => ?_
  split
  · next hi => exact mul_le_mul_of_nonneg_left hi (m.pos i)
  · exact mul_nonneg (m.pos i) (h i)

/-!
### Theorem 22.3 — Chebyshev's inequality

For any finite real variable $`X` with mean $`\mu` and any $`a>0`,

$$`P(|X-\mu|\geq a)\leq V(X)/a^2.`

*Proof.* Use $`Y=(X-\mu)^2`. This variable is nonnegative even if $`X` can have either sign. Because $`a` and the absolute deviation are nonnegative, the event $`|X-\mu|\geq a` is exactly $`Y\geq a^2`.

Apply Markov's inequality with threshold $`a^2>0`. By definition, $`E[Y]=V(X)`. Substituting these identities gives the stated two-sided estimate.

*Reading note.* The mean must be the same center as the one used in the variance. A different center calls for its own mean squared error.
-/

def Law.dev (m : Law Ω) (X : Ω → ℝ) (c a : ℝ) :=
  m.pr (univ.filter fun i => a ≤ |X i - c|)

theorem cheb (m : Law Ω) (X : Ω → ℝ) {a : ℝ} (ha : 0 < a) :
    m.dev X (m.avg X) a ≤ m.variance X / a^2 := by
  have E : m.dev X (m.avg X) a =
      m.tail (fun i => (X i - m.avg X)^2) (a^2) := by
    unfold Law.dev Law.tail
    simp_rw [sq_le_sq, abs_of_pos ha]
  rw [E]
  exact markovBound m _ (fun i => sq_nonneg _) (sq_pos_of_pos ha)

/-!
### Example 22.4 — A long wait

A nonnegative delay $`X` has mean three minutes. Bound the probability that a customer waits at least twelve minutes.

*Solution.* A delay of at least twelve minutes contributes at least twelve times its probability weight to the total average. All shorter waits make nonnegative contributions. By Markov's inequality,

$$`P(X\geq12)\leq\frac{E[X]}{12}=\frac3{12}=\frac14.`

This is an upper bound on the fraction of customers with long waits. The actual fraction depends on the distribution of delays inside and outside that event.

*Reading note.* Keeping the mean and threshold in the same unit makes their ratio dimensionless, as a probability bound should be.
-/

theorem queueDelay (m : Law Ω) (X : Ω → ℝ) (h : ∀ i, 0 ≤ X i)
    (e : m.avg X = 3) : m.tail X 12 ≤ 1/4 := by
  have b := markovBound m X h (show (0:ℝ) < 12 by norm_num)
  rw [e] at b
  linarith

/-!
### Exercise 22.5 — Attaining the bound

A queue has delay $`12` with probability $`1/4` and delay zero otherwise. Compute the probability of waiting at least twelve minutes and compare with the preceding estimate.

*Hint.* Check whether the endpoint is included in the tail.

*Solution.* The threshold event contains the twelve-minute outcome itself. Its complement consists of the zero-minute outcome, so the probability is $`1/4`. The weighted mean is $`(1/4)12+(3/4)0=3`. Hence the bound in the previous example is attained.

At both possible delays the lower variable used in the Markov proof equals the actual delay. This explains why there is no slack in this case.

*Reading note.* The Lean declaration verifies the threshold probability. The next calculation records the mean separately.
-/

theorem tightTail :
    (coin (1/4) (by norm_num) (by norm_num)).tail
      (fun b => if b then 12 else 0) 12 = 1/4 := by
  norm_num [Law.tail, Law.pr, coin, sum_filter]

/-!
### Example 22.6 — Checking the mean of the extremizer

Verify the mean of the delay taking value $`12` with probability $`1/4` and zero otherwise.

*Solution.* The two possible delays are associated to the two Boolean outcomes. The positive-delay outcome contributes one quarter of twelve minutes to the weighted sum. The second contributes zero regardless of its probability.

$$`E[X]=12\left(\frac14\right)+0\left(\frac34\right)=3.`

This confirms that the distribution used to attain the bound belongs to the class of delays with the stipulated mean. Without this check a large tail probability alone would not demonstrate sharpness.

*Reading note.* An extremal example needs both feasibility and attainment. The two adjacent declarations separate those checks.
-/

theorem extremalDelay :
    (coin (1/4) (by norm_num) (by norm_num)).avg
      (fun b => if b then 12 else 0) = 3 := by
  norm_num [Law.avg, coin]

/-!
### Exercise 22.7 — The square of a mean

Prove $`(E[X])^2\leq E[X^2]` for a finite real variable.

*Hint.* Identify the difference of the right and left sides.

*Solution.* By the second moment formula, the difference $`E[X^2]-(E[X])^2` is the variance of $`X`. It is a weighted average of squared deviations and therefore nonnegative. Transposing the square of the mean yields the desired comparison.

The proof uses no positivity of $`X` itself. Squaring occurs before averaging on the right, which is exactly what makes the variance identity applicable.

*Reading note.* This is the special case of the convexity inequality for the function $`x\mapsto x^2`.
-/

theorem rms (m : Law Ω) (X : Ω → ℝ) :
    m.avg X ^ 2 ≤ m.avg (fun i => X i ^ 2) := by
  have h := spreadPos m X
  rw [secondMoment] at h
  linarith

/-!
### Workshop 22.8 — A tolerance guarantee

The variance of a sensor reading is at most $`9`. Bound the probability of being at least $`15` units from its own mean.

*Hint.* Use the squared tolerance to match the units of the variance.

*Solution.* Let $`\mu` denote the reading's mean. The threshold concerns an absolute deviation, so both signs of error must be included. Chebyshev's inequality gives

$$`P(|X-\mu|\geq15)\leq\frac{V(X)}{15^2}\leq\frac9{225}=\frac1{25}.`

The second comparison uses the positive denominator to substitute the known upper bound on variance. No numerical value of $`\mu` was needed.

*Reading note.* A sensor with a systematic bias may still stay near its own mean. The bound is centered at that mean.
-/

theorem sensorError (m : Law Ω) (X : Ω → ℝ)
    (h : m.variance X ≤ 9) : m.dev X (m.avg X) 15 ≤ 1/25 := by
  linarith [cheb m X (show (0:ℝ) < 15 by norm_num)]

/-!
## 23. A weak law of large numbers

How large a batch of measurements should we average? Before taking a limit, we want a guarantee for a particular batch size. The key is that correlations determine how much averaging can reduce variance.

For a batch of size $`n` write $`S_n=\sum_{j=0}^{n-1} X_j` and $`\overline X_n=S_n/n` when $`n>0`. The observations have common mean $`\mu`, common variance $`v` and zero covariance between distinct indices. The empty sum is zero. In formal definitions the sequence extends beyond the batch, but the assumptions only concern the first $`n` entries.

For a fixed tolerance $`a>0` we study the probability of $`|\overline X_n-\mu|\geq a`. Convergence of this probability to zero for every positive tolerance is the concentration conclusion called the weak law here. Each batch may have its own finite experiment.

*Scope.* Finite batches with equal moments and zero pairwise covariance. Averages use $`n>0`.
-/

/-!
### Lemma 23.1 — Mean of a block

For a finite batch, show $`E[S_n]=\sum_{j<n} E[X_j]`, including $`n=0`.

*Proof.* Expand the left side over outcomes. At each outcome distribute its weight over the observations. Now the sum has one index for outcomes and another for positions within the batch. Interchange the order.

$$`E[S_n]=\sum_i\sum_{j<n}w_i X_j(i)=\sum_{j<n}\sum_i w_i X_j(i).`

The last inner sum is $`E[X_j]`. With no observations both descriptions produce zero. No assumptions on means or covariances were required.

*Reading note.* The subscript $`j<n` means $`0\leq j<n` throughout. This matters when adding one last observation to a block.
-/

def partialSum (X : ℕ → Ω → ℝ) (n : ℕ) (i : Ω) :=
  ∑ j ∈ range n, X j i

lemma sumMean (m : Law Ω) (X : ℕ → Ω → ℝ) (n : ℕ) :
    m.avg (partialSum X n) = ∑ j ∈ range n, m.avg (X j) := by
  simp only [partialSum, Law.avg, mul_sum]
  rw [sum_comm]

/-!
### Lemma 23.2 — Covariance of a block

For any real variable $`Y` on the same experiment,

$$`C(S_n,Y)=\sum_{j<n} C(X_j,Y).`

*Proof.* Expand the covariance as $`E[S_nY]-E[S_n]E[Y]`. The first term is the mean of $`\sum_{j<n} X_jY` by distributivity. The second is $`\sum_{j<n}E[X_j]E[Y]` by the block mean identity.

Move each finite sum outside the mean, then combine the two sums term by term. The difference at position $`j` is precisely $`C(X_j,Y)`. This proves the claimed identity.

*Reading note.* We will take $`Y` to be the next observation. This makes the effect of its dependence on the existing block explicit.
-/

theorem sumCov (m : Law Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (Y : Ω → ℝ) :
    m.cov (partialSum X n) Y = ∑ j ∈ range n, m.cov (X j) Y := by
  unfold Law.cov
  rw [sumMean, sum_mul, sum_sub_distrib]
  congr 1
  simp only [partialSum, Law.avg, sum_mul, mul_sum]
  rw [sum_comm]

/-!
### Theorem 23.3 — Variance accumulates linearly

If the first $`n` variables have common variance $`v` and $`C(X_j,X_k)=0` for $`j<k<n`, then $`V(S_n)=nv`.

*Proof.* Use induction. The empty sum is constantly zero and has variance zero. At the next step write $`S_{n+1}=S_n+X_n`. The covariance of $`S_n` with $`X_n` is a sum of $`n` zero covariances by the previous lemma.

The sum formula now gives $`V(S_{n+1})=V(S_n)+V(X_n)+2\cdot0=nv+v`. This is $`(n+1)v`. The induction hypothesis uses exactly the assumptions restricted to the shorter block.

*Reading note.* Equal means play no role in this calculation.
-/

theorem riskBlock (m : Law Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (v : ℝ)
    (V : ∀ j < n, m.variance (X j) = v)
    (C : ∀ j k, j < k → k < n → m.cov (X j) (X k) = 0) :
    m.variance (partialSum X n) = n * v := by
  induction n with
  | zero => simp [partialSum, secondMoment, avgConst, sumMean]
  | succ n ih =>
    have e : partialSum X (n+1) =
        fun i => partialSum X n i + X n i := by
      funext i; simp [partialSum, sum_range_succ]
    have z : m.cov (partialSum X n) (X n) = 0 := by
      rw [sumCov]
      exact sum_eq_zero fun j h => C j n (mem_range.mp h) (by omega)
    rw [e, riskSum, z, V n (by omega),
      ih (fun j h => V j (by omega))
        (fun j k h t => C j k h (by omega))]
    push_cast
    ring

/-!
### Theorem 23.4 — The average is unbiased

For $`n>0`, if each of the first $`n` observations has mean $`\mu`, show that $`E[\overline X_n]=\mu`.

*Proof.* The block mean identity and the common-mean assumption give $`E[S_n]=\sum_{j<n}\mu=n\mu`. The sample average multiplies the block by the fixed real scalar $`1/n`. By linearity its expectation is

$$`E[\overline X_n]=\frac1n E[S_n]=\frac1n n\mu=\mu.`

The cancellation uses $`n>0`. No assumptions about the relationships among observations were used, only their separate means.

*Reading note.* Unbiasedness concerns the center of the sample average. It tells us nothing by itself about the size of the fluctuations.
-/

def sampleAvg (X : ℕ → Ω → ℝ) (n : ℕ) (i : Ω) :=
  (n : ℝ)⁻¹ * partialSum X n i

theorem unbiased (m : Law Ω) (X : ℕ → Ω → ℝ) {n : ℕ} (h : 0 < n)
    (u : ℝ) (U : ∀ j < n, m.avg (X j) = u) :
    m.avg (sampleAvg X n) = u := by
  have s : m.avg (partialSum X n) = n * u := by
    rw [sumMean, sum_congr rfl (fun j hj => U j (mem_range.mp hj))]
    simp
  unfold sampleAvg
  rw [avgScale, s, inv_mul_cancel_left₀ (by positivity)]

/-!
### Theorem 23.5 — Precision of the average

With common variance $`v` and pairwise zero covariance, a batch of $`n>0` observations has $`V(\overline X_n)=v/n`.

*Proof.* Apply the variance scaling rule with factor $`1/n` to the sum. The block variance is $`nv`, so

$$`V(\overline X_n)=(1/n)^2 nv=v/n.`

The cancellation uses a positive sample size. Lean also checks the totalized identity at $`n=0`, where both expressions evaluate to zero by the formal division convention. That boundary value is excluded from the interpretation as a sample average.

*Reading note.* The factor multiplying a variance is the square of the scale. This is the source of the reduction after the linear growth of the block variance.
-/

theorem meanRisk (m : Law Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (v : ℝ)
    (V : ∀ j < n, m.variance (X j) = v)
    (C : ∀ j k, j < k → k < n → m.cov (X j) (X k) = 0) :
    m.variance (sampleAvg X n) = v / n := by
  have h := affineRisk m (partialSum X n) (n : ℝ)⁻¹ 0
  simp only [add_zero] at h
  unfold sampleAvg
  rw [h, riskBlock m X n v V C]
  by_cases hn : n = 0
  · simp [hn]
  · field_simp

/-!
### Theorem 23.6 — An explicit finite guarantee

Under the common mean $`\mu`, common variance $`v` and zero pairwise covariance assumptions, for $`n>0` and $`a>0`,

$$`P(|\overline X_n-\mu|\geq a)\leq\frac{v}{a^2 n}.`

*Proof.* Apply Chebyshev's inequality to the sample average itself. Its mean is $`\mu`, so the deviation is centered exactly where required. Its variance is $`v/n`, giving the upper estimate $`(v/n)/a^2`. Interchanging the two positive divisors yields the displayed expression.

*Reading note.* This is a guarantee for each finite experiment. We have not taken any limit yet.
-/

theorem meanTail (m : Law Ω) (X : ℕ → Ω → ℝ) {n : ℕ} (h : 0 < n)
    (u v : ℝ) (U : ∀ j < n, m.avg (X j) = u)
    (V : ∀ j < n, m.variance (X j) = v)
    (C : ∀ j k, j < k → k < n → m.cov (X j) (X k) = 0)
    {a : ℝ} (ha : 0 < a) :
    m.dev (sampleAvg X n) u a ≤ (v / a^2) / n := by
  have b := cheb m (sampleAvg X n) ha
  rw [unbiased m X h u U, meanRisk m X n v V C, div_right_comm] at b
  exact b

/-!
### Example 23.7 — Two thousand observations

Evaluate the finite upper bound when $`v=1/4`, $`a=1/20` and $`n=2000`.

*Solution.* The tolerance squared is $`1/400`. Dividing the variance by this number gives $`(1/4)400=100`. One final division by the sample size yields

$$`\frac{100}{2000}=\frac1{20}.`

Whenever the hypotheses of the finite guarantee hold with these parameters, the probability of a deviation of at least $`1/20` is at most $`1/20`. The code evaluates the bound exactly.

*Reading note.* Here the numerical tolerance and the allowed probability happen to coincide. Conceptually one measures error size and the other measures frequency.
-/

theorem batchSize : ((1/4:ℝ) / (1/20)^2) / 2000 = 1/20 := by
  norm_num

/-!
### Exercise 23.8 — Solving for a batch size

For positive $`n,a,b` and real $`v`, solve $`(v/a^2)/n\leq b` for $`n`. Regard $`n` as real for this algebraic step.

*Hint.* Identify the signs of all factors before clearing denominators.

*Solution.* Multiply the given inequality by the positive number $`na^2`. It becomes $`v\leq bna^2`. Now divide by $`a^2 b>0` to obtain $`v/(a^2b)\leq n`. Each operation is reversible, so the two conditions are equivalent.

For a batch one selects a positive integer satisfying this lower bound. If the threshold is fractional the next higher integer suffices.

*Reading note.* This solves the inequality on our guarantee. It need not give the smallest sample size that works for a particular distribution.
-/

theorem sufficient (v a b n : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hn : 0 < n) :
    (v / a^2) / n ≤ b ↔ v / (a^2 * b) ≤ n := by
  rw [div_le_iff₀ hn, div_le_iff₀ (sq_pos_of_pos ha),
    div_le_iff₀ (by positivity : 0 < a^2 * b)]
  ring_nf

/-!
### Exercise 23.9 — A second design

Find the smallest positive integer $`n` making the upper bound at most $`1/10` when $`v=2` and $`a=3/10`.

*Hint.* Compare the resulting fraction with the two integers on either side.

*Solution.* The design threshold is $`2/((3/10)^2(1/10))=2000/9`. Since $`9\cdot222=1998` and $`9\cdot223=2007`, the smallest integer at least this large is $`223`.

The Lean result checks that $`223` reaches the threshold and every smaller natural number falls below it, so minimality follows directly from the preceding design equivalence.

*Reading note.* Rounding down would lose the promised tolerance guarantee even though the numerical difference looks small.
-/

theorem smallestBatch :
    (2:ℝ) / ((3/10)^2 * (1/10)) ≤ 223 ∧
    ∀ n : ℕ, n < 223 → (n : ℝ) < 2 / ((3/10)^2 * (1/10)) := by
  constructor
  · norm_num
  · intro n hn
    have le : (n : ℝ) ≤ 222 := by exact_mod_cast (show n ≤ 222 by omega)
    norm_num
    linarith

/-!
### Workshop 23.10 — The weak law for a sequence of batches

For each $`n`, take a finite experiment and a batch of $`n` variables. Assume a common mean $`\mu` and variance $`v` across all batches, with zero pairwise covariance within each. For every $`a>0`, prove that the deviation probabilities tend to zero.

*Hint.* Trap the sequence between zero and a constant divided by the batch size.

*Solution.* Write $`d_n=P(|\overline X_n-\mu|\geq a)`. For all $`n>0` the finite estimate gives $`0\leq d_n\leq(v/a^2)/n`. The upper sequence tends to zero because its numerator is fixed. The squeeze theorem gives $`d_n\to0`. An initial value at zero cannot affect this limit.

*Reading note.* No joint law across different sample sizes is needed. This statement concerns the separate probabilities.
-/

theorem weakLaw {S : ℕ → Type} [∀ n, Fintype (S n)]
    (m : ∀ n, Law (S n)) (X : ∀ n, ℕ → S n → ℝ) (u v : ℝ)
    (U : ∀ n, ∀ j < n, (m n).avg (X n j) = u)
    (V : ∀ n, ∀ j < n, (m n).variance (X n j) = v)
    (C : ∀ n j k, j < k → k < n → (m n).cov (X n j) (X n k) = 0)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => (m n).dev (sampleAvg (X n) n) u a)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_const_div_atTop_nhds_zero_nat (v/a^2))
    (Eventually.of_forall fun n => massPos (m n) _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact meanTail (m n) (X n) hn u v (U n) (V n) (C n) ha

/-!
## 24. Finite Markov chains

A server may be idle or busy. Forecasting tomorrow's load from today's state is convenient. When does this simplification make sense? If a busy server near the end of a long job behaves differently from one that just started, include the job's age in the state.

A time-homogeneous Markov chain has a finite state set $`S` here. Given any history of positive probability ending at $`i`, the probability of next visiting $`j` is a fixed number $`K(i,j)`. Each row of this transition matrix is a law, meaning a nonnegative function with sum one. A starting law $`\mu` is a row vector. In Lean, $`rowLaw` checks the same two conditions as $`Law` while leaving the weights separate from the proofs.

Split tomorrow's event by today's state. The contribution from $`i` to $`j` is $`\mu(i)K(i,j)`, which vanishes if the starting state is impossible. Summing these contributions defines the update $`(\mu K)(j)`. We work directly with these updates, which let us forecast one-time distributions without enumerating paths.

*Scope.* Finite state space, row-vector laws and a fixed one-step transition rule.
-/

/-!
### Lemma 24.1 — Conservation of mass

Suppose each row of $`K` is a law on a finite set. For any real weights $`\mu`, the update preserves their total, even if some weights are negative.

$$`\sum_j(\mu K)(j)=\sum_i\mu(i).`

*Proof.* Picture a table whose entry in row $`i` and column $`j` is the weight transferred from $`i` to $`j`. Adding the column totals gives the left side. Add the row totals instead. Since the set is finite we can exchange the sums without any convergence assumption.

$$`\sum_i\sum_j\mu(i)K(i,j)=\sum_i\mu(i)\sum_jK(i,j).`

Each inner sum on the right is one. Multiplying by one leaves exactly the original weight in row $`i`.

*Reading note.* The calculation uses only the row totals. Nonnegativity will matter when interpreting the entries as probabilities.
-/

def rowLaw {S : Type*} [Fintype S] (p : S → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def rowKernel {S : Type*} [Fintype S] (K : S → S → ℝ) : Prop :=
  ∀ i, rowLaw (K i)

def rowStep {S : Type*} [Fintype S] (p : S → ℝ) (K : S → S → ℝ)
    (j : S) : ℝ := ∑ i, p i * K i j

lemma rowStep_sum {S : Type*} [Fintype S] (p : S → ℝ)
    {K : S → S → ℝ} (h : rowKernel K) :
    ∑ j, rowStep p K j = ∑ i, p i := by
  unfold rowStep
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← mul_sum, (h i).2, mul_one]

/-!
### Theorem 24.2 — Forecasts at every horizon

Start with a law $`\mu` and a transition matrix $`K`. Define $`\mu_0=\mu` and $`\mu_{n+1}=\mu_n K`. For every integer $`n\geq 0`, $`\mu_n` is a law.

*Proof.* Induct on the number of updates. At time zero the assertion is precisely the assumption on the initial vector. Now suppose $`\mu_n` is a law. For each fixed destination $`j` the next probability is

$$`\mu_{n+1}(j)=\sum_i\mu_n(i)K(i,j).`

Every term multiplies a nonnegative current probability by a nonnegative transition probability. Thus the sum is nonnegative. By conservation of mass its sum over all destinations equals the sum of $`\mu_n`, which is one. These two properties complete the induction.

*Reading note.* The proof works even if a state becomes unreachable after a single step. Zero entries create no divisions.
-/

def rowRun {S : Type*} [Fintype S] (p : S → ℝ) (K : S → S → ℝ) :
    ℕ → S → ℝ
  | 0 => p
  | n + 1 => rowStep (rowRun p K n) K

theorem rowRun_law {S : Type*} [Fintype S] {p : S → ℝ}
    {K : S → S → ℝ} (hp : rowLaw p) (hK : rowKernel K) (n : ℕ) :
    rowLaw (rowRun p K n) := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [rowRun]
    exact ⟨fun j => sum_nonneg fun i _ =>
      mul_nonneg (ih.1 i) ((hK i).1 j), (rowStep_sum _ hK).trans ih.2⟩

/-!
### Theorem 24.3 — Two transitions as one

For arbitrary real $`\mu,K,L` on a finite state set, define $`(KL)(i,j)=\sum_k K(i,k)L(k,j)`. Updating first by $`K`, then by $`L`, gives $`\mu(KL)`.

*Proof.* Fix the final state $`j`. The second update sums over intermediate states $`k`. Expand the first update inside it and distribute $`L(k,j)`.

$$`((\mu K)L)(j)=\sum_k\sum_i\mu(i)K(i,k)L(k,j).`

Reverse the finite sums. In the sum over $`k`, $`\mu(i)` is constant. Factor it out and recognize $`(KL)(i,j)` in the remaining sum. Summing over $`i` yields the desired entry of $`\mu(KL)`. Equality at every $`j` is equality of the two vectors.

*Reading note.* In a Markov model, each intermediate state contributes an entire route. Multiplying corresponding matrix entries would miss routes through other states.
-/

def rowProduct {S : Type*} [Fintype S] (K L : S → S → ℝ)
    (i : S) : S → ℝ := rowStep (K i) L

theorem rowStep_assoc {S : Type*} [Fintype S] (p : S → ℝ)
    (K L : S → S → ℝ) :
    rowStep (rowStep p K) L = rowStep p (rowProduct K L) := by
  funext j
  simp only [rowProduct, rowStep, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-!
### Example 24.4 — A server with two states

Use $`0` for idle and $`1` for busy. Let $`a` be the probability of becoming busy from idle and $`b` the probability of becoming idle from busy. Verify that $`K` is a transition matrix whenever $`a,b\in[0,1]`.

$$`K=\begin{pmatrix}1-a&a\\b&1-b\end{pmatrix}.`

*Solution.* An idle server either stays idle or becomes busy. The two entries are nonnegative because $`a\leq1` and $`a\geq0`, and their sum is $`(1-a)+a=1`. The busy row uses $`b\geq0` and $`b\leq1`, and its total is $`b+(1-b)=1`.

These checks cover all rows because the state set contains exactly two elements. Lean represents idle by false and busy by true. Its finite sum over booleans lists true first, reversing the printed order but preserving the row total.

*Reading note.* The sum $`a+b` may exceed one. These two probabilities refer to different starting states.
-/

def serverK (a b : ℝ) (i j : Bool) : ℝ :=
  if i then (if j then 1 - b else b) else (if j then a else 1 - a)

theorem serverK_valid {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : rowKernel (serverK a b) := by
  intro i
  constructor
  · intro j
    cases i <;> cases j <;> simp [serverK, ha.1, ha.2, hb.1, hb.2]
  · cases i <;> simp [serverK]

/-!
### Exercise 24.5 — Composing stochastic matrices

Prove that if $`K` and $`L` are transition matrices on the same finite set, then $`KL` is also a transition matrix.

*Hint.* Treat row $`i` of $`K` as a starting distribution and run one step with $`L`.

*Solution.* Fix a starting state $`i`. The row $`K(i,\cdot)` is a law because $`K` is stochastic. The forecast theorem says that one update of this law by $`L` gives another law. Its entry at $`j` equals

$$`\sum_k K(i,k)L(k,j)=(KL)(i,j).`

Thus every entry of row $`i` is nonnegative and its total is one. Since the choice of $`i` was arbitrary, the defining conditions hold for every row of the product.

*Reading note.* The matrices may differ. This is useful when the rule on weekdays differs from the one on weekends.
-/

theorem rowProduct_valid {S : Type*} [Fintype S]
    {K L : S → S → ℝ} (hK : rowKernel K) (hL : rowKernel L) :
    rowKernel (rowProduct K L) := by
  intro i
  exact rowRun_law (hK i) hL 1

/-!
### Exercise 24.6 — A single number to track

Assign weights $`1-x,x` to idle and busy. Show that after one server update the busy weight is $`a+(1-a-b)x`. The identity holds for all real $`a,b,x`.

*Hint.* A busy destination has two possible origins. Multiply along each incoming route and then add.

*Solution.* The server begins busy with weight $`x`. To remain busy, it must avoid a switch to idle, contributing $`x(1-b)`. From idle the route contributes $`(1-x)a`. Combine the two contributions and collect terms in $`x`.

$$`x(1-b)+(1-x)a=a+x-ax-bx=a+(1-a-b)x.`

The identity uses no positivity. In the probability model, $`x,a,b` all lie between zero and one and the initial weights sum to one.

*Reading note.* The coefficient of $`x` measures how much the previous forecast matters. If $`a+b=1`, the new forecast equals $`a` for every starting law.
-/

def busyLaw (x : ℝ) (i : Bool) : ℝ := if i then x else 1 - x

theorem server_busy (a b x : ℝ) :
    rowStep (busyLaw x) (serverK a b) true = a + (1 - a - b) * x := by
  simp [rowStep, serverK, busyLaw]
  ring

/-!
### Workshop 24.7 — Two inspections later

A server starts idle. At each inspection it switches from idle to busy with probability $`1/4` and from busy to idle with probability $`1/2`. Find the probability that it is busy at the second inspection.

*Hint.* Write the state immediately after the first inspection on each branch. The two branches use different second-step probabilities.

*Solution.* After one inspection the server is idle with probability $`3/4` and busy with probability $`1/4`. An idle server becomes busy with probability $`1/4`, while a busy one stays busy with probability $`1-1/2=1/2`.

The two possible intermediate states are disjoint. The Markov assumption makes the second transition depend only on this intermediate state. Therefore the required probability is

$$`\frac34\frac14+\frac14\frac12=\frac{3}{16}+\frac{2}{16}=\frac5{16}.`

*Reading note.* Requiring two switches would end the path in the idle state. The event here asks only where the server ends.
-/

theorem server_second_check :
    rowRun (busyLaw 0) (serverK (1/4) (1/2)) 2 true = 5/16 := by
  norm_num [rowRun, rowStep, Fintype.sum_bool, busyLaw, serverK]

/-!
## 25. Equilibrium and convergence

Imagine observing a server for a week and seeing its busy probability settle. Is the apparent stability an accident of the starting law? A stationary law $`\pi` for a transition matrix $`K` satisfies $`\pi K=\pi`. Convergence to $`\pi` asks a separate question about what happens to forecasts from other starts.

Use the server matrix with idle-to-busy chance $`a` and busy-to-idle chance $`b`, both in $`[0,1]`. Write $`v(x)=(1-x,x)` and $`T(x)=a+(1-a-b)x`. Instead of multiplying large matrix powers, follow the error relative to a fixed point of $`T`.

Here convergence of the busy probability to $`u` means that for every positive tolerance, all sufficiently late forecasts lie within that tolerance of $`u`. Lean expresses this limit with the filter of late natural numbers and the neighborhoods of $`u`. Several intermediate identities apply to arbitrary real parameters as well.

*Scope.* Two-state chains. Algebraic identities extend beyond probability parameters.
-/

/-!
### Lemma 25.1 — Reconstructing the whole row

For all real $`a,b,x`, one update of the vector $`v(x)` with the server matrix is the entire vector $`v(T(x))`, where $`T(x)=a+(1-a-b)x`.

*Proof.* Compare the coordinates separately. The busy coordinate is $`T(x)` by the two-route computation. To be idle after one step, a server either starts busy and switches or starts idle and stays there. Thus the idle weight is

$$`xb+(1-x)(1-a)=1-a-(1-a-b)x=1-T(x).`

These two identities establish equality at every possible destination. Lean uses function extensionality, which replaces an equality of functions by the task of comparing values on an arbitrary input.

*Reading note.* Knowing the busy coordinate alone would leave the other coordinate unrestricted in a general pair of weights. The initial weights sum to one here.
-/

lemma server_vector (a b x : ℝ) :
    rowStep (busyLaw x) (serverK a b) =
      busyLaw (a + (1 - a - b) * x) := by
  funext i
  cases i with
  | false =>
    simp [rowStep, busyLaw, serverK]
    ring
  | true => exact server_busy a b x

/-!
### Theorem 25.2 — Solving the balance equation

Suppose $`a+b>0`. Among vectors of the form $`v(x)` with real $`x`, the update leaves $`v(x)` fixed exactly when $`x=a/(a+b)`.

*Proof.* Compare the busy coordinates of the old and new vectors. At a fixed point the equation reads $`a+(1-a-b)x=x`. Subtract $`x` and collect terms to obtain

$$`x(a+b)=a.`

Since $`a+b` is positive, divide by it to obtain the proposed value. Conversely, if $`x=a/(a+b)`, multiplication gives $`x(a+b)=a`. Reverse the rearrangement to obtain $`T(x)=x`. The vector update lemma now gives $`v(T(x))=v(x)`, proving the converse for both coordinates.

*Reading note.* The excluded case $`a=b=0` has no switching. Both states retain their initial weights.
-/

theorem server_fixed {a b : ℝ} (h : 0 < a + b) (x : ℝ) :
    rowStep (busyLaw x) (serverK a b) = busyLaw x ↔ x = a / (a + b) := by
  rw [server_vector, eq_div_iff h.ne']
  constructor
  · intro he
    have q := congrFun he true
    simp only [busyLaw, if_true] at q
    linarith
  · intro he
    congr 1
    linarith

/-!
### Exercise 25.3 — Is the fixed point a law?

For nonnegative $`a,b` with $`a+b>0`, show that $`v(a/(a+b))` is a probability law.

*Hint.* Compare the numerator with the positive denominator before checking both coordinates.

*Solution.* Set $`u=a/(a+b)`. The numerator is nonnegative, so dividing by $`a+b>0` gives $`u\geq0`. Also $`a\leq a+b` because $`b\geq0`. Division by the same positive number gives $`u\leq1`.

The busy coordinate is $`u\geq0`. The idle coordinate is $`1-u\geq0`. Finally the sum is $`u+(1-u)=1`, so these values define a law. If one switching rate is zero, one coordinate may be zero. The definition of a law permits this.

*Reading note.* Together with the balance equation this supplies a stationary probability vector for the server model when its switching probabilities are valid.
-/

theorem server_equilibrium_law {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 0 < a + b) : rowLaw (busyLaw (a / (a + b))) := by
  have hlo := div_nonneg ha h.le
  have hhi : a / (a + b) ≤ 1 := (div_le_one h).mpr (by linarith)
  constructor
  · intro i
    cases i <;> simp [busyLaw, hlo, hhi]
  · simp [busyLaw]

/-!
### Theorem 25.4 — An exact forecast for every time

Let $`u(a+b)=a` and write $`r=1-a-b`. For real $`x,a,b,u` and every $`n\geq0`, the forecast from $`v(x)` after $`n` updates equals

$$`v\big(u+r^n(x-u)\big).`

*Proof.* At $`n=0`, $`r^0=1`, so the formula gives $`v(x)`. Suppose it holds after $`n` updates. Put $`e=r^n(x-u)`. The next update replaces $`u+e` by

$$`a+r(u+e)=(a+ru)+re=u+re.`

The last equality uses $`u(a+b)=a`. Substituting for $`e` and combining powers gives $`u+r^{n+1}(x-u)`. The vector update lemma applies to both coordinates, completing the induction.

*Reading note.* The formula also covers $`r=0`. The zeroth power convention gives the initial value even in that case.
-/

theorem server_forecast (a b x u : ℝ) (hu : u * (a + b) = a) (n : ℕ) :
    rowRun (busyLaw x) (serverK a b) n =
      busyLaw (u + (1 - a - b)^n * (x - u)) := by
  induction n with
  | zero => simp [rowRun]
  | succ n ih =>
    rw [rowRun, ih, server_vector, pow_succ]
    congr 1
    linarith

/-!
### Theorem 25.5 — When the starting law washes out

If $`0<a+b<2`, the busy coordinate from any real starting weight $`x` converges to $`u=a/(a+b)`.

*Proof.* Put $`r=1-a-b`. The two strict bounds on the sum give $`-1<r<1`, hence $`|r|<1`. The geometric sequence $`r^n` tends to zero. To see the decay for $`0<|r|<1`, write $`1/|r|=1+c` with $`c>0`. Then $`(1+c)^n\geq1+nc`, so $`|r|^n\leq1/(1+nc)`. For $`r=0` the powers vanish from the first update.

Multiply the geometric limit by the constant $`x-u` and add $`u`. The exact forecast identifies this sequence with the busy probability, and its limit is $`u+0=u`.

*Reading note.* Lean uses the geometric limit theorem and continuity of multiplication and addition. A negative multiplier alternates the sign of the error.
-/

theorem server_limit (a b x : ℝ) (hl : 0 < a + b) (hh : a + b < 2) :
    Tendsto (fun n => rowRun (busyLaw x) (serverK a b) n true)
      atTop (𝓝 (a / (a + b))) := by
  let u := a / (a + b)
  have hu : u * (a + b) = a := div_mul_cancel₀ _ hl.ne'
  have hr : |1 - a - b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr
  simp only [server_forecast a b x u hu, busyLaw, if_true]
  simpa [u] using (hp.mul_const (x - u)).const_add u

/-!
### Example 25.6 — From idle to one third

A server starts idle and has switching probabilities $`a=1/4` and $`b=1/2`. Show that its busy probability at inspection $`n` is $`(1-(1/4)^n)/3`.

*Solution.* The stationary busy probability is $`u=(1/4)/(3/4)=1/3`. The error multiplier is $`r=1-1/4-1/2=1/4`. The initial busy weight is zero, so its signed error is $`-1/3`. Insert these values into the exact forecast.

$$`u+r^n(0-u)=\frac13-\frac13\left(\frac14\right)^n.`

Factoring out $`1/3` gives the claimed expression. At time zero the expression vanishes. At time two it gives $`(1-1/16)/3=5/16`, recovering the earlier two-route calculation.

*Reading note.* The factor $`1/4` describes the fraction of the current error left after an inspection. It happens to equal $`a` in this example.
-/

theorem server_from_idle (n : ℕ) :
    rowRun (busyLaw 0) (serverK (1/4) (1/2)) n true =
      (1 - (1/4 : ℝ)^n) / 3 := by
  rw [server_forecast _ _ _ (1/3) (by norm_num)]
  norm_num [busyLaw]
  ring

/-!
### Exercise 25.7 — Equilibrium without settling

Set $`a=b=1` and start idle. Prove that for each $`m\geq0` the busy weight is zero at time $`2m` and one at time $`2m+1`.

*Hint.* Group updates in pairs. A single update exchanges the two coordinates.

*Solution.* At time zero the initial row is $`v(0)`. If the row at $`2m` is $`v(0)`, the next update gives $`v(1)` and the following one returns to $`v(0)`. Since $`2(m+1)=2m+2`, induction proves the even-time row assertion for every $`m`.

One more update yields the odd-time row. Reading off the busy coordinate in each row gives the two required values.

*Reading note.* The stationary busy probability is $`1/2` by the balance equation. The constant even and odd subsequences have different limits, so the forecasts from idle do not converge to it.
-/

theorem server_alternates (m : ℕ) :
    rowRun (busyLaw 0) (serverK 1 1) (2*m) true = 0 ∧
    rowRun (busyLaw 0) (serverK 1 1) (2*m+1) true = 1 := by
  have he : rowRun (busyLaw 0) (serverK 1 1) (2*m) = busyLaw 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.mul_succ, rowRun, rowRun, ih, server_vector, server_vector]
      norm_num
  rw [rowRun, he, server_vector]
  norm_num [busyLaw]

/-!
### Workshop 25.8 — Forgetting the start

With $`a=1/4` and $`b=1/2`, compare two forecasts that begin at busy weights $`x` and $`y`. Find their signed difference at inspection $`n`.

*Hint.* Subtract the two exact forecasts before doing any numerical approximation.

*Solution.* The common equilibrium is $`u=1/3`, and both forecasts have the multiplier $`1/4`. The difference in busy weights is therefore

$$`\left[u+4^{-n}(x-u)\right]-\left[u+4^{-n}(y-u)\right].`

First the two copies of $`u` outside the powers cancel. Factor out $`4^{-n}` from the remaining terms. The two occurrences of $`-u` cancel as well, leaving $`(1/4)^n(x-y)`.

*Reading note.* This calculation compares two initial conditions under exactly the same transition rule. Comparing two different rules would generally leave separate equilibrium terms.
-/

theorem server_gap (x y : ℝ) (n : ℕ) :
    rowRun (busyLaw x) (serverK (1/4) (1/2)) n true -
    rowRun (busyLaw y) (serverK (1/4) (1/2)) n true =
      (1/4 : ℝ)^n * (x - y) := by
  rw [server_forecast _ _ x (1/3) (by norm_num),
      server_forecast _ _ y (1/3) (by norm_num)]
  norm_num [busyLaw]
  ring

/-!
## 26. Reversible sampling

Suppose a sampler should spend more time on high-weight configurations, yet its proposal mechanism favors low-weight ones. How can we correct the proposals while preserving a known target distribution? Compare the mass that tries to cross each edge in its two directions.

Let $`\pi` be a law on a finite state set, and let $`K` be a transition matrix. The quantity $`\pi(i)K(i,j)` is the mass flowing from $`i` to $`j` in one step from $`\pi`. Detailed balance requires this flow to equal $`\pi(j)K(j,i)` for every pair. A chain satisfying this condition is called reversible with respect to $`\pi`.

We will construct a Metropolis–Hastings update from a proposal matrix $`Q`. The construction uses strictly positive target masses. Proposals can have zero entries. A final example shows how resampling one coordinate from its conditional law achieves balance by a different mechanism.

*Scope.* Finite-state samplers. Detailed balance suffices for invariance.
-/

/-!
### Theorem 26.1 — Pairwise balance gives stationarity

For a finite transition matrix $`K`, if real weights $`\pi` satisfy detailed balance, then $`\pi K=\pi`. In particular, a law satisfying detailed balance is stationary.

*Proof.* Fix a destination $`j` and write down all incoming mass. Detailed balance replaces the incoming contribution from each $`i` by the outgoing contribution to that same $`i`.

$$`(\pi K)(j)=\sum_i\pi(i)K(i,j)=\sum_i\pi(j)K(j,i).`

The factor $`\pi(j)` is constant with respect to $`i`. Factor it out. The remaining sum is the total of row $`j` of $`K`, and that row sums to one. Hence the incoming mass is $`\pi(j)`. Since this holds at every destination, the whole vector is fixed.

*Reading note.* Global stationarity constrains a total at each state. Detailed balance imposes a separate equation along each edge.
-/

def inBalance {S : Type*} (p : S → ℝ) (K : S → S → ℝ) : Prop :=
  ∀ i j, p i * K i j = p j * K j i

theorem balance_invariant {S : Type*} [Fintype S]
    {p : S → ℝ} {K : S → S → ℝ} (hK : rowKernel K)
    (h : inBalance p K) : rowStep p K = p := by
  funext j
  unfold rowStep
  simp_rw [fun i => h i j]
  rw [← mul_sum, (hK j).2, mul_one]

/-!
### Lemma 26.2 — How much can cross an edge?

For a positive target $`\pi` and a proposal matrix $`Q`, let the accepted transition weight from $`i` to $`j` be

$$`A(i,j)=\frac{\min\{\pi(i)Q(i,j),\ \pi(j)Q(j,i)\}}{\pi(i)}.`

Show that $`0\leq A(i,j)\leq Q(i,j)` for every pair.

*Proof.* Each proposed flow multiplies a positive mass by a nonnegative proposal probability, so both flows are nonnegative. Their minimum is nonnegative. Dividing by the positive mass at $`i` preserves this sign.

For the upper bound, the minimum is at most the first flow $`\pi(i)Q(i,j)`. Divide by $`\pi(i)` to leave $`Q(i,j)`. In particular, if an edge is never proposed, the accepted weight vanishes.

*Reading note.* This formula specifies the combined probability of proposing and accepting a move. Its row can have total below one.
-/

def mhPart {S : Type*} (p : S → ℝ) (Q : S → S → ℝ) (i j : S) : ℝ :=
  min (p i * Q i j) (p j * Q j i) / p i

lemma mhPart_bounds {S : Type*} [Fintype S]
    {p : S → ℝ} {Q : S → S → ℝ}
    (hp : ∀ i, 0 < p i) (hQ : rowKernel Q) (i j : S) :
    0 ≤ mhPart p Q i j ∧ mhPart p Q i j ≤ Q i j := by
  constructor
  · exact div_nonneg (le_min
      (mul_nonneg (hp i).le ((hQ i).1 j))
      (mul_nonneg (hp j).le ((hQ j).1 i))) (hp i).le
  · apply (div_le_iff₀ (hp i)).mpr
    rw [mul_comm (Q i j)]
    exact min_le_left _ _

/-!
### Exercise 26.3 — Recovering the acceptance ratio

Suppose $`\pi(i)>0` and $`Q(i,j)>0`. Show that the fraction of proposals from $`i` to $`j` that are accepted is

$$`\frac{A(i,j)}{Q(i,j)}=\min\left\{1,\frac{\pi(j)Q(j,i)}{\pi(i)Q(i,j)}\right\}.`

*Hint.* Combine the two denominators. A positive divisor preserves the order of the proposed flows.

*Solution.* Write $`u=\pi(i)Q(i,j)` and $`v=\pi(j)Q(j,i)`. We need the ratio $`(\min\{u,v\}/\pi(i))/Q(i,j)`, which combines to $`\min\{u,v\}/u`.

Since $`u>0`, dividing both entries by $`u` preserves their order. Thus the quotient equals $`\min\{u/u,v/u\}=\min\{1,v/u\}`. Substitution gives the stated ratio.

*Reading note.* For a proposal of zero probability there is no conditional acceptance fraction to compute. The accepted transition weight from the preceding lemma still makes sense.
-/

theorem mh_acceptance {S : Type*} (p : S → ℝ) (Q : S → S → ℝ)
    (i j : S) (hi : 0 < p i) (hq : 0 < Q i j) :
    mhPart p Q i j / Q i j =
      min 1 (p j * Q j i / (p i * Q i j)) := by
  have h := mul_pos hi hq
  rw [mhPart, div_div]
  rw [← min_div_div_right h.le, div_self h.ne']

/-!
### Theorem 26.4 — Returning rejected mass

Let $`\pi` be strictly positive and $`Q` stochastic on a finite set. Put $`R(i)=1-\sum_k A(i,k)` and define $`K(i,j)=A(i,j)+R(i)\mathbf{1}_{i=j}`. Then $`K` is stochastic.

*Proof.* Fix $`i`. Summing the upper bounds $`A(i,k)\leq Q(i,k)` over $`k` gives $`\sum_k A(i,k)\leq1`. Therefore $`R(i)` is nonnegative. Both the accepted part and the amount added at the diagonal are nonnegative.

Exactly one destination equals $`i`. Thus the row total is $`\sum_k A(i,k)+R(i)=1` by the definition of $`R(i)`. This proves both conditions on every row.

*Reading note.* A proposal to remain in the current state counts as accepted. Rejected proposals also keep the current state.
-/

def mhStep {S : Type*} [Fintype S] [DecidableEq S]
    (p : S → ℝ) (Q : S → S → ℝ) (i j : S) : ℝ :=
  mhPart p Q i j + if i = j then 1 - ∑ k, mhPart p Q i k else 0

theorem mh_stochastic {S : Type*} [Fintype S] [DecidableEq S]
    {p : S → ℝ} {Q : S → S → ℝ}
    (hp : ∀ i, 0 < p i) (hQ : rowKernel Q) : rowKernel (mhStep p Q) := by
  intro i
  have h : ∑ k, mhPart p Q i k ≤ 1 :=
    (sum_le_sum fun k _ => (mhPart_bounds hp hQ i k).2).trans_eq (hQ i).2
  constructor
  · intro j
    apply add_nonneg (mhPart_bounds hp hQ i j).1
    split
    · exact sub_nonneg.mpr h
    · exact le_rfl
  · simp [mhStep, sum_add_distrib]

/-!
### Theorem 26.5 — Symmetric accepted flows

For positive weights $`\pi` on a finite set, the corrected rule $`K` satisfies detailed balance with $`\pi`. The identity holds algebraically for any real proposal array $`Q`.

*Proof.* If $`i=j`, the two flows are identical. For $`i\ne j` the rejection term vanishes in both directions. Multiply the accepted weight by the target mass at its starting point. That positive mass cancels the denominator to give

$$`\pi(i)K(i,j)=\min\{\pi(i)Q(i,j),\pi(j)Q(j,i)\}.`

Starting from $`j` gives the minimum of the same two numbers in reverse order. A minimum is unchanged when its inputs are exchanged, establishing the flow identity.

*Reading note.* Keeping the case $`i=j` separate avoids having to simplify the entire row of rejection weights.
-/

theorem mh_balanced {S : Type*} [Fintype S] [DecidableEq S]
    {p : S → ℝ} (hp : ∀ i, 0 < p i) (Q : S → S → ℝ) :
    inBalance p (mhStep p Q) := by
  intro i j
  by_cases h : i = j
  · subst j
    rfl
  · simp only [mhStep, if_neg h, if_neg (Ne.symm h), add_zero, mhPart]
    rw [mul_div_cancel₀ _ (hp i).ne', mul_div_cancel₀ _ (hp j).ne']
    exact min_comm _ _

/-!
### Corollary 26.6 — Sampling from the target law

For a strictly positive target law $`\pi` and a finite proposal matrix $`Q`, starting from $`\pi` gives the same law at time $`n` under the Metropolis–Hastings rule for every $`n\geq0`. The fixed-vector identity holds even for unnormalized positive weights.

*Proof.* The corrected matrix is stochastic by the rejection calculation. The accepted-flow theorem establishes detailed balance for that same matrix. Therefore one update of the target reproduces it by the balance theorem.

Start the induction at time zero, where no transitions have occurred. If the current weights are $`\pi`, applying the one-step identity shows that the next weights are also $`\pi`. Induction now gives the conclusion at every horizon.

*Reading note.* This argument starts the chain at the target. It gives no bound on the time needed to approach the target from an arbitrary state.
-/

theorem mh_preserves {S : Type*} [Fintype S] [DecidableEq S]
    {p : S → ℝ} {Q : S → S → ℝ}
    (hp : ∀ i, 0 < p i) (hQ : rowKernel Q) (n : ℕ) :
    rowRun p (mhStep p Q) n = p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rowRun, ih]
    exact balance_invariant (mh_stochastic hp hQ) (mh_balanced hp Q)

/-!
### Example 26.7 — A sampler that always proposes a switch

On the idle and busy states use target masses $`3/4` and $`1/4`. Always propose the opposite state. Compute both transition probabilities out of idle under the corrected rule.

*Solution.* For an idle-to-busy move, the two proposed flows are $`(3/4)\cdot1` and $`(1/4)\cdot1`. Their minimum is $`1/4`. Divide by the idle mass $`3/4` to get the accepted transition probability $`1/3`.

There is no proposal from idle to idle, so the accepted self-transition weight is zero. The rejected portion is $`1-1/3=2/3`, all assigned back to idle. The corrected idle row is therefore $`(2/3,1/3)`.

*Reading note.* A chain can remain still even when its proposal mechanism always tries to move. The repeated observation carries information about the target.
-/

theorem mh_switch_example :
    mhStep (busyLaw (1/4)) (serverK 1 1) false true = 1/3 ∧
    mhStep (busyLaw (1/4)) (serverK 1 1) false false = 2/3 := by
  norm_num [mhStep, mhPart, serverK, busyLaw, Fintype.sum_bool, min_def]

/-!
### Exercise 26.8 — A resampling kernel

Let $`X,Y` have finite state sets. For each $`x` let $`q_x` be a law on the second set. A Gibbs update keeps the first coordinate and redraws the second with law $`q_x`. Show this rule is stochastic.

*Hint.* In the sum over all destination pairs $`(u,v)`, sum first over $`v` and separate the case $`u=x`.

*Solution.* For a start $`(x,y)` the transition weight to $`(u,v)` is $`q_x(v)` when $`u=x` and zero otherwise. Both possible values are nonnegative. The sum over all pairs can be grouped by the first coordinate.

$$`\sum_u\sum_v \mathbf{1}_{u=x}q_x(v)=\sum_u\mathbf{1}_{u=x}\sum_v q_x(v).`

Every term with $`u\ne x` vanishes. The single surviving term is the total of $`q_x`, which is one. Hence each row is a law.

*Reading note.* A single update of this type cannot explore other first coordinates. A full sampling scheme may change which coordinate is refreshed.
-/

def gibbsY {X Y : Type*} [DecidableEq X] (q : X → Y → ℝ)
    (i j : X × Y) : ℝ := if i.1 = j.1 then q i.1 j.2 else 0

theorem gibbsY_valid {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] {q : X → Y → ℝ} (hq : ∀ x, rowLaw (q x)) :
    rowKernel (gibbsY q) := by
  intro i
  constructor
  · intro j
    unfold gibbsY
    split
    · exact (hq i.1).1 _
    · exact le_rfl
  · rw [Fintype.sum_prod_type, sum_comm]
    simpa [gibbsY] using (hq i.1).2

/-!
### Workshop 26.9 — Why a Gibbs update balances

Factor a joint law as $`\pi(x,y)=m(x)q_x(y)` using a marginal law $`m` and conditional laws $`q_x`. Show that resampling the second coordinate satisfies detailed balance. The identity itself holds for arbitrary real arrays $`m,q`.

*Hint.* Compare the first coordinates of the two states before expanding the products.

*Solution.* If the first coordinates differ, neither direction of travel is possible, and both weighted flows are zero. Otherwise the states have the form $`(x,y)` and $`(x,v)`. The forward flow is

$$`m(x)q_x(y)q_x(v).`

For the reverse flow the initial mass is $`m(x)q_x(v)` and the transition probability is $`q_x(y)`. The three factors are identical up to their order, so the flows agree.

*Reading note.* There is no division by a marginal mass. If a first coordinate has zero probability, any chosen conditional law there produces the same zero flows.
-/

theorem gibbsY_balance {X Y : Type*} [DecidableEq X]
    (m : X → ℝ) (q : X → Y → ℝ) :
    inBalance (fun i => m i.1 * q i.1 i.2) (gibbsY q) := by
  rintro ⟨x, y⟩ ⟨u, v⟩
  by_cases h : x = u
  · subst u
    simp [gibbsY]
    ring
  · simp [gibbsY, h, Ne.symm h]

/-!
## 27. A walk between barriers

A token starts at $`i` on the integer line from $`0` to $`N`, with $`N>0`. At an interior site it moves left or right with equal probability, independently of previous moves. The first visit to either endpoint stops the walk. How often does it reach $`N` first? How long does it move?

Solve both questions with one reward rule. Pay $`c\geq0` per move and a bonus $`b\geq0` for reaching $`N`. With a deadline of $`n` moves, let $`V_n(i)` be the expected reward. At deadline zero only a token already at $`N` receives a bonus. At a positive deadline, interior sites earn $`c` immediately and then average the two shorter forecasts. Endpoints keep their fixed payouts.

Define the infinite-horizon value by the supremum of these finite expectations. Setting $`(b,c)=(1,0)` gives the increasing limit of probabilities of a win by the deadline. Setting $`(b,c)=(0,1)` gives mean duration, defined through the expectations of the truncated move counts.

*Scope.* Fair steps with absorbing barriers. Rewards use finite recursions and limits.
-/

/-!
### Example 27.1 — Two moves to win

With barriers at $`0` and $`3`, start at $`1`. Compute the chance of hitting the upper barrier within two moves and the mean number of moves actually taken before absorption or the two-move deadline.

*Solution.* Of the first moves, half go directly to zero. On this branch there is no win and the token makes one move. Otherwise the token reaches $`2` and makes a second move. The conditional chance of winning on this branch is $`1/2`.

Thus the win probability is $`(1/2)(1/2)=1/4`. For the move count, averaging the two branch lengths gives $`(1+2)/2=3/2`. Encoding the bonus and the running reward separately yields both results from the same recurrence.

*Reading note.* The formal functions take all natural inputs. We use only $`0\leq i\leq N`. An interior step keeps both destinations in this interval.
-/

def walkUpdate (N : ℕ) (b c : ℝ) (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => if i + 1 = N then b else c + (v i + v (i+2)) / 2

def walkPay (N : ℕ) (b c : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun i => if i = N then b else 0
  | n + 1 => walkUpdate N b c (walkPay N b c n)

theorem walk_two_moves :
    walkPay 3 1 0 2 1 = 1/4 ∧ walkPay 3 0 1 2 1 = 3/2 := by
  norm_num [walkPay, walkUpdate]

/-!
### Lemma 27.2 — Comparing two forecasts

For $`N>0`, denote one update by $`T`. If $`v(i)\leq w(i)` on $`0\leq i\leq N`, prove that $`Tv(i)\leq Tw(i)` on the same interval for any real bonus and running reward.

*Proof.* At the lower barrier both forecasts become zero, and at the upper barrier both become $`b`. At an interior point $`i+1` the neighboring sites are $`i` and $`i+2`. Both belong to the allowed interval because $`i+1<N`.

Apply the assumption at these two sites and add. Dividing by two and adding the same constant $`c` to both sides preserves order. This gives

$$`c+\frac{v(i)+v(i+2)}2\leq c+\frac{w(i)+w(i+2)}2.`

These are exactly the updated values at $`i+1`.

*Reading note.* The comparison uses the signs of the two averaging weights. It places no sign conditions on the common reward.
-/

lemma walk_compare (N : ℕ) (b c : ℝ) {v w : ℕ → ℝ}
    (h : ∀ i ≤ N, v i ≤ w i) (j : ℕ) (hj : j ≤ N) :
    walkUpdate N b c v j ≤ walkUpdate N b c w j := by
  cases j with
  | zero => exact le_rfl
  | succ i =>
    simp only [walkUpdate]
    split
    · exact le_rfl
    · linarith [h i (by omega), h (i+2) (by omega)]

/-!
### Exercise 27.3 — Extending the deadline

For $`N>0`, $`b,c\geq0` and $`0\leq i\leq N`, show that $`V_n(i)` is nondecreasing in $`n`.

*Hint.* Compare deadlines zero and one first. Propagate this comparison through the update.

*Solution.* At either endpoint the reward is unchanged. For an interior starting site, $`V_0` is zero. Each neighbor's zero-deadline value is either zero or the nonnegative bonus. Its average with the other neighbor's value is nonnegative, and adding $`c` preserves that sign. Thus $`V_0\leq V_1` everywhere on the interval.

If $`V_n\leq V_{n+1}` everywhere, the comparison lemma gives $`TV_n\leq TV_{n+1}`. These are the forecasts with deadlines $`n+1` and $`n+2`. Induction proves every consecutive inequality and hence monotonicity.

*Reading note.* Keep all starting sites in the induction hypothesis. The next update needs two different neighbors.
-/

theorem walk_mono {N : ℕ} (hN : 0 < N) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (i : ℕ) (hi : i ≤ N) :
    Monotone (fun n => walkPay N b c n i) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing i with
  | zero =>
    have h : ∀ j, 0 ≤ walkPay N b c 0 j := by
      intro j
      simp only [walkPay]
      split
      · exact hb
      · exact le_rfl
    cases i with
    | zero => simp [walkPay, walkUpdate, hN.ne]
    | succ k =>
      change (if k+1 = N then b else 0) ≤
        walkUpdate N b c (walkPay N b c 0) (k+1)
      rw [walkUpdate]
      split
      · exact le_rfl
      · linarith [h k, h (k+2)]
  | succ n ih => exact walk_compare N b c ih i hi

/-!
### Lemma 27.4 — Guessing the solution

For $`N>0` define the candidate value $`W(i)` for real rewards $`b,c` by

$$`W(i)=c\,i(N-i)+b\,i/N.`

Show that one update leaves $`W` fixed on $`0\leq i\leq N`.

*Proof.* We have $`W(0)=0` and $`W(N)=b` since $`N` is positive. At an interior point $`j`, the average of $`j-1` and $`j+1` equals $`j`, so the linear term in $`W` survives averaging. The average of their squares is $`j^2+1`.

Expand the quadratic part as $`cNj-cj^2`. The extra one in the average of the squares decreases the average of $`W` by precisely $`c`. Adding the running reward restores $`W(j)`, as required.

*Reading note.* The fixed point is a candidate. We still have to connect it to the values obtained by increasing the deadline.
-/

def walkCurve (N : ℕ) (b c : ℝ) (i : ℕ) : ℝ :=
  c * i * (N - (i : ℝ)) + b * i / N

lemma walk_curve_fixed {N : ℕ} (hN : 0 < N) (b c : ℝ)
    (j : ℕ) (hj : j ≤ N) :
    walkUpdate N b c (walkCurve N b c) j = walkCurve N b c j := by
  cases j with
  | zero => simp [walkUpdate, walkCurve]
  | succ i =>
    rw [walkUpdate]
    split
    · next h =>
      have hn : (N : ℝ) ≠ 0 := by positivity
      rw [h]
      simp [walkCurve, hn]
    · simp only [walkCurve, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring

/-!
### Exercise 27.5 — A ceiling independent of the deadline

For $`b,c\geq0` and $`N>0`, prove that $`V_n(i)\leq W(i)` for all deadlines $`n` and all $`0\leq i\leq N`.

*Hint.* Check the inequality when $`n=0`, then apply the comparison lemma using the fixed point.

*Solution.* At deadline zero the upper endpoint has value $`b=W(N)`. At every other site the value is zero. On the allowed interval $`i` and $`N-i` are both nonnegative, so $`c\,i(N-i)` is nonnegative. The bonus term $`b\,i/N` is nonnegative as well. This establishes the base case.

Given $`V_n\leq W` on the whole interval, apply the comparison lemma to obtain $`V_{n+1}=TV_n\leq TW`. Since $`TW=W`, we recover the same upper bound for the next deadline.

*Reading note.* For a running reward of one, the trivial bound of $`n` grows with the deadline. Here the ceiling depends only on the site and barriers.
-/

theorem walk_bound {N : ℕ} (hN : 0 < N) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (n i : ℕ) (hi : i ≤ N) :
    walkPay N b c n i ≤ walkCurve N b c i := by
  induction n generalizing i with
  | zero =>
    simp only [walkPay]
    split
    · next h =>
      subst i
      have hn : (N : ℝ) ≠ 0 := by positivity
      simp [walkCurve, hn]
    · have h : (0 : ℝ) ≤ N - (i : ℝ) := sub_nonneg.mpr (by exact_mod_cast hi)
      unfold walkCurve
      positivity
  | succ n ih =>
    exact (walk_compare N b c ih i hi).trans_eq (walk_curve_fixed hN b c i hi)

/-!
### Theorem 27.6 — Removing the deadline

Let $`V(i)=\sup_{n\geq0}V_n(i)`. For $`N>0`, $`b,c\geq0` and $`0\leq i\leq N`, the finite forecasts converge to $`V(i)` as $`n` tends to infinity.

*Proof.* At a fixed starting site the set of forecasts is nonempty, since it includes the zero-deadline value. Every forecast is bounded above by $`W(i)`. Completeness of the real numbers therefore gives a finite least upper bound $`V(i)`.

Given $`\varepsilon>0`, the smaller number $`V(i)-\varepsilon` cannot be an upper bound. Choose a deadline with forecast strictly above this threshold. Monotonicity keeps every later forecast above the same threshold, and the supremum bounds it above by $`V(i)`. This is precisely convergence to $`V(i)`.

*Reading note.* In Lean, the monotone convergence theorem for real sequences takes the two ingredients proved above, monotonicity and a bound on the range.
-/

def walkValue (N : ℕ) (b c : ℝ) (i : ℕ) : ℝ :=
  ⨆ n, walkPay N b c n i

theorem walk_limit {N : ℕ} (hN : 0 < N) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (i : ℕ) (hi : i ≤ N) :
    Tendsto (fun n => walkPay N b c n i) atTop (𝓝 (walkValue N b c i)) := by
  apply tendsto_atTop_ciSup (walk_mono hN hb hc i hi)
  refine ⟨walkCurve N b c i, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact walk_bound hN hb hc n i hi

/-!
### Lemma 27.7 — Passing through the update

Under the preceding nonnegative reward assumptions with $`N>0`, the limiting forecast solves $`TV(i)=V(i)` at every site $`0\leq i\leq N`.

*Proof.* The shifted sequence $`V_{n+1}(i)` tends to $`V(i)`, since removing the first term of a convergent sequence preserves its limit. By the recurrence, this same sequence is $`TV_n(i)`.

At the endpoints the updated sequence is constant. At a site $`j+1` strictly between them, the two neighboring sequences converge to $`V(j)` and $`V(j+2)`. Addition, division by two and addition of $`c` preserve these limits. Thus $`TV_n(i)` tends to $`TV(i)` in every case. A real sequence has at most one limit, proving the equation.

*Reading note.* Only a finite average passes through this limit. No infinite sum over paths needs to change order.
-/

lemma walk_value_fixed {N : ℕ} (hN : 0 < N) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (i : ℕ) (hi : i ≤ N) :
    walkUpdate N b c (walkValue N b c) i = walkValue N b c i := by
  have ht := walk_limit hN hb hc
  have h : Tendsto (fun n => walkPay N b c (n+1) i) atTop
      (𝓝 (walkUpdate N b c (walkValue N b c) i)) := by
    cases i with
    | zero => exact tendsto_const_nhds
    | succ j =>
      by_cases hj : j+1 = N
      · simp only [walkPay, walkUpdate, if_pos hj]
        exact tendsto_const_nhds
      · simp only [walkPay, walkUpdate, if_neg hj]
        have hs := (ht j (by omega)).add (ht (j+2) (by omega))
        exact (hs.div_const 2).const_add c
  exact tendsto_nhds_unique h ((ht i hi).comp (tendsto_add_atTop_nat 1))

/-!
### Lemma 27.8 — The only zero-boundary solution

Let $`N>0` and let $`d` be a real function on the sites with $`d(0)=d(N)=0`. Suppose $`2d(j+1)=d(j)+d(j+2)` whenever $`j+1<N`. Then $`d` vanishes throughout the interval.

*Proof.* Prove $`d(i)=i\,d(1)` by two-step induction. The claim holds at zero by assumption and at one by multiplication by one. Given the claim at $`j` and $`j+1` with $`j+2\leq N`, solve for the next value.

$$`d(j+2)=2(j+1)d(1)-j\,d(1)=(j+2)d(1).`

At $`N` this yields $`N\,d(1)=0`. Positivity of $`N` forces $`d(1)=0`, so every entry vanishes. The argument works even at $`N=1` when there are no interior sites.

*Reading note.* The averaging equation forces equal increments at successive sites. The two boundary values then fix that common increment.
-/

lemma walk_zero {N : ℕ} (hN : 0 < N) (d : ℕ → ℝ)
    (h0 : d 0 = 0) (hEnd : d N = 0)
    (h : ∀ j, j+1 < N → 2 * d (j+1) = d j + d (j+2))
    (i : ℕ) (hi : i ≤ N) : d i = 0 := by
  have lin : ∀ k ≤ N, d k = k * d 1 := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simp [h0]
    | one => simp
    | more j h₁ h₂ =>
      intro hj
      push_cast at h₂ ⊢
      linarith [h j (by omega), h₁ (by omega), h₂ (by omega)]
  have hn : (N : ℝ) ≠ 0 := by positivity
  have he := (mul_eq_zero.mp ((lin N le_rfl).symm.trans hEnd)).resolve_left hn
  rw [lin i hi, he, mul_zero]

/-!
### Theorem 27.9 — The infinite-horizon reward

For $`N>0`, $`b,c\geq0` and $`0\leq i\leq N`, the infinite-horizon reward satisfies

$$`V(i)=c\,i(N-i)+b\,i/N.`

*Proof.* Subtract the candidate $`W` from the limiting value $`V` and write $`d=V-W`. Both functions are fixed by the same update. At zero they are therefore both zero, and at $`N` both equal $`b`. Thus $`d` vanishes at the two endpoints.

At $`j+1<N`, subtract the two interior equations. The running reward cancels, leaving $`2d(j+1)=d(j)+d(j+2)`. The zero-boundary lemma implies $`d(i)=0` throughout the interval. This identifies the limit with the proposed formula.

*Reading note.* Checking a proposed formula in a recurrence establishes existence. The zero-boundary argument shows why the actual limiting value must coincide with it.
-/

theorem walk_reward {N : ℕ} (hN : 0 < N) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (i : ℕ) (hi : i ≤ N) :
    walkValue N b c i = walkCurve N b c i := by
  have hV := walk_value_fixed hN hb hc
  have hW := walk_curve_fixed hN b c
  apply sub_eq_zero.mp
  apply walk_zero hN (fun j => walkValue N b c j - walkCurve N b c j)
    _ _ _ i hi
  · dsimp only
    rw [← hV 0 (by omega), ← hW 0 (by omega)]
    exact sub_self _
  · dsimp only
    rw [← hV N le_rfl, ← hW N le_rfl]
    cases N with
    | zero => omega
    | succ k => simp [walkUpdate]
  · intro j hj
    have hv := hV (j+1) hj.le
    have hw := hW (j+1) hj.le
    simp only [walkUpdate, if_neg hj.ne] at hv hw
    linarith

/-!
### Corollary 27.10 — A fair gambler's chance

With barriers $`0` and $`N>0`, the probability of reaching $`N` before zero from a site $`0\leq i\leq N` is $`i/N`, where the probability is the limit of the chances of winning by a finite deadline.

*Proof.* Set the running reward to zero. Give a bonus of one precisely when the token arrives at $`N`, including a start at $`N`. The truncated reward is now an indicator of a win by the deadline, so its expectation is the chance of that event.

The infinite-horizon reward takes the increasing limit of those probabilities. In the reward formula the quadratic term vanishes, and the bonus term is $`1\cdot i/N=i/N`.

*Reading note.* This reasoning allows arbitrary waiting before a win. It does not impose a fixed number of moves. Starting at the lower endpoint gives probability zero and starting at the upper endpoint gives one.
-/

theorem walk_win {N : ℕ} (hN : 0 < N) (i : ℕ) (hi : i ≤ N) :
    walkValue N 1 0 i = (i : ℝ) / N := by
  rw [walk_reward hN zero_le_one le_rfl i hi]
  simp [walkCurve]

/-!
### Corollary 27.11 — Mean time to absorption

Let $`\tau` be the first time a barrier is reached for the fair walk from $`0\leq i\leq N` with $`N>0`. Its mean duration, defined as the supremum of the means of $`\min(\tau,n)` over natural $`n`, is $`i(N-i)`.

*Proof.* Give a running reward of one for each move and set the bonus to zero. If the walk reaches a barrier before the deadline, the total paid is the number of moves until then. Otherwise it receives one for each of the $`n` moves. Thus the finite reward is exactly the truncated duration.

In the infinite-horizon formula substitute $`b=0` and $`c=1`. The linear term disappears, and the quadratic part becomes $`i(N-i)`. This equals zero at either barrier.

*Reading note.* The duration concerns both exits. Conditioning on a specific exit would change the question and would require another argument.
-/

theorem walk_duration {N : ℕ} (hN : 0 < N) (i : ℕ) (hi : i ≤ N) :
    walkValue N 0 1 i = i * (N - (i : ℝ)) := by
  rw [walk_reward hN le_rfl zero_le_one i hi]
  simp [walkCurve]

/-!
### Workshop 27.12 — Two starting sites, one duration

Two players walk independently with barriers at $`0` and $`5`. One starts at $`2`, the other at $`3`. Find each player's chance of reaching $`5` before $`0` and each mean duration.

*Hint.* Separate the indicators of success from the move counts. Compare how reflection acts on the two formulas.

*Solution.* The first player is two of the five units from the lower barrier. The winning probability is $`2/5`. The reflected position $`3` gives the other player probability $`3/5`. Reflection exchanges a favorable direction with an unfavorable one.

For mean durations the products are $`2(5-2)=6` and $`3(5-3)=6`. Reflection only interchanges these two factors, so the two starting sites yield the same mean duration despite their different prospects of reaching the upper barrier.

*Reading note.* Independence between the players is immaterial for these four separate quantities. Nothing in the computation compares their actual finishing times on the same trial.
-/

theorem walk_reflected :
    walkValue 5 1 0 2 = 2/5 ∧ walkValue 5 1 0 3 = 3/5 ∧
    walkValue 5 0 1 2 = 6 ∧ walkValue 5 0 1 3 = 6 := by
  rw [walk_win (by decide : 0 < 5) 2 (by decide),
      walk_win (by decide : 0 < 5) 3 (by decide),
      walk_duration (by decide : 0 < 5) 2 (by decide),
      walk_duration (by decide : 0 < 5) 3 (by decide)]
  norm_num

end Chance
