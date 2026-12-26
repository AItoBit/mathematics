import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option doc.verso true

noncomputable section
namespace Survey

/-!
# Sampling Techniques

Read each statement first. For a problem, pause at the hint and try to construct the argument. Each solution is followed by its formal proof.

*1.* Design averages. *2.* Simple random samples. *3.* Variance without replacement. *4.* Proportions and sample size. *5.* Stratified allocation. *6.* Ratio estimation. *7.* Difference and regression estimation. *8.* Systematic sampling. *9.* Clusters of unequal sizes. *10.* Two-stage sampling. *11.* Nonresponse and bias. *12.* Calibration and unequal inclusion.
-/

/-!
## 1. Design averages

Suppose three possible samples would give three different estimates of a town's total electricity use. Before drawing the sample we can compare the estimates with the true total in a small test population. To judge the sampling procedure fairly we must account for the chance of each sample.

A finite population $`U` consists of units with fixed values $`y_i`. A design has a finite set $`\Omega` of possible outcomes and a probability $`p_s\ge0` for each outcome $`s`, with $`\sum_s p_s=1`. An outcome may record an entire sample. An estimator $`T` is a rule assigning a number $`T_s` to each outcome. The design expectation is $`E_pT=\sum_s p_sT_s`.

An estimator is design unbiased for a target $`\theta` when $`E_pT=\theta`. We keep randomness in the selection procedure. Some algebraic results hold for any real weights, so the proofs request normalization only where it is used.

*Scope.* Finite sums over possible samples. Population values stay fixed.
-/

/-!
### Lemma 1.1 — Repeating a constant

Suppose $`\sum_s p_s=1`. A rule reports the same number $`c` on every outcome. Show its design expectation equals $`c`.

*Proof.* Write the expectation by listing the contribution from each outcome. Every term is $`p_sc`. The number $`c` is independent of the outcome, so distributivity gives

$$`\sum_s p_sc=\left(\sum_s p_s\right)c=1\cdot c=c.`

This computation works for a positive, negative or zero constant. Only the sum of the weights matters here.

*Reading note.* Applying the result with $`c=1` gives a quick check on a proposed table of probabilities. The expected value of a guaranteed unit payment must be one.
-/

section
variable {Ω U : Type*} [Fintype Ω] [Fintype U]

def designMean (p t : Ω → ℝ) : ℝ := ∑ s, p s * t s

lemma meanConstant (p : Ω → ℝ) (hp : ∑ s, p s = 1) (c : ℝ) :
    designMean p (fun _ => c) = c := by
  rw [designMean, ← Finset.sum_mul, hp, one_mul]

/-!
### Exercise 1.2 — Changing units

If $`a` is a fixed real number and $`T` an estimator, show $`E_p(aT)=aE_pT`.

*Hint.* Compare the summand in the expectation with the corresponding summand after distributing the outside factor.

*Solution.* For outcome $`s` the contribution to $`E_p(aT)` is $`p_s(aT_s)`. By commutativity and associativity of multiplication it equals $`a(p_sT_s)`. Summing gives

$$`E_p(aT)=\sum_s a(p_sT_s)=a\sum_s p_sT_s=aE_pT.`

A fixed conversion factor therefore has the same effect before and after averaging over samples.

*Reading note.* If $`a` depends on the selected sample, there is no common factor to take outside the sum. A ratio with an estimated denominator needs a separate analysis.
-/

theorem designScale (p t : Ω → ℝ) (a : ℝ) :
    designMean p (fun s => a * t s) = a * designMean p t := by
  unfold designMean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-!
### Theorem 1.3 — Combining two readings

For estimators $`T,V` on the same finite design, prove $`E_p(T+V)=E_pT+E_pV`.

*Proof.* At a fixed outcome $`s` the combined rule reports $`T_s+V_s`. Its contribution is $`p_s(T_s+V_s)=p_sT_s+p_sV_s`. Separate the finite sum into one sum for each reading.

$$`\sum_s(p_sT_s+p_sV_s)=\sum_s p_sT_s+\sum_s p_sV_s.`

The two sums on the right are precisely the two design expectations.

*Reading note.* The two readings may come from the same sampled households. Additivity of expectation requires no independence between them.
-/

theorem designAdd (p t u : Ω → ℝ) :
    designMean p (fun s => t s + u s) =
      designMean p t + designMean p u := by
  simp only [designMean, mul_add, Finset.sum_add_distrib]

/-!
### Theorem 1.4 — Interchanging samples and units

A unit $`i` contributes $`X_i(s)` on outcome $`s`. Show that

$$`E_p\left(\sum_{i\in U}X_i\right)=\sum_{i\in U}E_pX_i.`

*Proof.* Imagine a table with one row per sample and one column per population unit. The entry at row $`s`, column $`i`, is $`p_sX_i(s)`. Adding within each row and then down the table gives the expectation of the combined contributions.

Adding down each column first gives $`E_pX_i` for unit $`i`. Adding these column sums gives the right side. Both procedures count every entry once, so they agree.

*Reading note.* This rearrangement will turn a sum over many possible samples into a calculation with one inclusion probability per unit.
-/

theorem meanAcrossUnits (p : Ω → ℝ) (x : U → Ω → ℝ) :
    designMean p (fun s => ∑ i, x i s) =
      ∑ i, designMean p (x i) := by
  simp only [designMean, Finset.mul_sum]
  exact Finset.sum_comm

/-!
### Example 1.5 — Three equally likely outcomes

A design has three possible outcomes numbered $`0,1,2`, each with probability $`1/3`. Compute the expectation of an arbitrary rule $`T`.

*Solution.* There are three terms in the defining sum, one for each possible outcome. Substituting the common probability gives

$$`E_pT=\tfrac13 T_0+\tfrac13 T_1+\tfrac13 T_2=\frac{T_0+T_1+T_2}{3}.`

The simplification follows by factoring out the common coefficient. The formal calculation expands a finite sum indexed by the three labels.

*Reading note.* For reports $`8,10,15` the expectation is $`11`. A design expectation need not be one of the numbers that a particular draw can produce.
-/

def equiprobableThree (_ : Fin 3) : ℝ := 1/3

theorem threeOutcomes (t : Fin 3 → ℝ) :
    designMean equiprobableThree t = (t 0 + t 1 + t 2) / 3 := by
  simp [designMean, equiprobableThree, Fin.sum_univ_succ]
  ring

/-!
### Exercise 1.6 — Average signed error

Assume $`\sum_s p_s=1`. Show that $`T` is unbiased for $`\theta` if and only if $`E_p(T-\theta)=0`.

*Hint.* The target is a fixed number on every sample. Compute the expectation of that constant separately.

*Solution.* Expand the difference inside the finite sum. Distributing each probability gives

$$`E_p(T-\theta)=\sum_s p_sT_s-\sum_s p_s\theta=E_pT-\theta.`

The final step uses normalization of the probabilities. The resulting difference vanishes exactly when $`E_pT=\theta`, the defining condition for unbiasedness.

*Reading note.* Signed errors can cancel. Even a perfectly unbiased rule may report values far from the target on individual samples.
-/

def designUnbiased (p t : Ω → ℝ) (θ : ℝ) := designMean p t = θ

theorem zeroMeanError (p t : Ω → ℝ) (hp : ∑ s, p s = 1) (θ : ℝ) :
    designUnbiased p t θ ↔
      designMean p (fun s => t s - θ) = 0 := by
  have h := meanConstant p hp θ
  unfold designMean at h
  simp only [designUnbiased, designMean, mul_sub,
    Finset.sum_sub_distrib, h, sub_eq_zero]

/-!
### Workshop 1.7 — Blending two estimators

Two rules $`T,V` are unbiased for the same target $`\theta`. Show that $`aT+(1-a)V` is unbiased for every fixed real $`a`.

*Hint.* Apply additivity and then take each constant coefficient outside its expectation.

*Solution.* The expected blended estimate is

$$`aE_pT+(1-a)E_pV=a\theta+(1-a)\theta=\theta.`

The first equality uses the two given unbiasedness conditions. The second follows because the coefficients sum to one. Hence the combined rule is unbiased.

*Reading note.* For $`a=1/2` this averages two reports on the same sample. Whether it reduces error depends on how those reports vary together. Selecting $`a` after looking at the sample would require a new argument.
-/

theorem blendEstimates (p t u : Ω → ℝ) (θ a : ℝ)
    (ht : designUnbiased p t θ) (hu : designUnbiased p u θ) :
    designUnbiased p (fun s => a * t s + (1-a) * u s) θ := by
  unfold designUnbiased at *
  rw [designAdd, designScale, designScale, ht, hu]
  ring
end

/-!
## 2. Simple random samples

Three farms are listed on a register. We can visit two by drawing the label of the farm to leave out. This way of drawing pairs gives a useful test case for a general question. How should the observed total be expanded to represent all the farms?

Write $`U` for the population of $`N>0` units. A simple random sample without replacement of size $`n` gives each $`n`-element subset equal probability. For outcome $`s` let $`I_i(s)` equal one if unit $`i` is selected and zero otherwise. Its expectation $`\pi_i=E_p I_i` is the inclusion probability. The sample total is $`D_y=\sum_i y_iI_i`, and the target total is $`Y=\sum_i y_i`.

We isolate two consequences of simple random sampling, fixed size and equal inclusion probabilities. The general identities use these conditions explicitly. For the three farms we verify them by listing all outcomes.

*Scope.* Finite designs. Equal inclusion is a hypothesis except in the explicit example.
-/

/-!
### Exercise 2.1 — Counting the sample twice

In a normalized design every outcome has $`\sum_i I_i(s)=n`. Prove $`\sum_i\pi_i=n`.

*Hint.* Compute the expected sample size by first summing over outcomes, then by first summing over units.

*Solution.* By the interchange of finite sums, $`\sum_i E_pI_i=E_p(\sum_i I_i)`. The inner sum counts the included units and equals $`n` on every sample. Its expectation therefore equals $`n` by normalization.

Replacing $`E_pI_i` by $`\pi_i` yields the asserted equality.

*Reading note.* The inclusion probabilities need not sum to one. When two units are selected on every outcome they sum to two because each outcome contributes to two inclusion events.
-/

section
variable {Ω U : Type*} [Fintype Ω] [Fintype U]

theorem inclusionMass (p : Ω → ℝ) (I : U → Ω → ℝ)
    (hp : ∑ s, p s = 1) (n : ℝ) (hs : ∀ s, ∑ i, I i s = n) :
    ∑ i, designMean p (I i) = n := by
  rw [← meanAcrossUnits]
  simp only [hs]
  exact meanConstant p hp n

/-!
### Theorem 2.2 — Inclusion under symmetry

In a fixed size design of size $`n` on $`N>0` units, assume each unit has the same inclusion probability $`a`. Prove $`a=n/N`.

*Proof.* Sum the equal probabilities over the $`N` population units. The sum is $`Na`. By counting the sample twice the same sum equals $`n`. Dividing $`Na=n` by the nonzero population size gives the answer.

For a simple random sample the assumed equality follows by exchanging the labels of two units. This sends samples containing the first bijectively to samples containing the second while preserving probabilities.

*Reading note.* The proof only needs equality of the marginal probabilities. Different designs can have the same sampling fraction and very different probabilities of selecting particular pairs.
-/

theorem commonInclusion (p : Ω → ℝ) (I : U → Ω → ℝ)
    (hp : ∑ s, p s = 1) (n a : ℝ) (hs : ∀ s, ∑ i, I i s = n)
    (ha : ∀ i, designMean p (I i) = a)
    (hN : (Fintype.card U : ℝ) ≠ 0) : a = n / Fintype.card U := by
  have h := inclusionMass p I hp n hs
  simp only [ha, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (eq_div_iff hN).mpr ((mul_comm _ _).trans h)

/-!
### Theorem 2.3 — Expected sample total

For any finite design show $`E_pD_y=\sum_i y_i\pi_i` where $`D_y=\sum_i y_i I_i`.

*Proof.* A unit with value $`y_i` contributes $`y_i` on samples containing it and zero on all other samples. The product $`y_iI_i` describes both cases. Sum the expected contributions by interchanging the finite sums over outcomes and units.

$$`E_pD_y=\sum_i E_p(y_iI_i)=\sum_i y_iE_pI_i.`

Each $`y_i` is a fixed population value and can leave the expectation. The remaining factor is the inclusion probability by definition.

*Reading note.* No product of indicators occurs in this calculation. Pairwise inclusion will enter when we consider squared errors.
-/

def drawnTotal (I : U → Ω → ℝ) (y : U → ℝ) (s : Ω) :=
  ∑ i, y i * I i s

theorem expectedDraw (p : Ω → ℝ) (I : U → Ω → ℝ) (y : U → ℝ) :
    designMean p (drawnTotal I y) =
      ∑ i, y i * designMean p (I i) := by
  unfold drawnTotal
  rw [meanAcrossUnits]
  simp only [designScale]

/-!
### Theorem 2.4 — Expanding the observed total

Suppose all units have the same positive inclusion probability $`a`. Prove that $`D_y/a` is unbiased for the population total $`Y`.

*Proof.* From the expected sample total formula,

$$`E_pD_y=\sum_i y_i a=a\sum_i y_i=aY.`

Multiplying the sample total by the fixed factor $`1/a` multiplies its expectation by the same factor. Since $`a\ne0`, cancellation gives $`E_p(D_y/a)=Y`.

*Reading note.* Under simple random sampling with $`n>0`, the expansion factor is $`N/n`. Dividing the expanded total by $`N` gives the ordinary sample mean as an unbiased estimate of the population mean.
-/

theorem expandedDraw (p : Ω → ℝ) (I : U → Ω → ℝ)
    (y : U → ℝ) (a : ℝ) (ha : a ≠ 0)
    (h : ∀ i, designMean p (I i) = a) :
    designUnbiased p (fun s => a⁻¹ * drawnTotal I y s) (∑ i, y i) := by
  rw [designUnbiased, designScale, expectedDraw]
  simp only [h, ← Finset.sum_mul]
  field_simp

/-!
### Example 2.5 — Selecting two of three

Omit a uniformly chosen label $`s\in\{0,1,2\}` and include every other label. Verify the sample size and each inclusion probability.

*Solution.* Omitting label zero leaves $`\{1,2\}`. Omitting one leaves $`\{0,2\}` and omitting two leaves $`\{0,1\}`. These are exactly the three possible pairs and each occurs with probability $`1/3`. Each outcome contains two units.

Fix a label $`i`. Its indicator is zero on the single outcome $`s=i` and one on the two remaining outcomes. Averaging the three readings gives $`(0+1+1)/3=2/3` for every label.

*Reading note.* The code checks all three column counts and all three row averages in the indicator table.
-/

def omitOne (i s : Fin 3) : ℝ := if i = s then 0 else 1

theorem threePairs :
    (∀ s, ∑ i, omitOne i s = 2) ∧
    (∀ i, designMean equiprobableThree (omitOne i) = 2/3) := by
  simp only [threeOutcomes, Fin.sum_univ_succ, Fin.forall_fin_succ]
  norm_num [omitOne, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide]

/-!
### Exercise 2.6 — Estimating the three-farm total

For three arbitrary values $`y_0,y_1,y_2` and a uniformly chosen pair, prove that three halves of the observed total is unbiased for $`y_0+y_1+y_2`.

*Hint.* Each value occurs in two of the three possible pair totals.

*Solution.* Each farm has inclusion probability $`2/3`. The expansion theorem therefore applies with $`a=2/3`. Its reciprocal is $`3/2`, giving exactly the proposed estimator.

Equivalently, the three pair totals add to $`2(y_0+y_1+y_2)`. Scaling this sum by $`3/2` and then dividing by the three outcomes gives the population total.

*Reading note.* Unbiasedness holds with no restriction on the magnitudes or signs of the three population values.
-/

theorem pairEstimate (y : Fin 3 → ℝ) :
    designUnbiased equiprobableThree
      (fun s => (3/2) * drawnTotal omitOne y s) (∑ i, y i) := by
  rw [show (3:ℝ)/2 = (2/3 : ℝ)⁻¹ by norm_num]
  exact expandedDraw _ _ _ _ (by norm_num) threePairs.2

/-!
### Workshop 2.7 — Unequal chances of selection

For a finite design with $`\pi_i>0` for every unit, show that $`\widehat Y=\sum_i I_i y_i/\pi_i` is unbiased for $`Y`.

*Hint.* Treat $`y_i/\pi_i` as a new, fixed population value in the sample total formula.

*Solution.* The given inclusion probabilities are fixed by the design. Apply the expected sample total formula to the values $`y_i/\pi_i`. This gives

$$`E_p\widehat Y=\sum_i (y_i/\pi_i)\pi_i=\sum_i y_i=Y.`

Each cancellation is legal because its own denominator is positive. Different units may have completely different probabilities.

*Reading note.* A unit with zero inclusion probability cannot contribute to any sample. Its unknown value cannot be recovered for arbitrary populations by inverse weighting.
-/

theorem inverseWeighted (p : Ω → ℝ) (I : U → Ω → ℝ)
    (y : U → ℝ) (h : ∀ i, designMean p (I i) ≠ 0) :
    designUnbiased p
      (drawnTotal I (fun i => y i / designMean p (I i))) (∑ i, y i) := by
  rw [designUnbiased, expectedDraw]
  exact Finset.sum_congr rfl fun i _ => div_mul_cancel₀ _ (h i)
end

/-!
## 3. Variance without replacement

Visiting every unit gives the exact population mean. A formula for sampling error should therefore fall to zero as the sample reaches the full population. We will locate that cancellation inside a calculation with pairs of inclusion indicators.

Let $`N>1`, $`1\le n\le N` and $`\mu=N^{-1}\sum_i y_i`. Put $`z_i=y_i-\mu`, so $`\sum_i z_i=0`. Define $`Q=\sum_i z_i^2` and $`S^2=Q/(N-1)`. Write $`D_z=\sum_i z_i I_i`. In a fixed size sample the sample mean error is $`D_z/n`. Its expected square is the variance when the sample mean is unbiased.

For simple random sampling, the single inclusion probability is $`a=n/N`. Conditional on including one specified unit, the other $`n-1` draws form a uniform subset of the remaining $`N-1` units. Thus distinct units have joint probability $`b=n(n-1)/(N(N-1))`. We use these moments explicitly and verify them in a three-unit design.

*Scope.* General formulas assume stated inclusion moments. The three-unit case is checked.
-/

/-!
### Lemma 3.1 — The diagonal moment

If $`I` has only the values zero and one, show that $`E_p(I^2)=E_p I`.

*Proof.* For any outcome $`s` there are only two possibilities. If $`I(s)=0`, then its square is $`0\cdot0=0`. If $`I(s)=1`, the square is $`1\cdot1=1`. Hence the two functions $`I^2` and $`I` have identical values on every outcome.

Their weighted sums must agree. In particular $`E_p(I_iI_i)=\pi_i`, the single inclusion probability.

*Reading note.* A repeated index in a double sum needs special treatment. Its contribution involves the probability of inclusion once, since the same event occurs in both factors.
-/

section
variable {Ω U : Type*} [Fintype Ω] [Fintype U]

lemma indicatorSquare (p t : Ω → ℝ)
    (ht : ∀ s, t s = 0 ∨ t s = 1) :
    designMean p (fun s => t s * t s) = designMean p t := by
  congr 1
  funext s
  rcases ht s with h | h <;> simp [h]

/-!
### Example 3.2 — All nine products of indicators

Omit a uniformly chosen label from three units and include the remaining pair. Compute $`E_p(I_iI_j)` for every ordered pair of labels.

*Solution.* For $`i=j` the diagonal moment equals the inclusion probability $`2/3`. For $`i\ne j` the product is one precisely when both units are selected. This happens only when the omitted label is the third one. Its probability is $`1/3`.

We can write the two cases together as

$$`E_p(I_iI_j)=\tfrac13+\mathbf 1_{\{i=j\}}\bigl(\tfrac23-\tfrac13\bigr).`

The indicator here tests equality of labels. The code checks the full table of nine expectations.

*Reading note.* The joint probability $`1/3` is smaller than the product $`4/9` of the two marginal probabilities.
-/

theorem pairMoment :
    ∀ i j, designMean equiprobableThree
      (fun s => omitOne i s * omitOne j s) =
        1/3 + (if i = j then 2/3 - 1/3 else 0) := by
  simp only [threeOutcomes, Fin.forall_fin_succ]
  norm_num [omitOne, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide]

/-!
### Theorem 3.3 — Multiplying a total by a random reading

Let $`T` be any estimator on the same design as $`D_z=\sum_i z_iI_i`. Prove $`E_p(D_zT)=\sum_i z_i E_p(I_iT)`.

*Proof.* Work at a fixed outcome $`s`. Distributing $`T_s` through the sample total gives

$$`D_z(s)T_s=\sum_i z_i\bigl(I_i(s)T_s\bigr).`

Taking design expectations permits the finite sum to move outside. The $`z_i` are fixed population values, so each also moves outside its expectation. The product $`I_iT` remains inside.

*Reading note.* No independence has been assumed. In particular, we can take $`T` to be an indicator from the very sample used to calculate $`D_z`.
-/

theorem totalProduct (p t : Ω → ℝ) (I : U → Ω → ℝ) (z : U → ℝ) :
    designMean p (fun s => drawnTotal I z s * t s) =
      ∑ i, z i * designMean p (fun s => I i s * t s) := by
  simp only [drawnTotal, Finset.sum_mul, mul_assoc]
  rw [meanAcrossUnits]
  simp only [designScale]

/-!
### Theorem 3.4 — Cancelling the common contribution

Suppose $`\sum_i z_i=0` and $`E_p(I_iI_j)=b+\mathbf1_{\{i=j\}}(a-b)`. Prove $`E_p(D_z I_j)=z_j(a-b)` for each $`j`.

*Proof.* Apply the product moment formula with $`T=I_j`. Substituting the given joint moment divides the sum into two pieces.

$$`E_p(D_zI_j)=b\sum_i z_i+(a-b)\sum_i z_i\mathbf1_{\{i=j\}}.`

The first piece vanishes by centring. In the second piece only the summand with $`i=j` survives, so the remaining value is $`(a-b)z_j`.

*Reading note.* Writing the diagonal probability as $`b+(a-b)` lets us cancel one complete population sum without explicitly listing all distinct pairs.
-/

variable [DecidableEq U]

theorem centredRow (p : Ω → ℝ) (I : U → Ω → ℝ) (z : U → ℝ)
    (hz : ∑ i, z i = 0) (a b : ℝ)
    (h : ∀ i j, designMean p (fun s => I i s * I j s) =
      b + (if i = j then a - b else 0)) (j : U) :
    designMean p (fun s => drawnTotal I z s * I j s) = z j * (a-b) := by
  rw [totalProduct]
  simp only [h, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    hz, zero_mul, zero_add, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-!
### Exercise 3.5 — Squaring the centred total

Suppose $`\sum_i z_i=0` and the inclusion moments equal $`a` on the diagonal and $`b` off the diagonal. Prove $`E_p(D_z^2)=(a-b)\sum_i z_i^2`.

*Hint.* Apply the product moment formula with $`T=D_z` and reuse the calculation for one fixed index.

*Solution.* Expand just one copy of the total in the product. This yields

$$`E_p(D_z^2)=\sum_i z_i E_p(I_iD_z).`

Multiplication commutes, so the preceding calculation identifies each expectation with $`z_i(a-b)`. The resulting sum is $`\sum_i z_i^2(a-b)`. Factoring out the common coefficient proves the identity.

*Reading note.* Expanding one copy at a time avoids manipulating a long double sum and identifies where the joint moment enters.
-/

theorem centredSecond (p : Ω → ℝ) (I : U → Ω → ℝ) (z : U → ℝ)
    (hz : ∑ i, z i = 0) (a b : ℝ)
    (h : ∀ i j, designMean p (fun s => I i s * I j s) =
      b + (if i = j then a - b else 0)) :
    designMean p (fun s => drawnTotal I z s ^ 2) =
      (∑ i, z i ^ 2) * (a-b) := by
  simp only [sq]
  rw [totalProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [mul_comm (I i _) (drawnTotal I z _)]
  rw [centredRow p I z hz a b h, mul_assoc]

/-!
### Exercise 3.6 — Extracting the correction factor

For $`N>1`, $`n>0` and any $`Q`, simplify

$$`\frac{Q}{n^2}\left(\frac nN-\frac{n(n-1)}{N(N-1)}\right).`

*Hint.* Put the two probabilities over the denominator $`N(N-1)` and factor the numerator.

*Solution.* The difference has numerator $`n(N-1)-n(n-1)=n(N-n)`. Multiplication by $`Q/n^2` therefore gives

$$`\frac{Q(N-n)}{nN(N-1)}=\left(1-\frac nN\right)\frac{Q/(N-1)}{n}.`

The cancellation uses $`n>0`, and $`N>1` keeps both remaining denominators positive.

*Reading note.* The factor $`1-n/N` becomes zero at a census. For a small sampling fraction it is close to one.
-/

theorem correctionIdentity (N n Q : ℝ) (hN : 1 < N) (hn : 0 < n) :
    (1/n)^2 * (Q * (n/N - n*(n-1)/(N*(N-1)))) =
      (1 - n/N) * (Q/(N-1)) / n := by
  have hp : 0 < N := by linarith
  have hm : 0 < N - 1 := by linarith
  field_simp
  ring

/-!
### Theorem 3.7 — Variance of the sample mean

Let $`N>1`, $`n>0`, $`\sum_i z_i=0`, with diagonal inclusion moments $`a=n/N` and distinct moments $`b=n(n-1)/(N(N-1))`. Then

$$`E_p[(D_z/n)^2]=(1-n/N)\frac{S^2}{n}.`

*Proof.* Pull the fixed multiplier $`(1/n)^2` outside the expectation. The centred second moment formula supplies $`E_p(D_z^2)=Q(a-b)`. Hence the left side equals $`(1/n)^2 Q(a-b)`.

Substitute the prescribed probabilities and apply the correction identity. Since $`S^2=Q/(N-1)`, the result follows.

*Reading note.* With fixed size $`n` and $`z_i=y_i-\mu`, this is the variance of the unbiased sample mean. The formal equality only needs the indicated moments and centring.
-/

theorem correctedMean (p : Ω → ℝ) (I : U → Ω → ℝ) (z : U → ℝ)
    (hz : ∑ i, z i = 0) (N n : ℝ) (hN : 1 < N) (hn : 0 < n)
    (h : ∀ i j, designMean p (fun s => I i s * I j s) =
      n*(n-1)/(N*(N-1)) +
        (if i = j then n/N - n*(n-1)/(N*(N-1)) else 0)) :
    designMean p (fun s => (drawnTotal I z s / n) ^ 2) =
      (1 - n/N) * ((∑ i, z i ^ 2)/(N-1)) / n := by
  have e (x : ℝ) : (x/n)^2 = (1/n)^2 * x^2 := by ring
  simp only [e (drawnTotal I z _)]
  rw [designScale, centredSecond p I z hz _ _ h]
  exact correctionIdentity N n _ hN hn

/-!
### Workshop 3.8 — Auditing a small design

Three centred values $`z_0,z_1,z_2` sum to zero. A uniformly chosen pair is averaged. Prove its expected squared mean is $`\sum_i z_i^2/12`.

*Hint.* Use the checked table of product moments. As a second route, express each sampled pair in terms of the omitted value.

*Solution.* The three-unit design has $`a=2/3` and $`b=1/3`, verified by enumeration. Thus $`E_p(D_z^2)=Q/3`. Dividing the sample total by two multiplies its expected square by $`1/4`, giving $`Q/12`.

For a direct check, omitting $`i` leaves total $`-z_i` by centring. Averaging the three squared means $`z_i^2/4` also gives $`Q/12`.

*Reading note.* The calculation verifies the general result in a design whose probabilities were computed from the actual outcomes.
-/

theorem checkThreeVariance (z : Fin 3 → ℝ) (hz : ∑ i, z i = 0) :
    designMean equiprobableThree (fun s => (drawnTotal omitOne z s / 2)^2) =
      (∑ i, z i ^ 2)/12 := by
  have m := centredSecond _ _ z hz _ _ pairMoment
  have e (x : ℝ) : (x/2)^2 = (1/4) * x^2 := by ring
  simp only [e]
  rw [designScale, m]
  ring
end

/-!
## 4. Proportions and sample size

A register holds one hundred records. A survey team wants to estimate the proportion with a particular feature and keep the standard error at most $`0.05`. The unknown proportion affects the variance, so how can the team choose a sample size before seeing a single record?

Use a simple random sample without replacement from $`N>1` units. Code the feature by a binary value $`y_i` and put $`P=N^{-1}\sum_i y_i`. The sample proportion is the sample mean of these indicators. It is unbiased, so its variance is its expected squared error. The standard error is the square root of that variance.

We will derive the risk function $`R(N,n,P)=(N-n)P(1-P)/(n(N-1))`. Treat $`P` as a continuous planning parameter in $`[0,1]` to obtain a conservative requirement. The final choice of $`n` must be a positive integer no larger than $`N`.

*Scope.* Simple random sampling. The target controls standard error.
-/

/-!
### Theorem 4.1 — Spread of a binary population

For $`N` binary values $`y_i` with $`\sum_i y_i=NP`, prove

$$`\sum_i(y_i-P)^2=NP(1-P).`

*Proof.* Since each $`y_i` is zero or one, $`y_i^2=y_i`. Expanding the square therefore gives $`(y_i-P)^2=y_i(1-2P)+P^2`. Sum over the population.

$$`\sum_i(y_i-P)^2=(1-2P)NP+NP^2=NP(1-P).`

The constant $`P^2` contributes once per population unit, accounting for its coefficient $`N`.

*Reading note.* This calculation uses the binary coding. A variable taking the values zero and two would require a different second moment.
-/

section
variable {U : Type*} [Fintype U]

theorem binarySpread (y : U → ℝ) (hy : ∀ i, y i = 0 ∨ y i = 1)
    (P : ℝ) (h : ∑ i, y i = Fintype.card U * P) :
    ∑ i, (y i - P)^2 = Fintype.card U * P * (1-P) := by
  have e (i : U) : (y i-P)^2 = y i * (1-2*P) + P^2 := by
    rcases hy i with k | k <;> rw [k] <;> ring
  simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, h,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-!
### Lemma 4.2 — The most variable proportion

Prove $`P(1-P)\le1/4` for every real $`P`.

*Proof.* Subtract the quadratic from its proposed upper bound and complete the square.

$$`\frac14-P(1-P)=P^2-P+\frac14=\left(P-\frac12\right)^2.`

The last expression is nonnegative, so the asserted inequality follows. Equality requires the square to vanish and occurs at $`P=1/2`.

*Reading note.* An odd population size precludes an exact half of the population having the feature. Optimizing over the entire interval $`[0,1]` still gives a valid upper bound in that case.
-/

theorem binaryMaximum (P : ℝ) : P*(1-P) ≤ 1/4 :=
  by nlinarith [sq_nonneg (P - 1/2)]

/-!
### Exercise 4.3 — Simplifying the proportion variance

Starting with the finite population correction for a sample mean, simplify $`(1-n/N)NP(1-P)/(n(N-1))` for $`N>1` and $`n>0`.

*Hint.* Combine the factor $`N` with $`1-n/N` before expanding any other terms.

*Solution.* The binary spread calculation gives $`S^2=NP(1-P)/(N-1)`. Multiplying $`S^2/n` by the correction factor, use $`N(1-n/N)=N-n`. The result is

$$`R(N,n,P)=\frac{N-n}{n(N-1)}P(1-P).`

The cancellation is legitimate since $`N>1`. The variance is zero at $`n=N` or whenever every unit has the same binary value.

*Reading note.* The entire dependence on the unknown population proportion is now isolated in the factor $`P(1-P)`.
-/

def propRisk (N n P : ℝ) := (N-n) / (n*(N-1)) * (P*(1-P))

theorem binaryCorrection (N n P : ℝ) (hN : 1 < N) (hn : 0 < n) :
    (1-n/N) * ((N * P * (1-P))/(N-1)) / n = propRisk N n P := by
  have hp : 0 < N := by linarith
  have hm : 0 < N - 1 := by linarith
  unfold propRisk
  field_simp

/-!
### Exercise 4.4 — Applying the worst case

Given $`N>1` and $`0<n\le N`, show $`R(N,n,P)\le R(N,n,1/2)`.

*Hint.* Determine the sign of the multiplier of $`P(1-P)` before comparing the two risks.

*Solution.* The numerator $`N-n` is nonnegative by the upper limit on the sample size. The denominator $`n(N-1)` is strictly positive. Consequently their ratio is nonnegative.

Multiplying $`P(1-P)\le1/4` by this ratio preserves the inequality. The right side becomes $`R(N,n,1/2)` because $`(1/2)(1-1/2)=1/4`. The argument includes the census case, where both sides are zero.

*Reading note.* The restriction $`n\le N` is needed for this comparison. It is intrinsic to sampling without replacement.
-/

theorem worstCaseRisk (N n P : ℝ) (hN : 1 < N)
    (hn : 0 < n) (hs : n ≤ N) :
    propRisk N n P ≤ propRisk N n (1/2) := by
  apply mul_le_mul_of_nonneg_left
  · norm_num
    exact binaryMaximum P
  · exact div_nonneg (sub_nonneg.mpr hs)
      (mul_nonneg hn.le (sub_nonneg.mpr hN.le))

/-!
### Theorem 4.5 — Solving for the required size

For $`N>1` and $`n>0` show that

$$`R(N,n,1/2)\le e^2\quad\Longleftrightarrow\quad\frac{N}{1+4(N-1)e^2}\le n.`

*Proof.* The left side is $`(N-n)/(4n(N-1))\le e^2`. Clear the positive denominator to obtain $`N-n\le4n(N-1)e^2`. Add $`n` and factor it out on the right.

$$`N\le n\bigl(1+4(N-1)e^2\bigr).`

The parenthesis is positive because $`N>1` and the square is nonnegative. Division yields the stated threshold. Each step is reversible.

*Reading note.* For a standard error tolerance $`e\ge0`, requiring the variance to be at most $`e^2` is equivalent to requiring standard error at most $`e`.
-/

theorem riskThreshold (N n e : ℝ) (hN : 1 < N) (hn : 0 < n) :
    propRisk N n (1/2) ≤ e^2 ↔ N / (1 + 4*(N-1)*e^2) ≤ n := by
  have hm : 0 < N-1 := by linarith
  have hd : 0 < 1 + 4*(N-1)*e^2 := by positivity
  unfold propRisk
  rw [div_le_iff₀ hd]
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hn hm)]
  constructor <;> intro h <;> linarith

/-!
### Example 4.6 — Fifty or fifty-one records

For $`N=100`, compare sample sizes $`50` and $`51` at $`P=1/2` with target variance $`(1/20)^2`.

*Solution.* At size $`50` the risk equals $`50/(4\cdot50\cdot99)=1/396`. This exceeds $`1/400`, so the standard error target fails.

At size $`51` the risk becomes $`49/(4\cdot51\cdot99)=49/20196`. This is below $`1/400` since $`49\cdot400=19600<20196`. Thus size $`51` meets the target.

*Reading note.* The real threshold is $`100/1.99`, slightly more than fifty. Rounding down would violate the requested precision.
-/

theorem hundredPlan :
    propRisk 100 50 (1/2) > (1/20)^2 ∧
    propRisk 100 51 (1/2) ≤ (1/20)^2 := by
  norm_num [propRisk]

/-!
### Workshop 4.7 — A plan for every proportion

Assume $`N>1` and $`0<n\le N`. Prove that $`R(N,n,P)\le e^2` for every $`P\in[0,1]` exactly when $`n\ge N/(1+4(N-1)e^2)`.

*Hint.* In one direction test a single special proportion. In the other use the universal upper bound.

*Solution.* If the requirement holds for every $`P` in the interval, it holds at $`P=1/2`. The threshold theorem then forces the lower bound on $`n`.

Conversely, the lower bound ensures $`R(N,n,1/2)\le e^2`. Every other proportion has risk no greater by the worst case comparison, so the requirement holds uniformly.

*Reading note.* Taking the ceiling produces the smallest integer satisfying this continuous planning criterion. A probability guarantee on the realized error would require an additional argument.
-/

theorem conservativePlan (N n e : ℝ) (hN : 1 < N)
    (hn : 0 < n) (hs : n ≤ N) :
    (∀ P : ℝ, 0 ≤ P → P ≤ 1 → propRisk N n P ≤ e^2) ↔
      N / (1 + 4*(N-1)*e^2) ≤ n := by
  rw [← riskThreshold N n e hN hn]
  exact ⟨fun h => h (1/2) (by norm_num) (by norm_num),
    fun h P _ _ => (worstCaseRisk N n P hN hn hs).trans h⟩
end

/-!
## 5. Stratified allocation

A survey covers two regions with very different variation in income. Giving each region a sample proportional to its population is simple. Can we reduce variance by assigning more interviews to the region where incomes are more dispersed?

A stratification divides the population into disjoint groups called strata, together covering all units. Stratum $`h` has size $`N_h`, population mean $`\mu_h` and weight $`W_h=N_h/N`, where $`N=\sum_h N_h`. Combine stratum estimates $`T_h` as $`\sum_h W_hT_h`. Their design averages refer to the joint randomization across the strata.

For two strata with uncorrelated errors, simple random samples of sizes $`m,n` give a variance with variable part $`A^2/m+B^2/n`, where $`A=W_1S_1` and $`B=W_2S_2`. Here $`S_h` is the stratum standard deviation computed with divisor $`N_h-1`. We will derive the allocation rule by making a square vanish.

*Scope.* Finite strata. Two-stratum allocation uses equal costs and positive sizes.
-/

/-!
### Theorem 5.1 — Combining unbiased stratum estimates

Suppose $`E_pT_h=\mu_h` for each of finitely many strata. For fixed real weights $`W_h`, prove $`\sum_h W_hT_h` is unbiased for $`\sum_h W_h\mu_h`.

*Proof.* Interchange the sum over outcomes with the sum over strata. Each weight is a fixed number and can move outside the design expectation.

$$`E_p\left(\sum_h W_hT_h\right)=\sum_h W_h E_pT_h=\sum_h W_h\mu_h.`

The last equality substitutes the given stratum means one at a time. This is precisely unbiasedness for the stated target.

*Reading note.* Dependence between stratum estimates has no effect on this calculation. To compute their combined variance, we must also consider their joint errors.
-/

section
variable {Ω H : Type*} [Fintype Ω] [Fintype H]

theorem stratifiedUnbiased (p : Ω → ℝ) (w m : H → ℝ) (t : H → Ω → ℝ)
    (h : ∀ i, designUnbiased p (t i) (m i)) :
    designUnbiased p (fun s => ∑ i, w i * t i s) (∑ i, w i * m i) := by
  unfold designUnbiased at *
  rw [meanAcrossUnits]
  simp only [designScale, h]

/-!
### Exercise 5.2 — Why population weights appear

For stratum sizes $`N_h` with positive total $`N`, verify that the weighted mean $`\sum_h(N_h/N)\mu_h` equals the sum of all stratum totals divided by $`N`.

*Hint.* Express a stratum total as size times mean, then distribute the common division through the sum.

*Solution.* Stratum $`h` contributes $`N_h\mu_h` to the population total. The strata are disjoint and exhaustive, so adding their contributions counts each unit once. Dividing by the population size gives

$$`\frac{\sum_h N_h\mu_h}{N}=\sum_h\frac{N_h\mu_h}{N}=\sum_h\frac{N_h}{N}\mu_h.`

This is exactly the weighted target from the preceding theorem.

*Reading note.* A design can deliberately oversample a small stratum. Its population weight stays fixed even when its share of interviews increases.
-/

theorem combineTotals (N m : H → ℝ) (T : ℝ) :
    ∑ i, (N i / T) * m i = (∑ i, N i * m i) / T := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _

/-!
### Theorem 5.3 — Adding stratum errors

Two signed estimation errors $`X,Y` have $`E_p(XY)=0`. Show for fixed $`a,b` that

$$`E_p[(aX+bY)^2]=a^2E_p(X^2)+b^2E_p(Y^2).`

*Proof.* The square expands into the two separate squared terms and a cross term $`2abXY`. Taking expectations and pulling out the fixed multipliers gives an extra contribution $`2abE_p(XY)`, which vanishes by assumption.

For unbiased stratum estimates the signed errors have mean zero. In that case the assumed zero product moment is exactly zero covariance.

*Reading note.* Applying the finite population correction separately to two strata gives $`A^2(1/m-1/N_1)+B^2(1/n-1/N_2)`. Only the terms involving $`m,n` change as interviews are reallocated.
-/

theorem uncoupledRisk (p x y : Ω → ℝ) (a b : ℝ)
    (h : designMean p (fun s => x s * y s) = 0) :
    designMean p (fun s => (a * x s + b * y s)^2) =
      a^2 * designMean p (fun s => x s ^ 2) +
      b^2 * designMean p (fun s => y s ^ 2) := by
  have e (u v : ℝ) : (a*u + b*v)^2 =
      (a^2*u^2 + b^2*v^2) + (2*a*b)*(u*v) := by ring
  simp only [e, designAdd, designScale, h, mul_zero, add_zero]

/-!
### Theorem 5.4 — The exact cost of imbalance

For $`m,n>0` and real $`A,B`, prove the identity

$$`\frac{A^2}{m}+\frac{B^2}{n}-\frac{(A+B)^2}{m+n}=\frac{(An-Bm)^2}{mn(m+n)}.`

*Proof.* Put the left side over the positive common denominator $`mn(m+n)`. Its numerator is

$$`A^2n(m+n)+B^2m(m+n)-mn(A+B)^2.`

Expand the last square. The terms $`A^2mn` and $`B^2mn` cancel, leaving $`A^2n^2-2ABmn+B^2m^2`. This factors as $`(An-Bm)^2`, proving the formula.

*Reading note.* The expression isolates the effect of the split at a fixed total $`m+n`. It also shows precisely which relation makes the gap zero.
-/

theorem allocationGap (A B m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    A^2/m + B^2/n - (A+B)^2/(m+n) =
      (A*n-B*m)^2/(m*n*(m+n)) := by
  have ht := add_pos hm hn
  field_simp
  ring

/-!
### Exercise 5.5 — A bound for every split

For positive $`m,n`, show $`A^2/m+B^2/n\ge(A+B)^2/(m+n)`.

*Hint.* Apply the preceding identity and determine the sign of its right side.

*Solution.* Subtract the proposed lower bound from the variable variance term. By the square identity, the difference equals $`(An-Bm)^2/(mn(m+n))`.

The numerator is a square of a real number and is nonnegative. The denominator is a product of positive numbers. Therefore the difference is nonnegative and the claimed inequality follows.

*Reading note.* The lower bound depends on the total interview count alone once $`A` and $`B` are fixed. To prove an allocation optimal it suffices to attain this bound.
-/

theorem allocationMinimum (A B m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    (A+B)^2/(m+n) ≤ A^2/m + B^2/n := by
  rw [← sub_nonneg, allocationGap A B m n hm hn]
  exact div_nonneg (sq_nonneg _) (by positivity)

/-!
### Example 5.6 — Reassigning five interviews

Take $`A=2` and $`B=1`. Compare the variable variance terms for splits $`(20,10)` and $`(15,15)` of thirty interviews.

*Solution.* In the first split the variable term equals $`4/20+1/10=3/10`. For the equal split it is $`4/15+1/15=1/3`. Since $`3/10<1/3`, assigning five additional interviews to the first stratum improves the variance when both splits are feasible.

The correction terms $`-A^2/N_1-B^2/N_2` are the same in both calculations. They cancel when comparing the two variances.

*Reading note.* The improving split satisfies $`2\cdot10=1\cdot20`, exactly the condition that makes the squared imbalance zero.
-/

theorem allocationExample :
    (2:ℝ)^2/20 + 1^2/10 < 2^2/15 + 1^2/15 := by norm_num

/-!
### Workshop 5.7 — Choosing the best allocation

Suppose $`m,n>0` satisfy $`An=Bm`. For every other positive split $`u,v` with $`u+v=m+n`, prove $`A^2/m+B^2/n\le A^2/u+B^2/v`.

*Hint.* Compare both allocations to the same lower bound. One of them reaches it.

*Solution.* The square identity gives zero gap for the chosen split because $`An-Bm=0`. Hence its variable variance is $`(A+B)^2/(m+n)`. The alternative has variable variance at least $`(A+B)^2/(u+v)`. Equal total sizes make these bounds identical.

For positive $`A,B` this prescribes $`m/n=A/B=N_1S_1/(N_2S_2)`. The resulting split is the two-stratum Neyman allocation.

*Reading note.* Feasible interview counts must be integers within stratum capacities. The theorem covers any feasible split satisfying the exact ratio. If the ratio is unattainable, compare nearby feasible choices.
-/

theorem neymanAllocation (A B m n : ℝ) (hm : 0 < m) (hn : 0 < n)
    (h : A*n = B*m) (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (ht : u+v = m+n) : A^2/m+B^2/n ≤ A^2/u+B^2/v := by
  have e := allocationGap A B m n hm hn
  rw [h, sub_self, zero_pow (by decide), zero_div] at e
  rw [sub_eq_zero.mp e, ← ht]
  exact allocationMinimum A B u v hu hv
end

/-!
## 6. Ratio estimation

A register gives the total acreage farmed in a district. We visit a sample of farms and measure acreage and harvest together. Multiplying the district acreage by the sample harvest per acre seems natural. The method is exact under a common yield per acre, yet a population of two farms already shows how design bias can arise.

Write $`X` for a known auxiliary population total and $`Y` for the target total. Let $`x,y` denote the corresponding sample totals, or their expansions by the same nonzero factor. Assume $`x\ne0`. The ratio estimate is $`R=X(y/x)`. With raw totals, $`y/x` is the ratio of sums, which weights individual yields by their acreage.

For a finite design let $`s` index the possible samples and let $`w_s` be their probabilities. The design bias of $`R` is $`\sum_s w_sR_s-Y`. When a result requires unbiased input totals we use expanded estimates and state the relevant expectation explicitly.

*Scope.* Ratio estimates of totals. Each observed denominator must be nonzero.
-/

/-!
### Lemma 6.1 — The error as an expanded residual

If $`X\ne0` and $`x\ne0`, prove that

$$`R-Y=\frac Xx\left(y-\frac YX x\right).`

*Proof.* Let $`b=Y/X` be the true population yield. The harvest predicted at the observed acreage under this yield is $`bx`. Expand the difference $`y-bx` by the factor $`X/x`. The first term becomes $`Xy/x=R`. In the second term the two copies of $`x` cancel, leaving $`Xb=Y`. Subtraction gives the equation.

*Reading note.* This is a diagnostic identity. The unknown population yield appears in the explanation of the error. Computing the estimator only requires the register total and sample readings.
-/

section
variable {ι : Type*}

def ratioFit (X x y : ℝ) : ℝ := X * (y / x)

lemma ratioError (X Y x y : ℝ) (hX : X ≠ 0) (hx : x ≠ 0) :
    ratioFit X x y - Y = X / x * (y - (Y / X) * x) := by
  unfold ratioFit
  field_simp


/-!
### Theorem 6.2 — A line through the origin

Let $`S` be a finite sample with $`y_i=b x_i` for each sampled unit and $`\sum_{i\in S}x_i\ne0`. Show that its ratio estimate is $`bX`.

*Proof.* Sum the unit equations. The same coefficient multiplies every auxiliary reading, so distributivity gives

$$`\sum_{i\in S}y_i=b\sum_{i\in S}x_i.`

Dividing by the nonzero auxiliary sum recovers $`b`. Multiplying this sample ratio by the register total gives $`bX`. In particular, if the proportionality holds throughout the population, summing over the entire population yields $`Y=bX`, and the estimate is exact for every admissible sample.

*Reading note.* Proportionality only on the visited farms determines the reported value. Proportionality throughout the population justifies equating it with the district harvest.
-/

theorem ratioThroughOrigin (s : Finset ι) (x y : ι → ℝ)
    (X b : ℝ) (h : ∀ i ∈ s, y i = b * x i)
    (hx : ∑ i ∈ s, x i ≠ 0) :
    ratioFit X (∑ i ∈ s, x i) (∑ i ∈ s, y i) = b * X := by
  have e : ∑ i ∈ s, y i = b * ∑ i ∈ s, x i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl h
  rw [ratioFit, e, mul_div_cancel_right₀ _ hx, mul_comm]

/-!
### Lemma 6.3 — Changing acreage units

For $`c\ne0`, prove that replacing $`X,x` by $`cX,cx` leaves the ratio estimate unchanged whenever $`x\ne0`.

*Proof.* The revised reading per auxiliary unit becomes $`y/(cx)`. Multiplying by the revised known total gives

$$`(cX)\frac{y}{cx}=X\frac yx.`

The common conversion factor cancels because both readings were converted consistently. The two nonzero assumptions ensure the old and new denominators are legitimate.

*Reading note.* A unit conversion changes the numerical yield per unit and the reported district acreage in opposite directions. A conversion applied to just one of the two acreage totals would generally alter the result.
-/

theorem ratioUnitChange (X x y c : ℝ) (hc : c ≠ 0) (hx : x ≠ 0) :
    ratioFit (c * X) (c * x) y = ratioFit X x y := by
  unfold ratioFit
  field_simp

/-!
### Example 6.4 — Two farms with unequal yields

Farms have $`(x_i,y_i)=(1,1)` and $`(3,6)`. Select one farm uniformly. Compute the design bias of the ratio estimate for total harvest.

*Solution.* The register total is $`4` and the true harvest is $`7`. Selecting the first farm gives yield one and estimate $`4`. Selecting the second gives yield two and estimate $`8`. The two estimates have equal selection probabilities, so the bias is

$$`\frac{4+8}{2}-7=-1.`

The method therefore underestimates by one unit on average for this design. The larger farm supplies three quarters of the district acreage but only half the probability of determining the observed yield.

*Reading note.* The calculation disproves a blanket claim of unbiasedness even with positive auxiliary values and a uniform sampling design.
-/

theorem unequalRatioBias :
    (ratioFit 4 1 1 + ratioFit 4 3 6) / 2 - 7 = -1 := by
  norm_num [ratioFit]

/-!
### Exercise 6.5 — When two farms suffice

Two farms have nonzero acreages $`u,v` and yields $`a,b`. Select one uniformly. Prove that the ratio estimate has bias $`(v-u)(a-b)/2`.

*Hint.* Express the farm harvests as $`au` and $`bv` before expanding.

*Solution.* The ratio readings simplify to $`a` and $`b`. Their expanded estimates have mean $`(u+v)(a+b)/2`. Subtract the true harvest $`au+bv`. Collecting terms gives

$$`\frac{ua+ub+va+vb-2au-2bv}{2}=\frac{(v-u)(a-b)}2.`

Thus in this particular two-farm experiment equal acreages or equal yields suffice for unbiasedness. The factorization also shows that at least one of these equalities is necessary.

*Reading note.* The signs of the acreage and yield contrasts reveal the direction of the bias.
-/

theorem twoRatioBias (u v a b : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    (ratioFit (u + v) u (a * u) + ratioFit (u + v) v (b * v)) / 2 -
      (a * u + b * v) = (v - u) * (a - b) / 2 := by
  simp only [ratioFit, mul_div_cancel_right₀ _ hu, mul_div_cancel_right₀ _ hv]
  ring

/-!
### Exercise 6.6 — The effect of a fixed intercept

Suppose the sample harvest is $`na+bx` and the population harvest is $`Na+bX`, where $`n,N` count farms and $`x\ne0`. Find the ratio error.

*Hint.* Separate the per-farm contribution $`a` from the contribution proportional to acreage.

*Solution.* Distribute the expansion over the two components of the sample harvest.

$$`X\frac{na+bx}{x}=\frac{nXa}{x}+bX.`

Subtracting $`Na+bX` cancels the slope contribution. What remains is $`a(nX/x-N)`. This equals zero whenever the intercept vanishes or when the acreage expansion carries the sample count to the population count.

*Reading note.* A perfect straight-line relation with a nonzero intercept can still leave error. The acreage expansion has no automatic reason to reproduce a count of farms.
-/

theorem ratioIntercept (X x a b n N : ℝ) (hx : x ≠ 0) :
    ratioFit X x (n * a + b * x) - (N * a + b * X) =
    a * (n * X / x - N) := by
  unfold ratioFit
  field_simp
  ring

/-!
### Lemma 6.7 — A correction to an initial estimate

Show that the ratio estimate can be written as $`R=y+(y/x)(X-x)` for $`x\ne0`.

*Proof.* Start with the initial target estimate $`y` and add the discrepancy in the auxiliary total multiplied by the measured yield. Expanding this expression gives

$$`y+\frac yx(X-x)=y+\frac yx X-\frac yx x.`

The last term subtracts exactly $`y` because $`x\ne0`. The only remaining term is $`Xy/x`, the ratio estimate. When $`x=X` the correction vanishes.

*Reading note.* This form links ratio estimation with linear adjustment. The multiplier $`y/x` varies with the sample, a fact that affects its design expectation.
-/

theorem ratioCalibration (X x y : ℝ) (hx : x ≠ 0) :
    ratioFit X x y = y + (y / x) * (X - x) := by
  unfold ratioFit
  field_simp
  ring

/-!
### Workshop 6.8 — Locating the source of bias

On a finite design assume $`\sum_s w_s y_s=Y` and $`x_s\ne0` for every outcome. Show

$$`\sum_s w_sR_s-Y=-\sum_s w_s(x_s-X)\frac{y_s}{x_s}.`

*Hint.* Replace $`Y` by its given weighted sum before subtracting.

*Solution.* Subtraction under the finite sum gives $`\sum_s w_s(R_s-y_s)`. By the correction formula each difference equals $`(y_s/x_s)(X-x_s)`. Reverse the subtraction inside the parentheses, take the common minus sign outside and collect the factors. This proves the claimed identity.

*Reading note.* If also $`\sum_s w_s x_s=X`, the right side is minus the covariance of the expanded auxiliary estimate and the sample ratio. Unbiased component estimates alone do not control this covariance.
-/

theorem ratioBiasIdentity (s : Finset ι) (w x y : ι → ℝ) (X Y : ℝ)
    (hu : ∑ i ∈ s, w i * y i = Y) (hx : ∀ i ∈ s, x i ≠ 0) :
    (∑ i ∈ s, w i * ratioFit X (x i) (y i)) - Y =
    -∑ i ∈ s, w i * ((x i - X) * (y i / x i)) := by
  rw [← hu, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ratioCalibration _ _ _ (hx i hi)]
  ring
end

/-!
## 7. Difference and regression estimation

A register and a fresh survey both give estimates of the same auxiliary total. If the sample overstates that total by fifteen units, how much should we subtract from the estimate of the target? Correcting one for one is the difference method. Regression adjustment lets the response to a one-unit discrepancy have a different size.

Write $`X` for the known auxiliary total, $`Y` for the target, and $`x_s,y_s` for initial estimates on outcome $`s` of a finite design with probabilities $`w_s`. For a chosen slope $`b` use $`D_b=y_s+b(X-x_s)`. The difference estimator uses $`b=1`. A fixed slope is chosen before observing which sample occurs.

Define $`u_s=x_s-X` and $`v_s=y_s-Y`. The mean squared error is the design average of $`(D_b-Y)^2`. Three moments of the two initial errors will determine the entire risk curve. This supplies a precise criterion for comparing slopes independently of the appearance of a fitted line.

*Scope.* Finite designs. Unbiasedness uses a fixed slope and unbiased initial estimates.
-/

/-!
### Lemma 7.1 — Removing part of the error

For $`D_b=y+b(X-x)`, prove $`D_b-Y=(y-Y)-b(x-X)`.

*Proof.* Group the terms $`y` and $`-Y` to obtain the initial target error. The correction that remains is $`b(X-x)`. Since $`X-x=-(x-X)`, this is minus the slope times the auxiliary error. Combining the terms gives the desired expression.

The signs are worth checking with a positive slope. If the sample overstates the known total, $`x-X` is positive. The adjustment then reduces the reported target. A sample below the register total instead receives an increase.

*Reading note.* This identity will let us analyze squared error by working with just two centered readings.
-/

section
variable {ι : Type*}

def regFit (X x y b : ℝ) : ℝ := y + b * (X - x)

lemma regResidual (X Y x y b : ℝ) :
    regFit X x y b - Y = (y - Y) - b * (x - X) := by
  unfold regFit
  ring

/-!
### Theorem 7.2 — A fixed slope preserves unbiasedness

Suppose $`\sum_s w_s=1`, $`\sum_s w_s x_s=X` and $`\sum_s w_s y_s=Y`. For every fixed $`b`, show $`\sum_s w_s D_{b,s}=Y`.

*Proof.* Distribute the weights and separate the sums. The same numbers $`b` and $`X` occur in every outcome, so they can be taken outside the appropriate sums.

$$`\sum_s w_s D_{b,s}=\sum_s w_s y_s+b\left(X\sum_s w_s-\sum_s w_s x_s\right).`

Substitution of the stated expectations turns the right side into $`Y+b(X-X)=Y`. No particular relationship between the two initial errors is needed for this mean calculation.

*Reading note.* The choice of slope will affect squared error. The proof of unbiasedness only used that the slope stays fixed across samples.
-/

theorem fixedSlopeUnbiased (s : Finset ι) (w x y : ι → ℝ) (X Y b : ℝ)
    (hw : ∑ i ∈ s, w i = 1) (hx : ∑ i ∈ s, w i * x i = X)
    (hy : ∑ i ∈ s, w i * y i = Y) :
    ∑ i ∈ s, w i * regFit X (x i) (y i) b = Y := by
  calc
    _ = ∑ i ∈ s, (w i * y i + b * (w i * X - w i * x i)) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold regFit
      ring
    _ = Y := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib, ← Finset.sum_mul, hw, hx, hy]
      ring

/-!
### Example 7.3 — Two corrections to the same reading

With $`X=120`, $`x=135` and $`y=183`, compare the difference estimate with the adjustment using slope two.

*Solution.* The discrepancy is $`120-135=-15`. The difference estimator with unit slope adds this discrepancy once, giving $`183-15=168`. The second rule doubles the discrepancy and gives $`183-30=153`.

Another way to read the first calculation is to keep the target-minus-auxiliary difference $`183-135=48` and add it to the known total $`120`. This gives the same $`168`.

*Reading note.* One realized sample cannot decide which rule has smaller mean squared error. That comparison depends on the errors over every possible sample.
-/

theorem knownDifference :
    regFit 120 135 183 1 = 168 ∧ regFit 120 135 183 2 = 153 := by
  norm_num [regFit]

/-!
### Exercise 7.4 — Preserving a common intercept

Suppose $`y=a+bx`. Verify that using slope $`b` produces the value $`a+bX` for any $`x`.

*Hint.* Expand the correction while leaving the additive term $`a` untouched.

*Solution.* Substitute the given linear formula for $`y`. Then

$$`D_b=a+bx+b(X-x)=a+bx+bX-bx=a+bX.`

The contribution depending on the observed $`x` cancels. In particular, if the same linear relation gives the population target $`Y=a+bX`, the adjustment recovers it exactly.

*Reading note.* Here $`a` is an intercept on the scale of the estimates. A per-unit intercept first needs to be put on the appropriate total scale.
-/

theorem commonIntercept (X x a b : ℝ) :
    regFit X x (a + b * x) b = a + b * X := by
  unfold regFit
  ring

/-!
### Exercise 7.5 — A data-dependent slope can introduce bias

Two equally likely outcomes have $`(x,y)=(1,4)` and $`(3,4)`. Take $`X=2`, $`Y=4` and let $`b=x`. Compute the bias of the adjusted estimator.

*Hint.* Compute the multiplier and the discrepancy separately in each outcome.

*Solution.* In the first outcome the discrepancy equals one and the slope is one, giving $`4+1=5`. In the second the discrepancy is minus one and the slope is three, giving $`4-3=1`. The mean of the adjusted readings is $`3`, so the bias is $`3-4=-1`.

The initial readings have means $`2` and $`4` as required for unbiasedness. The changing slope weights the two corrections unequally. Pulling that slope outside the expectation would have lost this effect.

*Reading note.* The example isolates dependence on the selected sample as the source of the failed fixed-slope argument.
-/

theorem randomSlopeBias :
    (regFit 2 1 4 1 + regFit 2 3 4 3) / 2 - 4 = -1 := by
  norm_num [regFit]

/-!
### Theorem 7.6 — The risk curve

Put $`V=\sum_s w_sv_s^2`, $`C=\sum_s w_su_sv_s`, $`U=\sum_s w_su_s^2`. Show that the mean squared error of the adjusted rule is $`L(b)=V-2bC+b^2U`.

*Proof.* On each outcome the adjusted error is $`v_s-bu_s`. Squaring and multiplying by its design probability gives

$$`w_s(v_s-bu_s)^2=w_sv_s^2-2b\,w_su_sv_s+b^2w_su_s^2.`

Sum across the design. Distributivity separates the three finite sums and the common multipliers $`2b` and $`b^2` can be taken outside. The resulting moments are exactly $`V,C,U` in that order.

*Reading note.* This derivation uses raw second moments of the errors. No centering by their own means or unbiasedness assumption is required.
-/

theorem regRisk (s : Finset ι) (w u v : ι → ℝ) (b : ℝ) :
    (∑ i ∈ s, w i * (v i - b * u i) ^ 2) =
    (∑ i ∈ s, w i * v i ^ 2) - 2 * b * (∑ i ∈ s, w i * u i * v i)
      + b ^ 2 * ∑ i ∈ s, w i * u i ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-!
### Lemma 7.7 — Completing the risk square

Let $`U\ne0`. Prove $`L(b)-L(C/U)=U(b-C/U)^2`, where $`L(b)=V-2bC+b^2U`.

*Proof.* At $`b=C/U` the middle term is $`-2C^2/U` and the final term is $`C^2/U`. Thus $`L(C/U)=V-C^2/U`. Subtract this expression from the original loss.

$$`L(b)-L(C/U)=Ub^2-2bC+C^2/U.`

Expanding $`U(b-C/U)^2` gives exactly those three terms. The algebra is valid for any nonzero $`U`. In the design interpretation $`U` is a sum of squares with nonnegative weights.

*Reading note.* This expression reports the cost of using a slope away from the optimum and how rapidly that cost grows.
-/

def regLoss (V C U b : ℝ) : ℝ := V - 2 * b * C + b ^ 2 * U

theorem regGap (V C U b : ℝ) (h : U ≠ 0) :
    regLoss V C U b - regLoss V C U (C / U) =
      U * (b - C / U) ^ 2 := by
  unfold regLoss
  field_simp
  ring

/-!
### Workshop 7.8 — Choosing a unique optimal adjustment

For $`U>0` show that $`L(b)\le L(C/U)` holds exactly when $`b=C/U`.

*Hint.* Determine when the product of a positive number with a square can be nonpositive.

*Solution.* The inequality is equivalent to $`L(b)-L(C/U)\le0`. Substitute the completed square. If $`b\ne C/U`, then $`(b-C/U)^2>0`. Multiplying by $`U>0` gives a strictly positive difference, contradicting the inequality. Conversely, if $`b=C/U`, the two losses coincide.

Thus the slope $`C/U` uniquely minimizes the loss among fixed slopes. Matching the difference estimator with this optimum would require $`C=U`.

*Reading note.* The optimum uses moments of the full design. Estimating these moments from the selected sample brings back the issue of data-dependent slopes.
-/

theorem regOptimal (V C U b : ℝ) (h : 0 < U) :
    regLoss V C U b ≤ regLoss V C U (C / U) ↔ b = C / U := by
  rw [← sub_nonpos, regGap V C U b h.ne']
  constructor
  · intro hb
    by_contra hn
    exact (mul_pos h (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))).not_ge hb
  · rintro rfl
    simp
end

/-!
## 8. Systematic sampling

A register holds twelve units. Starting at a position chosen uniformly from the first three, an interviewer visits every third unit. This is convenient in the field. But what if the list repeats the same three kinds of units in the same order? An entire sample could then consist of just one kind.

Suppose the population size is $`km` with positive integers $`k,m`. Write position $`i+kj` in zero-based numbering as cell $`(i,j)`, where $`0\le i<k` and $`0\le j<m`. Each position has a unique such expression by division with remainder. Write $`y_{ij}` for its value, $`R_i=\sum_j y_{ij}` for a start total, and $`T=\sum_iR_i` for the population total.

Draw one start $`i` uniformly. This selects the whole row and reports $`\widehat T_i=kR_i`. The formulas use finite sets of starts and columns and real scaling factors. For the design interpretation take exactly $`k` starts. The ordering of the rows reveals how spacing affects precision.

*Scope.* Random start with equal row lengths. Population size is a multiple of spacing.
-/

/-!
### Theorem 8.1 — Every position contributes once

With $`k` equally likely starts the expanded total is unbiased. Equivalently, $`\sum_i k R_i/k=T` with division applied to the entire sum.

*Proof.* Sum the expanded readings over all starts. The common expansion factor comes outside, giving $`k\sum_iR_i`. Dividing by $`k` for the uniform average cancels it, leaving the sum of all row totals. Every population position occurs in exactly one row, so the resulting sum equals $`T`.

*Reading note.* The finite-sum identity only requires $`k\ne0`. Its interpretation as an expectation also uses the fact that the number of equally likely starts is $`k`.
-/

section
variable {ι κ : Type*}

def sysTotal (k : ℝ) (s : Finset κ) (y : ι → κ → ℝ) (i : ι) :=
  k * ∑ j ∈ s, y i j

theorem randomStartTotal (r : Finset ι) (s : Finset κ) (y : ι → κ → ℝ)
    (k : ℝ) (hk : k ≠ 0) :
    (∑ i ∈ r, sysTotal k s y i) / k = ∑ i ∈ r, ∑ j ∈ s, y i j := by
  unfold sysTotal
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hk]

/-!
### Theorem 8.2 — Spread across starts

Prove that the design mean squared error satisfies

$$`\frac1k\sum_i(\widehat T_i-T)^2=k\sum_i(R_i-T/k)^2.`

*Proof.* Factor $`k` out of each error, writing $`kR_i-T=k(R_i-T/k)`. Squaring contributes $`k^2` to every term. The design average divides by $`k`, so exactly one factor of $`k` remains in front of the centered sum.

The centering value $`T/k` is the mean of the start totals, since they sum to $`T`. Unbiasedness identifies the left side with the variance of the estimator.

*Reading note.* Variation within a single start is absent from this formula. The decisive quantity is how much the totals change as the starting position changes.
-/

theorem systematicSpread (r : Finset ι) (s : Finset κ) (y : ι → κ → ℝ)
    (k T : ℝ) (hk : k ≠ 0) :
    (∑ i ∈ r, (sysTotal k s y i - T) ^ 2) / k =
    k * ∑ i ∈ r, ((∑ j ∈ s, y i j) - T / k) ^ 2 := by
  rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold sysTotal
  field_simp


/-!
### Lemma 8.3 — Locking onto a periodic signal

Suppose $`y_{ij}=a_i` at every column $`j`. For any start $`i` and $`m` columns, show that $`\widehat T_i=kma_i`.

*Proof.* The sum over the visited positions consists of $`m` copies of the same number $`a_i`. Their total is $`ma_i`. Multiplying by the spacing $`k` gives the reported value $`kma_i`.

The estimator thus projects the selected phase onto the entire population. Taking more columns increases the count of observations but provides no additional information about the values at other phases.

*Reading note.* Every observed value in such a sample is equal. A zero spread within this sample can coexist with large differences between possible start totals.
-/

theorem phaseEffect (s : Finset κ) (a : ι → ℝ) (i : ι) (k : ℝ) :
    sysTotal k s (fun p _ => a p) i = k * s.card * a i := by
  simp [sysTotal, mul_assoc]

/-!
### Example 8.4 — Twelve positions and three starts

Repeat the pattern $`0,3,6` four times and sample every third position. List the three estimates and calculate their mean squared error for the total $`36`.

*Solution.* Starting at the first phase selects four zeros and reports zero. The second selects four threes and reports $`3\cdot12=36`. The third selects four sixes and reports $`3\cdot24=72`. The true total is $`4(0+3+6)=36`.

Their deviations from the target are $`-36,0,36`. Averaging their squares gives

$$`\frac{1296+0+1296}{3}=864.`

*Reading note.* The mean of the estimates is exactly $`36`. Unbiasedness is compatible with substantial uncertainty when only one start is used.
-/

theorem threeStarts :
    let a : Fin 3 → ℝ := fun i => if i = 0 then 0 else
      if i = 1 then 3 else 6
    let T := sysTotal 3 (Finset.univ : Finset (Fin 4)) (fun p _ => a p)
    T 0 = 0 ∧ T 1 = 36 ∧ T 2 = 72 ∧
      ((T 0 - 36)^2 + (T 1 - 36)^2 + (T 2 - 36)^2) / 3 = 864 := by
  norm_num [sysTotal, Finset.sum_const,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

/-!
### Exercise 8.5 — Perfect balance

Suppose every start total equals $`T/k`. Prove that every reported estimate equals $`T`.

*Hint.* Apply the expansion factor to each start separately.

*Solution.* Pick any start $`i`. Its observed row total is $`T/k` by assumption. Consequently $`\widehat T_i=k(T/k)=T`, since $`k>0`. The start was arbitrary, so the error is zero on every possible outcome.

This condition is stronger than requiring the average of all the estimates to be correct. It removes the entire variation across starts. Individual entries may differ considerably as long as their row totals agree.

*Reading note.* When the population can be ordered using auxiliary information, balancing auxiliary row totals can be a useful aim. The calculation is exact for balanced target totals.
-/

theorem balancedStarts (s : Finset κ) (y : ι → κ → ℝ) (k T : ℝ)
    (hk : k ≠ 0) (h : ∀ i, ∑ j ∈ s, y i j = T / k) (i : ι) :
    sysTotal k s y i = T := by
  rw [sysTotal, h]
  field_simp

/-!
### Exercise 8.6 — Which trend survives subtraction

Suppose $`y_{ij}=a_i+b_j`. Find the difference between estimates from starts $`i` and $`\ell`.

*Hint.* Sum the two parts of each row separately and look for the common column contribution.

*Solution.* The first row total is $`ma_i+\sum_j b_j` and the other is $`ma_\ell+\sum_j b_j`. The same column sum enters both because each start visits the same set of column indices. Subtract and expand by $`k` to obtain

$$`\widehat T_i-\widehat T_\ell=km(a_i-a_\ell).`

Thus even an arbitrarily large common column trend cancels in a start comparison. The phase differences remain fully visible.

*Reading note.* A linear trend in position $`i+kj` fits this model by splitting its starting offset from the progression along the row.
-/

theorem affineRows (s : Finset κ) (a : ι → ℝ) (b : κ → ℝ)
    (i l : ι) (k : ℝ) :
    sysTotal k s (fun p j => a p + b j) i -
    sysTotal k s (fun p j => a p + b j) l =
    k * s.card * (a i - a l) := by
  simp [sysTotal, Finset.sum_add_distrib]
  ring

/-!
### Corollary 8.7 — Pairing complementary starts

Suppose the paired rows satisfy $`\sum_j(y_{ij}+y_{\ell j})=2T/k`. Prove that the average of their two estimates is $`T`.

*Proof.* Distribute the finite sum over addition. The pairing hypothesis says $`R_i+R_\ell=2T/k`. The mean of the two expanded estimates is therefore

$$`\frac{kR_i+kR_\ell}{2}=\frac{k}{2}(R_i+R_\ell)=T.`

A large positive error in one start is exactly offset by the negative error in its partner. Either start alone may still be inaccurate.

*Reading note.* The condition concerns the sum over columns. Complementarity at each individual column would be sufficient, but the result only needs aggregate balance.
-/

theorem parallelStarts (s : Finset κ) (y : ι → κ → ℝ) (i l : ι)
    (k T : ℝ) (h : ∑ j ∈ s, (y i j + y l j) = 2 * T / k)
    (hk : k ≠ 0) : (sysTotal k s y i + sysTotal k s y l) / 2 = T := by
  unfold sysTotal
  rw [← mul_add, ← Finset.sum_add_distrib, h]
  field_simp

/-!
### Workshop 8.8 — Auditing a two-start design

Two equally likely starts have totals $`u,v`. Express the mean squared error of the expanded estimate using only their difference.

*Hint.* Write the population total as $`u+v`. Compute both errors before squaring.

*Solution.* The first estimate is $`2u`, with error $`2u-(u+v)=u-v`. The second is $`2v`, with error $`2v-(u+v)=v-u`. Their errors have opposite signs but identical squares. Hence

$$`\frac{(2u-(u+v))^2+(2v-(u+v))^2}{2}=(u-v)^2.`

The result is zero precisely at equal row totals. Doubling a fixed nonzero row contrast multiplies the mean squared error by four.

*Reading note.* For a proposed ordering whose values are known in a pilot population, this contrast gives a direct check on the spacing.
-/

theorem twoPhaseMSE (u v : ℝ) :
    ((2 * u - (u + v)) ^ 2 + (2 * v - (u + v)) ^ 2) / 2 =
      (u - v) ^ 2 := by
  ring
end

/-!
## 9. Clusters of unequal sizes

A survey chooses a classroom and interviews everyone in it. Does the average of classroom means describe the typical pupil? A small classroom contributes one classroom mean just as a large one does. The population of pupils gives the larger classroom more weight. We need to distinguish these two ways of choosing what counts equally.

Partition a finite population into nonempty clusters indexed by $`i`. Write $`m_i` for the number of units in cluster $`i`, $`u_i` for its mean and $`t_i=m_i u_i` for its total. Thus $`M=\sum_i m_i` is population size and $`T=\sum_i t_i` is the target total. The unit mean is $`T/M`.

Choose a single cluster with probabilities $`p_i>0` summing to one. We observe its entire contents. A design with probability proportional to size uses $`p_i=m_i/M`. The calculations allow general real weights and state the extra positivity or nonzero conditions needed for division and comparison.

*Scope.* One cluster is selected and fully observed. Sizes and probabilities are known.
-/

/-!
### Lemma 9.1 — Reconstructing the unit mean

For $`M\ne0`, express the population mean as a weighted sum of the cluster means.

$$`\frac{\sum_i m_i u_i}{M}=\sum_i\frac{m_i}{M}u_i.`

*Proof.* Begin with each cluster's contribution $`m_i u_i` to the population total. Division by the fixed population size distributes over the finite sum. Within one summand, associativity and commutativity of multiplication move the factor $`1/M` next to $`m_i`, giving $`(m_i/M)u_i`.

The weights are the proportions of the population in the respective clusters. In particular, a cluster with twice as many pupils receives twice as much weight in a pupil average.

*Reading note.* This identity uses a partition of the population for its interpretation. Overlapping groups would count some units more than once.
-/

section
variable {ι : Type*}

lemma clusterTotal (s : Finset ι) (m u : ι → ℝ)
    (M : ℝ) (h : M ≠ 0) :
    (∑ i ∈ s, m i * u i) / M = ∑ i ∈ s, (m i / M) * u i := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

/-!
### Theorem 9.2 — Bias from equal classroom weights

Two clusters have sizes $`m,n` and means $`a,b`. Select one uniformly and report its mean. Prove that the design bias for the unit mean is

$$`\frac{(n-m)(a-b)}{2(m+n)}.`

*Proof.* The reported mean has expectation $`(a+b)/2`. The population mean is $`(ma+nb)/(m+n)`. Subtract the second from the first using the common denominator $`2(m+n)`, which is positive for nonempty clusters.

The numerator becomes $`(a+b)(m+n)-2ma-2nb`. Collect the terms involving $`a` and $`b` separately to obtain $`(n-m)a-(n-m)b`. Factoring gives the displayed expression.

*Reading note.* Both a size contrast and a mean contrast are needed for bias in this two-cluster example.
-/

theorem clusterBias (m n a b : ℝ) (h : m + n ≠ 0) :
    (a + b) / 2 - (m * a + n * b) / (m + n) =
    (n - m) * (a - b) / (2 * (m + n)) := by
  field_simp
  ring

/-!
### Example 9.3 — Four pupils in two groups

One group contains a single pupil with score two. Another contains three pupils whose mean is ten. Compare the equal-group mean with the individual mean.

*Solution.* Selecting one of the two groups uniformly and reporting its mean yields the expected score $`(2+10)/2=6`. The groups contribute totals $`1\cdot2=2` and $`3\cdot10=30`. The four pupils therefore have mean

$$`(1\cdot2+3\cdot10)/(1+3)=8.`

The equally weighted group mean is two points lower. Only one pupil is in the lower-scoring group, yet a uniform draw gives that group half the chance of determining the reported mean.

*Reading note.* Both numbers summarize the same population. Their interpretations differ because a group and an individual supply different units of averaging.
-/

theorem unevenGroups :
    ((2 : ℝ) + 10) / 2 = 6 ∧ (1 * 2 + 3 * 10 : ℝ) / (1 + 3) = 8 := by
  norm_num

/-!
### Theorem 9.4 — Expanding a single cluster total

Select cluster $`i` with positive probability $`p_i` and report $`t_i/p_i`. Show that the design expectation equals $`T`.

*Proof.* Since each cluster is observed in full when selected, the estimate on that outcome is the known cluster total divided by its chance of selection. The outcome contributes $`p_i(t_i/p_i)` to the design expectation. Positivity permits cancellation of $`p_i`, leaving exactly $`t_i`.

Summing these contributions over all possible draws gives $`\sum_i t_i=T`. The estimate is unbiased for the population total regardless of the relationship between size and mean.

*Reading note.* Clusters of small probability receive a large expansion. Their influence on squared error is worth checking before implementing a design.
-/

theorem inverseProbability (s : Finset ι) (p t : ι → ℝ)
    (hp : ∀ i ∈ s, p i ≠ 0) :
    ∑ i ∈ s, p i * (t i / p i) = ∑ i ∈ s, t i := by
  apply Finset.sum_congr rfl
  intro i hi
  exact mul_div_cancel₀ _ (hp i hi)

/-!
### Exercise 9.5 — Checking the size probabilities

Assuming $`M=\sum_i m_i\ne0`, show that the size weights $`m_i/M` sum to one.

*Hint.* Bring the common denominator outside the finite sum.

*Solution.* Add the proposed probabilities before choosing a cluster. The denominator is fixed, so distributivity gives

$$`\sum_i m_i/M=\left(\sum_i m_i\right)/M=M/M=1.`

The last division is legitimate by the nonzero assumption. In the survey setting each size is strictly positive and the population is nonempty, so every weight is positive as well. Together these facts make a valid distribution on the clusters.

*Reading note.* To implement the design, one can pick a uniformly random pupil from a complete register and visit that pupil's group. Exactly $`m_i` register entries lead to cluster $`i`.
-/

theorem sizeSelection (s : Finset ι) (m : ι → ℝ)
    (M : ℝ) (hm : ∑ i ∈ s, m i = M) (hM : M ≠ 0) :
    ∑ i ∈ s, m i / M = 1 := by
  rw [← Finset.sum_div, hm, div_self hM]

/-!
### Exercise 9.6 — Why the raw cluster mean now works

When a cluster of size $`m` and mean $`u` is selected with probability $`m/M`, simplify its inverse-probability total estimate divided by $`M`. Assume $`m,M>0`.

*Hint.* Replace the total by $`mu` and divide by the fraction $`m/M`.

*Solution.* The selected cluster gives an expanded total of $`mu/(m/M)`. Invert the probability, obtaining $`mu(M/m)=Mu`. Dividing by the population size gives $`u`.

Thus the cluster mean itself is the expanded estimate of the population mean under this design. The preceding unbiasedness argument for totals applies, since all the selection probabilities are positive. Dividing by the fixed population size preserves the expectation calculation.

*Reading note.* Size weighting has already occurred at selection. Applying a second size weight to the reported mean would change the estimator.
-/

theorem sizeMean (m u M : ℝ) (hm : m ≠ 0) (hM : M ≠ 0) :
    (m * u) / (m / M) / M = u := by
  field_simp

/-!
### Lemma 9.7 — A formula for cluster risk

For positive selection probabilities, prove this identity for the design mean squared error of the expanded total.

$$`\sum_i p_i(t_i/p_i-T)^2=\sum_i\frac{(t_i-p_iT)^2}{p_i}`

*Proof.* The error in cluster $`i` equals $`(t_i-p_i T)/p_i`. Squaring divides the squared discrepancy by $`p_i^2`. Multiplication by the design probability cancels one factor in this denominator, giving $`(t_i-p_iT)^2/p_i`. Summing proves the identity.

*Reading note.* When the discrepancy $`t_i-p_iT` is held fixed, small selection probability magnifies its contribution. Matching probabilities to totals would reduce these discrepancies.
-/

theorem clusterRisk (s : Finset ι) (p t : ι → ℝ) (T : ℝ)
    (h : ∀ i ∈ s, p i ≠ 0) :
    (∑ i ∈ s, p i * (t i / p i - T) ^ 2) =
      ∑ i ∈ s, (t i - p i * T) ^ 2 / p i := by
  apply Finset.sum_congr rfl
  intro i hi
  have hp := h i hi
  field_simp

/-!
### Workshop 9.8 — A zero-risk design

Suppose $`p_i>0` for every cluster. Show that the expanded total has zero mean squared error exactly when $`t_i=p_iT` for every $`i`.

*Hint.* Use the risk formula and decide when a sum of nonnegative terms can vanish.

*Solution.* Each term $`(t_i-p_iT)^2/p_i` is nonnegative because its denominator is positive. If their finite sum is zero then every term must vanish. With positive denominators this is equivalent to the vanishing of every squared numerator. Each equation therefore reads $`t_i=p_iT`.

Conversely those equalities make every numerator zero, so their sum is zero. In particular, if all cluster means equal a common value $`u`, then $`T=Mu` and the size probabilities give $`p_iT=m_i u=t_i`.

*Reading note.* This is a benchmark for assessing an available size measure. The design generally has to be chosen before the cluster totals are observed.
-/

theorem exactPps (s : Finset ι) (p t : ι → ℝ) (T : ℝ)
    (hp : ∀ i ∈ s, 0 < p i) :
    (∑ i ∈ s, p i * (t i / p i - T) ^ 2) = 0 ↔
      ∀ i ∈ s, t i = p i * T := by
  rw [clusterRisk s p t T (fun i hi => (hp i hi).ne')]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i hi =>
    div_nonneg (sq_nonneg _) (hp i hi).le)]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  simp [div_eq_zero_iff, (hp i hi).ne', sub_eq_zero]
end

/-!
## 10. Two-stage sampling

A register lists schools and their sizes. Visiting a whole selected school may still exceed the budget. A second draw inside that school reduces the fieldwork, but what extra uncertainty does it introduce? A tree with probabilities on both levels lets us trace the change one branch at a time.

Choose a first-stage unit $`i` from a finite set with probabilities $`p_i`. Conditional on $`i`, draw $`j` from the finite set $`R_i` with probabilities $`q_{ij}`. Each list of probabilities is nonnegative and sums to one. The joint probability of leaf $`(i,j)` is $`p_iq_{ij}`. Second-stage choices can differ across first-stage units.

Let $`z_{ij}` be the estimate reported at the selected leaf. Its conditional mean is $`a_i=\sum_{j\in R_i}q_{ij}z_{ij}`. For a fixed target $`t`, we will split the overall mean squared error into variation inside selected units and error remaining in their conditional means.

*Scope.* Finite two-stage designs. Divisions require positive probabilities.
-/

/-!
### Lemma 10.1 — Total probability at the leaves

Given $`\sum_i p_i=1` and $`\sum_{j\in R_i}q_{ij}=1` for every $`i`, prove $`\sum_i\sum_{j\in R_i}p_iq_{ij}=1`.

*Proof.* Focus on one first-stage choice $`i`. Its probability $`p_i` stays fixed while $`j` runs over the second-stage choices. Taking it outside the inner sum gives

$$`\sum_{j\in R_i}p_iq_{ij}=p_i\sum_{j\in R_i}q_{ij}=p_i.`

Sum this equality over the first-stage choices. Their probabilities sum to one, so the complete list of leaf probabilities is normalized.

*Reading note.* The conditional lists may have different lengths. Each list must exhaust the possibilities under its own first-stage choice.
-/

section
variable {ι κ : Type*}

lemma jointMass (s : Finset ι) (r : ι → Finset κ)
    (p : ι → ℝ) (q : ι → κ → ℝ) (hp : ∑ i ∈ s, p i = 1)
    (hq : ∀ i ∈ s, ∑ j ∈ r i, q i j = 1) :
    ∑ i ∈ s, ∑ j ∈ r i, p i * q i j = 1 := by
  rw [← hp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_sum, hq i hi, mul_one]

/-!
### Theorem 10.2 — Averaging in stages

For arbitrary estimates $`z_{ij}` show that the full design expectation equals the average of the conditional means.

$$`\sum_i\sum_{j\in R_i}p_iq_{ij}z_{ij}=\sum_i p_i\sum_{j\in R_i}q_{ij}z_{ij}.`

*Proof.* Fix $`i` and regroup each summand as $`p_i(q_{ij}z_{ij})`. Since the first factor is constant along the branch, distributivity takes it outside the sum over $`R_i`. Repeating this in every branch gives the displayed formula.

The expression inside the final sum has an immediate interpretation. It is the expected report if the first-stage outcome is already known and the second draw has yet to take place.

*Reading note.* The finite-sum calculation uses no independence assumption. The conditional probabilities can depend on the chosen first-stage unit.
-/

theorem nestedMean (s : Finset ι) (r : ι → Finset κ)
    (p : ι → ℝ) (q z : ι → κ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ r i, p i * q i j * z i j) =
    ∑ i ∈ s, p i * ∑ j ∈ r i, q i j * z i j := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum, mul_assoc]

/-!
### Theorem 10.3 — One leaf estimates the total

Suppose each leaf corresponds to one population unit with value $`y_{ij}` and all branch probabilities are positive. Prove that $`z_{ij}=y_{ij}/(p_iq_{ij})` is unbiased for $`\sum_i\sum_{j\in R_i}y_{ij}`.

*Proof.* Within a fixed first-stage branch, the contribution of leaf $`j` to the full design average is

$$`p_iq_{ij}\,\frac{y_{ij}}{p_iq_{ij}}=y_{ij}.`

The product in the denominator is nonzero because both individual probabilities are positive. Summing over the branch gives its total. Summing over the branches gives the population total because each unit corresponds to one leaf.

*Reading note.* Expansion by the conditional probability alone would miss the chance of reaching this branch. The Lean proof applies the one-draw cancellation identity separately within each branch.
-/

theorem twoStageTotal (s : Finset ι) (r : ι → Finset κ)
    (p : ι → ℝ) (q y : ι → κ → ℝ)
    (hp : ∀ i ∈ s, p i ≠ 0)
    (hq : ∀ i ∈ s, ∀ j ∈ r i, q i j ≠ 0) :
    (∑ i ∈ s, ∑ j ∈ r i,
      p i * q i j * (y i j / (p i * q i j))) =
    ∑ i ∈ s, ∑ j ∈ r i, y i j := by
  apply Finset.sum_congr rfl
  intro i hi
  exact inverseProbability _ _ _ (fun j hj =>
    mul_ne_zero (hp i hi) (hq i hi j hj))

/-!
### Exercise 10.4 — Uniform selection through unequal groups

A school with $`m` pupils is selected with probability $`m/M` from a population of $`M` pupils. Then one of its pupils is drawn uniformly. Find that pupil's joint probability and the total estimate from score $`y`.

*Hint.* A larger school is easier to reach, but each pupil there has more competitors.

*Solution.* Multiply the two branch probabilities. Since $`m,M>0`, cancellation gives

$$`\frac mM\cdot\frac1m=\frac1M.`

Every pupil therefore has the same chance of selection. The inverse-probability estimate divides the selected score by $`1/M` and hence equals $`My`. Both formulas have lost their dependence on the school size.

*Reading note.* The second-stage draw has balanced out the unequal first-stage probabilities. Selecting schools uniformly instead would give pupils in smaller schools higher individual chances.
-/

theorem equalLeaf (m M y : ℝ) (hm : m ≠ 0) (hM : M ≠ 0) :
    (m / M) * (1 / m) = 1 / M ∧ y / ((m / M) * (1 / m)) = M * y := by
  constructor <;> field_simp

/-!
### Example 10.5 — A selected pupil with score ten

In a population of four pupils the school of three pupils is selected with probability $`3/4`. A particular pupil in it scores ten. Compute the probability of drawing this pupil after uniform selection inside the school and the resulting estimate of total score.

*Solution.* The chance of reaching the school is $`3/4` and the chance of drawing this particular pupil once there is $`1/3`. Thus the leaf probability is $`(3/4)(1/3)=1/4`. Its estimated total is

$$`10/(1/4)=40.`

The reported total describes one outcome. The actual total also depends on the scores of the other pupils, which remain unobserved on this visit.

*Reading note.* The score ten should be divided by the probability of the individual leaf. Other pupils with an identical score would still be distinct leaves.
-/

theorem leafExample :
    (3 / 4 : ℝ) * (1 / 3) = 1 / 4 ∧
    (10 : ℝ) / ((3 / 4) * (1 / 3)) = 40 := by
  norm_num

/-!
### Exercise 10.6 — Centering within a branch

In a branch write $`q_j` for the probabilities, $`z_j` for the readings and $`a=\sum_j q_jz_j` for their mean. Prove $`\sum_j q_j(z_j-a)=0`.

*Hint.* Separate the contribution of the constant $`a` and keep the weights attached to it.

*Solution.* Expanding the weighted residual and summing yields

$$`\sum_j q_jz_j-\sum_j q_ja=a-a\sum_j q_j.`

The conditional probabilities on this branch sum to one. Hence the final expression is $`a-a=0`. This proof works in each branch separately, even if the means differ from one branch to another.

*Reading note.* The residual is centered by its own conditional mean. Subtracting the overall mean instead would usually leave a nonzero branch average.
-/

lemma stageResidual (r : Finset κ) (q z : κ → ℝ) (a : ℝ)
    (hq : ∑ j ∈ r, q j = 1) (ha : ∑ j ∈ r, q j * z j = a) :
    ∑ j ∈ r, q j * (z j - a) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq, ha]
  ring

/-!
### Lemma 10.7 — Moving the center of a squared error

For normalized weights $`q_j` and mean $`a=\sum_j q_jz_j` prove that

$$`\sum_j q_j(z_j-t)^2=\sum_jq_j(z_j-a)^2+(a-t)^2.`

*Proof.* Write $`z_j-t=(z_j-a)+(a-t)` and square. After weighting, the mixed terms sum to $`2(a-t)\sum_j q_j(z_j-a)`, which vanishes by centering. The constant square contributes $`(a-t)^2\sum_jq_j=(a-t)^2`.

The remaining terms are the squared deviations from the branch mean with their own conditional weights. Combining the contributions proves the formula.

*Reading note.* This identity uses a fixed target $`t` and does not require the branch mean to equal it.
-/

theorem stageShift (r : Finset κ) (q z : κ → ℝ) (a t : ℝ)
    (hq : ∑ j ∈ r, q j = 1) (ha : ∑ j ∈ r, q j * z j = a) :
    (∑ j ∈ r, q j * (z j - t) ^ 2) =
      (∑ j ∈ r, q j * (z j - a) ^ 2) + (a - t) ^ 2 := by
  have E := stageResidual r q z a hq ha
  have e : (∑ j ∈ r, q j * (z j - t) ^ 2) =
      ∑ j ∈ r, (q j * (z j - a) ^ 2 +
      2 * (a - t) * (q j * (z j - a)) + q j * (a - t) ^ 2) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, E, hq]
  ring

/-!
### Workshop 10.8 — Separating the two sources of error

For normalized branch probabilities and conditional means $`a_i`, prove the decomposition

$$`\sum_{i,j}p_iq_{ij}(z_{ij}-t)^2`

$$`{}=\sum_i p_i\sum_j q_{ij}(z_{ij}-a_i)^2+\sum_i p_i(a_i-t)^2.`

*Hint.* Average the squared error in stages and apply the change of center inside each branch.

*Solution.* Use the tower identity with readings $`(z_{ij}-t)^2`. In each branch the previous lemma splits the conditional mean squared error into its variance plus $`(a_i-t)^2`. Multiply this identity by $`p_i` and sum over the branches. Distributing the outer sum gives the result.

*Reading note.* Replacing the second draw by the exact conditional mean would eliminate the first term. The second term would remain.
-/

theorem twoStageRisk (s : Finset ι) (r : ι → Finset κ) (t : ℝ)
    (p a : ι → ℝ) (q z : ι → κ → ℝ)
    (hq : ∀ i ∈ s, ∑ j ∈ r i, q i j = 1)
    (ha : ∀ i ∈ s, ∑ j ∈ r i, q i j * z i j = a i) :
    (∑ i ∈ s, ∑ j ∈ r i, p i * q i j * (z i j - t) ^ 2) =
      (∑ i ∈ s, p i * (∑ j ∈ r i, q i j * (z i j - a i) ^ 2)) +
      ∑ i ∈ s, p i * (a i - t) ^ 2 := by
  rw [nestedMean s r p q (fun i j => (z i j - t) ^ 2),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [stageShift _ _ _ _ _ (hq i hi) (ha i hi), mul_add]
end

/-!
## 11. Nonresponse and bias

Eight of every ten sampled households send back a questionnaire. Their average score is sixty. How much could the overall mean differ? A response rate tells us how much weight is missing. To understand the direction and size of the error we also need information about the missing households.

First fix the groups. Write $`r` for the responding fraction, $`a` for the respondent mean and $`b` for the missing group mean. Their combined mean is $`M(r,a,b)=ra+(1-r)b`. If a group has zero size its placeholder mean carries zero weight. The gap for a realized split is a descriptive error.

For a repeated selection or response procedure, let $`p_s` be the probability of outcome $`s` and $`E_p` its expectation. The design bias of an estimator $`T` for $`\theta` is $`E_pT-\theta`. We will distinguish this average quantity from the realized gap and prove a follow-up correction.

*Scope.* Fixed group means for sensitivity analysis. Design expectations for follow-up.
-/

/-!
### Lemma 11.1 — The respondent gap

For fixed respondent fraction $`r` and group means $`a,b`, prove

$$`a-M(r,a,b)=(1-r)(a-b).`

*Proof.* Substitute the definition of the combined mean. The difference is $`a-ra-(1-r)b`. Factor the first two terms as $`(1-r)a`. A second factorization gives $`(1-r)(a-b)`.

For $`0\le r\le1` the multiplier is nonnegative. Thus when the missing group has a smaller mean, the respondent mean can overstate the overall mean. Reversing the ordering reverses the direction of the gap.

*Reading note.* The response rate alone cannot give the sign of the error. The contrast between group means supplies that information.
-/

def responseMixture (r a b : ℝ) := r*a + (1-r)*b

theorem responseGap (r a b : ℝ) :
    a - responseMixture r a b = (1-r)*(a-b) := by
  unfold responseMixture
  ring

/-!
### Exercise 11.2 — When does the gap vanish?

Show that $`a=M(r,a,b)` if and only if $`r=1` or $`a=b`.

*Hint.* A product of real numbers vanishes exactly when at least one factor vanishes.

*Solution.* Equality of the two means is equivalent to zero difference. The respondent gap formula writes this difference as $`(1-r)(a-b)`. Since real numbers have no zero divisors, the product vanishes exactly when $`1-r=0` or $`a-b=0`.

These are precisely $`r=1` and $`a=b`. Each condition also suffices by substitution into the product.

*Reading note.* Complete response removes the missing contribution. With incomplete response, identical group means would also suffice, although the missing mean is generally unknown.
-/

theorem responseExact (r a b : ℝ) :
    a = responseMixture r a b ↔ r = 1 ∨ a = b := by
  rw [← sub_eq_zero, responseGap, mul_eq_zero,
    sub_eq_zero, sub_eq_zero, eq_comm (a := 1)]

/-!
### Example 11.3 — An eighty percent response

Suppose $`r=4/5`, the respondent mean is $`60` and the missing group mean is $`40`. Compute the overall mean and the discrepancy of the respondent mean.

*Solution.* Respondents contribute $`(4/5)60=48` and the missing group contributes $`(1/5)40=8`. Thus the overall mean is $`48+8=56`. Reporting sixty gives an overstatement of four points.

The gap identity provides a second check. The difference between group means is twenty points and the missing group accounts for one fifth of the population. Their product equals four.

*Reading note.* In a real survey the value forty might come from an intensive follow-up study or be a hypothetical scenario. The response count by itself does not establish it.
-/

theorem responseExample :
    responseMixture (4/5) 60 40 = 56 ∧
    60 - responseMixture (4/5) 60 40 = 4 := by
  norm_num [responseMixture]

/-!
### Theorem 11.4 — A range for the missing mean

Suppose $`r\le1` and $`L\le b\le U`. Show that

$$`M(r,a,L)\le M(r,a,b)\le M(r,a,U).`

*Proof.* Since $`r\le1`, the coefficient $`1-r` attached to the missing group is nonnegative. Multiplying both inequalities for $`b` by this coefficient preserves their direction. Adding the same term $`ra` to each expression yields the displayed bounds.

If $`r=1`, all three quantities are $`a`. Otherwise larger possible missing means move the combined mean upward.

*Reading note.* For a score bounded between zero and one hundred, taking those endpoints gives bounds that need no estimate of the missing group mean.
-/

theorem missingRange (r a b L U : ℝ) (hr : r ≤ 1) (hb : L ≤ b)
    (hu : b ≤ U) :
    responseMixture r a L ≤ responseMixture r a b ∧
    responseMixture r a b ≤ responseMixture r a U := by
  have h := sub_nonneg.mpr hr
  exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left hb h) _,
    add_le_add_right (mul_le_mul_of_nonneg_left hu h) _⟩

/-!
### Exercise 11.5 — Width of the sensitivity interval

Given a range $`[L,U]` for the missing mean, prove that the endpoints for the overall mean differ by $`(1-r)(U-L)`.

*Hint.* Which term is shared by the two endpoint calculations?

*Solution.* Subtract the endpoint associated with $`L` from the endpoint associated with $`U`. The common respondent contribution $`ra` cancels.

$$`M(r,a,U)-M(r,a,L)=(1-r)U-(1-r)L=(1-r)(U-L).`

The width is the product of the missing fraction and the original range width. Holding that range fixed, halving the missing fraction halves the resulting uncertainty interval.

*Reading note.* This interval describes sensitivity to assumptions about the missing mean. It does not have a confidence level attached to it.
-/

theorem sensitivityWidth (r a L U : ℝ) :
    responseMixture r a U - responseMixture r a L = (1-r)*(U-L) := by
  unfold responseMixture
  ring

/-!
### Theorem 11.6 — Bias of the unadjusted total

Let $`R_i(s)` indicate whether unit $`i` is observed. For fixed values $`y_i`, compute the bias of the observed total $`D_y=\sum_i y_iR_i` for $`Y=\sum_i y_i`.

*Proof.* Write $`\rho_i=E_pR_i`. The expected observed total is $`\sum_i y_i\rho_i` by linearity. Subtract the target term by term to obtain

$$`E_pD_y-Y=\sum_i(y_i\rho_i-y_i)=\sum_i y_i(\rho_i-1).`

For nonnegative values and observation probabilities at most one, every contribution to this bias is nonpositive.

*Reading note.* The calculation concerns a total in which unobserved values contribute zero. A respondent mean has a random denominator and needs a different calculation.
-/

section
variable {Ω U : Type*} [Fintype Ω] [Fintype U]

theorem missingTotal (p : Ω → ℝ) (R : U → Ω → ℝ) (y : U → ℝ) :
    designMean p (drawnTotal R y) - ∑ i, y i =
      ∑ i, y i * (designMean p (R i) - 1) := by
  rw [expectedDraw, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-!
### Workshop 11.7 — Following up missing units

Fix $`r,a,b`. A follow-up design with normalized probabilities yields an estimator $`T` unbiased for the missing mean $`b`. Prove $`M(r,a,T)` is unbiased for the overall mean $`M(r,a,b)`.

*Hint.* Condition on the original response split. In the follow-up design, which terms remain fixed?

*Solution.* The term $`ra` is constant over follow-up outcomes and has expectation $`ra`. The remaining term has the fixed coefficient $`1-r`. Hence

$$`E_p[ra+(1-r)T]=ra+(1-r)E_pT=ra+(1-r)b.`

This is exactly the target mean, proving the claim. The given follow-up unbiasedness is used only in the second equality.

*Reading note.* A simple random subsample of the missing group with complete follow-up supplies such a mean estimator. Continuing nonresponse would need separate treatment.
-/

theorem followUp (p t : Ω → ℝ) (r a b : ℝ) (hp : ∑ s, p s = 1)
    (h : designUnbiased p t b) :
    designUnbiased p (fun s => responseMixture r a (t s))
      (responseMixture r a b) := by
  unfold designUnbiased at *
  unfold responseMixture
  rw [designAdd, meanConstant p hp, designScale, h]
end

/-!
## 12. Calibration and unequal inclusion

Two units have different chances of selection. How much weight must each observed value receive if the estimated total is to be unbiased for every possible pair of values? A second question arises when the survey has a known auxiliary total. Can we use that information to correct the estimate on each realized sample?

Use a finite population $`U` with study values $`y_i` and auxiliary values $`x_i`. Let $`I_i` be the inclusion indicators of a design with probabilities $`p_s` and write $`\pi_i=E_p I_i`. For fixed weights $`w_i` write $`D_w(y)=\sum_i I_iw_i y_i`, and denote the population totals by $`Y=\sum_i y_i` and $`X=\sum_i x_i`.

Calibration asks that an estimation rule reproduce a known auxiliary total. We will study an additive adjustment with fixed coefficient and distinguish exact agreement on a realized sample from unbiasedness across repeated draws.

*Scope.* Fixed weights and coefficients. Any joint observation probability is specified.
-/

/-!
### Lemma 12.1 — Bias from arbitrary weights

For fixed weights $`w_i` and values $`y_i`, show

$$`E_pD_w(y)-Y=\sum_i(w_i\pi_i-1)y_i.`

*Proof.* Apply the expected sample total formula to the fixed values $`w_i y_i`. This gives $`\sum_i w_i y_i\pi_i`. Subtract the true population total $`\sum_i y_i` term by term. Factoring $`y_i` out of each difference yields the claimed expression.

The identity keeps the contribution from each unit separate. Opposite signs could cancel for one particular set of values even when some weight factors are incorrect.

*Reading note.* If $`w_i\pi_i=1` for every $`i`, the bias vanishes for all populations. We next show why these equations are forced by that stronger requirement.
-/

section
variable {Ω U : Type*} [Fintype Ω] [Fintype U]

theorem weightBias (p : Ω → ℝ) (I : U → Ω → ℝ) (w y : U → ℝ) :
    designMean p (drawnTotal I (fun i => w i * y i)) - ∑ i, y i =
      ∑ i, (w i * designMean p (I i) - 1) * y i := by
  rw [expectedDraw, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-!
### Theorem 12.2 — Unbiased for every population

A fixed weight rule $`D_w` is unbiased for every vector of study values exactly when $`w_i\pi_i=1` for every unit.

*Proof.* Suppose the rule is always unbiased. Fix a unit $`j` and choose a test population with $`y_j=1` and $`y_i=0` for every $`i\ne j`. The bias formula leaves just $`w_j\pi_j-1`. This must vanish, and $`j` was arbitrary.

Conversely, if $`w_i\pi_i=1` holds throughout the population, every term of the bias sum is zero for every choice of $`y`. This proves universal unbiasedness.

*Reading note.* For positive inclusion probabilities the equations determine each weight uniquely as $`1/\pi_i`. The conclusion applies to fixed weights in the stated class of estimators.
-/

theorem universalWeights [DecidableEq U] (p : Ω → ℝ) (I : U → Ω → ℝ)
    (w : U → ℝ) :
    (∀ y : U → ℝ, designUnbiased p
      (drawnTotal I (fun i => w i * y i)) (∑ i, y i)) ↔
      ∀ i, w i * designMean p (I i) = 1 := by
  constructor
  · intro h j
    have k := sub_eq_zero.mpr (h (fun i => if i = j then 1 else 0))
    rw [weightBias] at k
    simpa [mul_ite, sub_eq_zero] using k
  · intro h y
    rw [designUnbiased, ← sub_eq_zero, weightBias]
    simp [h]

/-!
### Example 12.3 — One unequal draw

Select the first unit with probability $`1/4` and the second with probability $`3/4`. Their values are $`a,b`. Prove that reporting $`4a` in the first case and $`4b/3` in the second is unbiased for $`a+b`.

*Solution.* The two weights are the reciprocals of the probabilities. The design expectation, computed over both outcomes, is

$$`\tfrac14(4a)+\tfrac34(4b/3)=a+b.`

Each selected value contributes its full population value after averaging. The rarer selection receives a larger multiplier, exactly compensating for how seldom it appears.

*Reading note.* If the first unit carries a large value, the occasional report $`4a` can be very large. An unbiased total can still have substantial variance.
-/

def unequalTwo (s : Fin 2) : ℝ := if s = 0 then 1/4 else 3/4

theorem unequalDraw (a b : ℝ) :
    designUnbiased unequalTwo (fun s => if s = 0 then 4*a else 4*b/3)
      (a+b) := by
  simp [designUnbiased, designMean, unequalTwo, Fin.sum_univ_succ]

/-!
### Exercise 12.4 — Hitting the auxiliary total

For known $`X=\sum_i x_i` and fixed $`c`, put $`A_c(y)=D_w(y)+c(X-D_w(x))`. Show $`A_1(x)=X` on every sample.

*Hint.* Substitute the auxiliary variable for the study variable in both occurrences of the weighted total.

*Solution.* With $`y=x` and $`c=1`, the estimate becomes

$$`D_w(x)+(X-D_w(x))=X.`

The same weighted total appears with opposite signs in the two terms. Thus it cancels for every outcome, without averaging over the design. No assumption on the initial weights is needed.

*Reading note.* This is an exact calibration check on the auxiliary variable. It alone says nothing about accuracy on an unrelated study variable.
-/

def adjustedTotal (I : U → Ω → ℝ) (w x y : U → ℝ) (c : ℝ) (s : Ω) :=
  drawnTotal I (fun i => w i * y i) s +
    c * ((∑ i, x i) - drawnTotal I (fun i => w i * x i) s)

omit [Fintype Ω] in
theorem auxiliaryExact (I : U → Ω → ℝ) (w x : U → ℝ) (s : Ω) :
    adjustedTotal I w x x 1 s = ∑ i, x i := by
  unfold adjustedTotal
  ring

/-!
### Exercise 12.5 — Working with residuals

Write $`A_c(y)=D_w(y)+c(X-D_w(x))`. Prove that $`A_c(y)=cX+D_w(y-cx)` for every sample.

*Hint.* Expand the two weighted totals over the same units and collect their coefficients.

*Solution.* First separate the constant contribution $`cX`. The remaining terms are $`D_w(y)-cD_w(x)`. On a fixed sample the indicators and weights in these two totals coincide, so unit $`i` contributes

$$`I_iw_i y_i-c I_iw_i x_i=I_iw_i(y_i-cx_i).`

Summing yields the weighted total of the residuals $`y_i-cx_i`. Restoring $`cX` proves the identity.

*Reading note.* A well chosen coefficient can make the residuals small. This identity explains why a reliable auxiliary total may help control sampling error.
-/

omit [Fintype Ω] in
theorem residualIdentity (I : U → Ω → ℝ) (w x y : U → ℝ)
    (c : ℝ) (s : Ω) :
    adjustedTotal I w x y c s = c * (∑ i, x i) +
      drawnTotal I (fun i => w i * (y i - c*x i)) s := by
  unfold adjustedTotal drawnTotal
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-!
### Theorem 12.6 — Unbiased difference adjustment

Assume a normalized design with fixed $`w_i\pi_i=1` for all units. For any fixed $`c`, show that $`A_c(y)` is unbiased for $`Y`.

*Proof.* The residual identity gives $`A_c(y)=cX+D_w(y-cx)`. Universal unbiasedness applies to the fixed residual vector. The expectation of its weighted total is therefore $`\sum_i(y_i-cx_i)`.

Taking expectations and using normalization for the constant gives

$$`E_pA_c(y)=cX+\sum_i(y_i-cx_i)=cX+Y-cX=Y.`

This proves the claim without requiring a perfect relationship between the study variable and the auxiliary variable.

*Reading note.* If the coefficient is estimated from the selected sample, the residual vector is random. The same unbiasedness proof cannot simply be reused.
-/

theorem adjustedUnbiased (p : Ω → ℝ) (I : U → Ω → ℝ)
    (hp : ∑ s, p s = 1) (w x y : U → ℝ) (c : ℝ)
    (hw : ∀ i, w i * designMean p (I i) = 1) :
    designUnbiased p (adjustedTotal I w x y c) (∑ i, y i) := by
  classical
  have h := (universalWeights p I w).mpr hw (fun i => y i - c*x i)
  unfold designUnbiased at *
  simp_rw [funext (residualIdentity I w x y c)]
  rw [designAdd, meanConstant p hp, h, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

/-!
### Workshop 12.7 — Correcting selection and response

Let $`J_i` indicate observation after sampling and response. Given positive factors $`\pi_i,r_i` satisfying $`E_p J_i=\pi_i r_i`, prove $`\sum_i J_i y_i/(\pi_i r_i)` is unbiased for $`Y`.

*Hint.* Treat observation at the end of both stages as the single inclusion event.

*Solution.* The probability of final observation is the product in the hypothesis. Each factor is nonzero, so every final inclusion probability is nonzero. Apply the inverse probability total formula to the indicators $`J_i`.

$$`E_p\sum_i\frac{J_i y_i}{\pi_i r_i}=\sum_i\frac{y_i}{\pi_i r_i}E_pJ_i=\sum_i y_i.`

The formula uses the joint probability. Taking $`r_i` as response probability conditional on selection allows response to depend on the selection process.

*Reading note.* Estimated response probabilities introduce an extra source of uncertainty. The proof assumes the stated probabilities are known.
-/

theorem responseWeights (p : Ω → ℝ) (J : U → Ω → ℝ)
    (π r y : U → ℝ) (hπ : ∀ i, π i ≠ 0) (hr : ∀ i, r i ≠ 0)
    (h : ∀ i, designMean p (J i) = π i * r i) :
    designUnbiased p (drawnTotal J (fun i => y i / (π i * r i)))
      (∑ i, y i) := by
  have k (i : U) : designMean p (J i) ≠ 0 := by
    rw [h]
    exact mul_ne_zero (hπ i) (hr i)
  simpa only [h] using inverseWeighted p J y k
end

end Survey
