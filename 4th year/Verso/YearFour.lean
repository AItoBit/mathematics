module

public import MathBooks.TopologySeminar
public import MathBooks.ComplexAnalysis
public import MathBooks.MeasureIntegration
public import MathBooks.SmoothManifolds
public import MathBooks.StochasticProcesses

public section

/-!
# Five problems for the end of the semester

Use each course's API to answer a question about composing two operations.
-/

namespace YearFour

/-!
## 1. Algebraic topology

Exercise. Given two operations H and V with a common two-sided unit and
interchange, prove the mixed symmetry V(a,b) = H(b,a).

Hint. First change the operation, then change the order.

Solution. Put the arguments on the diagonal of a square and fill the remaining
positions with units. Evaluating by rows and by columns identifies V with H.
Moving both arguments to the other diagonal gives commutativity of H. Compose
the two equalities.
-/

theorem mixedSymmetry {T : Type*} (H V : T → T → T) (e : T)
    (hl : ∀ a, H e a = a) (hr : ∀ a, H a e = a)
    (vl : ∀ a, V e a = a) (vr : ∀ a, V a e = a)
    (swap : ∀ a b c d, V (H a b) (H c d) = H (V a c) (V b d))
    (a b : T) : V a b = H b a := by
  obtain ⟨same, comm⟩ := MathBooks.TopologySeminar.two_products H V e hl hr vl vr swap a b
  exact same.trans comm

/-!
## 2. Complex analysis

Exercise. Evaluate the ratio of the exponential at z + w to its value at z.

Hint. Which factor can never vanish?

Solution. The addition law splits the numerator into the exponential at z
times the exponential at w. The first factor is nonzero, so cancelling it
leaves the second factor.
-/

theorem translationRatio (z w : ℂ) :
    Complex.exp (z + w) / Complex.exp z = Complex.exp w := by
  rw [MathBooks.ComplexAnalysis.exp_add, mul_comm]
  exact mul_div_cancel_right₀ _ (MathBooks.ComplexAnalysis.exp_nonzero z)

/-!
## 3. Measure and integration

Exercise. For two increasing sequences of sets in the same measure space,
suppose the nth set in the first sequence has measure at most that of the nth
set in the second. Compare the measures of their unions.

Hint. The sets need not be nested across the two sequences.

Solution. Continuity from below expresses both measures as suprema. Each
term of the first sequence is bounded by the matching term of the second,
hence by its supremum. Taking the first supremum preserves the inequality.
-/

open MeasureTheory

theorem compareUnions {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {A B : ℕ → Set X} (ha : Monotone A) (hb : Monotone B)
    (h : ∀ n, μ (A n) ≤ μ (B n)) :
    μ (⋃ n, A n) ≤ μ (⋃ n, B n) := by
  rw [MathBooks.MeasureIntegration.measure_increasing_union μ ha,
      MathBooks.MeasureIntegration.measure_increasing_union μ hb]
  exact iSup_le fun n ↦ (h n).trans (le_iSup (fun k ↦ μ (B k)) n)

/-!
## 4. Smooth manifolds

Exercise. Two points in overlapping charts have equal coordinates in
the first chart. Prove that their coordinates in the second chart agree.

Hint. Recover the points before comparing the second coordinates.

Solution. Both points lie in the source of the first chart, so applying its
inverse gives equality of the points. Applying the second chart preserves
equality. Only the first chart's domain matters for this calculation, so the
formal result permits any observation in place of the second chart.
-/

theorem changeOfObservation {M E F : Type*} [TopologicalSpace M] [TopologicalSpace E]
    (a : OpenPartialHomeomorph M E) (b : M → F) {p q : M}
    (hp : p ∈ a.source) (hq : q ∈ a.source) (h : a p = a q) : b p = b q :=
  congrArg b (MathBooks.SmoothManifolds.coordinates_determine_point a hp hq h)

/-!
## 5. Stochastic processes

Exercise. Use transition matrix P for m steps, then switch to Q for n
steps. Prove that the resulting matrix is row stochastic on a finite state space.

Hint. The two matrices need not commute.

Solution. Repeated multiplication preserves nonnegativity and row sums of
one. Apply this power law to the two phases separately. The product theorem
then joins the phases in chronological order, also when a phase has length zero.
-/

open MathBooks.StochasticProcesses

theorem switchKernels {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} (hP : RowStochastic P) (hQ : RowStochastic Q) (m n : ℕ) :
    RowStochastic (P ^ m * Q ^ n) :=
  stochastic_mul (stochastic_pow hP m) (stochastic_pow hQ n)

#print axioms mixedSymmetry
#print axioms translationRatio
#print axioms compareUnions
#print axioms changeOfObservation
#print axioms switchKernels

end YearFour
