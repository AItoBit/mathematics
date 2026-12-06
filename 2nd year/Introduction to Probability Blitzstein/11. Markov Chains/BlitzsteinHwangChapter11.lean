import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Real

/-! # Blitzstein and Hwang, Chapter 11: Markov Chains -/

open Matrix Finset MeasureTheory ProbabilityTheory
open Filter
open scoped Topology
open scoped BigOperators ProbabilityTheory

namespace BlitzsteinHwang.Chapter11

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {Q : Matrix S S ℝ} {p : S → ℝ}

/-- A finite-state transition matrix. Rows correspond to the current state. -/
abbrev TransitionMatrix (S : Type*) [Fintype S] [DecidableEq S] :=
  ↥(rowStochastic ℝ S)

def IsDistribution (p : S → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def IsStationary (Q : Matrix S S ℝ) (p : S → ℝ) : Prop :=
  IsDistribution p ∧ p ᵥ* Q = p

def DetailedBalance (Q : Matrix S S ℝ) (p : S → ℝ) : Prop :=
  ∀ i j, p i * Q i j = p j * Q j i

def IsIrreducible (Q : Matrix S S ℝ) : Prop :=
  ∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (Q ^ n) i j

def returnTimes (Q : Matrix S S ℝ) (i : S) : Set ℕ :=
  {n | 0 < n ∧ 0 < (Q ^ n) i i}

/-- Divisibility characterization of the period. An empty return set has no period. -/
def HasPeriod (Q : Matrix S S ℝ) (i : S) (d : ℕ) : Prop :=
  (returnTimes Q i).Nonempty ∧ 0 < d ∧
    (∀ n ∈ returnTimes Q i, d ∣ n) ∧
    (∀ k, (∀ n ∈ returnTimes Q i, k ∣ n) → k ∣ d)

def IsAperiodic (Q : Matrix S S ℝ) : Prop :=
  ∀ i, HasPeriod Q i 1

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable (X : ℕ → Ω → S)

/-- The homogeneous Markov property in joint-probability form on events determined
by the history through time `n`. Multiplication also covers null histories. -/
def HasTransition (P : Measure Ω) (X : ℕ → Ω → S) (Q : Matrix S S ℝ) : Prop :=
  ∀ (n : ℕ) (A : Set Ω), MeasurableSet A →
    (∀ ω ω', (∀ k ≤ n, X k ω = X k ω') → (ω ∈ A ↔ ω' ∈ A)) →
    ∀ i j, P.real (A ∩ {ω | X n ω = i} ∩ {ω | X (n + 1) ω = j}) =
      P.real (A ∩ {ω | X n ω = i}) * Q i j

noncomputable def marginal (P : Measure Ω) (X : ℕ → Ω → S) (n : ℕ) (i : S) : ℝ :=
  P.real {ω | X n ω = i}

/-- Definition 11.2.1, with the chain started from `i` on a positive-mass event. -/
def IsRecurrent (P : Measure Ω) (X : ℕ → Ω → S) (i : S) : Prop :=
  P {ω | X 0 ω = i} ≠ 0 ∧ P[|{ω | X 0 ω = i}] {ω | ∃ n : ℕ, 0 < n ∧ X n ω = i} = 1

omit [DecidableEq S] in
theorem marginal_step [IsFiniteMeasure P] [MeasurableSpace S] [MeasurableSingletonClass S]
    (hX : ∀ n, Measurable (X n)) (h : HasTransition P X Q) (n : ℕ) :
    marginal P X (n + 1) = marginal P X n ᵥ* Q := by
  classical
  funext j
  let A (i : S) : Set Ω := {ω | X n ω = i} ∩ {ω | X (n + 1) ω = j}
  have hcover : (⋃ i, A i) = {ω | X (n + 1) ω = j} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, A]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨X n ω, rfl, hj⟩⟩
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro i k hik
    refine Set.disjoint_left.2 fun ω hi hk => hik ?_
    exact hi.1.symm.trans hk.1
  have hm (i : S) : MeasurableSet (A i) :=
    ((hX n) (measurableSet_singleton i)).inter ((hX (n + 1)) (measurableSet_singleton j))
  change P.real {ω | X (n + 1) ω = j} = ∑ i, marginal P X n i * Q i j
  rw [← hcover, measureReal_iUnion_fintype (μ := P) hd hm]
  apply sum_congr rfl
  intro i _
  simpa [A, marginal] using h n Set.univ MeasurableSet.univ (by simp) i j

/-- Proposition 11.1.6. -/
theorem marginal_eq_initial_mul_pow [IsFiniteMeasure P]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (hX : ∀ n, Measurable (X n)) (h : HasTransition P X Q) (n : ℕ) :
    marginal P X n = marginal P X 0 ᵥ* Q ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [marginal_step X hX h, ih, vecMul_vecMul, pow_succ]

end Process

theorem transition_pow (hQ : Q ∈ rowStochastic ℝ S) (n : ℕ) :
    Q ^ n ∈ rowStochastic ℝ S :=
  (rowStochastic ℝ S).pow_mem hQ n

/-- Chapman–Kolmogorov identity for the matrix transition probabilities. -/
theorem transition_add (m n : ℕ) (i j : S) :
    (Q ^ (m + n)) i j = ∑ k, (Q ^ m) i k * (Q ^ n) k j := by
  rw [pow_add, Matrix.mul_apply]

theorem distribution_step (hQ : Q ∈ rowStochastic ℝ S) (hp : IsDistribution p) :
    IsDistribution (p ᵥ* Q) := by
  refine ⟨nonneg_vecMul_of_mem_rowStochastic hQ hp.1, ?_⟩
  simpa [dotProduct] using
    (vecMul_dotProduct_one_eq_one_rowStochastic hQ (x := p) (by simpa [dotProduct] using hp.2))

theorem stationary_pow (h : p ᵥ* Q = p) (n : ℕ) : p ᵥ* Q ^ n = p := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← vecMul_vecMul, ih, h]

theorem marginal_eq_stationary {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Measure Ω} [IsFiniteMeasure P]
    (X : ℕ → Ω → S) (hX : ∀ n, Measurable (X n)) (h : HasTransition P X Q)
    (hinit : marginal P X 0 = p) (hp : IsStationary Q p) (n : ℕ) :
    marginal P X n = p := by
  rw [marginal_eq_initial_mul_pow X hX h, hinit, stationary_pow hp.2]

theorem aperiodic_of_selfLoop {i : S} (hi : 0 < Q i i) : HasPeriod Q i 1 := by
  have h : 1 ∈ returnTimes Q i := by simpa [returnTimes] using hi
  exact ⟨⟨1, h⟩, Nat.one_pos, fun _ _ => one_dvd _, fun _ hk => hk 1 h⟩

/-- Positivity of a nonnegative invariant row that is positive in at least one state. -/
theorem invariant_pos (hQ : Q ∈ rowStochastic ℝ S) (hirr : IsIrreducible Q)
    (hnonneg : ∀ i, 0 ≤ p i) (hinv : p ᵥ* Q = p) {i : S} (hi : 0 < p i) (j : S) :
    0 < p j := by
  obtain ⟨n, _, hn⟩ := hirr i j
  rw [← congrFun (stationary_pow hinv n) j]
  change 0 < ∑ k, p k * (Q ^ n) k j
  exact (mul_pos hi hn).trans_le
    (single_le_sum (fun k _ => mul_nonneg (hnonneg k)
      (nonneg_of_mem_rowStochastic (transition_pow hQ n) (i := k) (j := j))) (mem_univ i))

theorem stationary_pos (hQ : Q ∈ rowStochastic ℝ S) (hirr : IsIrreducible Q)
    (hp : IsStationary Q p) (j : S) : 0 < p j := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
    by_contra! h
    have hz (i : S) : p i = 0 := le_antisymm (h i) (hp.1.1 i)
    simpa [hz] using hp.1.2
  exact invariant_pos hQ hirr hp.1.1 hp.2 hi j

/-- Cesàro averages yield a stationary distribution for any finite stochastic matrix. -/
theorem stationary_exists [Nonempty S] (hQ : Q ∈ rowStochastic ℝ S) :
    ∃ p, IsStationary Q p := by
  let u : S → ℝ := fun _ => (Fintype.card S : ℝ)⁻¹
  have hu : IsDistribution u := by
    have hc : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact ⟨fun _ => by dsimp [u]; positivity, by simp [u, hc]⟩
  let v (n : ℕ) := u ᵥ* Q ^ n
  have hv n : IsDistribution (v n) := distribution_step (transition_pow hQ n) hu
  have hstep n : v n ᵥ* Q = v (n + 1) := by simp [v, vecMul_vecMul, pow_succ]
  let a (n : ℕ) (j : S) := (∑ k ∈ range (n + 1), v k j) / (n + 1 : ℕ)
  have ha n : IsDistribution (a n) := by
    refine ⟨fun j => div_nonneg (sum_nonneg fun k _ => (hv k).1 j) (by positivity), ?_⟩
    simp only [a, ← sum_div, sum_comm (s := (univ : Finset S)), fun k => (hv k).2,
      sum_const, card_range, nsmul_eq_mul, mul_one]
    exact div_self (by positivity)
  have hclosed : IsClosed {x : S → ℝ | IsDistribution x} := by
    have heq : {x : S → ℝ | IsDistribution x} =
        (⋂ i : S, {x | 0 ≤ x i}) ∩ {x | ∑ i, x i = 1} := by
      ext x
      simp [IsDistribution]
    rw [heq]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hcompact : IsCompact {x : S → ℝ | IsDistribution x} :=
    IsCompact.of_isClosed_subset (isCompact_Icc (α := S → ℝ)) hclosed
      (fun x hx => ⟨hx.1, fun i => hx.2 ▸ single_le_sum (fun j _ => hx.1 j) (mem_univ i)⟩)
  obtain ⟨w, hw, φ, hφ, hlim⟩ := hcompact.tendsto_subseq ha
  refine ⟨w, hw, ?_⟩
  funext j
  have hab (n : ℕ) :
      (a n ᵥ* Q) j - a n j = (v (n + 1) j - v 0 j) / (n + 1 : ℕ) := by
    change (∑ i, ((∑ k ∈ range (n + 1), v k i) / (n + 1 : ℕ)) * Q i j) -
      (∑ k ∈ range (n + 1), v k j) / (n + 1 : ℕ) = _
    simp only [div_mul_eq_mul_div, sum_mul, ← sum_div, sum_comm (s := (univ : Finset S)),
      ← sub_div, ← sum_sub_distrib]
    change (∑ k ∈ range (n + 1), ((v k ᵥ* Q) j - v k j)) / (n + 1 : ℕ) = _
    simp_rw [hstep, sum_range_sub (fun k => v k j)]
  have hvle n : v n j ≤ 1 := by
    rw [← (hv n).2]
    exact single_le_sum (fun i _ => (hv n).1 i) (mem_univ j)
  have hab_le (n : ℕ) : |(a n ᵥ* Q) j - a n j| ≤ (↑(n + 1) : ℝ)⁻¹ := by
    rw [hab, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ↑(n + 1)), ← one_div]
    gcongr
    exact abs_le.mpr ⟨by linarith [(hv (n + 1)).1 j, hvle 0],
      by linarith [hvle (n + 1), (hv 0).1 j]⟩
  have hinv : Tendsto (fun n : ℕ => (↑(n + 1) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_add_atTop_nat 1))
  have hzero : Tendsto (fun n => (a (φ n) ᵥ* Q) j - a (φ n) j) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using hab_le (φ n))
      (hinv.comp hφ.tendsto_atTop)
  have hcont : Continuous (fun x : S → ℝ => (x ᵥ* Q) j - x j) := by
    simp only [vecMul, dotProduct]
    fun_prop
  exact sub_eq_zero.mp (tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hlim) hzero)

/-- Uniqueness assertion of Theorem 11.3.5. -/
theorem stationary_unique [Nonempty S] (hQ : Q ∈ rowStochastic ℝ S)
    (hirr : IsIrreducible Q) {q : S → ℝ} (hp : IsStationary Q p) (hq : IsStationary Q q) :
    p = q := by
  have hpos i := stationary_pos hQ hirr hq i
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => p j / q j) univ_nonempty
  let c := p i / q i
  let r : S → ℝ := c • q - p
  have hr j : 0 ≤ r j := sub_nonneg.mpr ((div_le_iff₀ (hpos j)).mp (hi j (mem_univ j)))
  have hri : r i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (hpos i).ne')
  have hrinv : r ᵥ* Q = r := by
    dsimp [r]
    rw [sub_vecMul, smul_vecMul, hp.2, hq.2]
  have hz j : r j = 0 := by
    apply le_antisymm _ (hr j)
    by_contra! hj
    exact (invariant_pos hQ hirr hr hrinv hj i).ne' hri
  have heq j : p j = c * q j := (sub_eq_zero.mp (hz j)).symm
  have hc : c = 1 := by
    have hsum := hp.1.2
    simp_rw [heq, ← mul_sum, hq.1.2, mul_one] at hsum
    exact hsum
  funext j
  simp [heq j, hc]

/-- Theorem 11.3.5. -/
theorem existsUnique_stationary [Nonempty S] (hQ : Q ∈ rowStochastic ℝ S)
    (hirr : IsIrreducible Q) : ∃! p, IsStationary Q p := by
  obtain ⟨p, hp⟩ := stationary_exists hQ
  exact ⟨p, hp, fun _ hq => stationary_unique hQ hirr hq hp⟩

/-- Proposition 11.4.2. -/
theorem stationary_of_detailedBalance (hQ : Q ∈ rowStochastic ℝ S)
    (hp : IsDistribution p) (h : DetailedBalance Q p) : IsStationary Q p := by
  refine ⟨hp, ?_⟩
  funext j
  change (∑ i, p i * Q i j) = p j
  simp_rw [h _ j, ← mul_sum, sum_row_of_mem_rowStochastic hQ, mul_one]

/-- Proposition 11.4.3. -/
theorem uniform_stationary [Nonempty S] (hQ : Q ∈ colStochastic ℝ S) :
    IsStationary Q (fun _ => (Fintype.card S : ℝ)⁻¹) := by
  have hc : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨⟨fun _ => by positivity, ?_⟩, ?_⟩
  · simp [hc]
  · funext j
    change (∑ i, (Fintype.card S : ℝ)⁻¹ * Q i j) = _
    rw [← mul_sum, sum_col_of_mem_colStochastic hQ, mul_one]

/-- Example 11.1.3, with rain indexed by zero. -/
noncomputable def weatherMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = 0 then (if j = 0 then 1 / 3 else 2 / 3) else 1 / 2

theorem weatherMatrix_stochastic : weatherMatrix ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [weatherMatrix]
  · intro i
    fin_cases i <;> norm_num [weatherMatrix, Fin.sum_univ_two]

theorem weatherMatrix_irreducible : IsIrreducible weatherMatrix := by
  intro i j
  refine ⟨1, Nat.one_pos, ?_⟩
  fin_cases i <;> fin_cases j <;> norm_num [weatherMatrix]

theorem weatherMatrix_stationary :
    IsStationary weatherMatrix (fun i => if i = 0 then 3 / 7 else 4 / 7) := by
  apply stationary_of_detailedBalance weatherMatrix_stochastic
  · constructor
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [weatherMatrix]

end BlitzsteinHwang.Chapter11
