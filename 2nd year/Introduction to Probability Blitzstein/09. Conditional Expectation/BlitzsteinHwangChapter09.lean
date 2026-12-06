import Mathlib.Probability.CondVar
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Blitzstein and Hwang, Introduction to Probability
## Chapter 9: Conditional Expectation

The event formula uses the normalized restricted measure. The general construction uses
a sub-σ-algebra, with equalities between versions stated almost everywhere.
-/

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

namespace BlitzsteinHwang.Chapter09

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
variable {m m₁ m₂ : MeasurableSpace Ω} {X Y : Ω → ℝ}

noncomputable def eventExpectation (μ : Measure Ω) (X : Ω → ℝ) (A : Set Ω) : ℝ :=
  ∫ ω, X ω ∂μ[|A]

theorem eventExpectation_eq (A : Set Ω) :
    eventExpectation μ X A = (∫ ω in A, X ω ∂μ) / μ.real A := by
  rw [eventExpectation, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul, div_eq_mul_inv, mul_comm]
  rfl

theorem eventExpectation_mul [IsFiniteMeasure μ] (A : Set Ω) :
    eventExpectation μ X A * μ.real A = ∫ ω in A, X ω ∂μ := by
  rw [eventExpectation_eq]
  by_cases h : μ A = 0
  · simp [Measure.restrict_eq_zero.mpr h]
  · have hn : μ.real A ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨h, measure_ne_top μ A⟩
    exact div_mul_cancel₀ _ hn

theorem totalExpectation_partition [IsFiniteMeasure μ] {ι : Type*} [Fintype ι]
    (A : ι → Set Ω) (hA : ∀ i, MeasurableSet[mΩ] (A i))
    (hdisjoint : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hcover : (⋃ i, A i) = Set.univ) (hX : Integrable X μ) :
    (∫ ω, X ω ∂μ) = ∑ i, eventExpectation μ X (A i) * μ.real (A i) := by
  simp_rw [eventExpectation_mul]
  simpa only [hcover, Measure.restrict_univ] using
    (integral_iUnion_fintype (f := X) (μ := μ) hA hdisjoint (fun i => hX.integrableOn (s := A i)))

theorem givenVariable_eq_kernel_mean [IsFiniteMeasure μ] {S : Type*}
    [mS : MeasurableSpace S] {Z : Ω → S} (hZ : @Measurable Ω S mΩ mS Z) (hX : Integrable X μ) :
    μ[X | mS.comap Z] =ᵐ[μ] fun ω => ∫ x, x ∂condDistrib X Z μ (Z ω) :=
  condExp_ae_eq_integral_condDistrib' hZ hX

theorem givenIndependent_eq_mean [IsFiniteMeasure μ]
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (hX : StronglyMeasurable[m₁] X) (h : Indep m₁ m₂ μ) :
    μ[X | m₂] =ᵐ[μ] fun _ => ∫ ω, X ω ∂μ :=
  condExp_indep_eq hm₁ hm₂ hX h

theorem takeOutKnownFactor (hX : AEStronglyMeasurable[m] X μ)
    (hXY : Integrable (X * Y) μ) (hY : Integrable Y μ) :
    μ[X * Y | m] =ᵐ[μ] X * μ[Y | m] :=
  condExp_mul_of_aestronglyMeasurable_left hX hXY hY

theorem givenKnown_eq [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (hX : StronglyMeasurable[m] X) (hi : Integrable X μ) :
    μ[X | m] = X :=
  condExp_of_stronglyMeasurable hm hX hi

theorem givenTrivial_eq_mean [IsProbabilityMeasure μ] :
    μ[X | ⊥] = fun _ => ∫ ω, X ω ∂μ :=
  condExp_bot X

theorem given_add (hX : Integrable X μ) (hY : Integrable Y μ) :
    μ[X + Y | m] =ᵐ[μ] μ[X | m] + μ[Y | m] :=
  condExp_add hX hY m

theorem given_smul (c : ℝ) :
    μ[c • X | m] =ᵐ[μ] c • μ[X | m] :=
  condExp_smul c X m

theorem integral_given [IsFiniteMeasure μ] (hm : m ≤ mΩ) :
    (∫ ω, μ[X | m] ω ∂μ) = ∫ ω, X ω ∂μ :=
  integral_condExp hm

theorem integral_given_on_known_event [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (hX : Integrable X μ) {A : Set Ω} (hA : MeasurableSet[m] A) :
    (∫ ω in A, μ[X | m] ω ∂μ) = ∫ ω in A, X ω ∂μ :=
  setIntegral_condExp hm hX hA

theorem tower [IsFiniteMeasure μ] (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ mΩ) :
    μ[μ[X | m₂] | m₁] =ᵐ[μ] μ[X | m₁] :=
  condExp_condExp_of_le h₁₂ h₂

theorem residual_orthogonal [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (hX : Integrable X μ) (hY : AEStronglyMeasurable[m] Y μ)
    (hprod : Integrable (Y * (X - μ[X | m])) μ) :
    (∫ ω, Y ω * (X ω - μ[X | m] ω) ∂μ) = 0 := by
  have hres : μ[X - μ[X | m] | m] =ᵐ[μ] 0 := by
    filter_upwards [condExp_sub hX (integrable_condExp (μ := μ) (f := X) (m := m)) m] with ω hω
    rw [hω, Pi.sub_apply, givenKnown_eq hm stronglyMeasurable_condExp integrable_condExp,
      sub_self, Pi.zero_apply]
  have hzero : μ[Y * (X - μ[X | m]) | m] =ᵐ[μ] 0 := by
    filter_upwards [takeOutKnownFactor hY hprod (hX.sub integrable_condExp), hres] with ω hω hr
    rw [hω, Pi.mul_apply, hr, Pi.zero_apply, mul_zero]
  calc
    _ = ∫ ω, μ[Y * (X - μ[X | m]) | m] ω ∂μ := (integral_given hm).symm
    _ = 0 := by simpa using integral_congr_ae hzero

set_option maxHeartbeats 800000 in
/-- Conditional expectation minimizes squared L² distance among measurable predictors. -/
theorem conditionalExpectation_minimizes_L2
    {Ω : Type*} {mΩ m : MeasurableSpace Ω} {μ : @Measure Ω mΩ}
    (hm : m ≤ mΩ) (f : Lp ℝ 2 μ) (g : @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ) :
    ‖f - (condExpL2 ℝ ℝ (m0 := mΩ) (m := m) (μ := μ) hm f).val‖ ^ 2 ≤ ‖f - g.val‖ ^ 2 := by
  let : Fact (m ≤ mΩ) := ⟨hm⟩
  have h : ‖f - (condExpL2 ℝ ℝ (m0 := mΩ) (m := m) (μ := μ) hm f).val‖ ≤ ‖f - g.val‖ := by
    change ‖f - (@lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ).starProjection f‖ ≤ _
    rw [Submodule.starProjection_minimal]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ g
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem conditionalVariance_eq_secondMoment_sub [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) (hX : MemLp X 2 μ) :
    Var[X; μ | m] =ᵐ[μ] μ[X ^ 2 | m] - μ[X | m] ^ 2 :=
  condVar_ae_eq_condExp_sq_sub_sq_condExp hm hX

theorem totalVariance [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (hX : MemLp X 2 μ) :
    (∫ ω, Var[X; μ | m] ω ∂μ) + Var[μ[X | m]; μ] = Var[X; μ] :=
  integral_condVar_add_variance_condExp hm hX

end BlitzsteinHwang.Chapter09
