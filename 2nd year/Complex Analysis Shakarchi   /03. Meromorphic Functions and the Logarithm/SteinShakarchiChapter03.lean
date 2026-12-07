import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Complex.AbsMax

/-! # Stein and Shakarchi, Chapter 3: Meromorphic Functions and the Logarithm -/

open Complex Set Filter Metric
open scoped Topology BigOperators

namespace SteinShakarchi.Chapter03

variable {f : ℂ → ℂ} {c w : ℂ} {r : ℝ} {U : Set ℂ}

/-- Local factorization, with positive orders for zeros and negative orders for poles. -/
theorem order_iff_local_factor (hf : MeromorphicAt f c) (n : ℤ) :
    meromorphicOrderAt f c = n ↔
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧ g c ≠ 0 ∧
        ∀ᶠ z in 𝓝[≠] c, f z = (z - c) ^ n * g z := by
  simpa only [smul_eq_mul] using (meromorphicOrderAt_eq_int_iff (n := n) hf)

theorem isolated_zeros (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hw : w ∈ U)
    (hn : ¬ EqOn f 0 U) : ∀ᶠ z in 𝓝[≠] w, f z ≠ 0 := by
  by_contra h
  exact hn ((hf.analyticOnNhd hU).eqOn_zero_of_preconnected_of_frequently_eq_zero hc hw
    (by simpa only [Filter.Frequently, not_ne_iff] using h))

/-- A nontrivial holomorphic germ vanishing at its center has positive order. -/
theorem zero_factorization (hf : AnalyticAt ℂ f c) (hzero : f c = 0)
    (hn : ¬ ∀ᶠ z in 𝓝 c, f z = 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧ g c ≠ 0 ∧
      ∀ᶠ z in 𝓝 c, f z = (z - c) ^ n * g z := by
  obtain ⟨n, g, hg, hgc, he⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    exact hgc (by simpa [hzero] using (Filter.EventuallyEq.eq_of_nhds he).symm)
  exact ⟨n, Nat.pos_of_ne_zero hn0, g, hg, hgc, by simpa only [smul_eq_mul] using he⟩

/-- A meromorphic germ is a pole exactly when it tends to infinity in norm. -/
theorem pole_iff_escapes_bounded_sets (hf : MeromorphicAt f c) :
    Tendsto f (𝓝[≠] c) (Bornology.cobounded ℂ) ↔ meromorphicOrderAt f c < 0 :=
  tendsto_cobounded_iff_meromorphicOrderAt_neg hf

/-- Cauchy's residue calculation for an individual Laurent monomial. -/
theorem laurent_monomial_circle (hr : w ∈ ball c r) (n : ℤ) :
    (∮ z in C(c, r), (z - w) ^ n) = if n = -1 then 2 * Real.pi * I else 0 := by
  by_cases h : n = -1
  · subst n
    simpa using circleIntegral.integral_sub_inv_of_mem_ball hr
  · simp [h, circleIntegral.integral_sub_zpow_of_ne h c w r]

/-- The residue formula for a specified finite list of principal-part terms
and a holomorphic remainder on the closed disk. -/
theorem circleIntegral_principal_parts {ι : Type*} (s : Finset ι)
    (pole coeff : ι → ℂ) (order : ι → ℤ)
    (hp : ∀ i ∈ s, pole i ∈ ball c r) (hr : 0 < r)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (closedBall c r)) :
    (∮ z in C(c, r), g z + ∑ i ∈ s, coeff i * (z - pole i) ^ (order i)) =
      ∑ i ∈ s, (if order i = -1 then coeff i * (2 * Real.pi * I) else 0) := by
  have hterm (i) (hi : i ∈ s) :
      CircleIntegrable (fun z => coeff i * (z - pole i) ^ (order i)) c r := by
    have hcont : ContinuousOn (fun z : ℂ => (z - pole i) ^ (order i)) (sphere c r) := by
      apply (continuousOn_id.sub continuousOn_const).zpow₀
      intro z hz
      have hne : z ≠ pole i := by
        intro he
        subst z
        exact (ne_of_lt (mem_ball.mp (hp i hi))) (mem_sphere.mp hz)
      exact Or.inl (sub_ne_zero.mpr hne)
    exact (continuousOn_const.mul hcont).circleIntegrable hr.le
  have hgi : CircleIntegrable g c r :=
    (hg.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr.le
  have hadd := circleIntegral.integral_add hgi (CircleIntegrable.sum s hterm)
  simp only [Finset.sum_apply] at hadd
  rw [hadd, (hg.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le,
    zero_add, circleIntegral.integral_fun_sum hterm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [circleIntegral.integral_const_mul, laurent_monomial_circle (hp i hi)]
  split_ifs <;> simp

/-- Riemann's removable-singularity theorem for a bounded punctured neighborhood. -/
theorem removable_bounded (hU : U ∈ 𝓝 c)
    (hf : DifferentiableOn ℂ f (U \ {c})) (hb : BddAbove (norm ∘ f '' (U \ {c}))) :
    DifferentiableOn ℂ (Function.update f c (limUnder (𝓝[≠] c) f)) U :=
  differentiableOn_update_limUnder_of_bddAbove hU hf hb

/-- At a point of finite order, the logarithmic derivative has principal
term `n / (z - c)` and an analytic remainder. -/
theorem logDerivative_principal_term (hf : MeromorphicAt f c) (n : ℤ)
    (hn : meromorphicOrderAt f c = n) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧
      ∀ᶠ z in 𝓝[≠] c, logDeriv f z = (n : ℂ) / (z - c) + g z := by
  obtain ⟨u, hu, huc, he⟩ := (order_iff_local_factor hf n).1 hn
  refine ⟨logDeriv u, hu.deriv.div hu huc, ?_⟩
  have he' := logDeriv_congr_nhdsNE he
  have hd : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ u z :=
    eventually_nhdsWithin_of_eventually_nhds (hu.eventually_analyticAt.mono fun _ h => h.differentiableAt)
  have hne : ∀ᶠ z in 𝓝[≠] c, u z ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds ((hu.continuousAt.ne_iff_eventually_ne continuousAt_const).mp huc)
  filter_upwards [he', hd, hne, self_mem_nhdsWithin] with z hz huz h0 hzc
  have hsub : z - c ≠ 0 := sub_ne_zero.mpr hzc
  have hdiff : DifferentiableAt ℂ (fun v : ℂ => v - c) z := differentiableAt_id.sub_const c
  rw [hz, logDeriv_fun_mul (f := fun v : ℂ => (v - c) ^ n) (g := u) z
    (zpow_ne_zero _ hsub) h0 (hdiff.zpow (Or.inl hsub)) huz, logDeriv_fun_zpow hdiff n]
  congr 1
  rw [logDeriv_apply]
  simp [div_eq_mul_inv]

/-- Local ingredient of the argument principle: the logarithmic derivative
has a simple pole at a zero or pole of nonzero finite order. -/
theorem logDerivative_simple_pole (hn : meromorphicOrderAt f c ≠ 0)
    (ht : meromorphicOrderAt f c ≠ ⊤) :
    meromorphicOrderAt (logDeriv f) c = -1 :=
  meromorphicOrderAt_logDeriv_eq_neg_one hn ht

theorem logDerivative_regular_of_order_zero (hf : MeromorphicAt f c)
    (h : meromorphicOrderAt f c = 0) : 0 ≤ meromorphicOrderAt (logDeriv f) c :=
  meromorphicOrderAt_logDeriv_nonneg hf h

theorem holomorphic_open_image (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hn : ¬ ∃ a, ∀ z ∈ U, f z = a) :
    IsOpen (f '' U) :=
  ((hf.analyticOnNhd hU).is_constant_or_isOpen hc).resolve_left hn U Subset.rfl hU

theorem maximum_modulus_constant (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hw : w ∈ U) (hm : IsMaxOn (norm ∘ f) U w) :
    EqOn f (fun _ => f w) U :=
  eqOn_of_isPreconnected_of_isMaxOn_norm hc hU hf hw hm

/-- Theorem 6.2. A nowhere-zero holomorphic function on a simply connected
domain has a holomorphic logarithm with derivative equal to its log derivative. -/
theorem holomorphic_log_branch (hU : IsOpen U) (hc : IsSimplyConnected U)
    (hf : DifferentiableOn ℂ f U) (hn : ∀ z ∈ U, f z ≠ 0) :
    ∃ L : ℂ → ℂ, EqOn (exp ∘ L) f U ∧ ∀ z ∈ U, HasDerivAt L (deriv f z / f z) z := by
  have hzero : 0 ∉ f '' U := by
    rintro ⟨z, hz, he⟩
    exact hn z hz he
  obtain ⟨L, hL, he⟩ := exists_continuousOn_eqOn_exp_comp hc hU hf.continuousOn hzero
  refine ⟨L, he, fun z hz => ?_⟩
  have hnh := hU.mem_nhds hz
  have hcomp : exp ∘ L =ᶠ[𝓝 z] f := by
    filter_upwards [hnh] with x hx using he hx
  have hd := HasDerivAt.of_comp_left (hL.continuousAt hnh) (Complex.hasDerivAt_exp (L z))
    (hf.differentiableAt hnh).hasDerivAt (Complex.exp_ne_zero _) hcomp
  simpa only [show exp (L z) = f z from he hz] using hd

/-- The normalized branch of the logarithm on a simply connected domain
containing 1 and avoiding 0. -/
theorem logarithm_normalized (hU : IsOpen U) (hc : IsSimplyConnected U)
    (h1 : (1 : ℂ) ∈ U) (h0 : (0 : ℂ) ∉ U) :
    ∃ L : ℂ → ℂ, L 1 = 0 ∧ EqOn (exp ∘ L) id U ∧
      ∀ z ∈ U, HasDerivAt L z⁻¹ z := by
  obtain ⟨L, he, hd⟩ := holomorphic_log_branch hU hc differentiableOn_id
    (fun z hz he => h0 (he ▸ hz))
  refine ⟨fun z => L z - L 1, sub_self _, ?_, fun z hz => ?_⟩
  · intro z hz
    change exp (L z - L 1) = z
    rw [Complex.exp_sub, show exp (L z) = z from he hz, show exp (L 1) = 1 from he h1, div_one]
  · simpa using (hd z hz).sub_const (L 1)

/-- Two normalized primitives of the reciprocal agree on their domain. -/
theorem logarithm_normalized_unique (hU : IsOpen U) (hc : IsSimplyConnected U)
    (h1 : (1 : ℂ) ∈ U) {L M : ℂ → ℂ} (hLM : L 1 = M 1)
    (hL : ∀ z ∈ U, HasDerivAt L z⁻¹ z) (hM : ∀ z ∈ U, HasDerivAt M z⁻¹ z) :
    EqOn L M U :=
  hU.eqOn_of_deriv_eq (IsPathConnected.isConnected hc.isPathConnected).isPreconnected
    (fun z hz => (hL z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hM z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hL z hz).deriv.trans (hM z hz).deriv.symm) h1 hLM

/-- Corollary 7.2 at the center of a circle. -/
theorem holomorphic_circle_mean (hr : 0 ≤ r) (hf : DifferentiableOn ℂ f (closedBall c r)) :
    Real.circleAverage f c r = f c := by
  exact DiffContOnCl.circleAverage (by
    rw [abs_of_nonneg hr]
    exact (hf.mono closure_ball_subset_closedBall).diffContOnCl)

/-- Corollary 7.3 for the real part of a holomorphic function. -/
theorem holomorphic_realPart_circle_mean (hr : 0 ≤ r)
    (hf : DifferentiableOn ℂ f (closedBall c r)) :
    Real.circleAverage (fun z => (f z).re) c r = (f c).re := by
  have hi : CircleIntegrable f c r :=
    (hf.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr
  change Real.circleAverage (Complex.reCLM ∘ f) c r = (f c).re
  rw [Complex.reCLM.circleAverage_comp_comm hi, holomorphic_circle_mean hr hf]
  rfl

end SteinShakarchi.Chapter03
