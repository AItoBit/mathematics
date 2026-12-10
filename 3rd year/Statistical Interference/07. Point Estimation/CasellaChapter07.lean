import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Selected results from Casella and Berger, *Statistical Inference*, Chapter 7. -/

open Finset Set
open scoped BigOperators

namespace CasellaBerger.Chapter07

variable {Θ A X : Type*}

/-- An attained maximum of a likelihood for a fixed observation. -/
def Maximizes (L : Θ → ℝ) (θ : Θ) : Prop := ∀ η, L η ≤ L θ

/-- The induced likelihood is the supremum over the fiber in the image of the target map. -/
noncomputable def inducedLikelihood (L : Θ → ℝ) (τ : Θ → A) (a : Set.range τ) : ℝ :=
  sSup {r | ∃ θ, τ θ = a.val ∧ L θ = r}

/-- Theorem 7.2.10, including many-to-one transformations of the parameter. -/
theorem mle_invariance {L : Θ → ℝ} (τ : Θ → A) {θ : Θ} (hθ : Maximizes L θ) :
    Maximizes (inducedLikelihood L τ) ⟨τ θ, θ, rfl⟩ := by
  intro a
  obtain ⟨η, hη⟩ := a.property
  have hu : ∀ b : Set.range τ, ∀ r ∈ {r | ∃ ξ, τ ξ = b.val ∧ L ξ = r}, r ≤ L θ :=
    fun _ _ ⟨ξ, _, hr⟩ ↦ hr ▸ hθ ξ
  have hle : inducedLikelihood L τ a ≤ L θ :=
    csSup_le ⟨L η, η, hη, rfl⟩ (hu a)
  exact hle.trans (le_csSup ⟨L θ, hu _⟩ ⟨θ, rfl, rfl⟩)

section Finite

variable [Fintype X]

/-- A finite expectation for normalized masses; also used with unnormalized weights. -/
def weighted (p f : X → ℝ) : ℝ := ∑ x, p x * f x

private theorem weighted_congr {p f g : X → ℝ} (h : ∀ x, f x = g x) :
    weighted p f = weighted p g := by simp_rw [weighted, h]

private theorem weighted_add (p f g : X → ℝ) :
    weighted p (fun x ↦ f x + g x) = weighted p f + weighted p g := by
  simp_rw [weighted, mul_add, sum_add_distrib]

private theorem weighted_sub (p f g : X → ℝ) :
    weighted p (fun x ↦ f x - g x) = weighted p f - weighted p g := by
  simp_rw [weighted, mul_sub, sum_sub_distrib]

private theorem weighted_mul (p f : X → ℝ) (c : ℝ) :
    weighted p (fun x ↦ c * f x) = c * weighted p f := by
  unfold weighted
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

private theorem weighted_const (p : X → ℝ) (c : ℝ) :
    weighted p (fun _ ↦ c) = (∑ x, p x) * c := by
  simp only [weighted, sum_mul]

private theorem weighted_sq_nonneg {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (f : X → ℝ) :
    0 ≤ weighted p (fun x ↦ f x ^ 2) :=
  sum_nonneg fun x _ ↦ mul_nonneg (hp x) (sq_nonneg _)

/-- Mean squared error, or posterior squared loss when `p` is a posterior mass function. -/
def mse (p W : X → ℝ) (a : ℝ) : ℝ := weighted p (fun x ↦ (W x - a)^2)

/-- The quadratic loss decomposition yields the variance plus squared bias identity. -/
theorem mse_decomposition {p : X → ℝ} (hn : ∑ x, p x = 1) (W : X → ℝ) (a : ℝ) :
    mse p W a = mse p W (weighted p W) + (weighted p W - a)^2 := by
  let m := weighted p W
  have hz : weighted p (fun x ↦ W x - m) = 0 := by
    rw [weighted_sub, weighted_const, hn, one_mul, sub_self]
  unfold mse
  change weighted p (fun x ↦ (W x - a)^2) = weighted p (fun x ↦ (W x - m)^2) + (m - a)^2
  calc
    _ = weighted p (fun x ↦ (W x - m)^2 + (2 * (m - a) * (W x - m) + (m - a)^2)) :=
      weighted_congr fun _ ↦ by ring
    _ = _ := by rw [weighted_add, weighted_add, weighted_mul, hz, mul_zero, zero_add,
        weighted_const, hn, one_mul]

/-- Under squared error the posterior mean is the unique risk-minimizing action. -/
theorem posterior_mean_unique {p : X → ℝ} (hn : ∑ x, p x = 1) (g : X → ℝ) (a : ℝ) :
    mse p g a ≤ mse p g (weighted p g) ↔ a = weighted p g := by
  rw [mse_decomposition hn g a]
  constructor
  · intro h
    have hz : (weighted p g - a)^2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact (sub_eq_zero.mp (by simpa using hz)).symm
  · rintro rfl
    simp

/-- The finite information inequality in terms of a centered score and the slope. -/
theorem score_information_bound {p W score : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hscore : weighted p score = 0)
    (hI : 0 < weighted p (fun x ↦ score x ^ 2)) :
    (weighted p (fun x ↦ W x * score x))^2 / weighted p (fun x ↦ score x ^ 2) ≤
      mse p W (weighted p W) := by
  let m := weighted p W
  let I := weighted p (fun x ↦ score x ^ 2)
  let D := weighted p (fun x ↦ W x * score x)
  have hD : weighted p (fun x ↦ (W x - m) * score x) = D := by
    simp_rw [sub_mul]
    rw [weighted_sub, weighted_mul, hscore, mul_zero, sub_zero]
  have he : weighted p (fun x ↦ (I * (W x - m) - D * score x)^2) =
      I * (I * mse p W m - D^2) := by
    calc
      _ = weighted p (fun x ↦ I^2 * (W x - m)^2 -
        (2 * I * D) * ((W x - m) * score x) + D^2 * score x^2) :=
        weighted_congr fun _ ↦ by ring
      _ = _ := by
        rw [weighted_add, weighted_sub, weighted_mul, weighted_mul, weighted_mul, hD]
        change I^2 * mse p W m - 2 * I * D * D + D^2 * I = _
        ring
  have h := weighted_sq_nonneg hp (fun x ↦ I * (W x - m) - D * score x)
  rw [he] at h
  have h₀ := nonneg_of_mul_nonneg_right h hI
  exact (div_le_iff₀ hI).mpr (by linarith only [h₀])

/-- Finite Cramér–Rao bound. The score is the derivative of the mass divided
by the positive mass, and information is its second moment. -/
theorem cramer_rao {p : ℝ → X → ℝ} (W : X → ℝ) (θ : ℝ)
    (hp : ∀ x, 0 < p θ x) (hn : ∀ t, ∑ x, p t x = 1)
    (hd : ∀ x, DifferentiableAt ℝ (fun t ↦ p t x) θ)
    (hI : 0 < weighted (p θ) (fun x ↦ (deriv (fun t ↦ p t x) θ / p θ x)^2)) :
    (deriv (fun t ↦ weighted (p t) W) θ)^2 /
      weighted (p θ) (fun x ↦ (deriv (fun t ↦ p t x) θ / p θ x)^2) ≤
      mse (p θ) W (weighted (p θ) W) := by
  let d x := deriv (fun t ↦ p t x) θ
  let score x := d x / p θ x
  have hs : HasDerivAt (fun t ↦ ∑ x, p t x) (∑ x, d x) θ :=
    HasDerivAt.fun_sum fun x _ ↦ (hd x).hasDerivAt
  have hz : (∑ x, d x) = 0 := by
    rw [← hs.deriv, show (fun t ↦ ∑ x, p t x) = (fun _ ↦ 1) from funext hn]
    simp
  have hmean : HasDerivAt (fun t ↦ weighted (p t) W) (∑ x, d x * W x) θ :=
    HasDerivAt.fun_sum fun x _ ↦ (hd x).hasDerivAt.mul_const (W x)
  have hps (x : X) : p θ x * score x = d x := mul_div_cancel₀ _ (hp x).ne'
  have hscore : weighted (p θ) score = 0 := by
    simp_rw [weighted, hps]
    exact hz
  have hcov : weighted (p θ) (fun x ↦ W x * score x) = ∑ x, d x * W x := by
    unfold weighted
    apply sum_congr rfl
    intro x _
    rw [← hps x]
    ring
  rw [hmean.deriv, ← hcov]
  exact score_information_bound (fun x ↦ (hp x).le) hscore hI

/-- A finite EM step cannot decrease the observed likelihood if the expected
complete-data log likelihood increases under the old conditional latent law. -/
theorem em_step_monotone {f g : X → ℝ} (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    (hZ : 0 < ∑ x, f x)
    (hQ : weighted (fun x ↦ f x / ∑ y, f y) (fun x ↦ Real.log (f x)) ≤
          weighted (fun x ↦ f x / ∑ y, f y) (fun x ↦ Real.log (g x))) :
    (∑ x, f x) ≤ ∑ x, g x := by
  have hQ' : 0 ≤ weighted f (fun x ↦ Real.log (g x / f x)) := by
    simp_rw [Real.log_div (hg _).ne' (hf _).ne', weighted_sub]
    have he (w : X → ℝ) :
        weighted (fun x ↦ f x / ∑ y, f y) w = weighted f w / (∑ y, f y) := by
      unfold weighted
      rw [sum_div]
      apply sum_congr rfl
      intro x _
      rw [div_mul_eq_mul_div]
    rw [he, he, div_le_div_iff_of_pos_right hZ] at hQ
    exact sub_nonneg.mpr hQ
  have hbound : weighted f (fun x ↦ Real.log (g x / f x)) ≤ (∑ x, g x) - ∑ x, f x := by
    unfold weighted
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro x _
    calc
      _ ≤ f x * (g x / f x - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hg x) (hf x))) (hf x).le
      _ = g x - f x := by rw [mul_sub, mul_div_cancel₀ _ (hf x).ne', mul_one]
  exact sub_nonneg.mp (hQ'.trans hbound)

section RaoBlackwell

variable [Fintype A] [DecidableEq A]

/-- The conditional mean from a parameter-independent array of fiber weights. -/
def fiberMean (T : X → A) (k W : X → ℝ) (a : A) : ℝ :=
  ∑ x, if T x = a then k x * W x else 0

private theorem weighted_by_fiber {p k : X → ℝ} {q : A → ℝ} {T : X → A}
    (hfac : ∀ x, p x = q (T x) * k x) (F : A → X → ℝ) :
    weighted p (fun x ↦ F (T x) x) =
      ∑ a, q a * (∑ x, if T x = a then k x * F a x else 0) := by
  unfold weighted
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (T x)]
  · simp [hfac, mul_assoc]
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

/-- Conditioning on a sufficient statistic preserves the mean and decomposes
squared error. Here `k` is a common conditional law on each fiber of `T`,
and `q` is the parameter-dependent marginal law of `T`. -/
theorem rao_blackwell {p : Θ → X → ℝ} {q : Θ → A → ℝ} {T : X → A} {k : X → ℝ}
    (hfac : ∀ θ x, p θ x = q θ (T x) * k x)
    (hk : ∀ a, (∑ x, if T x = a then k x else 0) = 1)
    (W : X → ℝ) (θ : Θ) (c : ℝ) :
    let V := fun x ↦ fiberMean T k W (T x)
    weighted (p θ) V = weighted (p θ) W ∧
      mse (p θ) W c = mse (p θ) V c + weighted (p θ) (fun x ↦ (W x - V x)^2) := by
  let m := fiberMean T k W
  have hkconst (a : A) (r : ℝ) :
      (∑ x, if T x = a then k x * r else 0) = r := by
    calc
      _ = (∑ x, if T x = a then k x else 0) * r := by
        rw [sum_mul]
        apply sum_congr rfl
        intro x _
        split <;> simp_all
      _ = _ := by rw [hk, one_mul]
  have hmean : weighted (p θ) (fun x ↦ m (T x)) = weighted (p θ) W := by
    rw [weighted_by_fiber (hfac θ) (fun a _ ↦ m a),
      weighted_by_fiber (hfac θ) (fun _ x ↦ W x)]
    simp_rw [hkconst]
    rfl
  have hcenter (a : A) :
      (∑ x, if T x = a then k x * (W x - m a) else 0) = 0 := by
    calc
      _ = m a - (∑ x, if T x = a then k x * m a else 0) := by
        unfold m at *
        unfold fiberMean
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro x _
        split <;> simp_all [mul_sub]
      _ = _ := by rw [hkconst, sub_self]
  have hcross : weighted (p θ) (fun x ↦ (2 * (m (T x) - c)) * (W x - m (T x))) = 0 := by
    rw [weighted_by_fiber (hfac θ) (fun a x ↦ (2 * (m a - c)) * (W x - m a))]
    apply sum_eq_zero
    intro a _
    have he : (∑ x, if T x = a then k x * ((2 * (m a - c)) * (W x - m a)) else 0) =
        (2 * (m a - c)) * (∑ x, if T x = a then k x * (W x - m a) else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      split
      · simp_all
        ring
      · simp_all
    rw [he, hcenter, mul_zero, mul_zero]
  refine ⟨hmean, ?_⟩
  unfold mse
  change weighted (p θ) (fun x ↦ (W x - c)^2) =
    weighted (p θ) (fun x ↦ (m (T x) - c)^2) +
      weighted (p θ) (fun x ↦ (W x - m (T x))^2)
  calc
    _ = weighted (p θ) (fun x ↦ (m (T x) - c)^2 +
      ((W x - m (T x))^2 + (2 * (m (T x) - c)) * (W x - m (T x)))) :=
      weighted_congr fun _ ↦ by ring
    _ = _ := by rw [weighted_add, weighted_add, hcross, add_zero]

/-- For a finite complete sufficient statistic, every estimator based on it
minimizes squared risk among estimators with the same expectations at all parameters. -/
theorem lehmann_scheffe_optimality {p : Θ → X → ℝ} {q : Θ → A → ℝ}
    {T : X → A} {k : X → ℝ} (hp : ∀ θ x, 0 ≤ p θ x)
    (hfac : ∀ θ x, p θ x = q θ (T x) * k x)
    (hk : ∀ a, (∑ x, if T x = a then k x else 0) = 1)
    (hc : ∀ f : A → ℝ, (∀ θ, weighted (p θ) (fun x ↦ f (T x)) = 0) → ∀ x, f (T x) = 0)
    (g : A → ℝ) (W : X → ℝ)
    (hunb : ∀ θ, weighted (p θ) W = weighted (p θ) (fun x ↦ g (T x)))
    (θ : Θ) (c : ℝ) :
    mse (p θ) (fun x ↦ g (T x)) c ≤ mse (p θ) W c := by
  have hmatch (x : X) : fiberMean T k W (T x) = g (T x) := by
    apply sub_eq_zero.mp
    apply hc (fun a ↦ fiberMean T k W a - g a) _ x
    intro η
    rw [weighted_sub, (rao_blackwell hfac hk W η c).1, hunb, sub_self]
  have h := (rao_blackwell hfac hk W θ c).2
  simp only [hmatch] at h
  rw [h]
  exact le_add_of_nonneg_right (weighted_sq_nonneg (hp θ) _)

end RaoBlackwell

end Finite

end CasellaBerger.Chapter07
