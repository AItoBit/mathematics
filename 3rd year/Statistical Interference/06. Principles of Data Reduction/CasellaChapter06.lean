import Mathlib.Data.Set.Function
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Selected results from Casella and Berger, *Statistical Inference*, Chapter 6. -/

open Finset
open scoped BigOperators

namespace CasellaBerger.Chapter06

variable {Θ X A B : Type*}

/-- The mass at a statistic value is the sum of sample masses on its fiber. -/
noncomputable def marginal [Fintype X] [DecidableEq A]
    (p : Θ → X → ℝ) (T : X → A) (θ : Θ) (a : A) : ℝ :=
  ∑ x, if T x = a then p θ x else 0

/-- On a positive-mass fiber, the conditional mass of the observed point is
`p θ x / marginal p T θ (T x)`. The witness is shared across parameters. -/
def Sufficient [Fintype X] [DecidableEq A] (p : Θ → X → ℝ) (T : X → A) : Prop :=
  ∃ k : X → ℝ, ∀ θ x, p θ x = k x * marginal p T θ (T x)

/-- The probability of each statistic value is constant across parameters. -/
def Ancillary [Fintype X] [DecidableEq A] (p : Θ → X → ℝ) (T : X → A) : Prop :=
  ∀ θ η a, marginal p T θ a = marginal p T η a

/-- On a strictly positive finite model, almost-sure equality at all parameters
means equality at each statistic value in the range. -/
def Complete [Fintype X] [Fintype A] [DecidableEq A]
    (p : Θ → X → ℝ) (T : X → A) : Prop :=
  ∀ g : A → ℝ, (∀ θ, (∑ a, g a * marginal p T θ a) = 0) → ∀ x, g (T x) = 0

section Finite

variable [Fintype X] [DecidableEq A] {p : Θ → X → ℝ} {T : X → A}

theorem marginal_positive (hp : ∀ θ x, 0 < p θ x) (θ : Θ) (x : X) :
    0 < marginal p T θ (T x) := by
  classical
  unfold marginal
  refine sum_pos' (fun y _ ↦ ?_) ⟨x, mem_univ _, ?_⟩
  · split
    · exact (hp θ y).le
    · exact le_rfl
  · simpa using hp θ x

theorem sufficient_iff_conditional_mass (hp : ∀ θ x, 0 < p θ x) :
    Sufficient p T ↔ ∀ θ η x,
      p θ x / marginal p T θ (T x) = p η x / marginal p T η (T x) := by
  constructor
  · rintro ⟨k, hk⟩ θ η x
    rw [hk θ x, hk η x, mul_div_cancel_right₀ _ (marginal_positive hp θ x).ne',
      mul_div_cancel_right₀ _ (marginal_positive hp η x).ne']
  · intro h
    by_cases hΘ : Nonempty Θ
    · let θ₀ := Classical.choice hΘ
      refine ⟨fun x ↦ p θ₀ x / marginal p T θ₀ (T x), fun θ x ↦ ?_⟩
      dsimp
      rw [← h θ θ₀ x, div_mul_cancel₀ _ (marginal_positive hp θ x).ne']
    · exact ⟨fun _ ↦ 0, fun θ ↦ (hΘ ⟨θ⟩).elim⟩

/-- The factorization theorem for a finite model with strictly positive masses. -/
theorem factorization (hp : ∀ θ x, 0 < p θ x) :
    Sufficient p T ↔ ∃ (g : Θ → A → ℝ) (h : X → ℝ),
      ∀ θ x, p θ x = g θ (T x) * h x := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨marginal p T, k, fun θ x ↦ (hk θ x).trans (mul_comm ..)⟩
  · rintro ⟨g, h, hh⟩
    apply (sufficient_iff_conditional_mass hp).mpr
    intro θ η x
    have hf (ν : Θ) :
        marginal p T ν (T x) = g ν (T x) * ∑ y, if T y = T x then h y else 0 := by
      unfold marginal
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      by_cases hy : T y = T x
      · simp [hy, hh]
      · simp [hy]
    have hg (ν : Θ) : g ν (T x) ≠ 0 := by
      intro he
      have := hh ν x
      rw [he, zero_mul] at this
      exact (hp ν x).ne' this
    rw [hh θ x, hh η x, hf θ, hf η, mul_div_mul_left _ _ (hg θ),
      mul_div_mul_left _ _ (hg η)]

/-- Proportional likelihoods on common positive support, with denominators cleared. -/
def SameLikelihood (p : Θ → X → ℝ) (x y : X) : Prop :=
  ∀ θ η, p θ x * p η y = p η x * p θ y

omit [Fintype X] in
theorem same_likelihood_iff_ratio (hp : ∀ θ x, 0 < p θ x) (x y : X) :
    SameLikelihood p x y ↔ ∀ θ η, p θ x / p θ y = p η x / p η y := by
  constructor
  · intro h θ η
    exact (div_eq_div_iff (hp θ y).ne' (hp η y).ne').mpr (h θ η)
  · intro h θ η
    exact (div_eq_div_iff (hp θ y).ne' (hp η y).ne').mp (h θ η)

/-- Sufficiency implies proportional likelihoods within each fiber. -/
theorem sufficient_same_likelihood (h : Sufficient p T) {x y : X} (hxy : T x = T y) :
    SameLikelihood p x y := by
  obtain ⟨k, hk⟩ := h
  intro θ η
  rw [hk θ x, hk η x, hk θ y, hk η y, hxy]
  ring

/-- Proportional likelihoods within fibers imply sufficiency. -/
theorem sufficient_of_same_likelihood_on_fibers [Nonempty Θ]
    (hp : ∀ θ x, 0 < p θ x)
    (hT : ∀ x y, T x = T y → SameLikelihood p x y) :
    Sufficient p T := by
  classical
  let θ₀ : Θ := Classical.choice inferInstance
  have hs : ∀ a : Set.range T, ∃ x, T x = a.val := fun a ↦ a.property
  choose r hr using hs
  let rep : A → X → X := fun a x ↦ if h : a ∈ Set.range T then r ⟨a, h⟩ else x
  have hrep (x : X) : T (rep (T x) x) = T x := by
    simp [rep, hr]
  let g : Θ → A → ℝ := fun θ a ↦ if h : a ∈ Set.range T then p θ (r ⟨a, h⟩) else 0
  refine (factorization hp).mpr ⟨g, fun x ↦ p θ₀ x / p θ₀ (rep (T x) x), ?_⟩
  intro θ x
  have he : g θ (T x) = p θ (rep (T x) x) := by
    simp [g, rep]
  dsimp only
  rw [he, ← mul_div_assoc, eq_div_iff (hp θ₀ _).ne']
  exact (hT x _ (hrep x).symm θ θ₀).trans (mul_comm ..)

/-- The likelihood-ratio criterion for minimal sufficiency on positive support.
Every sufficient statistic refines the fibers of `T`, independent of its codomain. -/
theorem minimal_sufficient_of_likelihood_criterion [Nonempty Θ]
    (hp : ∀ θ x, 0 < p θ x)
    (hT : ∀ x y, SameLikelihood p x y ↔ T x = T y) :
    Sufficient p T ∧ ∀ (C : Type*) [DecidableEq C] (U : X → C),
      Sufficient p U → ∀ x y, U x = U y → T x = T y := by
  refine ⟨sufficient_of_same_likelihood_on_fibers hp (fun x y ↦ (hT x y).mpr), ?_⟩
  intro C _ U hU x y hxy
  exact (hT x y).mp (sufficient_same_likelihood hU hxy)

/-- Basu's theorem for strictly positive finite models, formulated as factorization
of the joint masses. Completeness and sufficiency imply the conclusion. -/
theorem basu [Nonempty Θ] [Fintype A] [DecidableEq B] {S : X → B}
    (_hp : ∀ θ x, 0 < p θ x) (hnorm : ∀ θ, ∑ x, p θ x = 1)
    (hT : Sufficient p T) (hc : Complete p T) (ha : Ancillary p S) :
    ∀ θ a b, (∑ x, if T x = a ∧ S x = b then p θ x else 0) =
      marginal p T θ a * marginal p S θ b := by
  classical
  obtain ⟨k, hk⟩ := hT
  let J (θ : Θ) (a : A) (b : B) := ∑ x, if T x = a ∧ S x = b then p θ x else 0
  let K (a : A) (b : B) := ∑ x, if T x = a ∧ S x = b then k x else 0
  have hJ (θ : Θ) (a : A) (b : B) : J θ a b = K a b * marginal p T θ a := by
    unfold J K
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    by_cases hx : T x = a ∧ S x = b
    · simp [hx.1, hx.2, hk]
    · simp [hx]
  have hsumJ (θ : Θ) (b : B) : ∑ a, J θ a b = marginal p S θ b := by
    unfold J marginal
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    by_cases hx : S x = b <;> simp [hx, eq_comm]
  have hsumT (θ : Θ) : ∑ a, marginal p T θ a = 1 := by
    unfold marginal
    rw [sum_comm, ← hnorm θ]
    apply sum_congr rfl
    intro x _
    simp [eq_comm]
  let θ₀ : Θ := Classical.choice inferInstance
  intro θ a b
  change J θ a b = _
  have hz : ∀ η, ∑ t, (K t b - marginal p S θ₀ b) * marginal p T η t = 0 := by
    intro η
    simp_rw [sub_mul]
    rw [sum_sub_distrib, ← mul_sum, hsumT, mul_one, ← ha η θ₀ b, ← hsumJ η b]
    simp_rw [hJ]
    exact sub_self _
  have hzero := hc (fun t ↦ K t b - marginal p S θ₀ b) hz
  rw [hJ]
  by_cases h : ∃ x, T x = a
  · obtain ⟨x, rfl⟩ := h
    rw [sub_eq_zero.mp (hzero x), ha θ₀ θ b, mul_comm]
  · have hm : marginal p T θ a = 0 := by
      unfold marginal
      apply sum_eq_zero
      intro x _
      simp [show T x ≠ a from fun hx ↦ h ⟨x, hx⟩]
    simp [hm]

end Finite

open scoped Classical in
/-- A one-statistic exponential family yields a sufficient sum in a finite IID model. -/
theorem exponential_family_sum_sufficient {E I : Type*} [Fintype E] [Fintype I]
    (c η : Θ → ℝ) (h s : E → ℝ) (hc : ∀ θ, 0 < c θ) (hh : ∀ x, 0 < h x) :
    Sufficient (fun θ (x : I → E) ↦ ∏ i, c θ * h (x i) * Real.exp (η θ * s (x i)))
      (fun x ↦ ∑ i, s (x i)) := by
  classical
  apply (factorization (fun θ x ↦ prod_pos fun i _ ↦
    mul_pos (mul_pos (hc θ) (hh (x i))) (Real.exp_pos _))).mpr
  refine ⟨fun θ t ↦ c θ ^ Fintype.card I * Real.exp (η θ * t),
    fun x ↦ ∏ i, h (x i), ?_⟩
  intro θ x
  simp_rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum, ← mul_sum]
  ring

/-- The sufficiency-and-conditionality direction of Birnbaum's argument on
finite positive experiments. The two conditionality hypotheses identify evidence
in the equal-weight mixture with evidence in the experiment actually selected. -/
theorem birnbaum_mixture_implication [Nonempty Θ] [Fintype X] [Fintype B]
    [DecidableEq X] [DecidableEq B] {E : Type*}
    (p : Θ → X → ℝ) (q : Θ → B → ℝ)
    (hp : ∀ θ x, 0 < p θ x) (hq : ∀ θ y, 0 < q θ y)
    (e₁ : X → E) (e₂ : B → E) (eMix : X ⊕ B → E)
    (h₁ : ∀ x, eMix (Sum.inl x) = e₁ x) (h₂ : ∀ y, eMix (Sum.inr y) = e₂ y)
    (hs : let M := fun θ ↦ Sum.elim (fun x ↦ p θ x / 2) (fun y ↦ q θ y / 2)
          ∀ U : X ⊕ B → X ⊕ B, Sufficient M U →
            ∀ u v, U u = U v → eMix u = eMix v)
    (x : X) (y : B) (c : ℝ) (h : ∀ θ, p θ x = c * q θ y) :
    e₁ x = e₂ y := by
  let M := fun θ ↦ Sum.elim (fun x ↦ p θ x / 2) (fun y ↦ q θ y / 2)
  let u : X ⊕ B := Sum.inl x
  let v : X ⊕ B := Sum.inr y
  let U : X ⊕ B → X ⊕ B := fun z ↦ if z = v then u else z
  have hm : ∀ θ z, 0 < M θ z := by
    intro θ z
    cases z with
    | inl a => exact div_pos (hp θ a) (by norm_num)
    | inr b => exact div_pos (hq θ b) (by norm_num)
  have huv : SameLikelihood M u v := by
    intro θ η
    change (p θ x / 2) * (q η y / 2) = (p η x / 2) * (q θ y / 2)
    rw [h θ, h η]
    ring
  have hf : Sufficient M U := by
    apply sufficient_of_same_likelihood_on_fibers hm
    intro a b hab
    by_cases ha : a = v <;> by_cases hb : b = v
    · subst a; subst b
      intro θ η
      exact mul_comm ..
    · subst a
      have he : u = b := by simpa [U, hb] using hab
      subst b
      intro θ η
      simpa only [mul_comm (M θ v), mul_comm (M η v)] using (huv θ η).symm
    · subst b
      have he : a = u := by simpa [U, ha] using hab
      subst a
      exact huv
    · have he : a = b := by simpa [U, ha, hb] using hab
      subst b
      intro θ η
      exact mul_comm ..
  have he : U u = U v := by simp [U, u, v]
  exact (h₁ x).symm.trans ((hs U hf u v he).trans (h₂ y))

/-- Maximizers of a likelihood function for an observation. -/
def IsLikelihoodMaximizer (p : Θ → X → ℝ) (x : X) (θ : Θ) : Prop :=
  ∀ η, p η x ≤ p θ x

theorem likelihood_maximizer_of_proportional {p : Θ → X → ℝ} {x y : X}
    {c : ℝ} (hc : 0 < c) (h : ∀ θ, p θ x = c * p θ y) (θ : Θ) :
    IsLikelihoodMaximizer p x θ ↔ IsLikelihoodMaximizer p y θ := by
  unfold IsLikelihoodMaximizer
  simp_rw [h, mul_le_mul_iff_right₀ hc]

/-- A sample-space equivalence and its parameter relabeling transport the
likelihood maximizer set under the indicated positive scaling. -/
theorem likelihood_maximizer_equivariant {p : Θ → X → ℝ}
    (g : X ≃ X) (e : Θ ≃ Θ) (c : X → ℝ)
    (hc : ∀ x, 0 < c x) (h : ∀ θ x, p (e θ) (g x) = c x * p θ x)
    (x : X) (θ : Θ) :
    IsLikelihoodMaximizer p (g x) (e θ) ↔ IsLikelihoodMaximizer p x θ := by
  constructor
  · intro hm η
    have hh := hm (e η)
    rw [h, h] at hh
    exact (mul_le_mul_iff_right₀ (hc x)).mp hh
  · intro hm η
    obtain ⟨ζ, rfl⟩ := e.surjective η
    rw [h, h]
    exact (mul_le_mul_iff_right₀ (hc x)).mpr (hm ζ)

end CasellaBerger.Chapter06
