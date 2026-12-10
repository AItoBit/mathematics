import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Selected results from Casella and Berger, *Statistical Inference*, Chapter 8. -/

open Finset
open scoped BigOperators

namespace CasellaBerger.Chapter08

variable {Θ X J : Type*}

/-- The likelihood-ratio statistic, with the full parameter space in the denominator. -/
noncomputable def likelihoodRatio (L : Θ → X → ℝ) (H : Set Θ) (x : X) : ℝ :=
  sSup ((fun θ ↦ L θ x) '' H) / sSup (Set.range (fun θ ↦ L θ x))

theorem likelihoodRatio_mono_null {L : Θ → X → ℝ} {H K : Set Θ} {x : X}
    (hH : H.Nonempty) (hHK : H ⊆ K)
    (hb : BddAbove (Set.range (fun θ ↦ L θ x)))
    (hd : 0 ≤ sSup (Set.range (fun θ ↦ L θ x))) :
    likelihoodRatio L H x ≤ likelihoodRatio L K x := by
  apply div_le_div_of_nonneg_right _ hd
  exact csSup_le_csSup (hb.mono (Set.image_subset_range _ _)) (hH.image _)
    (Set.image_mono hHK)

private theorem sSup_scale (f : Θ → ℝ) (H : Set Θ) (hH : H.Nonempty)
    (hf : BddAbove (f '' H)) {a : ℝ} (ha : 0 < a) :
    sSup ((fun θ ↦ a * f θ) '' H) = a * sSup (f '' H) := by
  have hu {θ : Θ} (hθ : θ ∈ H) : f θ ≤ sSup (f '' H) := le_csSup hf ⟨θ, hθ, rfl⟩
  have hle : ∀ v ∈ (fun θ ↦ a * f θ) '' H, v ≤ a * sSup (f '' H) := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact mul_le_mul_of_nonneg_left (hu hθ) ha.le
  refine le_antisymm (csSup_le (hH.image _) hle) ?_
  rw [mul_comm, ← le_div_iff₀ ha]
  apply csSup_le (hH.image _)
  rintro _ ⟨θ, hθ, rfl⟩
  rw [le_div_iff₀ ha, mul_comm]
  exact le_csSup ⟨_, hle⟩ ⟨θ, hθ, rfl⟩

/-- The likelihood-ratio statistic is unchanged when the likelihood factors
through a statistic with a positive parameter-independent multiplier. -/
theorem likelihood_ratio_sufficient {A : Type*} (L : Θ → X → ℝ) (g : Θ → A → ℝ)
    (T : X → A) (h : X → ℝ) (H : Set Θ) (hH : H.Nonempty)
    (hp : ∀ x, 0 < h x) (hf : ∀ θ x, L θ x = h x * g θ (T x))
    (hb : ∀ a, BddAbove (Set.range fun θ ↦ g θ a)) (x : X) :
    likelihoodRatio L H x = likelihoodRatio g H (T x) := by
  have hu : (Set.univ : Set Θ).Nonempty := hH.mono (Set.subset_univ _)
  unfold likelihoodRatio
  simp_rw [hf, ← Set.image_univ]
  rw [sSup_scale _ H hH ((hb _).mono (Set.image_subset_range _ _)) (hp x),
    sSup_scale _ Set.univ hu (by simpa using hb (T x)) (hp x),
    mul_div_mul_left _ _ (hp x).ne']

section Finite

variable [Fintype X]

/-- The power of a test at a mass function. The test gives the conditional
probability of rejection at each observation. -/
def power (p φ : X → ℝ) : ℝ := ∑ x, p x * φ x

noncomputable def reject (R : Set X) (x : X) : ℝ := by
  classical
  exact if x ∈ R then 1 else 0

def IsTest (φ : X → ℝ) : Prop := ∀ x, 0 ≤ φ x ∧ φ x ≤ 1

def IsLevel (p : Θ → X → ℝ) (H : Set Θ) (α : ℝ) (φ : X → ℝ) : Prop :=
  IsTest φ ∧ ∀ θ ∈ H, power (p θ) φ ≤ α

def IsUMP (p : Θ → X → ℝ) (H K : Set Θ) (α : ℝ) (φ : X → ℝ) : Prop :=
  IsLevel p H α φ ∧ ∀ ψ, IsLevel p H α ψ → ∀ θ ∈ K, power (p θ) ψ ≤ power (p θ) φ

omit [Fintype X] in
theorem reject_isTest (R : Set X) : IsTest (reject R) := by
  classical
  intro x
  unfold reject
  split <;> simp

theorem rejection_power_mono {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    {R S : Set X} (h : R ⊆ S) : power p (reject R) ≤ power p (reject S) := by
  classical
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (hp x)
  by_cases hx : x ∈ R
  · simp [reject, hx, h hx]
  · have hr : reject R x = 0 := by simp [reject, hx]
    rw [hr]
    exact (reject_isTest S x).1

/-- The intersection-union test has level α for the union of its component nulls. -/
theorem intersection_union_level {p : Θ → X → ℝ} (hp : ∀ θ x, 0 ≤ p θ x)
    (H : J → Set Θ) (R : J → Set X) (α : ℝ)
    (h : ∀ j, IsLevel p (H j) α (reject (R j))) :
    IsLevel p (⋃ j, H j) α (reject (⋂ j, R j)) := by
  refine ⟨reject_isTest _, ?_⟩
  intro θ hθ
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hθ
  exact (rejection_power_mono (hp θ) (Set.iInter_subset R j)).trans ((h j).2 θ hj)

omit [Fintype X] in
/-- The union of the component LRT rejection sets is contained in the rejection
set of the LRT for the intersection null, at the same strict cutoff. -/
theorem union_intersection_rejection_subset {L : Θ → X → ℝ} (H : J → Set Θ)
    (hh : (⋂ j, H j).Nonempty) (c : ℝ)
    (hb : ∀ x, BddAbove (Set.range (fun θ ↦ L θ x)))
    (hd : ∀ x, 0 ≤ sSup (Set.range (fun θ ↦ L θ x))) :
    (⋃ j, {x | likelihoodRatio L (H j) x < c}) ⊆
      {x | likelihoodRatio L (⋂ j, H j) x < c} := by
  intro x hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
  exact (likelihoodRatio_mono_null hh (Set.iInter_subset H j) (hb x) (hd x)).trans_lt hj

/-- The union-intersection test of component LRTs inherits the common LRT level. -/
theorem union_intersection_level {p : Θ → X → ℝ} (hp : ∀ θ x, 0 ≤ p θ x)
    (H : J → Set Θ) (hh : (⋂ j, H j).Nonempty) (c α : ℝ)
    (hb : ∀ x, BddAbove (Set.range (fun θ ↦ p θ x)))
    (hd : ∀ x, 0 ≤ sSup (Set.range (fun θ ↦ p θ x)))
    (hl : IsLevel p (⋂ j, H j) α (reject {x | likelihoodRatio p (⋂ j, H j) x < c})) :
    IsLevel p (⋂ j, H j) α (reject (⋃ j, {x | likelihoodRatio p (H j) x < c})) := by
  refine ⟨reject_isTest _, fun θ hθ ↦ ?_⟩
  exact (rejection_power_mono (hp θ) (union_intersection_rejection_subset H hh c hb hd)).trans
    (hl.2 θ hθ)

omit [Fintype X] in
private theorem neyman_pearson_term {p q φ ψ : X → ℝ} {k : ℝ}
    (hψ : IsTest ψ) (hφ : ∀ x, (k * p x < q x → φ x = 1) ∧
      (q x < k * p x → φ x = 0)) (x : X) :
    0 ≤ (φ x - ψ x) * (q x - k * p x) := by
  rcases lt_trichotomy (k * p x) (q x) with h | h | h
  · rw [(hφ x).1 h]
    exact mul_nonneg (sub_nonneg.mpr (hψ x).2) (sub_nonneg.mpr h.le)
  · rw [h, sub_self, mul_zero]
  · rw [(hφ x).2 h]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hψ x).1) (sub_nonpos.mpr h.le)

private theorem power_gain (p q φ ψ : X → ℝ) (k : ℝ) :
    (∑ x, (φ x - ψ x) * (q x - k * p x)) =
      (power q φ - power q ψ) - k * (power p φ - power p ψ) := by
  unfold power
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  ring

/-- Finite Neyman–Pearson sufficiency, allowing randomization at a tie. -/
theorem neyman_pearson {p q φ ψ : X → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hψ : IsTest ψ) (hsize : power p ψ ≤ power p φ)
    (hφ : ∀ x, (k * p x < q x → φ x = 1) ∧ (q x < k * p x → φ x = 0)) :
    power q ψ ≤ power q φ := by
  have h : 0 ≤ ∑ x, (φ x - ψ x) * (q x - k * p x) :=
    sum_nonneg fun x _ ↦ neyman_pearson_term hψ hφ x
  rw [power_gain] at h
  exact sub_nonneg.mp ((mul_nonneg hk (sub_nonneg.mpr hsize)).trans (sub_nonneg.mp h))

/-- If a competitor ties the Neyman–Pearson power at a positive threshold, it
has the same size and agrees wherever the likelihood comparison is strict. -/
theorem neyman_pearson_necessity {p q φ ψ : X → ℝ} {k : ℝ} (hk : 0 < k)
    (hψ : IsTest ψ) (hsize : power p ψ ≤ power p φ) (hpower : power q ψ = power q φ)
    (hφ : ∀ x, (k * p x < q x → φ x = 1) ∧ (q x < k * p x → φ x = 0)) :
    power p ψ = power p φ ∧ ∀ x, q x ≠ k * p x → ψ x = φ x := by
  have hterm (x : X) := neyman_pearson_term hψ hφ x
  have hsum : 0 ≤ ∑ x, (φ x - ψ x) * (q x - k * p x) := sum_nonneg (fun x _ ↦ hterm x)
  have hneg : 0 ≤ -(k * (power p φ - power p ψ)) := by
    rwa [power_gain, hpower, sub_self, zero_sub] at hsum
  have he : power p ψ = power p φ := le_antisymm hsize (by
    by_contra! hlt
    have := mul_pos hk (sub_pos.mpr hlt)
    linarith)
  have hz : (∑ x, (φ x - ψ x) * (q x - k * p x)) = 0 := by
    rw [power_gain, he, hpower, sub_self, sub_self, mul_zero, sub_zero]
  refine ⟨he, fun x hx ↦ ?_⟩
  have h := (sum_eq_zero_iff_of_nonneg (fun x _ ↦ hterm x)).mp hz x (mem_univ x)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hx))).symm

/-- Neyman–Pearson as a UMP statement at the designated test's size. -/
theorem neyman_pearson_ump (p : Θ → X → ℝ) (θ₀ θ₁ : Θ) {φ : X → ℝ} {k : ℝ}
    (hk : 0 ≤ k) (hTest : IsTest φ)
    (hφ : ∀ x, (k * p θ₀ x < p θ₁ x → φ x = 1) ∧
      (p θ₁ x < k * p θ₀ x → φ x = 0)) :
    IsUMP p {θ₀} {θ₁} (power (p θ₀) φ) φ := by
  refine ⟨⟨hTest, ?_⟩, ?_⟩
  · intro θ hθ
    rw [Set.mem_singleton_iff.mp hθ]
  · intro ψ hψ θ hθ
    rw [Set.mem_singleton_iff.mp hθ]
    exact neyman_pearson hk hψ.1 (hψ.2 θ₀ (Set.mem_singleton _)) hφ

/-- A nondecreasing likelihood ratio supplies a Neyman–Pearson threshold for
any upper-tail rejection region on a finite common support. -/
theorem upper_tail_most_powerful {p q ψ : X → ℝ} (T : X → ℝ) (c : ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 ≤ q x)
    (hmlr : ∀ x y, T x ≤ T y → q x / p x ≤ q y / p y)
    (hψ : IsTest ψ) (hs : power p ψ ≤ power p (reject {x | c < T x})) :
    power q ψ ≤ power q (reject {x | c < T x}) := by
  classical
  let A := {x | T x ≤ c}
  by_cases hA : A.Nonempty
  · obtain ⟨a, ha, hmax⟩ := Set.exists_max_image A (fun x ↦ q x / p x) A.toFinite hA
    have hac : T a ≤ c := ha
    apply neyman_pearson (div_nonneg (hq a) (hp a).le) hψ hs
    intro x
    constructor
    · intro hx
      have hlt : c < T x := by
        by_contra! hle
        exact (not_lt_of_ge ((div_le_iff₀ (hp x)).mp (hmax x hle))) (by simpa [mul_comm] using hx)
      simp [reject, hlt]
    · intro hx
      have hle : T x ≤ c := by
        by_contra! hlt
        exact (not_lt_of_ge ((le_div_iff₀ (hp x)).mp (hmlr a x (hac.trans hlt.le))))
          (by simpa [mul_comm] using hx)
      simp [reject, not_lt_of_ge hle]
  · apply neyman_pearson (k := 0) le_rfl hψ hs
    intro x
    have hlt : c < T x := lt_of_not_ge (fun hx ↦ hA ⟨x, hx⟩)
    simp [reject, hlt, not_lt_of_ge (hq x)]

private theorem power_const (p : X → ℝ) (hn : ∑ x, p x = 1) (a : ℝ) :
    power p (fun _ ↦ a) = a := by rw [power, ← sum_mul, hn, one_mul]

private theorem power_upper_bound {p φ : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1) (hφ : IsTest φ) :
    power p φ ≤ 1 := by
  calc
    _ ≤ power p (fun _ ↦ 1) := sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hφ x).2 (hp x)
    _ = 1 := power_const p hn _

/-- Upper-tail power is nondecreasing along a monotone likelihood ratio. -/
theorem upper_tail_power_mono {p q : X → ℝ} (T : X → ℝ) (c : ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 ≤ q x) (hnp : ∑ x, p x = 1) (hnq : ∑ x, q x = 1)
    (hmlr : ∀ x y, T x ≤ T y → q x / p x ≤ q y / p y) :
    power p (reject {x | c < T x}) ≤ power q (reject {x | c < T x}) := by
  let φ := reject {x | c < T x}
  let a := power p φ
  have ha : IsTest (fun _ : X ↦ a) := fun _ ↦
    ⟨sum_nonneg fun x _ ↦ mul_nonneg (hp x).le (reject_isTest _ x).1,
      power_upper_bound (fun x ↦ (hp x).le) hnp (reject_isTest _)⟩
  have h := upper_tail_most_powerful T c hp hq hmlr ha (by rw [power_const p hnp])
  rwa [power_const q hnq] at h

/-- Finite Karlin–Rubin for positive masses, when the sample likelihood ratios
are nondecreasing functions of the statistic. -/
theorem karlin_rubin {p : ℝ → X → ℝ} (T : X → ℝ) (θ₀ c : ℝ)
    (hp : ∀ θ x, 0 < p θ x) (hn : ∀ θ, ∑ x, p θ x = 1)
    (hmlr : ∀ θ η, θ ≤ η → ∀ x y, T x ≤ T y → p η x / p θ x ≤ p η y / p θ y) :
    IsUMP p (Set.Iic θ₀) (Set.Ioi θ₀) (power (p θ₀) (reject {x | c < T x}))
      (reject {x | c < T x}) := by
  refine ⟨⟨reject_isTest _, fun θ hθ ↦ upper_tail_power_mono T c (hp θ)
    (fun x ↦ (hp θ₀ x).le) (hn θ) (hn θ₀) (hmlr θ θ₀ hθ)⟩, ?_⟩
  intro ψ hψ η hη
  exact upper_tail_most_powerful T c (hp θ₀) (fun x ↦ (hp η x).le)
    (hmlr θ₀ η (le_of_lt hη)) hψ.1 (hψ.2 θ₀ (Set.mem_Iic.mpr le_rfl))

/-- A level bound reached at a null parameter gives the exact size. -/
theorem size_eq_of_attained_level {p : Θ → X → ℝ} {H : Set Θ} {α : ℝ} {φ : X → ℝ}
    (h : IsLevel p H α φ) {θ : Θ} (hθ : θ ∈ H) (he : power (p θ) φ = α) :
    sSup ((fun η ↦ power (p η) φ) '' H) = α := by
  have hu : α ∈ (fun η ↦ power (p η) φ) '' H := ⟨θ, hθ, he⟩
  have hb : ∀ b ∈ (fun η ↦ power (p η) φ) '' H, b ≤ α := by
    rintro _ ⟨η, hη, rfl⟩
    exact h.2 η hη
  exact le_antisymm (csSup_le ⟨α, hu⟩ hb) (le_csSup ⟨α, hb⟩ hu)

/-- Inclusive upper-tail probability for a single null mass function. -/
noncomputable def tail (p : X → ℝ) (W : X → ℝ) (x : X) : ℝ :=
  power p (reject {y | W x ≤ W y})

/-- The p-value obtained by taking the supremum of inclusive null tail probabilities. -/
noncomputable def compositePValue (p : Θ → X → ℝ) (H : Set Θ) (W : X → ℝ) (x : X) : ℝ :=
  sSup ((fun θ ↦ tail (p θ) W x) '' H)

theorem composite_p_value_range {p : Θ → X → ℝ} {H : Set Θ} (hH : H.Nonempty)
    (hp : ∀ θ ∈ H, ∀ x, 0 ≤ p θ x) (hn : ∀ θ ∈ H, ∑ x, p θ x = 1)
    (W : X → ℝ) (x : X) :
    compositePValue p H W x ∈ Set.Icc (0 : ℝ) 1 := by
  have hu : ∀ r ∈ ((fun θ ↦ tail (p θ) W x) '' H), r ≤ 1 := by
    rintro _ ⟨θ, ht, rfl⟩
    exact power_upper_bound (hp θ ht) (hn θ ht) (reject_isTest _)
  obtain ⟨θ, ht⟩ := hH
  exact ⟨(sum_nonneg fun y _ ↦ mul_nonneg (hp θ ht y) (reject_isTest _ y).1).trans
      (le_csSup ⟨1, hu⟩ ⟨θ, ht, rfl⟩), csSup_le ⟨_, θ, ht, rfl⟩ hu⟩

/-- The finite-sample composite p-value controls size, including ties. -/
theorem composite_p_value_valid {p : Θ → X → ℝ} {H : Set Θ}
    (hp : ∀ θ ∈ H, ∀ x, 0 ≤ p θ x) (hn : ∀ θ ∈ H, ∑ x, p θ x = 1)
    (W : X → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    IsLevel p H α (reject {x | compositePValue p H W x ≤ α}) := by
  refine ⟨reject_isTest _, ?_⟩
  intro θ hθ
  let R := {x | compositePValue p H W x ≤ α}
  by_cases hR : R.Nonempty
  · obtain ⟨x, hx, hmin⟩ := Set.exists_min_image R W R.toFinite hR
    have hle : tail (p θ) W x ≤ compositePValue p H W x := by
      have hb : BddAbove ((fun η ↦ tail (p η) W x) '' H) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨η, hη, rfl⟩
        exact power_upper_bound (hp η hη) (hn η hη) (reject_isTest _)
      exact le_csSup hb ⟨θ, hθ, rfl⟩
    exact (rejection_power_mono (hp θ hθ) (fun y hy ↦ hmin y hy)).trans (hle.trans hx)
  · have hzero : power (p θ) (reject R) = 0 := by
      classical
      apply sum_eq_zero
      intro x _
      simp [reject, show x ∉ R from fun hx ↦ hR ⟨x, hx⟩]
    exact hzero.le.trans hα

end Finite

end CasellaBerger.Chapter08
