import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Data.Rat.Lemmas
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.ByContra

/-!
# Chapter 7. Three Hard Theorems
Michael Spivak, Calculus, pp. 120–130.
The real-number completeness results used by the three main theorems are
already established in Mathlib; the book defers their proofs to Chapter 8.
Intervals stated to have extrema are nonempty. Polynomial degrees are actual
degrees, and the even-degree range theorem assumes positive degree.
-/
namespace Spivak.Calculus.Chapter07
open Set Filter Topology Polynomial
noncomputable section
open Classical
open scoped BigOperators

def UpperBounded (f : ℝ → ℝ) (D : Set ℝ) : Prop := ∃ M, ∀ x ∈ D, f x≤M
def LowerBounded (f : ℝ → ℝ) (D : Set ℝ) : Prop := ∃ M, ∀ x ∈ D, M≤f x
def AttainsMax (f : ℝ → ℝ) (D : Set ℝ) : Prop := ∃ y ∈ D, ∀ x ∈ D, f x≤f y
def AttainsMin (f : ℝ → ℝ) (D : Set ℝ) : Prop := ∃ y ∈ D, ∀ x ∈ D, f y≤f x

-- Theorems 1–7.
theorem theorem4 {f : ℝ → ℝ} {a b c : ℝ} (hab : a≤b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a≤c) (hb : c≤f b) :
    ∃ x ∈ Icc a b, f x=c :=
  intermediate_value_Icc hab hf ⟨ha,hb⟩

theorem theorem1 {f : ℝ → ℝ} {a b : ℝ} (hab : a≤b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a<0) (hb : 0<f b) :
    ∃ x ∈ Icc a b, f x=0 := theorem4 hab hf ha.le hb.le

theorem theorem2 {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    UpperBounded f (Icc a b) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hf
  exact ⟨M,fun x hx => hM (mem_image_of_mem f hx)⟩

theorem theorem3 {f : ℝ → ℝ} {a b : ℝ} (hab : a≤b)
    (hf : ContinuousOn f (Icc a b)) : AttainsMax f (Icc a b) := by
  obtain ⟨y,hy,H⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf
  exact ⟨y,hy,fun x hx => H hx⟩

theorem theorem5 {f : ℝ → ℝ} {a b c : ℝ} (hab : a≤b)
    (hf : ContinuousOn f (Icc a b)) (ha : c≤f a) (hb : f b≤c) :
    ∃ x ∈ Icc a b, f x=c := by
  obtain ⟨x,hx,he⟩ := theorem4 hab hf.neg (c:= -c) (by linarith) (by linarith)
  exact ⟨x,hx,by linarith⟩

theorem theorem6 {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    LowerBounded f (Icc a b) := by
  obtain ⟨M,H⟩ := theorem2 hf.neg
  exact ⟨-M,fun x hx => by have h := H x hx; dsimp at h; linarith⟩

theorem bounded_abs {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ M, ∀ x ∈ Icc a b, |f x| ≤ M := by
  obtain ⟨M,H⟩ := theorem2 hf.abs
  exact ⟨M,H⟩

theorem theorem7 {f : ℝ → ℝ} {a b : ℝ} (hab : a≤b)
    (hf : ContinuousOn f (Icc a b)) : AttainsMin f (Icc a b) := by
  obtain ⟨y,hy,H⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hf
  exact ⟨y,hy,fun x hx => H hx⟩

theorem intermediate_value {f : ℝ → ℝ} {a b u v c : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hu : u∈Icc a b) (hv : v∈Icc a b)
    (h₁ : f u≤c) (h₂ : c≤f v) : ∃ x∈Icc a b, f x=c := by
  rcases le_total u v with h|h
  · have hs : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
    obtain ⟨x,hx,he⟩ := theorem4 h (hf.mono hs) h₁ h₂
    exact ⟨x,hs hx,he⟩
  · have hs : Icc v u ⊆ Icc a b := Icc_subset_Icc hv.1 hu.2
    obtain ⟨x,hx,he⟩ := theorem5 h (hf.mono hs) h₂ h₁
    exact ⟨x,hs hx,he⟩

-- Counterexamples demonstrating the importance of compact intervals.
def jump (x : ℝ) : ℝ := if x<Real.sqrt 2 then -1 else 1
theorem jump_no_root (x : ℝ) : jump x≠0 := by unfold jump; split <;> norm_num

theorem jump_endpoints : jump 0<0 ∧ 0<jump 2 := by
  have hs : 0<Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 ^ 2=(2:ℝ) := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt 2<2 := by
    by_contra! h
    nlinarith [mul_nonneg (show 0≤Real.sqrt 2-2 by linarith) (show 0≤Real.sqrt 2+2 by positivity)]
  simp [jump,hs,not_lt.mpr hlt.le]

theorem inverse_unbounded_open : ¬UpperBounded (fun x => 1/x) (Ioo 0 1) := by
  rintro ⟨M,H⟩
  let x := 1/(|M|+2)
  have hp : 0<x := by dsimp [x]; positivity
  have hlt : x<1 := by dsimp [x]; apply (div_lt_iff₀ (by positivity)).2; nlinarith [abs_nonneg M]
  have hh := H x ⟨hp,hlt⟩
  dsimp [x] at hh
  simp only [one_div,inv_inv] at hh
  linarith [le_abs_self M]

theorem inverse_unbounded_closed : ¬UpperBounded (fun x => 1/x) (Icc 0 1) := by
  rintro ⟨M,H⟩
  exact inverse_unbounded_open ⟨M,fun x hx => H x ⟨hx.1.le,hx.2.le⟩⟩

def droppedSquare (x : ℝ) := if x<1 then x^2 else 0
theorem droppedSquare_bounded : UpperBounded droppedSquare (Icc 0 1) := by
  refine ⟨1,fun x hx => ?_⟩
  unfold droppedSquare
  split
  · nlinarith [hx.1,hx.2,mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  · norm_num
theorem droppedSquare_no_max : ¬AttainsMax droppedSquare (Icc 0 1) := by
  rintro ⟨y,hy,H⟩
  by_cases h : y<1
  · let x := (y+1)/2
    have hx : x∈Icc (0:ℝ) 1 := ⟨by dsimp [x]; linarith [hy.1],by dsimp [x]; linarith⟩
    have hxy : y<x := by dsimp [x]; linarith
    have hxl : x<1 := by dsimp [x]; linarith
    have hh := H x hx
    simp [droppedSquare,h,hxl] at hh
    nlinarith [mul_pos (sub_pos.mpr hxy) (show 0<x+y by linarith [hy.1])]
  · have hh := H (1/2) (by norm_num : (1/2:ℝ)∈Icc 0 1)
    norm_num [droppedSquare,h] at hh

-- Theorem 8 and the nth-root generalization.
theorem theorem8 (α : ℝ) (hα : 0<α) : ∃ x : ℝ, 0<x ∧ x^2=α := by
  exact ⟨Real.sqrt α,Real.sqrt_pos.mpr hα,Real.sq_sqrt hα.le⟩

theorem positive_nth_root (α : ℝ) (n : ℕ) (hα : 0<α) (hn : 0<n) :
    ∃ x : ℝ, 0<x ∧ x^n=α := by
  let b := max 1 α+1
  have hb : 1<b := by dsimp [b]; linarith [le_max_left (1:ℝ) α]
  have hba : α<b := by dsimp [b]; linarith [le_max_right (1:ℝ) α]
  have hpow : b≤b^n := by
    calc
      b=b^1 := by simp
      _≤b^n := pow_le_pow_right₀ hb.le hn
  have hc : ContinuousOn (fun x : ℝ => x^n) (Icc 0 b) := by fun_prop
  obtain ⟨x,hx,he⟩ := theorem4 (by linarith : 0≤b) hc (c:=α)
    (by simpa [zero_pow hn.ne'] using hα.le) (le_trans hba.le hpow)
  refine ⟨x,lt_of_le_of_ne hx.1 ?_,he⟩
  intro hz
  subst x
  simp [zero_pow hn.ne'] at he
  linarith

theorem odd_nth_root (α : ℝ) (n : ℕ) (hn : Odd n) : ∃ x : ℝ, x^n=α := by
  have hn' : 0<n := (by obtain ⟨k,hk⟩ := hn; omega : 0<n)
  rcases lt_trichotomy α 0 with h|rfl|h
  · obtain ⟨x,_,hx⟩ := positive_nth_root (-α) n (by linarith) hn'
    refine ⟨-x,?_⟩
    rw [hn.neg_pow,hx]; ring
  · exact ⟨0,zero_pow hn'.ne'⟩
  · obtain ⟨x,_,hx⟩ := positive_nth_root α n h hn'
    exact ⟨x,hx⟩

-- General compact-interval truncation arguments for global extrema.
theorem global_min_of_tails (f : ℝ → ℝ) (hf : Continuous f)
    (h₁ : Tendsto f atTop atTop) (h₂ : Tendsto f atBot atTop) :
    ∃ y, ∀ x, f y≤f x := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (h₁.eventually_ge_atTop (f 0))
  obtain ⟨a,ha⟩ := eventually_atBot.mp (h₂.eventually_ge_atTop (f 0))
  let A := min a 0
  let B := max b 0
  have hA : A≤0 := min_le_right .. 
  have hB : 0≤B := le_max_right ..
  obtain ⟨y,hy,H⟩ := theorem7 (le_trans hA hB) (f:=f) hf.continuousOn
  refine ⟨y,fun x => ?_⟩
  have h0 := H 0 ⟨hA,hB⟩
  by_cases hx : x∈Icc A B
  · exact H x hx
  · by_cases hxa : x<A
    · exact le_trans h0 (ha x (le_trans hxa.le (min_le_left ..)))
    · have hxb : B<x := by
        by_contra! h
        exact hx ⟨le_of_not_gt hxa,h⟩
      exact le_trans h0 (hb x (le_trans (le_max_left ..) hxb.le))

theorem global_max_of_zero_tails (f : ℝ → ℝ) (hf : Continuous f) (hpos : 0<f 0)
    (h₁ : Tendsto f atTop (𝓝 0)) (h₂ : Tendsto f atBot (𝓝 0)) :
    ∃ y, ∀ x, f x≤f y := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (h₁.eventually_lt_const hpos)
  obtain ⟨a,ha⟩ := eventually_atBot.mp (h₂.eventually_lt_const hpos)
  let A := min a 0
  let B := max b 0
  have hA : A≤0 := min_le_right ..
  have hB : 0≤B := le_max_right ..
  obtain ⟨y,hy,H⟩ := theorem3 (le_trans hA hB) (f:=f) hf.continuousOn
  refine ⟨y,fun x => ?_⟩
  have h0 := H 0 ⟨hA,hB⟩
  by_cases hx : x∈Icc A B
  · exact H x hx
  · by_cases hxa : x<A
    · exact le_trans (ha x (le_trans hxa.le (min_le_left ..))).le h0
    · have hxb : B<x := by by_contra! hh; exact hx ⟨le_of_not_gt hxa,hh⟩
      exact le_trans (hb x (le_trans (le_max_left ..) hxb.le)).le h0

-- Theorems 9–11, using polynomial leading-term behavior.
theorem monic_top (p : Polynomial ℝ) (hm : p.Monic) (hd : 0<p.natDegree) :
    Tendsto p.eval atTop atTop :=
  p.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp hd) (by rw [hm]; norm_num)

theorem monic_bot_odd (p : Polynomial ℝ) (hm : p.Monic) (ho : Odd p.natDegree) :
    Tendsto p.eval atBot atBot := by
  let q := p.comp (-X)
  have hd : 0<q.degree := by
    dsimp [q]
    rw [degree_comp_neg_X]
    exact natDegree_pos_iff_degree_pos.mp ((by obtain ⟨k,hk⟩ := ho; omega : 0<p.natDegree))
  have hl : q.leadingCoeff≤0 := by
    dsimp [q]
    rw [comp_neg_X_leadingCoeff_eq,hm,ho.neg_one_pow]
    norm_num
  have H := (q.tendsto_atBot_of_leadingCoeff_nonpos hd hl).comp tendsto_neg_atBot_atTop
  simpa [q,Function.comp_def] using H

theorem monic_bot_even (p : Polynomial ℝ) (hm : p.Monic) (he : Even p.natDegree)
    (hd : 0<p.natDegree) : Tendsto p.eval atBot atTop := by
  let q := p.comp (-X)
  have hdeg : 0<q.degree := by dsimp [q]; rw [degree_comp_neg_X]; exact natDegree_pos_iff_degree_pos.mp hd
  have hl : 0≤q.leadingCoeff := by
    dsimp [q]; rw [comp_neg_X_leadingCoeff_eq,hm,he.neg_one_pow]; norm_num
  have H := (q.tendsto_atTop_of_leadingCoeff_nonneg hdeg hl).comp tendsto_neg_atBot_atTop
  simpa [q,Function.comp_def] using H

theorem theorem9 (p : Polynomial ℝ) (hm : p.Monic) (ho : Odd p.natDegree) :
    ∃ x : ℝ, p.eval x=0 := by
  obtain ⟨u,hu⟩ := eventually_atBot.mp ((monic_bot_odd p hm ho).eventually_lt_atBot 0)
  obtain ⟨v,hv⟩ := eventually_atTop.mp ((monic_top p hm ((by obtain ⟨k,hk⟩ := ho; omega : 0<p.natDegree))).eventually_gt_atTop 0)
  let a := min u v
  let b := max u v
  have hab : a≤b := le_trans (min_le_left ..) (le_max_left ..)
  obtain ⟨x,_,hx⟩ := theorem1 hab p.continuous.continuousOn (hu a (min_le_left ..)) (hv b (le_max_right ..))
  exact ⟨x,hx⟩

theorem theorem10 (p : Polynomial ℝ) (hm : p.Monic) (he : Even p.natDegree)
    (hd : 0<p.natDegree) : ∃ y : ℝ, ∀ x, p.eval y≤p.eval x :=
  global_min_of_tails p.eval p.continuous (monic_top p hm hd) (monic_bot_even p hm he hd)

theorem theorem11 (p : Polynomial ℝ) (hm : p.Monic) (he : Even p.natDegree)
    (hd : 0<p.natDegree) : ∃ m : ℝ, ∀ c, (∃ x, p.eval x=c) ↔ m≤c := by
  obtain ⟨y,hy⟩ := theorem10 p hm he hd
  refine ⟨p.eval y,fun c => ?_⟩
  constructor
  · rintro ⟨x,rfl⟩; exact hy x
  · intro hc
    obtain ⟨b,hb⟩ := eventually_atTop.mp ((monic_top p hm hd).eventually_ge_atTop c)
    let B := max b y
    obtain ⟨x,_,hx⟩ := theorem4 (le_max_right b y) p.continuous.continuousOn hc (hb B (le_max_left ..))
    exact ⟨x,hx⟩


-- The completeness-dependent first-zero construction discussed at the
-- end of the chapter: the zero set is compact and has a least element.
theorem first_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a≤b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a<0) (hb : 0<f b) :
    ∃ z∈Icc a b, f z=0 ∧ ∀ x∈Icc a b, f x=0 → z≤x := by
  let S : Set ℝ := {x∈Icc a b | f x=0}
  have hsclosed : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x:=(0:ℝ)))
  have hs : IsCompact S := isCompact_Icc.of_isClosed_subset hsclosed (fun x hx => hx.1)
  have hne : S.Nonempty := by
    obtain ⟨x,hx,h⟩ := theorem1 hab hf ha hb
    exact ⟨x,hx,h⟩
  obtain ⟨z,hz,H⟩ := hs.exists_isMinOn hne continuousOn_id
  exact ⟨z,hz.1,hz.2,fun x hx he => H ⟨hx,he⟩⟩

theorem theorem8_via_IVT (α : ℝ) (hα : 0<α) : ∃ x : ℝ, 0<x ∧ x^2=α :=
  positive_nth_root α 2 hα (by norm_num)

theorem inverse_continuous_open : ContinuousOn (fun x : ℝ => 1/x) (Ioo 0 1) := by
  apply continuousOn_const.div continuousOn_id
  intro x hx
  exact (show 0<x from hx.1).ne'


namespace Exercises

-- 1. Boundedness and attainment.
theorem ex1_i : UpperBounded (fun x => x^2) (Ioo (-1) 1) ∧
    LowerBounded (fun x => x^2) (Ioo (-1) 1) ∧
    ¬AttainsMax (fun x => x^2) (Ioo (-1) 1) ∧
    AttainsMin (fun x => x^2) (Ioo (-1) 1) := by
  refine ⟨⟨1,?_⟩,⟨0,fun x _ => sq_nonneg x⟩,?_,⟨0,by norm_num,fun x _ => by simpa using sq_nonneg x⟩⟩
  · intro x hx
    nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0<x+1 by linarith [hx.1])]
  · rintro ⟨y,hy,H⟩
    let x := (|y|+1)/2
    have hya : |y| < 1 := abs_lt.mpr hy
    have hxy : |y| < x := by dsimp [x]; linarith
    have hx : x∈Ioo (-1:ℝ) 1 := ⟨by dsimp [x]; linarith [abs_nonneg y],by dsimp [x]; linarith⟩
    have hh := H x hx
    nlinarith [sq_abs y,mul_pos (sub_pos.mpr hxy) (show 0<x+|y| by linarith [abs_nonneg y])]

theorem ex1_ii : UpperBounded (fun x => x^3) (Ioo (-1) 1) ∧
    LowerBounded (fun x => x^3) (Ioo (-1) 1) ∧
    ¬AttainsMax (fun x => x^3) (Ioo (-1) 1) ∧
    ¬AttainsMin (fun x => x^3) (Ioo (-1) 1) := by
  have H : StrictMono (fun x : ℝ => x^3) := by
    exact Odd.strictMono_pow (by decide : Odd (3:ℕ))
  refine ⟨⟨1,fun x hx => by have hh := H hx.2; norm_num at hh; exact hh.le⟩,
    ⟨-1,fun x hx => by have hh := H hx.1; norm_num at hh; exact hh.le⟩,?_,?_⟩
  · rintro ⟨y,hy,K⟩
    let x := (y+1)/2
    have hx : x∈Ioo (-1:ℝ) 1 := ⟨by dsimp [x]; linarith [hy.1],by dsimp [x]; linarith [hy.2]⟩
    have hxy : y<x := by dsimp [x]; linarith [hy.2]
    exact (not_lt_of_ge (K x hx)) (H hxy)
  · rintro ⟨y,hy,K⟩
    let x := (y-1)/2
    have hx : x∈Ioo (-1:ℝ) 1 := ⟨by dsimp [x]; linarith [hy.1],by dsimp [x]; linarith [hy.2]⟩
    have hxy : x<y := by dsimp [x]; linarith [hy.1]
    exact (not_lt_of_ge (K x hx)) (H hxy)

theorem ex1_iv : ¬UpperBounded (fun x => x^2) (Ici 0) ∧
    LowerBounded (fun x => x^2) (Ici 0) ∧
    ¬AttainsMax (fun x => x^2) (Ici 0) ∧ AttainsMin (fun x => x^2) (Ici 0) := by
  have H : ¬UpperBounded (fun x => x^2) (Ici 0) := by
    rintro ⟨M,K⟩
    have hh := K (|M|+1) (by simp only [mem_Ici]; positivity)
    nlinarith [le_abs_self M,abs_nonneg M,sq_nonneg |M|]
  exact ⟨H,⟨0,fun x _ => sq_nonneg x⟩,
    fun ⟨y,_,hy⟩ => H ⟨y^2,hy⟩,⟨0,by simp,fun x _ => by simpa using sq_nonneg x⟩⟩

theorem ex1_iii : ¬UpperBounded (fun x => x^2) univ ∧
    LowerBounded (fun x => x^2) univ ∧
    ¬AttainsMax (fun x => x^2) univ ∧ AttainsMin (fun x => x^2) univ := by
  have H : ¬UpperBounded (fun x => x^2) univ := fun ⟨M,hM⟩ => ex1_iv.1 ⟨M,fun x _ => hM x (mem_univ _)⟩
  exact ⟨H,⟨0,fun x _ => sq_nonneg x⟩,fun ⟨y,_,hy⟩ => H ⟨y^2,hy⟩,
    ⟨0,mem_univ _,fun x _ => by simpa using sq_nonneg x⟩⟩

-- Piecewise examples (v) and (vi). Empty intervals are represented explicitly.
def ex1v (a x : ℝ) := if x≤a then x^2 else a+2
def ex1vi (a x : ℝ) := if x<a then x^2 else a+2

theorem ex1v_bounded (a : ℝ) : UpperBounded (ex1v a) (Ioo (-a-1) (a+1)) ∧
    LowerBounded (ex1v a) (Ioo (-a-1) (a+1)) := by
  constructor
  · refine ⟨max ((|a|+1)^2) (a+2),fun x hx => ?_⟩
    unfold ex1v
    split
    · have hb : |x| ≤ |a|+1 := abs_le.mpr ⟨by linarith [hx.1,le_abs_self a],by linarith [hx.2,le_abs_self a]⟩
      have hh := mul_nonneg (sub_nonneg.mpr hb) (show 0≤|a|+1+|x| by positivity)
      exact le_trans (by nlinarith [sq_abs x]) (le_max_left ..)
    · exact le_max_right ..
  · refine ⟨min 0 (a+2),fun x hx => ?_⟩
    unfold ex1v
    split
    · exact le_trans (min_le_left ..) (sq_nonneg x)
    · exact min_le_right ..

theorem ex1vi_bounded (a : ℝ) : UpperBounded (ex1vi a) (Icc (-a-1) (a+1)) ∧
    LowerBounded (ex1vi a) (Icc (-a-1) (a+1)) := by
  constructor
  · refine ⟨max ((|a|+1)^2) (a+2),fun x hx => ?_⟩
    unfold ex1vi
    split
    · have hb : |x| ≤ |a|+1 := abs_le.mpr ⟨by linarith [hx.1,le_abs_self a],by linarith [hx.2,le_abs_self a]⟩
      have hh := mul_nonneg (sub_nonneg.mpr hb) (show 0≤|a|+1+|x| by positivity)
      exact le_trans (by nlinarith [sq_abs x]) (le_max_left ..)
    · exact le_max_right ..
  · refine ⟨min 0 (a+2),fun x hx => ?_⟩
    unfold ex1vi
    split
    · exact le_trans (min_le_left ..) (sq_nonneg x)
    · exact min_le_right ..

def thomae (x : ℝ) := if h : ∃ q : ℚ, (q:ℝ)=x then 1/((Classical.choose h).den:ℝ) else 0
theorem thomae_rat (q : ℚ) : thomae q=1/(q.den:ℝ) := by
  unfold thomae
  rw [dif_pos (show ∃ r : ℚ, (r:ℝ)=(q:ℝ) from ⟨q,rfl⟩)]
  have h := Classical.choose_spec (show ∃ r : ℚ, (r:ℝ)=(q:ℝ) from ⟨q,rfl⟩)
  have he : Classical.choose (show ∃ r : ℚ, (r:ℝ)=(q:ℝ) from ⟨q,rfl⟩)=q := by exact_mod_cast h
  rw [he]
theorem thomae_bounds (x : ℝ) : 0≤thomae x ∧ thomae x≤1 := by
  unfold thomae
  split
  · constructor
    · positivity
    · apply (div_le_iff₀ (by positivity)).2
      have h : 1≤(Classical.choose ‹∃ q : ℚ, (q:ℝ)=x›).den := Nat.one_le_iff_ne_zero.mpr (Classical.choose ‹∃ q : ℚ, (q:ℝ)=x›).den_nz
      rw [one_mul]
      exact_mod_cast h
  · norm_num
theorem thomae_irrational (x : ℝ) (hx : Irrational x) : thomae x=0 := by
  unfold thomae
  apply dif_neg
  exact fun h => hx h

theorem ex1_vii : AttainsMax thomae (Icc 0 1) ∧ AttainsMin thomae (Icc 0 1) := by
  have h0 : thomae 0=1 := by have h := thomae_rat (0:ℚ); norm_num at h; exact h
  obtain ⟨x,hx,hx0,hx1⟩ := exists_irrational_btwn (show (0:ℝ)<1 by norm_num)
  refine ⟨⟨0,by norm_num,fun y _ => by rw [h0]; exact (thomae_bounds y).2⟩,
    ⟨x,⟨hx0.le,hx1.le⟩,fun y _ => by rw [thomae_irrational x hx]; exact (thomae_bounds y).1⟩⟩

def ex1viii (x : ℝ) := if Irrational x then 1 else thomae x
def ex1ix (x : ℝ) := if Irrational x then 1 else -thomae x

theorem ex1_viii_no_min : ¬AttainsMin ex1viii (Icc 0 1) := by
  rintro ⟨y,hy,H⟩
  have hp : 0<ex1viii y := by
    unfold ex1viii thomae
    split
    · norm_num
    · split
      · positivity
      · rename_i hirr hrat
        exact False.elim (hirr hrat)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ex1viii y + 1)
  have hn' : 1<n := by
    have hh : 0<1/ex1viii y := by positivity
    exact_mod_cast (show (1:ℝ)<n by linarith)
  let q : ℚ := 1/n
  have hqd : q.den=n := by
    dsimp [q]
    rw [one_div]
    exact Rat.inv_natCast_den_of_pos (by omega)
  have hqpos : 0<(q:ℝ) := by dsimp [q]; push_cast; positivity
  have hqle : (q:ℝ)≤1 := by
    dsimp [q]; push_cast
    apply (div_le_iff₀ (by positivity)).2
    rw [one_mul]
    exact_mod_cast (Nat.one_le_of_lt hn')
  have hh := H q ⟨hqpos.le,hqle⟩
  have hirr : ¬Irrational (q:ℝ) := fun h => h ⟨q,rfl⟩
  have hqv : ex1viii q=1/(n:ℝ) := by rw [ex1viii,if_neg hirr,thomae_rat,hqd]
  rw [hqv] at hh
  have hnd : 0<(n:ℝ) := by positivity
  have h₁ := (le_div_iff₀ hnd).mp hh
  have h₂ := (div_lt_iff₀ hp).mp (show 1/ex1viii y<(n:ℝ) by linarith)
  nlinarith

-- 2. Integer bracketing for four polynomial roots.
theorem ex2_i : ∃ x∈Icc (-2:ℝ) (-1), x^3-x+3=0 := by
  exact theorem1 (by norm_num) (f:=fun x => x^3-x+3) (by fun_prop) (by norm_num) (by norm_num)
theorem ex2_ii : ∃ x∈Icc (-5:ℝ) (-4), x^5+5*x^4+2*x+1=0 := by
  exact theorem1 (by norm_num) (f:=fun x => x^5+5*x^4+2*x+1) (by fun_prop) (by norm_num) (by norm_num)
theorem ex2_iii : ∃ x∈Icc (-1:ℝ) 0, x^5+x+1=0 := by
  exact theorem1 (by norm_num) (f:=fun x => x^5+x+1) (by fun_prop) (by norm_num) (by norm_num)
theorem ex2_iv : ∃ x∈Icc (0:ℝ) 1, 4*x^2-4*x+1=0 := ⟨1/2,by norm_num,by norm_num⟩

-- 3. Existence of roots for transcendental equations.
theorem ex3_i : ∃ x : ℝ, x^179+163/(1+x^2+Real.sin x^2)=119 := by
  let f : ℝ → ℝ := fun x => x^179+163/(1+x^2+Real.sin x^2)
  have hc : Continuous f := by
    unfold f
    apply Continuous.add (by fun_prop)
    apply continuous_const.div (by fun_prop)
    intro x; positivity
  have h0 : 119≤f 0 := by norm_num [f]
  have h1 : f 1≤119 := by
    dsimp [f]
    have hh : 163/(1+(1:ℝ)^2+Real.sin 1^2)≤163/2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      nlinarith [sq_nonneg (Real.sin 1)]
    norm_num at hh ⊢
    linarith
  obtain ⟨x,_,hx⟩ := theorem5 (by norm_num : (0:ℝ)≤1) hc.continuousOn h0 h1
  exact ⟨x,hx⟩
theorem ex3_ii : ∃ x : ℝ, Real.sin x=x-1 := by
  let f : ℝ → ℝ := fun x => x-1-Real.sin x
  have hc : Continuous f := by unfold f; fun_prop
  have h0 : f 0≤0 := by norm_num [f]
  have h2 : 0≤f 2 := by dsimp [f]; linarith [Real.sin_le_one 2]
  obtain ⟨x,_,hx⟩ := theorem4 (by norm_num : (0:ℝ)≤2) hc.continuousOn h0 h2
  exact ⟨x,by dsimp [f] at hx; linarith⟩

-- 5. Connectedness plus density of the irrational numbers.
theorem ex5 {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hr : ∀ x∈Icc a b, ∃ q : ℚ, (q:ℝ)=f x) :
    ∀ u∈Icc a b, ∀ v∈Icc a b, f u=f v := by
  intro u hu v hv
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · obtain ⟨c,hc,hcu,hcv⟩ := exists_irrational_btwn h
    obtain ⟨x,hx,he⟩ := intermediate_value hf hu hv hcu.le hcv.le
    obtain ⟨q,hq⟩ := hr x hx
    exact hc ⟨q,hq.trans he⟩
  · obtain ⟨c,hc,hcv,hcu⟩ := exists_irrational_btwn h
    obtain ⟨x,hx,he⟩ := intermediate_value hf hv hu hcv.le hcu.le
    obtain ⟨q,hq⟩ := hr x hx
    exact hc ⟨q,hq.trans he⟩

-- 6. A continuous graph contained in the unit circle has one sign.
theorem ex6 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (h : ∀ x∈Icc (-1) 1, x^2+f x^2=1) :
    (∀ x∈Icc (-1) 1, f x=Real.sqrt (1-x^2)) ∨
    (∀ x∈Icc (-1) 1, f x= -Real.sqrt (1-x^2)) := by
  have h0 := h 0 (by norm_num)
  have hn : f 0≠0 := by intro hh; rw [hh] at h0; norm_num at h0
  have hsign : ∀ x∈Ioo (-1) 1, f x≠0 := by
    intro x hx hz
    have hh := h x ⟨hx.1.le,hx.2.le⟩
    rw [hz] at hh
    nlinarith [mul_pos (show 0<x+1 by linarith [hx.1]) (sub_pos.mpr hx.2)]
  have hmag : ∀ x∈Icc (-1) 1, |f x|=Real.sqrt (1-x^2) := by
    intro x hx
    rw [←Real.sqrt_sq_eq_abs]
    congr 1
    linarith [h x hx]
  rcases lt_or_gt_of_ne hn with hn|hn
  · right
    intro x hx
    have hneg : f x≤0 := by
      by_contra! hp
      obtain ⟨z,hz,he⟩ := intermediate_value hf (by norm_num : (0:ℝ)∈Icc (-1) 1) hx hn.le hp.le
      -- use an interval with strict interior endpoints by excluding the endpoints if f x is positive
      have hx' : x∈Ioo (-1:ℝ) 1 := by
        constructor
        · by_contra! hh
          have heq : x= -1 := le_antisymm hh hx.1
          rw [heq] at hp
          have H := h (-1) (by norm_num)
          nlinarith
        · by_contra! hh
          have heq : x=1 := le_antisymm hx.2 hh
          rw [heq] at hp
          have H := h 1 (by norm_num)
          nlinarith
      have hsub : Icc (min 0 x) (max 0 x) ⊆ Ioo (-1:ℝ) 1 := by
        intro t ht
        exact ⟨lt_of_lt_of_le (lt_min (by norm_num) hx'.1) ht.1,
          lt_of_le_of_lt ht.2 (max_lt (by norm_num) hx'.2)⟩
      have hs : Icc (min 0 x) (max 0 x) ⊆ Icc (-1:ℝ) 1 := fun t ht => ⟨(hsub ht).1.le,(hsub ht).2.le⟩
      obtain ⟨w,hw,hw0⟩ := intermediate_value (hf.mono hs)
        (show (0:ℝ)∈Icc (min 0 x) (max 0 x) from ⟨min_le_left ..,le_max_left ..⟩)
        (show x∈Icc (min 0 x) (max 0 x) from ⟨min_le_right ..,le_max_right ..⟩) hn.le hp.le
      exact hsign w (hsub hw) hw0
    have hh := hmag x hx
    rw [abs_of_nonpos hneg] at hh
    linarith
  · left
    intro x hx
    have hpos : 0≤f x := by
      by_contra! hneg
      have hx' : x∈Ioo (-1:ℝ) 1 := by
        constructor
        · by_contra! hh
          have heq : x= -1 := le_antisymm hh hx.1
          rw [heq] at hneg
          have H := h (-1) (by norm_num)
          nlinarith
        · by_contra! hh
          have heq : x=1 := le_antisymm hx.2 hh
          rw [heq] at hneg
          have H := h 1 (by norm_num)
          nlinarith
      have hsub : Icc (min 0 x) (max 0 x) ⊆ Ioo (-1:ℝ) 1 := by
        intro t ht
        exact ⟨lt_of_lt_of_le (lt_min (by norm_num) hx'.1) ht.1,
          lt_of_le_of_lt ht.2 (max_lt (by norm_num) hx'.2)⟩
      have hs : Icc (min 0 x) (max 0 x) ⊆ Icc (-1:ℝ) 1 := fun t ht => ⟨(hsub ht).1.le,(hsub ht).2.le⟩
      obtain ⟨w,hw,hw0⟩ := intermediate_value (hf.mono hs)
        (show x∈Icc (min 0 x) (max 0 x) from ⟨min_le_right ..,le_max_right ..⟩)
        (show (0:ℝ)∈Icc (min 0 x) (max 0 x) from ⟨min_le_left ..,le_max_left ..⟩) hneg.le hn.le
      exact hsign w (hsub hw) hw0
    simpa [abs_of_nonneg hpos] using hmag x hx

-- 8. A continuous nonvanishing quotient cannot change sign.
theorem ex8 {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x, f x^2=g x^2) (hn : ∀ x, f x≠0) :
    (∀ x, f x=g x) ∨ (∀ x, f x= -g x) := by
  let q : ℝ → ℝ := fun x => g x/f x
  have hc : Continuous q := hg.div hf hn
  have hq : ∀ x, q x=1 ∨ q x= -1 := by
    intro x
    have hz : (g x-f x)*(g x+f x)=0 := by nlinarith [he x]
    rcases mul_eq_zero.mp hz with h|h
    · left; dsimp [q]; rw [show g x=f x by linarith,div_self (hn x)]
    · right; dsimp [q]; rw [show g x= -f x by linarith,neg_div,div_self (hn x)]
  have hconst : ∀ x, q x=q 0 := by
    intro x
    rcases hq x with hx|hx <;> rcases hq 0 with h0|h0
    · rw [hx,h0]
    · exfalso
      obtain ⟨z,hz⟩ := intermediate_value_univ 0 x hc (show (0:ℝ)∈Icc (q 0) (q x) from ⟨by linarith,by linarith⟩)
      rcases hq z with h|h <;> linarith
    · exfalso
      obtain ⟨z,hz⟩ := intermediate_value_univ x 0 hc (show (0:ℝ)∈Icc (q x) (q 0) from ⟨by linarith,by linarith⟩)
      rcases hq z with h|h <;> linarith
    · rw [hx,h0]
  rcases hq 0 with h|h
  · left; intro x
    have H := hconst x
    rw [h] at H
    have hh := (div_eq_iff (hn x)).mp H
    linarith
  · right; intro x
    have H := hconst x
    rw [h] at H
    have hh := (div_eq_iff (hn x)).mp H
    linarith

-- 9(c). The sign is that of x+y.
theorem ex9_c (x y : ℝ) (h : x≠0 ∨ y≠0) :
    (0<x^3+x^2*y+x*y^2+y^3 ↔ 0<x+y) ∧
    (x^3+x^2*y+x*y^2+y^3<0 ↔ x+y<0) := by
  have hp : 0<x^2+y^2 := by
    rcases h with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  rw [show x^3+x^2*y+x*y^2+y^3=(x+y)*(x^2+y^2) by ring]
  refine ⟨mul_pos_iff_of_pos_right hp,?_⟩
  constructor
  · intro h; by_contra! hn; linarith [mul_nonneg hn hp.le]
  · intro h; exact mul_neg_of_neg_of_pos h hp

-- 10–12. Crossing graphs and fixed points.
theorem ex10 {f g : ℝ → ℝ} {a b : ℝ} (hab : a≤b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (ha : f a≤g a) (hb : g b≤f b) :
    ∃ x∈Icc a b, f x=g x := by
  obtain ⟨x,hx,he⟩ := theorem4 hab (hf.sub hg) (c:=0) (by linarith) (by linarith)
  exact ⟨x,hx,by linarith⟩

theorem ex11 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h : MapsTo f (Icc 0 1) (Icc 0 1)) : ∃ x∈Icc (0:ℝ) 1, f x=x := by
  obtain ⟨x,hx,he⟩ := theorem4 (by norm_num : (0:ℝ)≤1) (continuousOn_id.sub hf) (c:=0)
    (by have hh := (h (by norm_num : (0:ℝ)∈Icc 0 1)).1; dsimp; linarith)
    (by have hh := (h (by norm_num : (1:ℝ)∈Icc 0 1)).2; dsimp; linarith)
  exact ⟨x,hx,by change x-f x=0 at he; linarith⟩

theorem ex12_b {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (h : MapsTo f (Icc 0 1) (Icc 0 1))
    (he : (g 0=0 ∧ g 1=1) ∨ (g 0=1 ∧ g 1=0)) :
    ∃ x∈Icc (0:ℝ) 1, f x=g x := by
  have h0 := h (by norm_num : (0:ℝ)∈Icc 0 1)
  have h1 := h (by norm_num : (1:ℝ)∈Icc 0 1)
  rcases he with ⟨ha,hb⟩|⟨ha,hb⟩
  · obtain ⟨x,hx,he⟩ := ex10 (by norm_num : (0:ℝ)≤1) hg hf (by rw [ha]; exact h0.1) (by rw [hb]; exact h1.2)
    exact ⟨x,hx,he.symm⟩
  · exact ex10 (by norm_num : (0:ℝ)≤1) hf hg (by rw [ha]; exact h0.2) (by rw [hb]; exact h1.1)

theorem ex12_a {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h : MapsTo f (Icc 0 1) (Icc 0 1)) :
    ∃ x∈Icc (0:ℝ) 1, f x=1-x :=
  ex12_b hf (by fun_prop) h (Or.inr ⟨by norm_num,by norm_num⟩)

-- 16–17. Global minima of polynomial magnitude and positive maxima.
theorem ex16 (p : Polynomial ℝ) : ∃ y : ℝ, ∀ x, |p.eval y| ≤ |p.eval x| := by
  by_cases h : 0<p.degree
  · exact global_min_of_tails _ p.continuous.abs (p.abs_tendsto_atTop h) (p.abs_tendsto_atBot h)
  · have he := eq_C_of_degree_le_zero (le_of_not_gt h)
    rw [he]
    exact ⟨0,fun x => by simp⟩

theorem ex17 {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ x, 0<f x)
    (h₁ : Tendsto f atTop (𝓝 0)) (h₂ : Tendsto f atBot (𝓝 0)) :
    ∃ y, ∀ x, f x≤f y := global_max_of_zero_tails f hf (hp 0) h₁ h₂


-- 7 and 9: on an interval, a continuous nonzero function has constant sign.
theorem same_sign_on_interval {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hn : ∀ x∈Icc a b, f x≠0)
    {u v : ℝ} (hu : u∈Icc a b) (hv : v∈Icc a b) (hp : 0<f u) : 0<f v := by
  by_contra! h
  obtain ⟨x,hx,hz⟩ := intermediate_value hf hv hu h hp.le
  exact hn x hx hz

theorem same_sign_right {f : ℝ → ℝ} {a u : ℝ} (hf : Continuous f)
    (hn : ∀ x≠a, f x≠0) (hu : a<u) (hp : 0<f u) :
    ∀ v>a, 0<f v := by
  intro v hv
  apply same_sign_on_interval (a:=min u v) (b:=max u v) hf.continuousOn
    (fun x hx => hn x (by have hh := lt_min hu hv; linarith [hx.1]))
    ⟨min_le_left ..,le_max_left ..⟩ ⟨min_le_right ..,le_max_right ..⟩ hp

theorem same_sign_left {f : ℝ → ℝ} {a u : ℝ} (hf : Continuous f)
    (hn : ∀ x≠a, f x≠0) (hu : u<a) (hp : 0<f u) :
    ∀ v<a, 0<f v := by
  intro v hv
  apply same_sign_on_interval (a:=min u v) (b:=max u v) hf.continuousOn
    (fun x hx => hn x (by have hh := max_lt hu hv; linarith [hx.2]))
    ⟨min_le_left ..,le_max_left ..⟩ ⟨min_le_right ..,le_max_right ..⟩ hp

theorem ex9_a {f : ℝ → ℝ} {a u v : ℝ} (hf : Continuous f) (hn : ∀ x≠a, f x≠0)
    (hu : a<u) (hv : v<a) (hp : 0<f u) (hq : 0<f v) :
    ∀ x≠a, 0<f x := by
  intro x hx
  rcases lt_or_gt_of_ne hx with hx|hx
  · exact same_sign_left hf hn hv hq x hx
  · exact same_sign_right hf hn hu hp x hx

theorem ex9_b {f : ℝ → ℝ} {a u v : ℝ} (hf : Continuous f) (hn : ∀ x≠a, f x≠0)
    (hu : a<u) (hv : v<a) (hp : 0<f u) (hq : f v<0) :
    (∀ x>a, 0<f x) ∧ (∀ x<a, f x<0) := by
  refine ⟨same_sign_right hf hn hu hp,?_⟩
  intro x hx
  have hh := same_sign_left (f:=fun x => -f x) hf.neg (fun x hx => neg_ne_zero.mpr (hn x hx))
    hv (by linarith) x hx
  linarith

theorem ex7 {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ x, f x^2=x^2) :
    f=id ∨ f=(fun x => -x) ∨ f=abs ∨ f=(fun x => -|x|) := by
  have hz : f 0=0 := by nlinarith [h 0]
  have hn : ∀ x≠0, f x≠0 := by
    intro x hx hf0
    have hh := h x
    rw [hf0] at hh
    exact hx (by nlinarith)
  have hm : ∀ x, |f x|=|x| := by
    intro x
    rw [←Real.sqrt_sq_eq_abs,←Real.sqrt_sq_eq_abs x,h x]
  have hcase : (∀ x>0, f x=x) ∨ (∀ x>0, f x= -x) := by
    rcases lt_or_gt_of_ne (hn 1 one_ne_zero) with hh|hh
    · right
      intro x hx
      have hp := same_sign_right (f:=fun x => -f x) hf.neg
        (fun x hx => neg_ne_zero.mpr (hn x hx)) (a:=0) (u:=1)
        one_pos (by linarith) x hx
      have he := hm x
      rw [abs_of_neg (by linarith : f x<0),abs_of_pos hx] at he
      linarith
    · left
      intro x hx
      have hp := same_sign_right hf hn (a:=0) (u:=1) one_pos hh x hx
      simpa [abs_of_pos hp,abs_of_pos hx] using hm x
  have hcase' : (∀ x<0, f x=x) ∨ (∀ x<0, f x= -x) := by
    rcases lt_or_gt_of_ne (hn (-1) (by norm_num)) with hh|hh
    · left
      intro x hx
      have hp := same_sign_left (f:=fun x => -f x) hf.neg
        (fun x hx => neg_ne_zero.mpr (hn x hx)) (a:=0) (u:= -1)
        (by norm_num) (by linarith) x hx
      have he := hm x
      rw [abs_of_neg (by linarith : f x<0),abs_of_neg hx] at he
      linarith
    · right
      intro x hx
      have hp := same_sign_left hf hn (a:=0) (u:= -1) (by norm_num) hh x hx
      simpa [abs_of_pos hp,abs_of_neg hx] using hm x
  rcases hcase with h₁|h₁ <;> rcases hcase' with h₂|h₂
  · left; funext x
    rcases lt_trichotomy x 0 with hx|rfl|hx
    · exact h₂ x hx
    · exact hz
    · exact h₁ x hx
  · right; right; left; funext x
    rcases lt_trichotomy x 0 with hx|rfl|hx
    · rw [abs_of_neg hx]; exact h₂ x hx
    · simpa using hz
    · rw [abs_of_pos hx]; exact h₁ x hx
  · right; right; right; funext x
    rcases lt_trichotomy x 0 with hx|rfl|hx
    · rw [abs_of_neg hx,neg_neg]; exact h₂ x hx
    · simpa using hz
    · rw [abs_of_pos hx]; exact h₁ x hx
  · right; left; funext x
    rcases lt_trichotomy x 0 with hx|rfl|hx
    · exact h₂ x hx
    · simpa using hz
    · exact h₁ x hx

-- 14. Supremum norm on the unit interval.
def supNorm (f : ℝ → ℝ) : ℝ := sSup ((fun x => |f x|) '' Icc 0 1)

theorem supNorm_bound {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {x : ℝ}
    (hx : x∈Icc (0:ℝ) 1) : |f x| ≤ supNorm f :=
  le_csSup (isCompact_Icc.bddAbove_image hf.abs) (mem_image_of_mem _ hx)

theorem supNorm_attained {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    ∃ x∈Icc (0:ℝ) 1, supNorm f=|f x| := by
  obtain ⟨x,hx,H⟩ := theorem3 (by norm_num : (0:ℝ)≤1) hf.abs
  refine ⟨x,hx,le_antisymm ?_ (supNorm_bound hf hx)⟩
  unfold supNorm
  apply csSup_le ⟨|f x|,mem_image_of_mem (fun y => |f y|) hx⟩
  rintro _ ⟨y,hy,rfl⟩
  exact H y hy

theorem ex14_a {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (c : ℝ) :
    supNorm (fun x => c*f x)=|c| *supNorm f := by
  have hg : ContinuousOn (fun x => c*f x) (Icc 0 1) := continuousOn_const.mul hf
  obtain ⟨x,hx,he⟩ := supNorm_attained hg
  obtain ⟨y,hy,he'⟩ := supNorm_attained hf
  apply le_antisymm
  · rw [he,abs_mul]
    exact mul_le_mul_of_nonneg_left (supNorm_bound hf hx) (abs_nonneg c)
  · rw [he',←abs_mul]
    exact supNorm_bound hg hy

theorem ex14_b {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    supNorm (fun x => f x+g x)≤supNorm f+supNorm g := by
  obtain ⟨x,hx,he⟩ := supNorm_attained (hf.add hg)
  change supNorm (fun x => f x+g x)=|f x+g x| at he
  rw [he]
  exact le_trans (abs_add_le ..) (add_le_add (supNorm_bound hf hx) (supNorm_bound hg hx))

theorem ex14_c {f g h : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hh : ContinuousOn h (Icc 0 1)) :
    supNorm (fun x => h x-f x)≤supNorm (fun x => h x-g x)+supNorm (fun x => g x-f x) := by
  have H := ex14_b (hh.sub hg) (hg.sub hf)
  have he : (fun x => h x-g x+(g x-f x))=(fun x => h x-f x) := by funext x; ring
  rwa [he] at H

theorem ex14_strict :
    ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧
      supNorm (fun x => f x+g x)<supNorm f+supNorm g := by
  have hc (c : ℝ) : supNorm (fun _ => c)=|c| := by
    obtain ⟨x,_,he⟩ := supNorm_attained (f:=fun _ => c) continuousOn_const
    exact he
  refine ⟨fun _ => 1,fun _ => -1,continuous_const,continuous_const,?_⟩
  simp only [show (1:ℝ)+(-1)=0 by norm_num,hc]
  norm_num

-- 18. Squared Euclidean distance: minimizing it is equivalent to
-- minimizing the Euclidean distance.
def graphDistSq (f : ℝ → ℝ) (x y : ℝ) := (x-y)^2+f y^2
def graphDist (f : ℝ → ℝ) (x y : ℝ) := Real.sqrt (graphDistSq f x y)

theorem ex18_a {f : ℝ → ℝ} {a b : ℝ} (hab : a≤b)
    (hf : ContinuousOn f (Icc a b)) (x : ℝ) :
    ∃ y∈Icc a b, ∀ z∈Icc a b, graphDist f x y≤graphDist f x z := by
  apply theorem7 hab (f:=graphDist f x)
  unfold graphDist graphDistSq
  exact ((continuousOn_const.sub continuousOn_id).pow 2 |>.add (hf.pow 2)).sqrt

theorem ex18_b : ¬∃ y∈Ioo (0:ℝ) 1, ∀ z∈Ioo (0:ℝ) 1,
    graphDist (fun _ => 0) 0 y≤graphDist (fun _ => 0) 0 z := by
  rintro ⟨y,hy,H⟩
  have h := H (y/2) ⟨by linarith [hy.1],by linarith [hy.2]⟩
  simp [graphDist,graphDistSq,Real.sqrt_sq_eq_abs,abs_of_nonneg hy.1.le,
    abs_of_nonneg (show 0≤y/2 by linarith [hy.1])] at h
  linarith [hy.1]

theorem ex18_c {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    ∃ y, ∀ z, graphDist f x y≤graphDist f x z := by
  let B := 2 * |x|+|f 0|+1
  have hB : 0<B := by dsimp [B]; positivity
  obtain ⟨y,hy,H⟩ := ex18_a (a:= -B) (b:=B) (by linarith) hf.continuousOn x
  refine ⟨y,fun z => ?_⟩
  by_cases hz : z∈Icc (-B) B
  · exact H z hz
  · have h0 := H 0 ⟨by linarith,by linarith⟩
    have hz' : B< |z| := by
      by_contra! hh
      have he := abs_le.mp hh
      exact hz ⟨he.1,he.2⟩
    have hab : |x|+|f 0| <  |x-z| := by
      have ht := abs_add_le (z-x) x
      rw [sub_add_cancel,abs_sub_comm z x] at ht
      dsimp [B] at hz'
      linarith
    have hsq : graphDistSq f x 0≤graphDistSq f x z := by
      unfold graphDistSq
      simp only [sub_zero]
      have ht := mul_pos (show 0 < |x-z|-(|x|+|f 0|) by linarith)
        (show 0 < |x-z|+(|x|+|f 0|) by linarith [abs_nonneg x,abs_nonneg (f 0)])
      nlinarith [sq_abs (x-z),sq_abs x,sq_abs (f 0),sq_nonneg (f z),mul_nonneg (abs_nonneg x) (abs_nonneg (f 0))]
    exact le_trans h0 (Real.sqrt_le_sqrt hsq)

-- 18(e). A closest pair of points; the point on the axis may simply
-- share the first coordinate with a minimizer of |f|.
theorem ex18_e {f : ℝ → ℝ} {a b : ℝ} (hab : a≤b) (hf : ContinuousOn f (Icc a b)) :
    ∃ x₀∈Icc a b, ∃ x₁∈Icc a b, ∀ u∈Icc a b, ∀ v∈Icc a b,
      graphDist f x₀ x₁≤graphDist f u v := by
  obtain ⟨y,hy,H⟩ := theorem7 hab hf.abs
  refine ⟨y,hy,y,hy,fun u hu v hv => ?_⟩
  apply Real.sqrt_le_sqrt
  unfold graphDistSq
  rw [sub_self,zero_pow (by decide : 2≠0),zero_add]
  have hh := H v hv
  nlinarith [sq_abs (f y),sq_abs (f v),sq_nonneg (u-v),
    mul_nonneg (sub_nonneg.mpr hh) (show 0≤|f v|+|f y| by positivity)]

-- 19(b). A periodic oscillation with a nonzero linear drift.
theorem ex19_b (a : ℝ) (ha : 0<a) (ha1 : a<1)
    (h : ∀ n : ℕ, n≠0 → a≠1/(n:ℝ)) :
    ∃ f : ℝ → ℝ, Continuous f ∧ f 0=f 1 ∧ ∀ x, f x≠f (x+a) := by
  let c := Real.sin (Real.pi/a)^2
  let f : ℝ → ℝ := fun x => Real.sin (Real.pi*x/a)^2-x*c
  have hc : 0<c := by
    apply sq_pos_of_ne_zero
    intro hs
    obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp hs
    have hnpos : 0<(n:ℝ) := by
      have hπ := Real.pi_pos
      by_contra! hh
      have H := mul_nonpos_of_nonpos_of_nonneg hh hπ.le
      rw [hn] at H
      exact (not_le_of_gt (by positivity : 0<Real.pi/a)) H
    have hn' : 0<n := by exact_mod_cast hnpos
    have hmul := (eq_div_iff ha.ne').mp hn
    have H : (n:ℝ)*a=1 := by
      have hh : Real.pi*((n:ℝ)*a-1)=0 := by linear_combination hmul
      rcases mul_eq_zero.mp hh with hh|hh
      · exact False.elim (Real.pi_ne_zero hh)
      · linarith
    apply h n.toNat (by omega)
    have hc' : (n.toNat:ℝ)=(n:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn'.le
    rw [eq_div_iff (by rw [hc']; exact hnpos.ne')]
    rw [hc']; linarith
  refine ⟨f,?_,?_,?_⟩
  · dsimp [f]; fun_prop (disch := exact ha.ne')
  · simp [f,c]
  · intro x he
    have heq : Real.pi*(x+a)/a=Real.pi*x/a+Real.pi := by field_simp [ha.ne'] <;> ring
    dsimp [f] at he
    rw [heq,Real.sin_add_pi,neg_sq] at he
    nlinarith [mul_pos ha hc]


-- 13. Darboux property with finite fibers implies continuity.
def Darboux (f : ℝ → ℝ) : Prop :=
  ∀ u v c : ℝ, f u≤c → c≤f v → ∃ x∈Icc (min u v) (max u v), f x=c

theorem ex13_c {f : ℝ → ℝ} (hd : Darboux f)
    (hf : ∀ c, {x | f x=c}.Finite) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro a
  rw [ContinuousAt,Metric.tendsto_nhds_nhds]
  intro ε he
  let S : Set ℝ := ({x | f x=f a-ε/2} ∪ {x | f x=f a+ε/2})
  have hS : S.Finite := (hf _).union (hf _)
  have ha : a∈Sᶜ := by
    change ¬(f a=f a-ε/2 ∨ f a=f a+ε/2)
    rintro (h|h) <;> linarith
  obtain ⟨δ,hδ,H⟩ := Metric.mem_nhds_iff.mp (hS.isClosed.isOpen_compl.mem_nhds ha)
  refine ⟨δ,hδ,fun x hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  by_contra! hn
  have hz : ∃ y∈Icc (min x a) (max x a), y∈S := by
    rcases le_abs.mp hn with hn|hn
    · obtain ⟨y,hy,hey⟩ := hd a x (f a+ε/2) (by linarith) (by linarith)
      rw [min_comm,max_comm] at hy
      exact ⟨y,hy,Or.inr hey⟩
    · obtain ⟨y,hy,hey⟩ := hd x a (f a-ε/2) (by linarith) (by linarith)
      exact ⟨y,hy,Or.inl hey⟩
  obtain ⟨y,hy,hyS⟩ := hz
  have hyδ : |y-a| < δ := by
    rcases le_total x a with h|h
    · rw [min_eq_left h,max_eq_right h] at hy
      have hh := abs_lt.mp hx
      exact abs_lt.mpr ⟨by linarith [hy.1,hh.1],by linarith [hy.2]⟩
    · rw [min_eq_right h,max_eq_left h] at hy
      have hh := abs_lt.mp hx
      exact abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2,hh.2]⟩
  exact (H (by simpa [Metric.mem_ball,Real.dist_eq] using hyδ)) hyS

theorem ex13_b {f : ℝ → ℝ} (hd : Darboux f) (hf : Function.Injective f) :
    Continuous f := by
  apply ex13_c hd
  intro c
  apply Set.Subsingleton.finite
  intro x hx y hy
  exact hf (hx.trans hy.symm)

-- 19(a). Equal endpoints force a horizontal chord of length 1/n.
theorem ex19_a {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (he : f 0=f 1) (n : ℕ) (hn : 0<n) :
    ∃ x∈Icc (0:ℝ) (1-1/(n:ℝ)), f x=f (x+1/(n:ℝ)) := by
  let r : ℝ := 1/(n:ℝ)
  have hr : 0<r := by dsimp [r]; positivity
  have hr1 : r≤1 := by
    dsimp [r]
    apply (div_le_iff₀ (by positivity)).2
    rw [one_mul]; exact_mod_cast hn
  let g : ℝ → ℝ := fun x => f (x+r)-f x
  have hg : ContinuousOn g (Icc 0 (1-r)) := by
    apply ContinuousOn.sub
    · apply hf.comp (by fun_prop)
      intro x hx
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    · exact hf.mono (Icc_subset_Icc le_rfl (by linarith))
  by_contra! H
  have hnz : ∀ x∈Icc (0:ℝ) (1-r), g x≠0 := by
    intro x hx hz
    exact H x hx (by dsimp [g] at hz; linarith)
  have h0 : 0∈Icc (0:ℝ) (1-r) := ⟨le_rfl,by linarith⟩
  have hgrid : ∀ k : ℕ, k<n → (k:ℝ)*r∈Icc (0:ℝ) (1-r) := by
    intro k hk
    constructor
    · positivity
    · have hkn : (k:ℝ)+1≤n := by exact_mod_cast hk
      have hnr : (n:ℝ)*r=1 := by dsimp [r]; field_simp
      nlinarith [mul_le_mul_of_nonneg_right hkn hr.le]
  have hnr : (n:ℝ)*r=1 := by dsimp [r]; field_simp
  rcases lt_or_gt_of_ne (hnz 0 h0) with hneg|hpos
  · have hstep : ∀ k<n, f ((k+1:ℕ)*r)<f (k*r) := by
      intro k hk
      have hh := same_sign_on_interval (f:=fun x => -g x) hg.neg
        (fun x hx => neg_ne_zero.mpr (hnz x hx)) h0 (hgrid k hk) (by linarith)
      dsimp [g] at hh
      push_cast
      rw [show ((k:ℝ)+1)*r=k*r+r by ring]
      linarith
    have hchain : ∀ k≤n, f ((k:ℝ)*r)≤f 0 := by
      intro k
      induction k with
      | zero => intro; simp
      | succ k ih =>
        intro hk
        exact le_trans (hstep k (by omega)).le (ih (by omega))
    have hn' : n-1<n := by omega
    have hh := hstep (n-1) hn'
    have hnk : n-1+1=n := by omega
    rw [hnk,hnr] at hh
    linarith [hchain (n-1) (by omega)]
  · have hstep : ∀ k<n, f (k*r)<f ((k+1:ℕ)*r) := by
      intro k hk
      have hh := same_sign_on_interval hg hnz h0 (hgrid k hk) hpos
      dsimp [g] at hh
      push_cast
      rw [show ((k:ℝ)+1)*r=k*r+r by ring]
      linarith
    have hchain : ∀ k≤n, f 0≤f ((k:ℝ)*r) := by
      intro k
      induction k with
      | zero => intro; simp
      | succ k ih =>
        intro hk
        exact le_trans (ih (by omega)) (hstep k (by omega)).le
    have hh := hstep (n-1) (by omega)
    have hnk : n-1+1=n := by omega
    rw [hnk,hnr] at hh
    linarith [hchain (n-1) (by omega)]

-- 18(d). Moving the point on the axis by t changes each distance by
-- at most |t|, so the attained minimum is 1-Lipschitz.
theorem graphDist_axis_lipschitz (f : ℝ → ℝ) (x y z : ℝ) :
    graphDist f y z≤graphDist f x z+|x-y| := by
  let A := graphDist f x z
  let B := graphDist f y z
  have ha : 0≤A := Real.sqrt_nonneg _
  have hb : 0≤B := Real.sqrt_nonneg _
  have ha2 : A^2=(x-z)^2+f z^2 := Real.sq_sqrt (by unfold graphDistSq; positivity)
  have hb2 : B^2=(y-z)^2+f z^2 := Real.sq_sqrt (by unfold graphDistSq; positivity)
  have hax : |x-z| ≤ A := by
    by_contra! h
    nlinarith [sq_abs (x-z),sq_nonneg (f z),
      mul_pos (sub_pos.mpr h) (show 0 < |x-z|+A by linarith)]
  have htri : |y-z| ≤ |x-z|+|x-y| := by
    have hh := abs_add_le (y-x) (x-z)
    rw [show y-x+(x-z)=y-z by ring,abs_sub_comm y x] at hh
    linarith
  have hs : (y-z)^2≤(|x-z|+|x-y|)^2 := by
    nlinarith [sq_abs (y-z),mul_nonneg (sub_nonneg.mpr htri)
      (show 0≤|x-z|+|x-y|+|y-z| by positivity)]
  change B≤A+|x-y|
  by_contra! h
  have hh := mul_pos (sub_pos.mpr h) (show 0<B+(A+|x-y|) by linarith [abs_nonneg (x-y)])
  nlinarith [sq_abs (x-z),sq_abs (x-y),mul_le_mul_of_nonneg_right hax (abs_nonneg (x-y))]

theorem ex18_d {f g : ℝ → ℝ} {D : Set ℝ}
    (h : ∀ x, ∃ z∈D, g x=graphDist f x z ∧ ∀ w∈D, g x≤graphDist f x w) :
    (∀ x y, g y≤g x+|x-y|) ∧ Continuous g := by
  have H : ∀ x y, g y≤g x+|x-y| := by
    intro x y
    obtain ⟨z,hz,he,_⟩ := h x
    obtain ⟨w,hw,he',hy⟩ := h y
    rw [he]
    exact le_trans (hy z hz) (graphDist_axis_lipschitz f x y z)
  refine ⟨H,?_⟩
  apply continuous_iff_continuousAt.mpr
  intro a
  rw [ContinuousAt,Metric.tendsto_nhds_nhds]
  intro ε he
  refine ⟨ε,he,fun x hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have h₁ := H a x
  have h₂ := H x a
  rw [abs_sub_comm a x] at h₁
  exact abs_lt.mpr ⟨by linarith,by linarith⟩


-- 4(b). Remove all real roots with their multiplicities.
theorem odd_degree_has_root (p : Polynomial ℝ) (ho : Odd p.natDegree) :
    ∃ x : ℝ, p.eval x=0 := by
  have hp : p≠0 := by
    intro h; subst p; simp at ho
  let q := p*C p.leadingCoeff⁻¹
  have hq : q.Monic := monic_mul_leadingCoeff_inv hp
  have hd : q.natDegree=p.natDegree := by
    dsimp [q]
    rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hp))]
  obtain ⟨x,hx⟩ := theorem9 q hq (hd.symm ▸ ho)
  dsimp [q] at hx
  rw [eval_mul,eval_C] at hx
  exact ⟨x,(mul_eq_zero.mp hx).resolve_right (inv_ne_zero (leadingCoeff_ne_zero.mpr hp))⟩

theorem ex4_b (p : Polynomial ℝ) (hp : p≠0) :
    Even (p.natDegree-p.roots.card) := by
  obtain ⟨q,hq,hdeg,hroots⟩ := p.exists_prod_multiset_X_sub_C_mul
  have hqn : q≠0 := by intro h; rw [h,mul_zero] at hq; exact hp hq.symm
  have hqe : Even q.natDegree := by
    by_contra hn
    have ho : Odd q.natDegree := Nat.not_even_iff_odd.mp hn
    obtain ⟨x,hx⟩ := odd_degree_has_root q ho
    have hr : x∈q.roots := (mem_roots hqn).2 hx
    rw [hroots] at hr
    simp at hr
  have he : p.natDegree-p.roots.card=q.natDegree := by omega
  rwa [he]

-- 4(a). Prescribe k distinct real roots, with all remaining degree
-- contributed by a strictly positive quadratic factor.
theorem ex4_a (n k : ℕ) (hk : k≤n) (he : Even (n-k)) :
    ∃ p : Polynomial ℝ, p.natDegree=n ∧ p.roots.toFinset.card=k := by
  obtain ⟨m,hm⟩ := he
  let S : Finset ℝ := (Finset.range k).image (fun i : ℕ => (i:ℝ))
  let A : Polynomial ℝ := S.prod fun a => X-C a
  let Q : Polynomial ℝ := X^2+1
  have hS : S.card=k := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ (Nat.cast_injective)]
    simp
  have hA : A.Monic := monic_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)
  have hQd : Q.natDegree=2 := by dsimp [Q]; compute_degree <;> norm_num
  have hQ : Q≠0 := by intro h; rw [h] at hQd; norm_num at hQd
  have hQr : Q.roots=0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    have hh := (mem_roots hQ).1 hx
    dsimp [Q] at hh
    simp at hh
    nlinarith [sq_nonneg x]
  refine ⟨A*Q^m,?_,?_⟩
  · rw [natDegree_mul hA.ne_zero (pow_ne_zero _ hQ),natDegree_pow,hQd]
    have hAd : A.natDegree=S.card := by
      dsimp [A]
      exact natDegree_finset_prod_X_sub_C_eq_card S id
    rw [hAd,hS]
    omega
  · rw [roots_mul (mul_ne_zero hA.ne_zero (pow_ne_zero _ hQ)),roots_pow,hQr]
    simp [A,roots_prod_X_sub_C,hS]

-- 15. Lower-order perturbations of a power.
theorem perturbed_top (φ : ℝ → ℝ) (n : ℕ) (hn : n≠0)
    (h : Tendsto (fun x => φ x/x^n) atTop (𝓝 0)) :
    Tendsto (fun x => x^n+φ x) atTop atTop := by
  have h' : Tendsto (fun x => 1+φ x/x^n) atTop (𝓝 1) := by simpa using h.const_add 1
  have H := (tendsto_pow_atTop (α:=ℝ) hn).atTop_mul_pos one_pos h'
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  field_simp [hx.ne']

theorem perturbed_bot_even (φ : ℝ → ℝ) (n : ℕ) (hn : n≠0) (he : Even n)
    (h : Tendsto (fun x => φ x/x^n) atBot (𝓝 0)) :
    Tendsto (fun x => x^n+φ x) atBot atTop := by
  have hp : Tendsto (fun x : ℝ => x^n) atBot atTop := by
    have H := (tendsto_pow_atTop (α:=ℝ) hn).comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def,he.neg_pow] using H
  have h' : Tendsto (fun x => 1+φ x/x^n) atBot (𝓝 1) := by simpa using h.const_add 1
  apply (hp.atTop_mul_pos one_pos h').congr'
  filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
  field_simp [hx.ne]

theorem perturbed_bot_odd (φ : ℝ → ℝ) (n : ℕ) (ho : Odd n)
    (h : Tendsto (fun x => φ x/x^n) atBot (𝓝 0)) :
    Tendsto (fun x => x^n+φ x) atBot atBot := by
  have hn : n≠0 := by obtain ⟨k,hk⟩ := ho; omega
  have hp : Tendsto (fun x : ℝ => x^n) atBot atBot := by
    have H := tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (α:=ℝ) hn).comp tendsto_neg_atBot_atTop)
    simpa [Function.comp_def,ho.neg_pow] using H
  have h' : Tendsto (fun x => 1+φ x/x^n) atBot (𝓝 1) := by simpa using h.const_add 1
  apply (hp.atBot_mul_pos one_pos h').congr'
  filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
  field_simp [hx.ne]

theorem ex15_a (φ : ℝ → ℝ) (n : ℕ) (ho : Odd n) (hc : Continuous φ)
    (h₁ : Tendsto (fun x => φ x/x^n) atTop (𝓝 0))
    (h₂ : Tendsto (fun x => φ x/x^n) atBot (𝓝 0)) :
    ∃ x, x^n+φ x=0 := by
  have hn : n≠0 := by obtain ⟨k,hk⟩ := ho; omega
  obtain ⟨a,ha⟩ := eventually_atBot.mp ((perturbed_bot_odd φ n ho h₂).eventually_lt_atBot 0)
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((perturbed_top φ n hn h₁).eventually_gt_atTop 0)
  obtain ⟨x,_,hx⟩ := theorem1 (a:=min a b) (b:=max a b)
    (le_trans (min_le_left ..) (le_max_left ..)) ((continuous_id.pow n).add hc).continuousOn
    (ha _ (min_le_left ..)) (hb _ (le_max_right ..))
  exact ⟨x,hx⟩

theorem ex15_b (φ : ℝ → ℝ) (n : ℕ) (he : Even n) (hn : n≠0) (hc : Continuous φ)
    (h₁ : Tendsto (fun x => φ x/x^n) atTop (𝓝 0))
    (h₂ : Tendsto (fun x => φ x/x^n) atBot (𝓝 0)) :
    ∃ y, ∀ x, y^n+φ y≤x^n+φ x :=
  global_min_of_tails _ ((continuous_id.pow n).add hc) (perturbed_top φ n hn h₁)
    (perturbed_bot_even φ n hn he h₂)

-- 13(a) oscillatory Darboux example, including the assigned value at zero.
def sineReciprocal (x : ℝ) := Real.sin (1/x)

theorem sineReciprocal_hits_near_zero (c δ : ℝ) (hc : c∈Icc (-1) 1) (hδ : 0<δ) :
    ∃ x : ℝ, 0<x ∧ x<δ ∧ sineReciprocal x=c := by
  let t := Real.arcsin c
  obtain ⟨n,hn⟩ := exists_nat_gt ((1/δ-t)/(2*Real.pi))
  let T := t+(n:ℝ)*(2*Real.pi)
  have hT : 1/δ<T := by
    have hh := (div_lt_iff₀ (by positivity : 0<2*Real.pi)).mp hn
    dsimp [T]; linarith
  have hp : 0<T := lt_trans (by positivity) hT
  refine ⟨1/T,by positivity,?_,?_⟩
  · apply (div_lt_iff₀ hp).2
    have hh := (div_lt_iff₀ hδ).mp hT
    linarith
  · simp only [sineReciprocal,one_div,inv_inv]
    dsimp [T,t]
    rw [Real.sin_add_nat_mul_two_pi,Real.sin_arcsin hc.1 hc.2]

theorem sineReciprocal_darboux : Darboux sineReciprocal := by
  intro u v c hu hv
  have hc : c∈Icc (-1:ℝ) 1 := ⟨le_trans (Real.neg_one_le_sin _) hu,le_trans hv (Real.sin_le_one _)⟩
  let a := min u v
  let b := max u v
  have h₁ : a≤b := le_trans (min_le_left ..) (le_max_left ..)
  by_cases ha : a≤0
  · by_cases hb : 0≤b
    · by_cases hb' : 0<b
      · obtain ⟨x,hx,hxb,he⟩ := sineReciprocal_hits_near_zero c b hc hb'
        exact ⟨x,⟨by linarith,hxb.le⟩,he⟩
      · have hbe : b=0 := le_antisymm (le_of_not_gt hb') hb
        by_cases ha' : a<0
        · obtain ⟨x,hx,hxa,he⟩ := sineReciprocal_hits_near_zero (-c) (-a)
            ⟨by linarith [hc.2],by linarith [hc.1]⟩ (by linarith)
          refine ⟨-x,⟨by linarith,by linarith⟩,?_⟩
          simp [sineReciprocal,one_div] at he ⊢
          linarith
        · have hae : a=0 := le_antisymm ha (le_of_not_gt ha')
          have hzu : u=0 := by dsimp [a,b] at hae hbe; linarith [min_le_left u v,le_max_left u v]
          have hzv : v=0 := by dsimp [a,b] at hae hbe; linarith [min_le_right u v,le_max_right u v]
          subst u; subst v
          exact ⟨0,by simp,le_antisymm hu hv⟩
    · have H : ContinuousOn sineReciprocal (Icc a b) := by
        unfold sineReciprocal
        apply Real.continuous_sin.comp_continuousOn
        apply continuousOn_const.div continuousOn_id
        intro x hx; exact (lt_of_le_of_lt hx.2 (lt_of_not_ge hb)).ne
      exact intermediate_value H ⟨min_le_left ..,le_max_left ..⟩ ⟨min_le_right ..,le_max_right ..⟩ hu hv
  · have H : ContinuousOn sineReciprocal (Icc a b) := by
      unfold sineReciprocal
      apply Real.continuous_sin.comp_continuousOn
      apply continuousOn_const.div continuousOn_id
      intro x hx; exact (lt_of_lt_of_le (lt_of_not_ge ha) hx.1).ne'
    exact intermediate_value H ⟨min_le_left ..,le_max_left ..⟩ ⟨min_le_right ..,le_max_right ..⟩ hu hv

theorem sineReciprocal_not_continuous : ¬ContinuousWithinAt sineReciprocal (Icc (-1) 1) 0 := by
  intro h
  obtain ⟨δ,hd,H⟩ := Metric.continuousWithinAt_iff.mp h (1/2) (by norm_num)
  obtain ⟨x,hx,hxd,he⟩ := sineReciprocal_hits_near_zero 1 (min δ 1) (by norm_num) (by positivity)
  have hmem : x∈Icc (-1:ℝ) 1 := ⟨by linarith,(lt_of_lt_of_le hxd (min_le_right ..)).le⟩
  have hh := H hmem (by simpa [Real.dist_eq,abs_of_pos hx] using lt_of_lt_of_le hxd (min_le_left ..))
  rw [he] at hh
  norm_num [Real.dist_eq,sineReciprocal] at hh


-- 1(viii–xii), remaining extrema of the discontinuous examples.
theorem ex1_viii_max : AttainsMax ex1viii (Icc 0 1) := by
  obtain ⟨x,hx,hx0,hx1⟩ := exists_irrational_btwn (show (0:ℝ)<1 by norm_num)
  refine ⟨x,⟨hx0.le,hx1.le⟩,fun y _ => ?_⟩
  have he : ex1viii x=1 := by simp [ex1viii,hx]
  rw [he]
  unfold ex1viii
  split
  · norm_num
  · exact (thomae_bounds y).2

theorem ex1_viii_bounds : UpperBounded ex1viii (Icc 0 1) ∧ LowerBounded ex1viii (Icc 0 1) := by
  obtain ⟨x,hx,H⟩ := ex1_viii_max
  refine ⟨⟨ex1viii x,H⟩,⟨0,fun y _ => ?_⟩⟩
  unfold ex1viii
  split
  · norm_num
  · exact (thomae_bounds y).1

theorem ex1_ix : AttainsMax ex1ix (Icc 0 1) ∧ AttainsMin ex1ix (Icc 0 1) := by
  obtain ⟨x,hx,hx0,hx1⟩ := exists_irrational_btwn (show (0:ℝ)<1 by norm_num)
  have h0 : thomae 0=1 := by have h := thomae_rat (0:ℚ); norm_num at h; exact h
  have hi : ¬Irrational (0:ℝ) := fun h => h ⟨0,by norm_num⟩
  refine ⟨⟨x,⟨hx0.le,hx1.le⟩,fun y _ => ?_⟩,⟨0,by norm_num,fun y _ => ?_⟩⟩
  · have he : ex1ix x=1 := by simp [ex1ix,hx]
    rw [he]
    unfold ex1ix
    split
    · norm_num
    · linarith [(thomae_bounds y).1]
  · have he : ex1ix 0= -1 := by simp [ex1ix,hi,h0]
    rw [he]
    unfold ex1ix
    split
    · norm_num
    · linarith [(thomae_bounds y).2]

def rationalPart (x : ℝ) := if Irrational x then 0 else x

theorem ex1_x_bounds (a : ℝ) (ha : 0≤a) :
    UpperBounded rationalPart (Icc 0 a) ∧ AttainsMin rationalPart (Icc 0 a) := by
  refine ⟨⟨a,fun x hx => ?_⟩,⟨0,⟨le_rfl,ha⟩,fun x hx => ?_⟩⟩
  · unfold rationalPart; split
    · exact ha
    · exact hx.2
  · have h0 : rationalPart 0=0 := by simp [rationalPart]
    rw [h0]
    unfold rationalPart; split
    · norm_num
    · exact hx.1

theorem ex1_x_max_iff (a : ℝ) (ha : 0≤a) :
    AttainsMax rationalPart (Icc 0 a) ↔ ¬Irrational a := by
  constructor
  · rintro ⟨y,hy,H⟩ hirr
    have hlt : rationalPart y<a := by
      by_cases h : y=a
      · subst y; simp [rationalPart,hirr]
        exact lt_of_le_of_ne ha (by intro he; exact hirr ⟨0,by simp [←he]⟩)
      · unfold rationalPart
        split
        · exact lt_of_le_of_ne ha (by intro he; exact hirr ⟨0,by simp [←he]⟩)
        · exact lt_of_le_of_ne hy.2 h
    have hnon : 0≤rationalPart y := by unfold rationalPart; split <;> simp_all [hy.1]
    obtain ⟨q,hq,hqa⟩ := exists_rat_btwn hlt
    have hqir : ¬Irrational (q:ℝ) := fun h => h ⟨q,rfl⟩
    have hh := H q ⟨(lt_of_le_of_lt hnon hq).le,hqa.le⟩
    rw [rationalPart,if_neg hqir] at hh
    linarith
  · intro hirr
    refine ⟨a,⟨ha,le_rfl⟩,fun x hx => ?_⟩
    have he : rationalPart a=a := by simp [rationalPart,hirr]
    rw [he]
    unfold rationalPart
    split
    · exact ha
    · exact hx.2

theorem ex1_xi (a : ℝ) (ha : 0≤a) :
    AttainsMax (fun x => Real.sin (Real.cos x+Real.sqrt (a+a^2))^2) (Icc 0 (a^3)) ∧
    AttainsMin (fun x => Real.sin (Real.cos x+Real.sqrt (a+a^2))^2) (Icc 0 (a^3)) := by
  have h : ContinuousOn (fun x => Real.sin (Real.cos x+Real.sqrt (a+a^2))^2) (Icc 0 (a^3)) := by fun_prop
  exact ⟨theorem3 (by positivity) h,theorem7 (by positivity) h⟩

theorem ex1_xii (a : ℝ) (ha : 0≤a) :
    AttainsMax (fun x => (⌊x⌋:ℝ)) (Icc 0 a) ∧ AttainsMin (fun x => (⌊x⌋:ℝ)) (Icc 0 a) := by
  exact ⟨⟨a,⟨ha,le_rfl⟩,fun x hx => by change (⌊x⌋:ℝ)≤(⌊a⌋:ℝ); exact_mod_cast Int.floor_mono hx.2⟩,
    ⟨0,⟨le_rfl,ha⟩,fun x hx => by change (⌊(0:ℝ)⌋:ℝ)≤(⌊x⌋:ℝ); exact_mod_cast Int.floor_mono hx.1⟩⟩

-- 20(a,b). A two-point fiber is always expressible as an ordered pair.
def TwoFibers (f : ℝ → ℝ) : Prop :=
  ∀ c∈range f, ∃ a b : ℝ, a<b ∧ ∀ x, f x=c ↔ x=a ∨ x=b

theorem no_three_fiber {f : ℝ → ℝ} (h : TwoFibers f) {x y z : ℝ}
    (hxy : x<y) (hyz : y<z) (h₁ : f x=f y) (h₂ : f y=f z) : False := by
  obtain ⟨a,b,hab,H⟩ := h (f y) ⟨y,rfl⟩
  rcases (H x).1 h₁ with hx|hx <;> rcases (H y).1 rfl with hy|hy <;>
    rcases (H z).1 h₂.symm with hz|hz <;> linarith

theorem two_fiber_outside {f : ℝ → ℝ} (hf : Continuous f) (h : TwoFibers f)
    {a b m : ℝ} (hab : a<m) (hmb : m<b) (he : f a=f b) (hp : f a<f m) :
    ∀ x, x<a ∨ b<x → f x<f a := by
  intro x hx
  by_contra! hx'
  have hn : f x≠f a := by
    intro heq
    rcases hx with hx|hx
    · exact no_three_fiber h hx (lt_trans hab hmb) heq he
    · exact no_three_fiber h (lt_trans hab hmb) hx he (he.symm.trans heq.symm)
  have hp' : f a<f x := lt_of_le_of_ne hx' (Ne.symm hn)
  let c := (f a+min (f m) (f x))/2
  have hc₁ : f a<c := by dsimp [c]; linarith [lt_min hp hp']
  have hc₂ : c<f m := by dsimp [c]; linarith [min_le_left (f m) (f x)]
  have hc₃ : c<f x := by dsimp [c]; linarith [min_le_right (f m) (f x)]
  obtain ⟨u,hu,hu'⟩ := theorem4 hab.le hf.continuousOn hc₁.le hc₂.le
  obtain ⟨v,hv,hv'⟩ := theorem5 hmb.le hf.continuousOn hc₂.le (by rw [←he]; exact hc₁.le)
  have hua : a<u := by
    apply lt_of_le_of_ne hu.1
    intro h; rw [←h] at hu'; linarith
  have hum : u<m := by
    apply lt_of_le_of_ne hu.2
    intro h; rw [h] at hu'; linarith
  have hmv : m<v := by
    apply lt_of_le_of_ne hv.1
    intro h; rw [←h] at hv'; linarith
  have hvb : v<b := by
    apply lt_of_le_of_ne hv.2
    intro h; rw [h,←he] at hv'; linarith
  rcases hx with hx|hx
  · obtain ⟨w,hw,hw'⟩ := theorem5 hx.le hf.continuousOn hc₃.le hc₁.le
    exact no_three_fiber h (lt_of_le_of_lt hw.2 hua) (lt_trans hum hmv)
      (hw'.trans hu'.symm) (hu'.trans hv'.symm)
  · obtain ⟨w,hw,hw'⟩ := theorem4 hx.le hf.continuousOn (by rw [←he]; exact hc₁.le) hc₃.le
    exact no_three_fiber h (lt_trans hum hmv) (lt_of_lt_of_le hvb hw.1)
      (hu'.trans hv'.symm) (hv'.trans hw'.symm)

theorem twoFibers_neg {f : ℝ → ℝ} (h : TwoFibers f) : TwoFibers (fun x => -f x) := by
  intro c hc
  obtain ⟨x,hx⟩ := hc
  have he : -c∈range f := ⟨x,by linarith⟩
  obtain ⟨a,b,hab,H⟩ := h (-c) he
  refine ⟨a,b,hab,fun y => ?_⟩
  exact Iff.trans (by constructor <;> intro h <;> linarith : -f y=c ↔ f y= -c) (H y)

theorem two_fibers_impossible_of_interior_above {f : ℝ → ℝ} (hf : Continuous f) (h : TwoFibers f)
    {a b m : ℝ} (hab : a<m) (hmb : m<b) (he : f a=f b) (hp : f a<f m) : False := by
  obtain ⟨y,hy,H⟩ := theorem3 (le_trans hab.le hmb.le) hf.continuousOn
  have hmax : ∀ x : ℝ, f x≤f y := by
    intro x
    by_cases hx : x∈Icc a b
    · exact H x hx
    · have hh : x<a ∨ b<x := by by_contra! h; exact hx ⟨h.1,h.2⟩
      exact le_trans (two_fiber_outside hf h hab hmb he hp x hh).le (H a ⟨le_rfl,le_trans hab.le hmb.le⟩)
  obtain ⟨u,v,huv,Hu⟩ := h (f y) ⟨y,rfl⟩
  have hU := (Hu u).2 (Or.inl rfl)
  have hV := (Hu v).2 (Or.inr rfl)
  let z := (u+v)/2
  have huz : u<z := by dsimp [z]; linarith
  have hzv : z<v := by dsimp [z]; linarith
  have hne : f z≠f y := by intro heq; rcases (Hu z).1 heq with hh|hh <;> linarith
  have hzlt : f z<f y := lt_of_le_of_ne (hmax z) hne
  have hh := two_fiber_outside (f:=fun x => -f x) hf.neg (twoFibers_neg h)
    huz hzv (by linarith) (by linarith) (u-1) (Or.inl (by linarith))
  linarith [hmax (u-1)]

theorem ex20_b : ¬∃ f : ℝ → ℝ, Continuous f ∧ TwoFibers f := by
  rintro ⟨f,hf,h⟩
  obtain ⟨a,b,hab,H⟩ := h (f 0) ⟨0,rfl⟩
  let m := (a+b)/2
  have ha : a<m := by dsimp [m]; linarith
  have hb : m<b := by dsimp [m]; linarith
  have he := (H a).2 (Or.inl rfl)
  have he' := (H b).2 (Or.inr rfl)
  have hn : f m≠f a := by
    intro hh
    have hq := (H m).1 (hh.trans he)
    rcases hq with hq|hq <;> linarith
  rcases lt_or_gt_of_ne hn with hs|hs
  · exact two_fibers_impossible_of_interior_above (f:=fun x => -f x) hf.neg (twoFibers_neg h)
      ha hb (by linarith) (by linarith)
  · exact two_fibers_impossible_of_interior_above hf h ha hb (he.trans he'.symm) hs

theorem ex20_a :
    ¬∃ f : ℝ → ℝ, Continuous f ∧ (∀ c : ℝ, ∃ a b : ℝ, a<b ∧ ∀ x, f x=c ↔ x=a ∨ x=b) := by
  rintro ⟨f,hf,h⟩
  exact ex20_b ⟨f,hf,fun c _ => h c⟩


-- 1(v): the open interval is nonempty iff a > -1.
theorem ex1v_min (a : ℝ) (ha : -1<a) : AttainsMin (ex1v a) (Ioo (-a-1) (a+1)) := by
  by_cases h : a≤ -1/2
  · refine ⟨0,⟨by linarith,by linarith⟩,fun x hx => ?_⟩
    have hxa : ¬x≤a := by linarith [hx.1]
    have h0 : ¬(0:ℝ)≤a := by linarith
    simp [ex1v,hxa,h0]
  · by_cases h0 : 0≤a
    · refine ⟨0,⟨by linarith,by linarith⟩,fun x hx => ?_⟩
      have hn : ex1v a 0=0 := by simp [ex1v,h0]
      rw [hn]
      unfold ex1v
      split
      · positivity
      · linarith
    · refine ⟨a,⟨by linarith,by linarith⟩,fun x hx => ?_⟩
      have hn : ex1v a a=a^2 := by simp [ex1v]
      rw [hn]
      unfold ex1v
      split
      · rename_i hx'
        nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0≤-x-a by linarith)]
      · nlinarith [mul_nonneg (show 0≤a+1/2 by linarith) (show 0≤-a by linarith)]

theorem ex1v_max_iff (a : ℝ) (ha : -1<a) :
    AttainsMax (ex1v a) (Ioo (-a-1) (a+1)) ↔ a≤ -1/2 ∨ (a+1)^2≤a+2 := by
  constructor
  · rintro ⟨y,hy,H⟩
    by_cases h : a≤ -1/2
    · exact Or.inl h
    · right
      by_contra! hbad
      have hlt : ex1v a y<(a+1)^2 := by
        unfold ex1v
        split
        · have h₁ : 0<y+a+1 := by linarith [hy.1]
          have h₂ : 0<a+1-y := by linarith [hy.2]
          nlinarith [mul_pos h₁ h₂]
        · exact hbad
      let x := (-a-1 + min a (-Real.sqrt (ex1v a y)))/2
      have hnon : 0≤ex1v a y := by unfold ex1v; split <;> (try positivity) <;> linarith
      have hs := Real.sq_sqrt hnon
      have hsp : 0≤Real.sqrt (ex1v a y) := Real.sqrt_nonneg _
      have hroot : Real.sqrt (ex1v a y)<a+1 := by
        by_contra! hn
        nlinarith [mul_nonneg (show 0≤Real.sqrt (ex1v a y)-(a+1) by linarith)
          (show 0≤Real.sqrt (ex1v a y)+(a+1) by linarith)]
      have hmin : -a-1<min a (-Real.sqrt (ex1v a y)) := lt_min (by linarith) (by linarith)
      have hx : x∈Ioo (-a-1) (a+1) := ⟨by dsimp [x]; linarith,by dsimp [x]; linarith [min_le_left a (-Real.sqrt (ex1v a y))]⟩
      have hxa : x≤a := by dsimp [x]; linarith [min_le_left a (-Real.sqrt (ex1v a y))]
      have hxs : x< -Real.sqrt (ex1v a y) := by
        dsimp [x]; linarith [min_le_right a (-Real.sqrt (ex1v a y))]
      have HH := H x hx
      rw [ex1v,if_pos hxa] at HH
      nlinarith [mul_pos (show 0< -x-Real.sqrt (ex1v a y) by linarith)
        (show 0< -x+Real.sqrt (ex1v a y) by linarith)]
  · intro h
    let y := max 0 (a+1/2)
    have hy : y∈Ioo (-a-1) (a+1) := by
      dsimp [y]
      exact ⟨lt_of_lt_of_le (by linarith) (le_max_left ..),max_lt (by linarith) (by linarith)⟩
    have hya : a<y := by dsimp [y]; linarith [le_max_right (0:ℝ) (a+1/2)]
    refine ⟨y,hy,fun x hx => ?_⟩
    have he : ex1v a y=a+2 := by simp [ex1v,not_le.mpr hya]
    rw [he]
    unfold ex1v
    split
    · rename_i hxa
      rcases h with h|h
      · exfalso; linarith [hx.1]
      · have h₁ : 0< x+a+1 := by linarith [hx.1]
        have h₂ : 0<a+1-x := by linarith [hx.2]
        nlinarith [mul_pos h₁ h₂]
    · rfl

-- 1(vi): both endpoint and constant branch are available in closed intervals.
theorem ex1vi_max (a : ℝ) (ha : -1≤a) :
    AttainsMax (ex1vi a) (Icc (-a-1) (a+1)) := by
  by_cases h : a≤ -1/2
  · refine ⟨a+1,⟨by linarith,le_rfl⟩,fun x hx => ?_⟩
    have hxa : ¬x<a := by linarith [hx.1]
    have he : ¬a+1<a := by linarith
    simp [ex1vi,hxa,he] <;> norm_num
  · have hL : -a-1<a := by linarith
    have hR : ¬a+1<a := by linarith
    by_cases hmax : (a+1)^2≤a+2
    · refine ⟨a+1,⟨by linarith,le_rfl⟩,fun x hx => ?_⟩
      have he : ex1vi a (a+1)=a+2 := by simp [ex1vi,hR]
      rw [he]
      unfold ex1vi
      split
      · nlinarith [mul_nonneg (show 0≤x+a+1 by linarith [hx.1])
          (show 0≤a+1-x by linarith [hx.2])]
      · rfl
    · refine ⟨-a-1,⟨le_rfl,by linarith⟩,fun x hx => ?_⟩
      have he : ex1vi a (-a-1)=(a+1)^2 := by simp [ex1vi,hL]; ring
      rw [he]
      unfold ex1vi
      split
      · nlinarith [mul_nonneg (show 0≤x+a+1 by linarith [hx.1])
          (show 0≤a+1-x by linarith [hx.2])]
      · exact (le_of_not_ge hmax)

theorem ex1vi_min_iff (a : ℝ) (ha : -1≤a) :
    AttainsMin (ex1vi a) (Icc (-a-1) (a+1)) ↔ a≤ -1/2 ∨ 0<a := by
  constructor
  · rintro ⟨y,hy,H⟩
    by_contra! h
    have hL : -a-1<a := by linarith [h.1]
    by_cases hya : y<a
    · let x := (y+a)/2
      have hx : x∈Icc (-a-1) (a+1) := ⟨by dsimp [x]; linarith [hy.1],by dsimp [x]; linarith⟩
      have hxy : y<x := by dsimp [x]; linarith
      have hxa : x<a := by dsimp [x]; linarith
      have HH := H x hx
      simp [ex1vi,hya,hxa] at HH
      nlinarith [mul_pos (sub_pos.mpr hxy) (show 0< -y-x by linarith [h.2])]
    · let x : ℝ := -1/2
      have hx : x∈Icc (-a-1) (a+1) := ⟨by dsimp [x]; linarith [h.1],by dsimp [x]; linarith [h.1]⟩
      have hxa : x<a := by dsimp [x]; linarith [h.1]
      have HH := H x hx
      simp [ex1vi,hya,hxa,x] at HH
      linarith [h.1]
  · rintro (h|h)
    · refine ⟨a+1,⟨by linarith,le_rfl⟩,fun x hx => ?_⟩
      have hxa : ¬x<a := by linarith [hx.1]
      have he : ¬a+1<a := by linarith
      simp [ex1vi,hxa,he] <;> norm_num
    · refine ⟨0,⟨by linarith,by linarith⟩,fun x hx => ?_⟩
      have he : ex1vi a 0=0 := by simp [ex1vi,h]
      rw [he]
      unfold ex1vi
      split
      · positivity
      · linarith

-- 20(c): the odd-fold sawtooth. Each unit cell rises through m+1
-- levels and falls through m levels; half-open branches avoid double-counting.
def oddSaw (m : ℕ) (x : ℝ) : ℝ :=
  x-(m:ℝ)+(2*(m:ℝ)+1)*min (Int.fract x) (1-Int.fract x)

theorem oddSaw_continuous (m : ℕ) : Continuous (oddSaw m) := by
  have h : Continuous (fun x : ℝ => min (Int.fract x) (1-Int.fract x)) := by
    exact (show ContinuousOn (fun t : ℝ => min t (1-t)) (Icc 0 1) by fun_prop).comp_fract''
      (by norm_num)
  unfold oddSaw
  fun_prop

def upIndex (c : ℝ) (i : Fin (m+1)) : ℤ := ⌊c⌋+i.val
def downIndex (c : ℝ) (i : Fin m) : ℤ := ⌈c⌉-1+i.val

def upPoint (m : ℕ) (c : ℝ) (i : Fin (m+1)) : ℝ :=
  (upIndex c i : ℝ)+(c-(upIndex c i : ℝ)+m)/(2*(m:ℝ)+2)
def downPoint (m : ℕ) (c : ℝ) (i : Fin m) : ℝ :=
  (downIndex c i : ℝ)+((downIndex c i : ℝ)+m+1-c)/(2*(m:ℝ))

theorem upPoint_spec (m : ℕ) (c : ℝ) (i : Fin (m+1)) :
    ⌊upPoint m c i⌋=upIndex c i ∧ Int.fract (upPoint m c i)<1/2 ∧
      oddSaw m (upPoint m c i)=c := by
  let k := upIndex c i
  let t : ℝ := (c-(k:ℝ)+m)/(2*(m:ℝ)+2)
  have hk : (k:ℝ)=(⌊c⌋:ℝ)+i.val := by dsimp [k,upIndex]; push_cast; ring
  have hcast : (i.val:ℝ)≤m := by exact_mod_cast (show i.val≤m by omega)
  have hn : 0≤(i.val:ℝ) := by positivity
  have hc1 := Int.floor_le c
  have hc2 := Int.lt_floor_add_one c
  have hden : 0<2*(m:ℝ)+2 := by positivity
  have htl : 0≤t := by dsimp [t]; apply div_nonneg _ hden.le; linarith
  have htu : t<1/2 := by dsimp [t]; apply (div_lt_iff₀ hden).2; linarith
  have hx : upPoint m c i=(k:ℝ)+t := rfl
  have hf : ⌊upPoint m c i⌋=k := by
    rw [hx]
    exact Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  have hfr : Int.fract (upPoint m c i)=t := by
    rw [Int.fract,hf,hx]; ring
  refine ⟨hf,by rwa [hfr],?_⟩
  unfold oddSaw
  rw [hfr,min_eq_left (by linarith),hx]
  dsimp [t]
  field_simp
  <;> ring

theorem downPoint_spec (m : ℕ) (hm : 0<m) (c : ℝ) (i : Fin m) :
    ⌊downPoint m c i⌋=downIndex c i ∧ 1/2≤Int.fract (downPoint m c i) ∧
      oddSaw m (downPoint m c i)=c := by
  let k := downIndex c i
  let t : ℝ := ((k:ℝ)+m+1-c)/(2*(m:ℝ))
  have hk : (k:ℝ)=(⌈c⌉:ℝ)-1+i.val := by dsimp [k,downIndex]; push_cast; ring
  have hcast : (i.val:ℝ)+1≤m := by exact_mod_cast i.isLt
  have hn : 0≤(i.val:ℝ) := by positivity
  have hc1 := Int.le_ceil c
  have hc2 := Int.ceil_lt_add_one c
  have hden : 0<2*(m:ℝ) := by positivity
  have htl : 1/2≤t := by dsimp [t]; apply (le_div_iff₀ hden).2; linarith
  have htu : t<1 := by dsimp [t]; apply (div_lt_iff₀ hden).2; linarith
  have hx : downPoint m c i=(k:ℝ)+t := rfl
  have hf : ⌊downPoint m c i⌋=k := by
    rw [hx]
    exact Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  have hfr : Int.fract (downPoint m c i)=t := by
    rw [Int.fract,hf,hx]; ring
  refine ⟨hf,by rwa [hfr],?_⟩
  unfold oddSaw
  rw [hfr,min_eq_right (by linarith),hx]
  dsimp [t]
  have hm' : (m:ℝ)≠0 := by positivity
  field_simp [hm']
  <;> ring

def sawPoints (m : ℕ) (c : ℝ) : Fin (m+1) ⊕ Fin m → ℝ :=
  Sum.elim (upPoint m c) (downPoint m c)

theorem sawPoints_injective (m : ℕ) (hm : 0<m) (c : ℝ) :
    Function.Injective (sawPoints m c) := by
  intro i j h
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change upPoint m c i=upPoint m c j at h
      have H := congrArg (fun x : ℝ => ⌊x⌋) h
      dsimp at H
      rw [(upPoint_spec m c i).1,(upPoint_spec m c j).1] at H
      unfold upIndex at H
      congr 1
      apply Fin.ext
      omega
    | inr j =>
      change upPoint m c i=downPoint m c j at h
      have H := (upPoint_spec m c i).2.1
      rw [h] at H
      linarith [(downPoint_spec m hm c j).2.1]
  | inr i =>
    cases j with
    | inl j =>
      change downPoint m c i=upPoint m c j at h
      have H := (upPoint_spec m c j).2.1
      rw [←h] at H
      linarith [(downPoint_spec m hm c i).2.1]
    | inr j =>
      change downPoint m c i=downPoint m c j at h
      have H := congrArg (fun x : ℝ => ⌊x⌋) h
      dsimp at H
      rw [(downPoint_spec m hm c i).1,(downPoint_spec m hm c j).1] at H
      unfold downIndex at H
      congr 1
      apply Fin.ext
      omega

theorem sawPoints_range (m : ℕ) (hm : 0<m) (c : ℝ) :
    range (sawPoints m c)={x | oddSaw m x=c} := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inl i => exact (upPoint_spec m c i).2.2
    | inr i => exact (downPoint_spec m hm c i).2.2
  · intro hx
    change oddSaw m x=c at hx
    let k := ⌊x⌋
    let t := Int.fract x
    have ht0 : 0≤t := Int.fract_nonneg x
    have ht1 : t<1 := Int.fract_lt_one x
    have hxk : x=(k:ℝ)+t := by dsimp [k,t]; rw [Int.fract]; ring
    unfold oddSaw at hx
    change x-(m:ℝ)+(2*(m:ℝ)+1)*min t (1-t)=c at hx
    by_cases ht : t<1/2
    · rw [min_eq_left (by linarith)] at hx
      have he : (k:ℝ)-m≤c ∧ c<(k:ℝ)+1 := by
        constructor
        · nlinarith [mul_nonneg (show 0≤(m:ℝ) by positivity) ht0]
        · nlinarith [mul_pos (show 0<(m:ℝ)+1 by positivity) (show 0<1/2-t by linarith)]
      have hklo : ⌊c⌋≤k := by
        have hh : c<(k+1:ℤ) := by push_cast; exact he.2
        have h' := Int.floor_lt.mpr hh
        omega
      have hkhi : k≤⌊c⌋+m := by
        have hh : ((k-(m:ℤ):ℤ):ℝ)≤c := by push_cast; exact he.1
        have h' := Int.le_floor.mpr hh
        omega
      let i : Fin (m+1) := ⟨(k-⌊c⌋).toNat,by omega⟩
      have hi : upIndex c i=k := by dsimp [upIndex,i]; omega
      refine ⟨Sum.inl i,?_⟩
      change upPoint m c i=x
      unfold upPoint
      rw [hi,hxk]
      have hden : (2*(m:ℝ)+2)≠0 := by positivity
      field_simp [hden]
      nlinarith
    · rw [min_eq_right (by linarith)] at hx
      have he : (k:ℝ)+1-m<c ∧ c≤(k:ℝ)+1 := by
        constructor
        · nlinarith [mul_pos (show 0<(m:ℝ) by positivity) (show 0<1-t by linarith)]
        · nlinarith [mul_nonneg (show 0≤(m:ℝ) by positivity) (show 0≤t-1/2 by linarith)]
      have hklo : ⌈c⌉-1≤k := by
        have hh : c≤(k+1:ℤ) := by push_cast; exact he.2
        have h' := Int.ceil_le.mpr hh
        omega
      have hkhi : k<⌈c⌉-1+m := by
        have hh : ((k+1-(m:ℤ):ℤ):ℝ)<c := by push_cast; exact he.1
        have h' := Int.lt_ceil.mpr hh
        omega
      let i : Fin m := ⟨(k-(⌈c⌉-1)).toNat,by omega⟩
      have hi : downIndex c i=k := by dsimp [downIndex,i]; omega
      refine ⟨Sum.inr i,?_⟩
      change downPoint m c i=x
      unfold downPoint
      rw [hi,hxk]
      have hden : (2*(m:ℝ))≠0 := by positivity
      field_simp [hden]
      nlinarith

-- Exact-fiber statements for Exercise 20(c,d).
def ExactlyNFibers (f : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ c : ℝ, ({x : ℝ | f x=c} : Set ℝ).Finite ∧ ({x : ℝ | f x=c} : Set ℝ).ncard=n

def Ex20cTarget : Prop :=
  ∀ n : ℕ, Odd n → ∃ f : ℝ → ℝ, Continuous f ∧ ExactlyNFibers f n

theorem ex20_c : Ex20cTarget := by
  intro n hn
  obtain ⟨m,hm⟩ := hn
  by_cases h : m=0
  · subst m
    have hn : n=1 := by omega
    subst n
    refine ⟨id,continuous_id,fun c => ?_⟩
    have he : {x : ℝ | id x=c}={c} := by ext x; rfl
    rw [he]
    simp
  · have hp : 0<m := Nat.pos_of_ne_zero h
    refine ⟨oddSaw m,oddSaw_continuous m,fun c => ?_⟩
    rw [←sawPoints_range m hp c]
    refine ⟨Set.finite_range _,?_⟩
    rw [Set.ncard_range_of_injective (sawPoints_injective m hp c)]
    simp
    omega

def Ex20dTarget : Prop :=
  ∀ n : ℕ, Even n → ¬∃ f : ℝ → ℝ, Continuous f ∧ ExactlyNFibers f n

-- 20(d). If an even number of points lie in a fiber then at least half
-- of the intervening gaps have the same sign. Each of those gaps
-- contributes two points at one nearby level. Surjectivity provides an
-- additional point outside the extreme roots, giving a contradiction.
theorem exactlyNFibers_surjective {f : ℝ → ℝ} {n : ℕ} (hn : 0<n)
    (h : ExactlyNFibers f n) : Function.Surjective f := by
  intro c
  have hc : ({x : ℝ | f x=c} : Set ℝ).Nonempty := by
    apply (Set.ncard_pos (h c).1).mp
    rw [(h c).2]
    exact hn
  exact hc

theorem exactlyNFibers_neg {f : ℝ → ℝ} {n : ℕ} (h : ExactlyNFibers f n) :
    ExactlyNFibers (fun x => -f x) n := by
  intro c
  have he : {x : ℝ | -f x=c}={x : ℝ | f x= -c} := by
    ext x
    constructor <;> intro hh <;> change _ = _ at hh ⊢ <;> linarith
  rw [he]
  exact h (-c)

theorem too_many_positive_gaps {f : ℝ → ℝ} {n : ℕ} (hn : 0<n)
    (hf : Continuous f) (h : ExactlyNFibers f n)
    (r : Fin n → ℝ) (hr : StrictMono r) (hroot : ∀ i, f (r i)=0)
    (P : Finset (Fin (n-1)))
    (hP : n≤2*P.card)
    (hpos : ∀ i∈P, 0<f ((r ⟨i.val,by omega⟩+r ⟨i.val+1,by omega⟩)/2)) : False := by
  let lo : ℝ := r ⟨0,hn⟩
  let hi : ℝ := r ⟨n-1,by omega⟩
  have hle : lo≤hi := hr.monotone (by change 0≤n-1; omega)
  obtain ⟨M,hM⟩ := theorem2 (a:=lo) (b:=hi) hf.continuousOn
  obtain ⟨w,hw⟩ := exactlyNFibers_surjective hn h (max M 0+1)
  have hwp : 0<f w := by rw [hw]; linarith [le_max_right M (0:ℝ)]
  have hout : w<lo ∨ hi<w := by
    by_contra! hh
    have H := hM w ⟨hh.1,hh.2⟩
    rw [hw] at H
    linarith [le_max_left M (0:ℝ)]
  -- Choose a common positive height below every selected midpoint and w.
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  let mid : Fin (n-1) → ℝ := fun i => (r ⟨i.val,by omega⟩+r ⟨i.val+1,by omega⟩)/2
  obtain ⟨i₀,hi₀,Hmin⟩ := Finset.exists_min_image P (fun i => f (mid i)) hPne
  let c := min (f (mid i₀)) (f w)/2
  have hc : 0<c := by dsimp [c]; exact div_pos (lt_min (hpos i₀ hi₀) hwp) (by norm_num)
  have hc' : ∀ i∈P, c<f (mid i) := by
    intro i hi'
    have H := Hmin i hi'
    dsimp [c]
    have hp : 0<f (mid i₀) := hpos i₀ hi₀
    linarith [min_le_left (f (mid i₀)) (f w)]
  have hcw : c<f w := by dsimp [c]; linarith [min_le_right (f (mid i₀)) (f w)]
  have hleft : ∀ i : Fin (n-1), r ⟨i.val,by omega⟩<mid i := by
    intro i
    have hh := hr (show (⟨i.val,by omega⟩:Fin n)<⟨i.val+1,by omega⟩ by exact Nat.lt_succ_self _)
    dsimp [mid]
    linarith
  have hright : ∀ i : Fin (n-1), mid i<r ⟨i.val+1,by omega⟩ := by
    intro i
    have hh := hr (show (⟨i.val,by omega⟩:Fin n)<⟨i.val+1,by omega⟩ by exact Nat.lt_succ_self _)
    dsimp [mid]
    linarith
  have left_exists : ∀ i : P, ∃ x, r ⟨i.val.val,by omega⟩<x ∧ x<mid i ∧ f x=c := by
    intro i
    obtain ⟨x,hx,he⟩ := theorem4 (hleft i).le hf.continuousOn
      (by rw [hroot]; exact hc.le) (hc' i i.property).le
    refine ⟨x,lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_,he⟩
    · intro hh; rw [←hh,hroot] at he; linarith
    · intro hh; rw [hh] at he; linarith [hc' i i.property]
  have right_exists : ∀ i : P, ∃ x, mid i<x ∧ x<r ⟨i.val.val+1,by omega⟩ ∧ f x=c := by
    intro i
    obtain ⟨x,hx,he⟩ := theorem5 (hright i).le hf.continuousOn
      (hc' i i.property).le (by rw [hroot]; exact hc.le)
    refine ⟨x,lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_,he⟩
    · intro hh; rw [←hh] at he; linarith [hc' i i.property]
    · intro hh; rw [hh,hroot] at he; linarith
  choose L hL₁ hL₂ hL₃ using left_exists
  choose R hR₁ hR₂ hR₃ using right_exists
  have ext_exists : ∃ x, (x<lo ∨ hi<x) ∧ f x=c := by
    rcases hout with h|h
    · obtain ⟨x,hx,he⟩ := theorem5 h.le hf.continuousOn hcw.le
        (by dsimp [lo]; rw [hroot]; exact hc.le)
      refine ⟨x,Or.inl (lt_of_le_of_ne hx.2 ?_),he⟩
      intro hh; rw [hh] at he; dsimp [lo] at he; rw [hroot] at he; linarith
    · obtain ⟨x,hx,he⟩ := theorem4 h.le hf.continuousOn
        (by dsimp [hi]; rw [hroot]; exact hc.le) hcw.le
      refine ⟨x,Or.inr (lt_of_le_of_ne hx.1 ?_),he⟩
      intro hh; rw [←hh] at he; dsimp [hi] at he; rw [hroot] at he; linarith
  obtain ⟨z,hz,hzc⟩ := ext_exists
  let point : Option (P × Bool) → ℝ := fun o =>
    match o with
    | none => z
    | some (i,b) => if b then R i else L i
  have interval : ∀ i : P, ∀ b : Bool,
      r ⟨i.val.val,by omega⟩ < point (some (i,b)) ∧
      point (some (i,b)) < r ⟨i.val.val+1,by omega⟩ := by
    intro i b
    cases b <;> dsimp [point]
    · exact ⟨hL₁ i,lt_trans (hL₂ i) (hright i)⟩
    · exact ⟨lt_trans (hleft i) (hR₁ i),hR₂ i⟩
  have hin : ∀ i : P, ∀ b : Bool, lo<point (some (i,b)) ∧ point (some (i,b))<hi := by
    intro i b
    exact ⟨lt_of_le_of_lt (hr.monotone (show (⟨0,hn⟩:Fin n)≤⟨i.val.val,by omega⟩ by exact Nat.zero_le _)) (interval i b).1,
      lt_of_lt_of_le (interval i b).2 (hr.monotone (show (⟨i.val.val+1,by omega⟩:Fin n)≤⟨n-1,by omega⟩ by change i.val.val+1≤n-1; omega))⟩
  have hinj : Function.Injective point := by
    intro u v he
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some v =>
        rcases v with ⟨i,b⟩
        have hh := hin i b
        change z=point (some (i,b)) at he
        rcases hz with hz|hz <;> linarith [hh.1,hh.2]
    | some u =>
      rcases u with ⟨i,b⟩
      cases v with
      | none =>
        have hh := hin i b
        change point (some (i,b))=z at he
        rcases hz with hz|hz <;> linarith [hh.1,hh.2]
      | some v =>
        rcases v with ⟨j,d⟩
        have hij : i=j := by
          by_contra hn
          have hne : i.val.val≠j.val.val := by
            intro hh; apply hn; apply Subtype.ext; apply Fin.ext; exact hh
          rcases lt_or_gt_of_ne hne with hh|hh
          · have horder : r ⟨i.val.val+1,by omega⟩≤r ⟨j.val.val,by omega⟩ :=
              hr.monotone (show (⟨i.val.val+1,by omega⟩:Fin n)≤⟨j.val.val,by omega⟩ by exact hh)
            linarith [(interval i b).2,(interval j d).1]
          · have horder : r ⟨j.val.val+1,by omega⟩≤r ⟨i.val.val,by omega⟩ :=
              hr.monotone (show (⟨j.val.val+1,by omega⟩:Fin n)≤⟨i.val.val,by omega⟩ by exact hh)
            linarith [(interval j d).2,(interval i b).1]
        subst j
        cases b <;> cases d <;> try rfl
        · change L i=R i at he
          linarith [hL₂ i,hR₁ i]
        · change R i=L i at he
          linarith [hL₂ i,hR₁ i]
  have hmem : range point ⊆ {x | f x=c} := by
    rintro x ⟨o,rfl⟩
    cases o with
    | none => exact hzc
    | some o =>
      rcases o with ⟨i,b⟩
      cases b
      · exact hL₃ i
      · exact hR₃ i
  have hcard := Set.ncard_le_ncard hmem (h c).1
  rw [Set.ncard_range_of_injective hinj,(h c).2] at hcard
  simp at hcard
  omega

theorem ex20_d : Ex20dTarget := by
  intro n he
  rintro ⟨f,hf,h⟩
  have hn : 0<n := by
    by_contra! hn
    have hz : n=0 := by omega
    have hpos : 0<({x : ℝ | f x=f 0} : Set ℝ).ncard :=
      (Set.ncard_pos (h (f 0)).1).2 ⟨0,rfl⟩
    rw [(h (f 0)).2,hz] at hpos
    omega
  let S : Set ℝ := {x | f x=0}
  let T := (h 0).1.toFinset
  have hT : T.card=n := by
    rw [←Set.ncard_eq_toFinset_card S (h 0).1]
    exact (h 0).2
  let r := T.orderEmbOfFin hT
  have hr : StrictMono r := r.strictMono
  have hroot : ∀ i, f (r i)=0 := by
    intro i
    have hh := T.orderEmbOfFin_mem hT i
    change r i∈S
    exact (Set.Finite.mem_toFinset (h 0).1).mp hh
  have hmid : ∀ i : Fin (n-1), f ((r ⟨i.val,by omega⟩+r ⟨i.val+1,by omega⟩)/2)≠0 := by
    intro i hz
    let m := (r ⟨i.val,by omega⟩+r ⟨i.val+1,by omega⟩)/2
    have hm : m ∈ (T : Set ℝ) := (Set.Finite.mem_toFinset _).2 hz
    have hrange := T.range_orderEmbOfFin hT
    rw [←hrange] at hm
    obtain ⟨j,hj⟩ := hm
    have hh := hr (show (⟨i.val,by omega⟩:Fin n)<⟨i.val+1,by omega⟩ by exact Nat.lt_succ_self _)
    have hlt : r ⟨i.val,by omega⟩<r j := by rw [hj]; dsimp [m]; linarith
    have hgt : r j<r ⟨i.val+1,by omega⟩ := by rw [hj]; dsimp [m]; linarith
    have h₁ := hr.lt_iff_lt.mp hlt
    have h₂ := hr.lt_iff_lt.mp hgt
    change i.val < j.val at h₁
    change j.val < i.val+1 at h₂
    omega
  let mid : Fin (n-1) → ℝ := fun i => (r ⟨i.val,by omega⟩+r ⟨i.val+1,by omega⟩)/2
  let P := Finset.univ.filter (fun i : Fin (n-1) => 0<f (mid i))
  let N := Finset.univ.filter (fun i : Fin (n-1) => ¬0<f (mid i))
  have hcards : P.card+N.card=n-1 := by
    dsimp [P,N]
    rw [Finset.card_filter_add_card_filter_not]
    simp
  obtain ⟨k,hk⟩ := he
  by_cases hp : n≤2*P.card
  · exact too_many_positive_gaps hn hf h r hr hroot P hp
      (fun i hi => (Finset.mem_filter.mp hi).2)
  · have hN : n≤2*N.card := by omega
    apply too_many_positive_gaps (f:=fun x => -f x) hn hf.neg (exactlyNFibers_neg h) r hr
      (fun i => by simp [hroot]) N hN
    intro i hi
    have hh := (Finset.mem_filter.mp hi).2
    change 0< -f (mid i)
    have hne : f (mid i)≠0 := hmid i
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hh) hne)


-- Explicit boundedness/attainment classification for all interval cases.
theorem extrema_imply_bounds {f : ℝ → ℝ} {D : Set ℝ}
    (hmax : AttainsMax f D) (hmin : AttainsMin f D) :
    UpperBounded f D ∧ LowerBounded f D := by
  obtain ⟨x,hx,H⟩ := hmax
  obtain ⟨y,hy,K⟩ := hmin
  exact ⟨⟨f x,H⟩,⟨f y,K⟩⟩

theorem empty_interval_extrema (f : ℝ → ℝ) (D : Set ℝ) (hD : D=∅) :
    UpperBounded f D ∧ LowerBounded f D ∧ ¬AttainsMax f D ∧ ¬AttainsMin f D := by
  subst D
  refine ⟨⟨0,by simp⟩,⟨0,by simp⟩,?_,?_⟩ <;> rintro ⟨y,hy,_⟩ <;> simp at hy

theorem ex1v_empty (a : ℝ) (ha : a≤ -1) :
    UpperBounded (ex1v a) (Ioo (-a-1) (a+1)) ∧
    LowerBounded (ex1v a) (Ioo (-a-1) (a+1)) ∧
    ¬AttainsMax (ex1v a) (Ioo (-a-1) (a+1)) ∧
    ¬AttainsMin (ex1v a) (Ioo (-a-1) (a+1)) :=
  empty_interval_extrema _ _ (Ioo_eq_empty (by linarith))

theorem ex1vi_empty (a : ℝ) (ha : a< -1) :
    UpperBounded (ex1vi a) (Icc (-a-1) (a+1)) ∧
    LowerBounded (ex1vi a) (Icc (-a-1) (a+1)) ∧
    ¬AttainsMax (ex1vi a) (Icc (-a-1) (a+1)) ∧
    ¬AttainsMin (ex1vi a) (Icc (-a-1) (a+1)) :=
  empty_interval_extrema _ _ (Icc_eq_empty (by linarith))

theorem ex1_nonpositive_interval_empty (f : ℝ → ℝ) (a : ℝ) (ha : a<0) :
    UpperBounded f (Icc 0 a) ∧ LowerBounded f (Icc 0 a) ∧
    ¬AttainsMax f (Icc 0 a) ∧ ¬AttainsMin f (Icc 0 a) :=
  empty_interval_extrema _ _ (Icc_eq_empty (not_le.mpr ha))

theorem ex1_negative_cube_interval_empty (f : ℝ → ℝ) (a : ℝ) (ha : a<0) :
    UpperBounded f (Icc 0 (a^3)) ∧ LowerBounded f (Icc 0 (a^3)) ∧
    ¬AttainsMax f (Icc 0 (a^3)) ∧ ¬AttainsMin f (Icc 0 (a^3)) :=
  ex1_nonpositive_interval_empty f (a^3) (by
    have h := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha.ne) ha
    simpa [pow_succ] using h)

-- Exactly four functions in Exercise 7, not merely an upper bound.
theorem ex7_iff (f : ℝ → ℝ) :
    (Continuous f ∧ ∀ x, f x^2=x^2) ↔
    f=id ∨ f=(fun x => -x) ∨ f=abs ∨ f=(fun x => -|x|) := by
  constructor
  · exact fun h => ex7 h.1 h.2
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨continuous_id,fun x => rfl⟩
    · exact ⟨continuous_neg,fun x => by ring⟩
    · exact ⟨continuous_abs,fun x => sq_abs x⟩
    · exact ⟨continuous_abs.neg,fun x => by rw [neg_sq,sq_abs]⟩

theorem ex7_four_distinct :
    ({id, (fun x : ℝ => -x), abs, (fun x : ℝ => -|x|)} : Set (ℝ → ℝ)).ncard=4 := by
  have h₁ : (id : ℝ → ℝ)≠fun x => -x := by
    intro h; have hh := congrFun h 1; norm_num at hh
  have h₂ : (id : ℝ → ℝ)≠abs := by
    intro h; have hh := congrFun h (-1); norm_num at hh
  have h₃ : (id : ℝ → ℝ)≠fun x => -|x| := by
    intro h; have hh := congrFun h 1; norm_num at hh
  have h₄ : (fun x : ℝ => -x)≠abs := by
    intro h; have hh := congrFun h 1; norm_num at hh
  have h₅ : (fun x : ℝ => -x)≠fun x => -|x| := by
    intro h; have hh := congrFun h (-1); norm_num at hh
  have h₆ : (abs : ℝ → ℝ)≠fun x => -|x| := by
    intro h; have hh := congrFun h 1; norm_num at hh
  simp [Set.ncard_insert_of_notMem,h₁,h₂,h₃,h₄,h₅,h₆]

theorem ex13_a : ¬ContinuousOn sineReciprocal (Icc (-1) 1) ∧
    ∀ u∈Icc (-1:ℝ) 1, ∀ v∈Icc (-1:ℝ) 1, ∀ c : ℝ,
      sineReciprocal u≤c → c≤sineReciprocal v →
      ∃ x∈Icc (min u v) (max u v), sineReciprocal x=c := by
  refine ⟨?_,fun u _ v _ c hu hv => sineReciprocal_darboux u v c hu hv⟩
  intro h
  exact sineReciprocal_not_continuous (h 0 (by norm_num))


end Exercises
end
end Spivak.Calculus.Chapter07

#print axioms Spivak.Calculus.Chapter07.theorem1
#print axioms Spivak.Calculus.Chapter07.theorem3
#print axioms Spivak.Calculus.Chapter07.theorem9
#print axioms Spivak.Calculus.Chapter07.theorem11
#print axioms Spivak.Calculus.Chapter07.Exercises.ex4_b
#print axioms Spivak.Calculus.Chapter07.Exercises.ex13_c
#print axioms Spivak.Calculus.Chapter07.Exercises.ex19_a
#print axioms Spivak.Calculus.Chapter07.Exercises.ex20_b

#print axioms Spivak.Calculus.Chapter07.Exercises.ex20_c
#print axioms Spivak.Calculus.Chapter07.Exercises.ex20_d
