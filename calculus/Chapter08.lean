import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Algebra.Module.Rat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.ByContra

/-!
# Chapter 8. Least Upper Bounds
Michael Spivak, Calculus, pp. 131–144, including the appendix on uniform continuity.
P13 is proved from Mathlib's conditionally complete ordered-field structure on
the real numbers. The three main results are derived using supremum arguments.
Positive natural indices are used for reciprocal sequences.
-/
namespace Spivak.Calculus.Chapter08
open Set Filter Topology
noncomputable section
open Classical
open scoped BigOperators

def Upper (A : Set ℝ) (x : ℝ) := ∀ y∈A, y≤x
def Lower (A : Set ℝ) (x : ℝ) := ∀ y∈A, x≤y

theorem upper_iff (A : Set ℝ) (x : ℝ) : Upper A x ↔ x∈upperBounds A := Iff.rfl
theorem lower_iff (A : Set ℝ) (x : ℝ) : Lower A x ↔ x∈lowerBounds A := Iff.rfl

theorem lub_unique {A : Set ℝ} {a b : ℝ} (ha : IsLUB A a) (hb : IsLUB A b) : a=b :=
  le_antisymm (ha.2 hb.1) (hb.2 ha.1)

theorem glb_unique {A : Set ℝ} {a b : ℝ} (ha : IsGLB A a) (hb : IsGLB A b) : a=b :=
  le_antisymm (hb.2 ha.1) (ha.2 hb.1)

theorem empty_bounded_above : BddAbove (∅ : Set ℝ) := ⟨0,by simp⟩
theorem empty_no_lub : ¬∃ x : ℝ, IsLUB ∅ x := by
  rintro ⟨x,hx⟩
  have hh := hx.2 (show x-1∈upperBounds (∅:Set ℝ) by simp)
  linarith

theorem P13 (A : Set ℝ) (hne : A.Nonempty) (hb : BddAbove A) :
    IsLUB A (sSup A) := isLUB_csSup hne hb

theorem infimum_exists (A : Set ℝ) (hne : A.Nonempty) (hb : BddBelow A) :
    IsGLB A (sInf A) := isGLB_csInf hne hb

theorem sup_approx {A : Set ℝ} (hne : A.Nonempty) (hb : BddAbove A)
    (ε : ℝ) (he : 0<ε) : ∃ x∈A, sSup A-ε<x := by
  exact exists_lt_of_lt_csSup hne (by linarith)

theorem inf_approx {A : Set ℝ} (hne : A.Nonempty) (hb : BddBelow A)
    (ε : ℝ) (he : 0<ε) : ∃ x∈A, x<sInf A+ε :=
  exists_lt_of_csInf_lt hne (by linarith)

theorem reals_unbounded : ¬BddAbove (univ : Set ℝ) := by
  rintro ⟨M,hM⟩
  have hh := hM (show M+1∈(univ:Set ℝ) from mem_univ _)
  linarith

theorem sup_Ico_zero_one : IsLUB (Ico (0:ℝ) 1) 1 := by
  constructor
  · intro x hx; exact hx.2.le
  · intro y hy
    by_contra! hn
    let x := (max 0 y+1)/2
    have hp : max 0 y<1 := max_lt (by norm_num) hn
    have hx : x∈Ico (0:ℝ) 1 := ⟨by dsimp [x]; linarith [le_max_left (0:ℝ) y],by dsimp [x]; linarith⟩
    have hh := hy hx
    dsimp [x] at hh
    linarith [le_max_right (0:ℝ) y]

-- Relative local continuity estimates, valid also at the endpoints.
theorem local_bound {f : ℝ → ℝ} {D : Set ℝ} {a : ℝ}
    (hf : ContinuousWithinAt f D a) :
    ∃ δ > 0, ∀ x∈D, |x-a| < δ → |f x-f a| < 1 := by
  obtain ⟨δ,hd,H⟩ := Metric.continuousWithinAt_iff.mp hf 1 one_pos
  exact ⟨δ,hd,fun x hx hxd => by simpa [Real.dist_eq] using H hx (by simpa [Real.dist_eq] using hxd)⟩

theorem theorem1 {f : ℝ → ℝ} {a : ℝ} (hf : ContinuousAt f a) :
    ∃ δ > 0, ∃ M : ℝ, ∀ x∈Ioo (a-δ) (a+δ), |f x| ≤ M := by
  obtain ⟨δ,hd,H⟩ := local_bound (D:=univ) hf.continuousWithinAt
  refine ⟨δ,hd,|f a|+1,fun x hx => ?_⟩
  have hxd : |x-a| < δ := abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hh := abs_add_le (f x-f a) (f a)
  rw [sub_add_cancel] at hh
  linarith [H x (mem_univ _) hxd]

theorem relative_pos {f : ℝ → ℝ} {D : Set ℝ} {a : ℝ}
    (hf : ContinuousWithinAt f D a) (h : 0<f a) :
    ∃ δ > 0, ∀ x∈D, |x-a| < δ → 0<f x := by
  obtain ⟨δ,hd,H⟩ := Metric.continuousWithinAt_iff.mp hf (f a) h
  refine ⟨δ,hd,fun x hx hxd => ?_⟩
  have hh := H hx (by simpa [Real.dist_eq] using hxd)
  rw [Real.dist_eq] at hh
  linarith [(abs_lt.mp hh).1]

theorem relative_neg {f : ℝ → ℝ} {D : Set ℝ} {a : ℝ}
    (hf : ContinuousWithinAt f D a) (h : f a<0) :
    ∃ δ > 0, ∀ x∈D, |x-a| < δ → f x<0 := by
  obtain ⟨δ,hd,H⟩ := relative_pos (f:=fun x => -f x) hf.neg (by linarith)
  exact ⟨δ,hd,fun x hx hxd => by have hh := H x hx hxd; linarith⟩

-- Chapter 7-1: the supremum of the initial interval of negativity.
theorem IVT_sup {f : ℝ → ℝ} {a b : ℝ} (hab : a≤b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a<0) (hb : 0<f b) :
    ∃ z∈Icc a b, f z=0 ∧ ∀ x∈Icc a b, x<z → f x<0 := by
  let A : Set ℝ := {x∈Icc a b | ∀ y∈Icc a x, f y<0}
  have hA : a∈A := by
    refine ⟨⟨le_rfl,hab⟩,fun y hy => ?_⟩
    have he : y=a := le_antisymm hy.2 hy.1
    simpa [he] using ha
  have hne : A.Nonempty := ⟨a,hA⟩
  have hbd : BddAbove A := ⟨b,fun x hx => hx.1.2⟩
  let α := sSup A
  have hα : α∈Icc a b := ⟨le_csSup hbd hA,csSup_le hne (fun x hx => hx.1.2)⟩
  have hbelow : ∀ x∈Icc a b, x<α → f x<0 := by
    intro x hx hlt
    obtain ⟨y,hy,hxy⟩ := exists_lt_of_lt_csSup hne hlt
    exact hy.2 x ⟨hx.1,hxy.le⟩
  have hz : f α=0 := by
    rcases lt_trichotomy (f α) 0 with hn|he|hp
    · have hαb : α<b := lt_of_le_of_ne hα.2 (by intro he; rw [he] at hn; linarith)
      obtain ⟨δ,hd,H⟩ := relative_neg (hf α hα) hn
      let x := α+min δ (b-α)/2
      have hx : α<x := by dsimp [x]; have : 0<min δ (b-α) := lt_min hd (sub_pos.mpr hαb); linarith
      have hxb : x≤b := by dsimp [x]; linarith [min_le_right δ (b-α)]
      have hxδ : x-α<δ := by dsimp [x]; linarith [min_le_left δ (b-α)]
      have hmem : x∈A := by
        refine ⟨⟨le_trans hα.1 hx.le,hxb⟩,fun y hy => ?_⟩
        have hyD : y∈Icc a b := ⟨hy.1,le_trans hy.2 hxb⟩
        by_cases hya : y<α
        · exact hbelow y hyD hya
        · apply H y hyD
          rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hya))]
          linarith [hy.2]
      have hh := le_csSup hbd hmem
      exact False.elim ((not_lt_of_ge hh) hx)
    · exact he
    · obtain ⟨δ,hd,H⟩ := relative_pos (hf α hα) hp
      obtain ⟨x,hx,hxd⟩ := sup_approx hne hbd δ hd
      have hxl : x≤α := le_csSup hbd hx
      have hh := H x hx.1 (by rw [abs_of_nonpos (sub_nonpos.mpr hxl)]; linarith)
      linarith [hx.2 x ⟨hx.1.1,le_rfl⟩]
  exact ⟨α,hα,hz,hbelow⟩

-- Chapter 7-2: supremum of the interval endpoints on which f is bounded.
theorem bounded_sup {f : ℝ → ℝ} {a b : ℝ} (hab : a≤b)
    (hf : ContinuousOn f (Icc a b)) : ∃ M, ∀ x∈Icc a b, f x≤M := by
  let A : Set ℝ := {x∈Icc a b | ∃ M, ∀ y∈Icc a x, f y≤M}
  have hA : a∈A := by
    refine ⟨⟨le_rfl,hab⟩,f a,fun y hy => ?_⟩
    have he : y=a := le_antisymm hy.2 hy.1
    rw [he]
  have hne : A.Nonempty := ⟨a,hA⟩
  have hbd : BddAbove A := ⟨b,fun x hx => hx.1.2⟩
  let α := sSup A
  have hα : α∈Icc a b := ⟨le_csSup hbd hA,csSup_le hne (fun x hx => hx.1.2)⟩
  obtain ⟨δ,hd,H⟩ := local_bound (hf α hα)
  obtain ⟨u,hu,huδ⟩ := sup_approx hne hbd δ hd
  have huα : u≤α := le_csSup hbd hu
  obtain ⟨M,hM⟩ := hu.2
  let v := min b (α+δ/2)
  have hvα : α≤v := le_min hα.2 (by linarith)
  have hvb : v≤b := min_le_left ..
  have hvδ : v-α<δ := by dsimp [v]; linarith [min_le_right b (α+δ/2)]
  have hvA : v∈A := by
    refine ⟨⟨le_trans hα.1 hvα,hvb⟩,max M (f α+1),fun y hy => ?_⟩
    by_cases hyu : y≤u
    · exact le_trans (hM y ⟨hy.1,hyu⟩) (le_max_left ..)
    · have hyD : y∈Icc a b := ⟨hy.1,le_trans hy.2 hvb⟩
      have hya : |y-α| < δ := abs_lt.mpr ⟨by linarith,by linarith [hy.2]⟩
      exact le_trans (by have hh := (abs_lt.mp (H y hyD hya)).2; linarith) (le_max_right ..)
  have hvle : v≤α := le_csSup hbd hvA
  have hαb : α=b := by
    by_contra hn
    have hh : α<b := lt_of_le_of_ne hα.2 hn
    have hv : α<v := lt_min hh (by linarith)
    exact (not_lt_of_ge hvle) hv
  have hve : v=b := by dsimp [v]; rw [hαb,min_eq_left (by linarith)]
  rw [hve] at hvA
  exact hvA.2

-- Chapter 7-3: reciprocal contradiction if the supremum is not attained.
theorem extrema_sup {f : ℝ → ℝ} {a b : ℝ} (hab : a≤b)
    (hf : ContinuousOn f (Icc a b)) : ∃ y∈Icc a b, ∀ x∈Icc a b, f x≤f y := by
  let A := f '' Icc a b
  have hne : A.Nonempty := ⟨f a,mem_image_of_mem _ ⟨le_rfl,hab⟩⟩
  obtain ⟨M,hM⟩ := bounded_sup hab hf
  have hbd : BddAbove A := ⟨M,by rintro _ ⟨x,hx,rfl⟩; exact hM x hx⟩
  let α := sSup A
  by_cases h : ∃ y∈Icc a b, f y=α
  · obtain ⟨y,hy,he⟩ := h
    exact ⟨y,hy,fun x hx => he ▸ le_csSup hbd (mem_image_of_mem f hx)⟩
  · have hn : ∀ x∈Icc a b, α-f x≠0 := by
      intro x hx he; apply h; exact ⟨x,hx,by linarith⟩
    have hg : ContinuousOn (fun x => 1/(α-f x)) (Icc a b) :=
      continuousOn_const.div (continuousOn_const.sub hf) hn
    obtain ⟨N,hN⟩ := bounded_sup hab hg
    obtain ⟨t,ht,hlt⟩ := sup_approx hne hbd (1/(|N|+1)) (by positivity)
    obtain ⟨x,hx,rfl⟩ := ht
    have hpos : 0<α-f x := lt_of_le_of_ne (sub_nonneg.mpr (le_csSup hbd (mem_image_of_mem f hx))) (Ne.symm (hn x hx))
    have h₁ := (lt_div_iff₀ (by positivity : 0 < |N|+1)).mp (show α-f x<1/(|N|+1) by linarith)
    have h₂ := (div_le_iff₀ hpos).mp (hN x hx)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self N) hpos.le]

-- Archimedean property derived directly using the supremum.
theorem theorem2 : ¬BddAbove (range (fun n : ℕ => (n:ℝ))) := by
  intro hb
  let A := range (fun n : ℕ => (n:ℝ))
  have hne : A.Nonempty := ⟨0,⟨0,by simp⟩⟩
  let α := sSup A
  have hu : α-1∈upperBounds A := by
    rintro _ ⟨n,rfl⟩
    have hh := le_csSup hb (show ((n+1:ℕ):ℝ)∈A from ⟨n+1,rfl⟩)
    push_cast at hh
    linarith
  have hh := (P13 A hne hb).2 hu
  linarith

theorem theorem3 (ε : ℝ) (he : 0<ε) : ∃ n : ℕ, 0<n ∧ 1/(n:ℝ)<ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have hnp : 0<(n:ℝ) := lt_trans (by positivity) hn
  refine ⟨n,by exact_mod_cast hnp,?_⟩
  apply (div_lt_iff₀ hnp).2
  have hh := (div_lt_iff₀ he).mp hn
  nlinarith


namespace Exercises

-- 1: sets in the order shown in the text.
def A1 : Set ℝ := range (fun n : ℕ => 1/(n+1:ℝ))
def A2 : Set ℝ := {x | ∃ n : ℤ, n≠0 ∧ x=1/(n:ℝ)}
def A3 : Set ℝ := insert 0 (range (fun n : ℕ => (1/(n+1:ℝ))^2))
def A4 : Set ℝ := {x∈Icc (0:ℝ) 2 | ∃ q : ℚ, (q:ℝ)=x}
def A5 : Set ℝ := {x | 0≤x^2+x+1}
def A6 : Set ℝ := {x | x^2+x-1<0}
def A7 : Set ℝ := {x | x<0 ∧ x^2+x-1<0}
def A8 : Set ℝ := range (fun n : ℕ => 1/(n+1:ℝ)+(-1:ℝ)^(n+1))
def rootL : ℝ := (-1-Real.sqrt 5)/2
def rootR : ℝ := (-1+Real.sqrt 5)/2

theorem lower_from_approx {A : Set ℝ} {a : ℝ} (h : ∀ x∈A, a≤x)
    (ha : ∀ ε>0, ∃ x∈A, x<a+ε) : IsGLB A a := by
  refine ⟨fun x hx => h x hx,fun b hb => ?_⟩
  by_contra! hn
  obtain ⟨x,hx,hlt⟩ := ha (b-a) (by linarith)
  linarith [hb hx]

theorem upper_from_approx {A : Set ℝ} {a : ℝ} (h : ∀ x∈A, x≤a)
    (ha : ∀ ε>0, ∃ x∈A, a-ε<x) : IsLUB A a := by
  refine ⟨fun x hx => h x hx,fun b hb => ?_⟩
  by_contra! hn
  obtain ⟨x,hx,hlt⟩ := ha (a-b) (by linarith)
  linarith [hb hx]

theorem A1_bounds : IsLUB A1 1 ∧ IsGLB A1 0 ∧ (1:ℝ)∈A1 ∧ (0:ℝ)∉A1 := by
  have h1 : (1:ℝ)∈A1 := ⟨0,by norm_num⟩
  have hb : ∀ x∈A1, x≤1 := by
    rintro x ⟨n,rfl⟩
    apply (div_le_iff₀ (by positivity)).2
    norm_num
  refine ⟨⟨fun x hx => hb x hx,fun _ hy => hy h1⟩,?_,h1,?_⟩
  · apply lower_from_approx
    · rintro x ⟨n,rfl⟩; positivity
    · intro ε he
      obtain ⟨n,hn,hh⟩ := theorem3 ε he
      refine ⟨1/(n+1:ℝ),⟨n,rfl⟩,?_⟩
      rw [zero_add]
      have hp : 0<(n:ℝ) := by exact_mod_cast hn
      exact lt_of_le_of_lt (one_div_le_one_div_of_le hp (by linarith)) hh
  · rintro ⟨n,hn⟩
    have h : 0<1/(n+1:ℝ) := by positivity
    linarith

theorem A2_bounds : IsLUB A2 1 ∧ IsGLB A2 (-1) ∧ (1:ℝ)∈A2 ∧ (-1:ℝ)∈A2 := by
  have h1 : (1:ℝ)∈A2 := ⟨1,by norm_num,by norm_num⟩
  have hm : (-1:ℝ)∈A2 := ⟨-1,by norm_num,by norm_num⟩
  have hb : ∀ x∈A2, |x| ≤ 1 := by
    rintro x ⟨n,hn,rfl⟩
    have h : (1:ℤ)≤|n| := by
      rcases lt_or_gt_of_ne hn with h|h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    rw [abs_div,abs_one]
    apply (div_le_iff₀ (by exact abs_pos.mpr (by exact_mod_cast hn))).2
    rw [one_mul]
    exact_mod_cast h
  exact ⟨⟨fun x hx => (abs_le.mp (hb x hx)).2,fun _ h => h h1⟩,
    ⟨fun x hx => (abs_le.mp (hb x hx)).1,fun _ h => h hm⟩,h1,hm⟩

theorem A3_bounds : IsLUB A3 1 ∧ IsGLB A3 0 ∧ (1:ℝ)∈A3 ∧ (0:ℝ)∈A3 := by
  have h1 : (1:ℝ)∈A3 := Or.inr ⟨0,by norm_num⟩
  have h0 : (0:ℝ)∈A3 := Or.inl rfl
  have hb : ∀ x∈A3, 0≤x ∧ x≤1 := by
    rintro x (rfl|⟨n,rfl⟩)
    · norm_num
    · have h : 1/(n+1:ℝ)≤1 := A1_bounds.1.1 ⟨n,rfl⟩
      exact ⟨sq_nonneg _,by nlinarith [mul_nonneg (show 0≤1-1/(n+1:ℝ) by linarith) (show 0≤1+1/(n+1:ℝ) by positivity)]⟩
  exact ⟨⟨fun x hx => (hb x hx).2,fun _ h => h h1⟩,
    ⟨fun x hx => (hb x hx).1,fun _ h => h h0⟩,h1,h0⟩

theorem A4_bounds : IsLUB A4 2 ∧ IsGLB A4 0 ∧ (2:ℝ)∈A4 ∧ (0:ℝ)∈A4 := by
  have h2 : (2:ℝ)∈A4 := ⟨by norm_num,⟨2,by norm_num⟩⟩
  have h0 : (0:ℝ)∈A4 := ⟨by norm_num,⟨0,by norm_num⟩⟩
  exact ⟨⟨fun x hx => hx.1.2,fun _ h => h h2⟩,⟨fun x hx => hx.1.1,fun _ h => h h0⟩,h2,h0⟩

theorem A5_eq_univ : A5=univ := by
  ext x
  simp only [A5,mem_setOf_eq,mem_univ,iff_true]
  nlinarith [sq_nonneg (x+1/2)]

theorem A5_unbounded : ¬BddAbove A5 ∧ ¬BddBelow A5 := by
  rw [A5_eq_univ]
  refine ⟨reals_unbounded,?_⟩
  rintro ⟨M,hM⟩
  have hh := hM (show M-1∈(univ:Set ℝ) from mem_univ _)
  linarith

theorem roots_order : rootL<0 ∧ 0<rootR := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
  have hp := Real.sqrt_nonneg 5
  have ht : (1:ℝ)<Real.sqrt 5 := by nlinarith
  unfold rootL rootR
  constructor <;> linarith

theorem A6_interval : A6=Ioo rootL rootR := by
  ext x
  change x^2+x-1<0 ↔ rootL<x ∧ x<rootR
  have hs := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
  have hp := Real.sqrt_nonneg 5
  have hfac : x^2+x-1=(x-rootL)*(x-rootR) := by unfold rootL rootR; nlinarith
  rw [hfac]
  constructor
  · intro h
    rcases mul_neg_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact ⟨sub_pos.mp h₁,sub_neg.mp h₂⟩
    · exfalso
      have hh := roots_order
      linarith
  · rintro ⟨h₁,h₂⟩
    exact mul_neg_of_pos_of_neg (sub_pos.mpr h₁) (sub_neg.mpr h₂)

theorem A7_interval : A7=Ioo rootL 0 := by
  ext x
  change x<0 ∧ x∈A6 ↔ rootL<x ∧ x<0
  rw [A6_interval]
  constructor
  · rintro ⟨h,hh⟩; exact ⟨hh.1,h⟩
  · rintro ⟨h,h'⟩; exact ⟨h',h,lt_trans h' roots_order.2⟩

theorem open_interval_bounds (a b : ℝ) (hab : a<b) :
    IsLUB (Ioo a b) b ∧ IsGLB (Ioo a b) a ∧ b∉Ioo a b ∧ a∉Ioo a b := by
  refine ⟨?_,?_,by simp,by simp⟩
  · apply upper_from_approx (fun x hx => hx.2.le)
    intro ε he
    let x := (max a (b-ε)+b)/2
    have h : max a (b-ε)<b := max_lt hab (by linarith)
    exact ⟨x,⟨by dsimp [x]; linarith [le_max_left a (b-ε)],by dsimp [x]; linarith⟩,
      by dsimp [x]; linarith [le_max_right a (b-ε)]⟩
  · apply lower_from_approx (fun x hx => hx.1.le)
    intro ε he
    let x := (min b (a+ε)+a)/2
    have h : a<min b (a+ε) := lt_min hab (by linarith)
    exact ⟨x,⟨by dsimp [x]; linarith,by dsimp [x]; linarith [min_le_left b (a+ε)]⟩,
      by dsimp [x]; linarith [min_le_right b (a+ε)]⟩

theorem A6_bounds : IsLUB A6 rootR ∧ IsGLB A6 rootL ∧ rootR∉A6 ∧ rootL∉A6 := by
  rw [A6_interval]
  exact open_interval_bounds _ _ (lt_trans roots_order.1 roots_order.2)
theorem A7_bounds : IsLUB A7 0 ∧ IsGLB A7 rootL ∧ (0:ℝ)∉A7 ∧ rootL∉A7 := by
  rw [A7_interval]
  exact open_interval_bounds _ _ roots_order.1

theorem A8_bounds : IsLUB A8 (3/2) ∧ IsGLB A8 (-1) ∧ (3/2:ℝ)∈A8 ∧ (-1:ℝ)∉A8 := by
  have hmax : (3/2:ℝ)∈A8 := ⟨1,by norm_num⟩
  have hneg : ∀ n : ℕ, 0<1/(n+1:ℝ)+(-1:ℝ)^(n+1)+1 := by
    intro n
    have hh : (-1:ℝ)≤(-1:ℝ)^(n+1) := by
      have ht := neg_abs_le ((-1:ℝ)^(n+1))
      simpa [abs_pow] using ht
    linarith [show 0<1/(n+1:ℝ) by positivity]
  refine ⟨?_,?_,hmax,?_⟩
  · constructor
    · rintro x ⟨n,rfl⟩
      cases n with
      | zero => norm_num
      | succ n =>
        have hb : 1/(n+1+1:ℝ)≤1/2 := by
          apply one_div_le_one_div_of_le (by norm_num)
          linarith [show 0≤(n:ℝ) by positivity]
        have hh : (-1:ℝ)^(n+1+1)≤1 := by simpa [abs_pow] using le_abs_self ((-1:ℝ)^(n+1+1))
        push_cast
        linarith
    · intro x hx; exact hx hmax
  · apply lower_from_approx
    · rintro x ⟨n,rfl⟩; linarith [hneg n]
    · intro ε he
      obtain ⟨n,hn,h⟩ := theorem3 ε he
      refine ⟨1/(2*n+1:ℝ)-1,⟨2*n,?_⟩,?_⟩
      · push_cast
        have H : Odd (2*n+1) := ⟨n,rfl⟩
        rw [H.neg_one_pow]
        ring
      · have hp : 0<(n:ℝ) := by exact_mod_cast hn
        have hh := one_div_le_one_div_of_le hp (show (n:ℝ)≤2*n+1 by linarith [show 0≤(n:ℝ) by positivity])
        linarith
  · rintro ⟨n,hn⟩; linarith [hneg n]

-- 2. Duality and the set of lower bounds.
theorem ex2_a (A : Set ℝ) (hne : A.Nonempty) (hb : BddBelow A) :
    ((fun x => -x) '' A).Nonempty ∧ BddAbove ((fun x => -x) '' A) ∧
      IsGLB A (-sSup ((fun x => -x) '' A)) := by
  let B := (fun x : ℝ => -x) '' A
  have hB : B.Nonempty := hne.image _
  obtain ⟨b,hb⟩ := hb
  have hBd : BddAbove B := ⟨-b,by rintro _ ⟨x,hx,rfl⟩; linarith [hb hx]⟩
  refine ⟨hB,hBd,?_⟩
  constructor
  · intro x hx
    have h := le_csSup hBd (show -x∈B from ⟨x,hx,rfl⟩)
    linarith
  · intro x hx
    have h : sSup B≤ -x := csSup_le hB (by rintro _ ⟨y,hy,rfl⟩; linarith [hx hy])
    linarith

theorem ex2_b (A : Set ℝ) (hne : A.Nonempty) (hb : BddBelow A) :
    (lowerBounds A).Nonempty ∧ BddAbove (lowerBounds A) ∧ IsGLB A (sSup (lowerBounds A)) := by
  obtain ⟨a,ha⟩ := hne
  have hbd : BddAbove (lowerBounds A) := ⟨a,fun x hx => hx ha⟩
  refine ⟨hb,hbd,?_⟩
  exact ⟨fun x hx => csSup_le hb (fun y hy => hy hx),fun x hx => le_csSup hbd hx⟩

-- 3 and 4. Extremal zeros and positive intervals.
theorem last_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a≤b) (hf : ContinuousOn f (Icc a b))
    (hne : ∃ x∈Icc a b, f x=0) : ∃ z∈Icc a b, f z=0 ∧ ∀ x∈Icc a b, f x=0 → x≤z := by
  let S : Set ℝ := {x∈Icc a b | f x=0}
  have hc : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x:=(0:ℝ)))
  have hs : IsCompact S := isCompact_Icc.of_isClosed_subset hc (fun x hx => hx.1)
  obtain ⟨z,hz,H⟩ := hs.exists_isMaxOn hne continuousOn_id
  exact ⟨z,hz.1,hz.2,fun x hx he => H ⟨hx,he⟩⟩

theorem first_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a≤b) (hf : ContinuousOn f (Icc a b))
    (hne : ∃ x∈Icc a b, f x=0) : ∃ z∈Icc a b, f z=0 ∧ ∀ x∈Icc a b, f x=0 → z≤x := by
  let S : Set ℝ := {x∈Icc a b | f x=0}
  have hc : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x:=(0:ℝ)))
  have hs : IsCompact S := isCompact_Icc.of_isClosed_subset hc (fun x hx => hx.1)
  obtain ⟨z,hz,H⟩ := hs.exists_isMinOn hne continuousOn_id
  exact ⟨z,hz.1,hz.2,fun x hx he => H ⟨hx,he⟩⟩

theorem ex3_a_last {f : ℝ → ℝ} {a b : ℝ} (hab : a≤b) (hf : ContinuousOn f (Icc a b))
    (ha : f a<0) (hb : 0<f b) : ∃ z∈Icc a b, f z=0 ∧ ∀ x∈Icc a b, f x=0 → x≤z := by
  obtain ⟨x,hx,he,_⟩ := IVT_sup hab hf ha hb
  exact last_zero hab hf ⟨x,hx,he⟩

theorem ex3_b {f : ℝ → ℝ} {a b : ℝ} (hab : a≤b) (hf : ContinuousOn f (Icc a b))
    (ha : f a<0) (hb : 0<f b) :
    let B := {x∈Icc a b | f x<0}
    sSup B∈Icc a b ∧ f (sSup B)=0 := by
  dsimp
  let B : Set ℝ := {x∈Icc a b | f x<0}
  have hne : B.Nonempty := ⟨a,⟨le_rfl,hab⟩,ha⟩
  have hbd : BddAbove B := ⟨b,fun x hx => hx.1.2⟩
  let α := sSup B
  have hα : α∈Icc a b := ⟨le_csSup hbd ⟨⟨le_rfl,hab⟩,ha⟩,csSup_le hne (fun x hx => hx.1.2)⟩
  refine ⟨hα,?_⟩
  rcases lt_trichotomy (f α) 0 with hn|he|hp
  · have hαb : α<b := lt_of_le_of_ne hα.2 (by intro he; rw [he] at hn; linarith)
    obtain ⟨δ,hd,H⟩ := relative_neg (hf α hα) hn
    let x := α+min δ (b-α)/2
    have hmin : 0<min δ (b-α) := lt_min hd (sub_pos.mpr hαb)
    have hx : α<x := by dsimp [x]; linarith
    have hxb : x≤b := by dsimp [x]; linarith [min_le_right δ (b-α)]
    have hxD : x∈Icc a b := ⟨le_trans hα.1 hx.le,hxb⟩
    have hxd : |x-α| < δ := by rw [abs_of_pos (sub_pos.mpr hx)]; dsimp [x]; linarith [min_le_left δ (b-α)]
    have hh := le_csSup hbd (show x∈B from ⟨hxD,H x hxD hxd⟩)
    linarith
  · exact he
  · obtain ⟨δ,hd,H⟩ := relative_pos (hf α hα) hp
    obtain ⟨x,hx,hxd⟩ := sup_approx hne hbd δ hd
    have hxl : x≤α := le_csSup hbd hx
    have hh := H x hx.1 (by rw [abs_of_nonpos (sub_nonpos.mpr hxl)]; linarith)
    linarith [hx.2]

theorem ex4_a {f : ℝ → ℝ} {a b x₀ : ℝ} (hf : ContinuousOn f (Icc a b))
    (ha : f a=0) (hb : f b=0) (hx : x₀∈Icc a b) (hp : 0<f x₀) :
    ∃ c d, a≤c ∧ c<x₀ ∧ x₀<d ∧ d≤b ∧ f c=0 ∧ f d=0 ∧ ∀ x∈Ioo c d, 0<f x := by
  have hleft : Icc a x₀ ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
  have hright : Icc x₀ b ⊆ Icc a b := Icc_subset_Icc hx.1 le_rfl
  obtain ⟨c,hc,hcz,Hc⟩ := last_zero hx.1 (hf.mono hleft) ⟨a,⟨le_rfl,hx.1⟩,ha⟩
  obtain ⟨d,hd,hdz,Hd⟩ := first_zero hx.2 (hf.mono hright) ⟨b,⟨hx.2,le_rfl⟩,hb⟩
  have hc' : c<x₀ := lt_of_le_of_ne hc.2 (by intro h; rw [h] at hcz; linarith)
  have hd' : x₀<d := lt_of_le_of_ne hd.1 (by intro h; rw [←h] at hdz; linarith)
  refine ⟨c,d,hc.1,hc',hd',hd.2,hcz,hdz,fun x hx' => ?_⟩
  by_contra! hn
  rcases le_total x x₀ with h|h
  · obtain ⟨y,hy,he⟩ := intermediate_value_Icc h (hf.mono (Icc_subset_Icc (le_trans hc.1 hx'.1.le) hx.2)) (show 0∈Icc (f x) (f x₀) from ⟨hn,hp.le⟩)
    have hh := Hc y ⟨le_trans (le_trans hc.1 hx'.1.le) hy.1,hy.2⟩ he
    linarith [hy.1,hx'.1]
  · obtain ⟨y,hy,he⟩ := intermediate_value_Icc' h (hf.mono (Icc_subset_Icc hx.1 (le_trans hx'.2.le hd.2))) (show 0∈Icc (f x) (f x₀) from ⟨hn,hp.le⟩)
    have hh := Hd y ⟨hy.1,le_trans hy.2 (le_trans hx'.2.le hd.2)⟩ he
    linarith [hy.2,hx'.2]

-- 5. Archimedean density arguments.
theorem ex5_a (x y : ℝ) (h : 1<y-x) : ∃ k : ℤ, x<k ∧ (k:ℝ)<y := by
  refine ⟨⌊x⌋+1,?_⟩
  push_cast
  exact ⟨Int.lt_floor_add_one x,by linarith [Int.floor_le x]⟩
theorem ex5_b (x y : ℝ) (h : x<y) : ∃ q : ℚ, x<q ∧ (q:ℝ)<y :=
  exists_rat_btwn h
theorem ex5_c (r s : ℚ) (h : r<s) : ∃ x : ℝ, Irrational x ∧ (r:ℝ)<x ∧ x<(s:ℝ) :=
  exists_irrational_btwn (by exact_mod_cast h)
theorem ex5_d (x y : ℝ) (h : x<y) : ∃ z : ℝ, Irrational z ∧ x<z ∧ z<y :=
  exists_irrational_btwn h

-- 6. Dense-set uniqueness and inequality.
theorem ex6_b {f g : ℝ → ℝ} {A : Set ℝ} (hA : Dense A) (hf : Continuous f) (hg : Continuous g)
    (h : EqOn f g A) : f=g := by
  funext x
  have hc : IsClosed {x | f x=g x} := isClosed_eq hf hg
  have hs : A⊆{x | f x=g x} := h
  have hh := closure_minimal hs hc
  rw [hA.closure_eq] at hh
  exact hh (mem_univ x)
theorem ex6_a {f : ℝ → ℝ} {A : Set ℝ} (hA : Dense A) (hf : Continuous f)
    (h : ∀ x∈A, f x=0) : ∀ x, f x=0 := by
  have he := ex6_b hA hf continuous_const (g:=fun _ => 0) h
  intro x
  exact congrFun he x
theorem ex6_c {f g : ℝ → ℝ} {A : Set ℝ} (hA : Dense A) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x∈A, g x≤f x) : ∀ x, g x≤f x := by
  have hc : IsClosed {x | g x≤f x} := isClosed_le hg hf
  have hh := closure_minimal (show A⊆{x | g x≤f x} from h) hc
  rw [hA.closure_eq] at hh
  exact fun x => hh (mem_univ x)

-- 7. Continuous Cauchy functional equation.
theorem ex7 (f : ℝ → ℝ) (hf : Continuous f) (hadd : ∀ x y, f (x+y)=f x+f y) :
    ∃ c : ℝ, ∀ x, f x=c*x := by
  have hz : f 0=0 := by have h:=hadd 0 0; simp at h; linarith
  let F : ℝ →+ ℝ := {toFun := f, map_zero' := hz, map_add' := hadd}
  refine ⟨f 1,?_⟩
  have he : EqOn f (fun x => f 1*x) (range (fun q : ℚ => (q:ℝ))) := by
    rintro x ⟨q,rfl⟩
    change F (q:ℝ)=F 1*(q:ℝ)
    have hh := map_rat_smul F q (1:ℝ)
    simpa [Rat.smul_def,mul_comm] using hh
  have H := ex6_b Rat.denseRange_cast hf (by fun_prop) he
  exact fun x => congrFun H x

-- 8. Monotone one-sided limits and Darboux continuity.
theorem ex8_a (f : ℝ → ℝ) (hf : Monotone f) (a : ℝ) :
    Tendsto f (𝓝[<] a) (𝓝 (sSup (f '' Iio a))) ∧
      Tendsto f (𝓝[>] a) (𝓝 (sInf (f '' Ioi a))) :=
  ⟨hf.tendsto_nhdsLT a,hf.tendsto_nhdsGT a⟩

theorem ex8_b {f : ℝ → ℝ} (hf : Monotone f) {a l : ℝ}
    (h : Tendsto f (𝓝[≠] a) (𝓝 l)) : f a=l := by
  have hL : Tendsto f (𝓝[<] a) (𝓝 l) := h.mono_left (nhdsWithin_mono _ (by intro x hx; simp; exact (show x<a from hx).ne))
  have hR : Tendsto f (𝓝[>] a) (𝓝 l) := h.mono_left (nhdsWithin_mono _ (by intro x hx; simp; exact (show a<x from hx).ne'))
  have h₁ := tendsto_nhds_unique (hf.tendsto_nhdsLT a) hL
  have h₂ := tendsto_nhds_unique (hf.tendsto_nhdsGT a) hR
  have hle : sSup (f '' Iio a)≤f a := csSup_le ((nonempty_Iio).image _) (by rintro _ ⟨x,hx,rfl⟩; exact hf hx.le)
  have hge : f a≤sInf (f '' Ioi a) := le_csInf ((nonempty_Ioi).image _) (by rintro _ ⟨x,hx,rfl⟩; exact hf hx.le)
  linarith

def Darboux (f : ℝ → ℝ) := ∀ a b c : ℝ, a≤b → f a≤c → c≤f b → ∃ x∈Icc a b, f x=c

theorem ex8_c {f : ℝ → ℝ} (hf : Monotone f) (hd : Darboux f) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have hL : sSup (f '' Iio a)=f a := by
    have hbd : BddAbove (f '' Iio a) := ⟨f a,by rintro _ ⟨x,hx,rfl⟩; exact hf hx.le⟩
    have hle : sSup (f '' Iio a)≤f a := csSup_le (nonempty_Iio.image _) (by rintro _ ⟨x,hx,rfl⟩; exact hf hx.le)
    apply le_antisymm hle
    by_contra! hn
    let c := (sSup (f '' Iio a)+f a)/2
    have hca : c<f a := by dsimp [c]; linarith
    have hcl : sSup (f '' Iio a)<c := by dsimp [c]; linarith
    have hlow : f (a-1)≤c := le_trans (le_csSup hbd ⟨a-1,by simp,rfl⟩) hcl.le
    obtain ⟨x,hx,he⟩ := hd (a-1) a c (by linarith) hlow hca.le
    have hxa : x<a := lt_of_le_of_ne hx.2 (by intro hh; rw [hh] at he; linarith)
    have hh := le_csSup hbd (show f x∈f '' Iio a from ⟨x,hxa,rfl⟩)
    linarith
  have hR : sInf (f '' Ioi a)=f a := by
    have hbd : BddBelow (f '' Ioi a) := ⟨f a,by rintro _ ⟨x,hx,rfl⟩; exact hf hx.le⟩
    have hge : f a≤sInf (f '' Ioi a) := le_csInf (nonempty_Ioi.image _) (by rintro _ ⟨x,hx,rfl⟩; exact hf hx.le)
    apply le_antisymm _ hge
    by_contra! hn
    let c := (sInf (f '' Ioi a)+f a)/2
    have hca : f a<c := by dsimp [c]; linarith
    have hcl : c<sInf (f '' Ioi a) := by dsimp [c]; linarith
    have hhigh : c≤f (a+1) := le_trans hcl.le (csInf_le hbd ⟨a+1,by simp,rfl⟩)
    obtain ⟨x,hx,he⟩ := hd a (a+1) c (by linarith) hca.le hhigh
    have hxa : a<x := lt_of_le_of_ne hx.1 (by intro hh; rw [←hh] at he; linarith)
    have hh := csInf_le hbd (show f x∈f '' Ioi a from ⟨x,hxa,rfl⟩)
    linarith
  have hl := hf.tendsto_nhdsLT a
  have hr := hf.tendsto_nhdsGT a
  rw [hL] at hl
  rw [hR] at hr
  rw [ContinuousAt,←nhdsWithin_univ a]
  have he : (Iio a ∪ ({a}:Set ℝ)) ∪ Ioi a=univ := by ext x; simp
  rw [←he,nhdsWithin_union,nhdsWithin_union,tendsto_sup,tendsto_sup]
  exact ⟨⟨hl,by rw [nhdsWithin_singleton]; exact tendsto_pure_nhds _ _⟩,hr⟩

-- 9. Supremum norm of bounded (not necessarily continuous) functions.
def BoundedOn (f : ℝ → ℝ) (D : Set ℝ) := BddAbove ((fun x => |f x|) '' D)
def supNorm (f : ℝ → ℝ) := sSup ((fun x => |f x|) '' Icc (0:ℝ) 1)
theorem supNorm_bound {f : ℝ → ℝ} (h : BoundedOn f (Icc 0 1)) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    |f x| ≤ supNorm f := le_csSup h (mem_image_of_mem _ hx)

theorem ex9_a (f : ℝ → ℝ) (hf : BoundedOn f (Icc 0 1)) (c : ℝ) :
    supNorm (fun x => c*f x)=|c| *supNorm f := by
  by_cases hc : c=0
  · subst c
    simp [supNorm]
  · have hp := abs_pos.mpr hc
    have hb : BoundedOn (fun x => c*f x) (Icc 0 1) :=
      ⟨|c| *supNorm f,by rintro _ ⟨x,hx,rfl⟩; dsimp; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (supNorm_bound hf hx) hp.le⟩
    apply le_antisymm
    · apply csSup_le ((nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1)).image _)
      rintro _ ⟨x,hx,rfl⟩
      dsimp
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (supNorm_bound hf hx) hp.le
    · have H : supNorm f≤supNorm (fun x => c*f x)/|c| := by
        apply csSup_le ((nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1)).image _)
        rintro _ ⟨x,hx,rfl⟩
        apply (le_div_iff₀ hp).2
        have hh := supNorm_bound hb hx
        change |c*f x|≤_ at hh
        rw [abs_mul] at hh
        simpa [mul_comm] using hh
      have hh := (le_div_iff₀ hp).mp H
      simpa [mul_comm] using hh

theorem ex9_b (f g : ℝ → ℝ) (hf : BoundedOn f (Icc 0 1)) (hg : BoundedOn g (Icc 0 1)) :
    supNorm (fun x => f x+g x)≤supNorm f+supNorm g := by
  apply csSup_le ((nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1)).image _)
  rintro _ ⟨x,hx,rfl⟩
  exact le_trans (abs_add_le ..) (add_le_add (supNorm_bound hf hx) (supNorm_bound hg hx))

-- 10. Unique quotient and remainder for a positive real divisor.
theorem ex10 (α x : ℝ) (ha : 0<α) :
    ∃! k : ℤ, ∃ r : ℝ, 0≤r ∧ r<α ∧ x=(k:ℝ)*α+r := by
  let k := ⌊x/α⌋
  have hk := Int.floor_le (x/α)
  have hk' := Int.lt_floor_add_one (x/α)
  refine ⟨k,⟨x-(k:ℝ)*α,?_,?_,by ring⟩,?_⟩
  · have hh := (le_div_iff₀ ha).mp hk
    dsimp [k]; linarith
  · have hh := (div_lt_iff₀ ha).mp hk'
    dsimp [k]; linarith
  · rintro j ⟨r,hr,hr',he⟩
    have hfloor : ⌊x/α⌋=j := Int.floor_eq_iff.mpr ⟨
      (le_div_iff₀ ha).2 (by linarith), (div_lt_iff₀ ha).2 (by linarith)⟩
    exact hfloor.symm

-- 11(a). Geometric decay.
theorem ex11_a (a : ℕ → ℝ) (hp : ∀ n, 0<a n) (h : ∀ n, a (n+1)≤a n/2) :
    ∀ ε>0, ∃ n, a n<ε := by
  have hb : ∀ n, a n≤a 0*(1/2:ℝ)^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      linarith [h n]
  have ht : Tendsto (fun n : ℕ => a 0*(1/2:ℝ)^n) atTop (𝓝 0) := by
    have H := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).const_mul (a 0)
    simpa using H
  intro ε he
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
  exact ⟨n,lt_of_le_of_lt (hb n) hn⟩

-- 12–13. Order separation and addition of suprema.
theorem ex12_a {A B : Set ℝ} (ha : A.Nonempty) (h : ∀ x∈A, ∀ y∈B, x≤y) :
    ∀ y∈B, sSup A≤y := fun y hy => csSup_le ha (fun x hx => h x hx y hy)
theorem ex12_b {A B : Set ℝ} (ha : A.Nonempty) (hb : B.Nonempty) (h : ∀ x∈A, ∀ y∈B, x≤y) :
    sSup A≤sInf B := le_csInf hb (ex12_a ha h)

def sumSet (A B : Set ℝ) := {z | ∃ x∈A, ∃ y∈B, z=x+y}
theorem ex13 (A B : Set ℝ) (ha : A.Nonempty) (hb : B.Nonempty) (hA : BddAbove A) (hB : BddAbove B) :
    sSup (sumSet A B)=sSup A+sSup B := by
  obtain ⟨a,ha'⟩ := ha
  obtain ⟨b,hb'⟩ := hb
  have hne : (sumSet A B).Nonempty := ⟨a+b,a,ha',b,hb',rfl⟩
  have hbd : BddAbove (sumSet A B) := ⟨sSup A+sSup B,by rintro _ ⟨x,hx,y,hy,rfl⟩; linarith [le_csSup hA hx,le_csSup hB hy]⟩
  apply le_antisymm
  · exact csSup_le hne (by rintro _ ⟨x,hx,y,hy,rfl⟩; linarith [le_csSup hA hx,le_csSup hB hy])
  · by_contra! hn
    let ε := (sSup A+sSup B-sSup (sumSet A B))/3
    have he : 0<ε := by dsimp [ε]; linarith
    obtain ⟨x,hx,hxx⟩ := sup_approx ⟨a,ha'⟩ hA ε he
    obtain ⟨y,hy,hyy⟩ := sup_approx ⟨b,hb'⟩ hB ε he
    have hh := le_csSup hbd (show x+y∈sumSet A B from ⟨x,hx,y,hy,rfl⟩)
    dsimp [ε] at hxx hyy
    linarith

-- 14. Nested closed intervals; open intervals fail.
theorem ex14_a (a b : ℕ → ℝ) (ha : Monotone a) (hb : Antitone b) (h : ∀ n, a n≤b n) :
    ∃ x, ∀ n, x∈Icc (a n) (b n) := by
  have H : ∀ n m, a n≤b m := by
    intro n m
    rcases le_total n m with h'|h'
    · exact le_trans (ha h') (h m)
    · exact le_trans (h n) (hb h')
  have hbd : BddAbove (range a) := ⟨b 0,by rintro _ ⟨n,rfl⟩; exact H n 0⟩
  exact ⟨sSup (range a),fun n => ⟨le_csSup hbd ⟨n,rfl⟩,csSup_le (range_nonempty _) (by rintro _ ⟨m,rfl⟩; exact H m n)⟩⟩

theorem ex14_b : ¬∃ x : ℝ, ∀ n : ℕ, x∈Ioo 0 (1/(n+1:ℝ)) := by
  rintro ⟨x,h⟩
  have hp := (h 0).1
  obtain ⟨n,hn,hh⟩ := theorem3 x hp
  have hnp : 0<(n:ℝ) := by exact_mod_cast hn
  have hx := (h n).2
  have he := one_div_le_one_div_of_le hnp (show (n:ℝ)≤n+1 by linarith)
  linarith

-- 17. Dedekind cuts generated by real numbers.
def Cut (A : Set ℝ) := A.Nonempty ∧ A≠univ ∧
  (∀ x∈A, ∀ y<x, y∈A) ∧ (∀ x∈A, ∃ y∈A, x<y)
theorem ex17_a (α : ℝ) : Cut (Iio α) := by
  refine ⟨⟨α-1,by simp⟩,?_,fun x hx y hy => lt_trans hy hx,?_⟩
  · intro h
    have hh : α∈Iio α := by rw [h]; trivial
    exact lt_irrefl _ (show α<α from hh)
  · intro x hx
    exact ⟨(x+α)/2,by change (x+α)/2<α; linarith [show x<α from hx],by linarith [show x<α from hx]⟩
theorem ex17_b (A : Set ℝ) (h : Cut A) : A=Iio (sSup A) := by
  obtain ⟨hne,hproper,hdown,hup⟩ := h
  obtain ⟨b,hb⟩ : ∃ b : ℝ, b∉A := by by_contra! hn; exact hproper (eq_univ_of_forall hn)
  have hbd : BddAbove A := ⟨b,fun x hx => by by_contra! h; exact hb (hdown x hx b h)⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,hyx⟩ := hup x hx
    exact lt_of_lt_of_le hyx (le_csSup hbd hy)
  · intro hx
    obtain ⟨y,hy,hxy⟩ := exists_lt_of_lt_csSup hne hx
    exact hdown y hy x hxy


-- 3(a): a zero interval has a least zero but no second least zero.
def plateau (x : ℝ) := min x 0+max (x-1) 0
theorem plateau_continuous : Continuous plateau := by unfold plateau; fun_prop
theorem plateau_zero_iff (x : ℝ) : plateau x=0 ↔ x∈Icc (0:ℝ) 1 := by
  unfold plateau
  rcases le_or_gt x 0 with h|h
  · rw [min_eq_left h,max_eq_right (by linarith)]
    constructor
    · intro he
      have hx0 : x=0 := by linarith
      subst x; norm_num
    · intro he; linarith [he.1]
  · rw [min_eq_right h.le]
    by_cases h1 : x≤1
    · simp [max_eq_right (by linarith : x-1≤0),show x∈Icc (0:ℝ) 1 from ⟨h.le,h1⟩]
    · rw [max_eq_left (by linarith)]
      constructor
      · intro he; linarith
      · intro he; exact False.elim (h1 he.2)

theorem ex3_a_no_second :
    Continuous plateau ∧ plateau (-1)<0 ∧ 0<plateau 2 ∧
      plateau 0=0 ∧ ¬∃ z∈Icc (0:ℝ) 1, 0<z ∧
        ∀ x∈Icc (0:ℝ) 1, 0<x → z≤x := by
  refine ⟨plateau_continuous,by norm_num [plateau],by norm_num [plateau],by norm_num [plateau],?_⟩
  rintro ⟨z,hz,hp,H⟩
  have hh := H (z/2) ⟨by linarith,by linarith [hz.2]⟩ (by linarith)
  linarith

theorem ex3_b_sets_different :
    let f : ℝ → ℝ := fun x => (x-1)*(x-2)*(x-3)
    {x∈Icc (0:ℝ) 4 | ∀ y∈Icc (0:ℝ) x, f y<0} ≠
      {x∈Icc (0:ℝ) 4 | f x<0} := by
  dsimp
  intro h
  have hx : (5/2:ℝ)∈{x∈Icc (0:ℝ) 4 | (x-1)*(x-2)*(x-3)<0} := by norm_num
  rw [←h] at hx
  have hh := hx.2 1 (by norm_num)
  norm_num at hh

-- The value located by the second construction is the rightmost boundary
-- of the negative set; it need not be the largest zero (a later tangency
-- can produce another zero without any negative values nearby).
theorem ex3_b_rightmost_negative {f : ℝ → ℝ} {a b : ℝ}
    (hab : a≤b) (hf : ContinuousOn f (Icc a b)) (ha : f a<0) (hb : 0<f b) :
    let B := {x∈Icc a b | f x<0}
    f (sSup B)=0 ∧ ∀ x∈Icc a b, sSup B<x → 0≤f x := by
  dsimp
  refine ⟨(ex3_b hab hf ha hb).2,fun x hx hlt => ?_⟩
  by_contra! hn
  have hbd : BddAbove {y∈Icc a b | f y<0} := ⟨b,fun x hx => hx.1.2⟩
  exact (not_lt_of_ge (le_csSup hbd ⟨hx,hn⟩)) hlt

-- 4(b): first hit the high endpoint value, then take the last low hit.
theorem ex4_b {f : ℝ → ℝ} {a b : ℝ} (hab : a≤b) (hf : ContinuousOn f (Icc a b))
    (h : f a<f b) :
    ∃ c d, a≤c ∧ c<d ∧ d≤b ∧ f c=f a ∧ f d=f b ∧
      ∀ x∈Ioo c d, f a<f x ∧ f x<f b := by
  let g : ℝ → ℝ := fun x => f x-f b
  obtain ⟨d,hd,hdz,Hd⟩ := first_zero (f:=g) hab
    (hf.sub continuousOn_const) ⟨b,⟨hab,le_rfl⟩,by simp [g]⟩
  have hde : f d=f b := by dsimp [g] at hdz; linarith
  let k : ℝ → ℝ := fun x => f x-f a
  obtain ⟨c,hc,hcz,Hc⟩ := last_zero (f:=k) hd.1 ((hf.mono (Icc_subset_Icc le_rfl hd.2)).sub continuousOn_const)
    ⟨a,⟨le_rfl,hd.1⟩,by simp [k]⟩
  have hce : f c=f a := by dsimp [k] at hcz; linarith
  have hcd : c<d := lt_of_le_of_ne hc.2 (by intro h'; rw [h'] at hce; linarith)
  refine ⟨c,d,hc.1,hcd,hd.2,hce,hde,fun x hx => ⟨?_,?_⟩⟩
  · by_contra! hn
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc hx.2.le (hf.mono (Icc_subset_Icc (le_trans hc.1 hx.1.le) hd.2))
      (show f a∈Icc (f x) (f d) from ⟨hn,by linarith⟩)
    have hh := Hc y ⟨le_trans (le_trans hc.1 hx.1.le) hy.1,hy.2⟩ (by dsimp [k]; linarith)
    linarith [hy.1,hx.1]
  · by_contra! hn
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc (le_trans hc.1 hx.1.le)
      (hf.mono (Icc_subset_Icc le_rfl (le_trans hx.2.le hd.2)))
      (show f b∈Icc (f a) (f x) from ⟨h.le,hn⟩)
    have hh := Hd y ⟨hy.1,le_trans hy.2 (le_trans hx.2.le hd.2)⟩ (by dsimp [g]; linarith)
    linarith [hy.2,hx.2]

theorem ex6_strict_counterexample :
    ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧
      (∃ A : Set ℝ, Dense A ∧ (∀ x∈A, g x<f x)) ∧ ¬(∀ x, g x<f x) := by
  refine ⟨fun x => x^2,fun _ => 0,by fun_prop,continuous_const,?_,?_⟩
  · refine ⟨{0}ᶜ,?_,fun x hx => ?_⟩
    · exact (dense_compl_singleton (0:ℝ))
    · exact sq_pos_of_ne_zero (by simpa using hx)
  · intro h
    have hh := h 0
    norm_num at hh

theorem ex9_c (f g h : ℝ → ℝ) (hf : BoundedOn f (Icc 0 1))
    (hg : BoundedOn g (Icc 0 1)) (hh : BoundedOn h (Icc 0 1)) :
    supNorm (fun x => h x-f x)≤supNorm (fun x => h x-g x)+supNorm (fun x => g x-f x) := by
  have bd (u v : ℝ → ℝ) (hu : BoundedOn u (Icc 0 1)) (hv : BoundedOn v (Icc 0 1)) :
      BoundedOn (fun x => u x-v x) (Icc 0 1) := by
    refine ⟨supNorm u+supNorm v,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact le_trans (abs_sub_le (u x) 0 (v x) |>.trans (by simp [abs_sub_comm]))
      (add_le_add (supNorm_bound hu hx) (supNorm_bound hv hx))
  have H := ex9_b (fun x => h x-g x) (fun x => g x-f x) (bd h g hh hg) (bd g f hg hf)
  have he : (fun x => h x-g x+(g x-f x))=(fun x => h x-f x) := by funext x; ring
  rwa [he] at H

-- 20. Rising Sun lemma.
def Shadow (f : ℝ → ℝ) (x : ℝ) := ∃ y>x, f x<f y

theorem rising_sun_a {f : ℝ → ℝ} {a b : ℝ} (hf : Continuous f)
    (hs : ∀ x∈Ioo a b, Shadow f x) (hb : ¬Shadow f b) :
    ∀ x∈Ioo a b, f x≤f b := by
  intro x hx
  let S : Set ℝ := {y∈Icc x b | f x≤f y}
  have hS : S.Nonempty := ⟨x,⟨le_rfl,hx.2.le⟩,le_rfl⟩
  have hbd : BddAbove S := ⟨b,fun y hy => hy.1.2⟩
  have hc : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hf)
  have hsSup : sSup S∈S := hc.csSup_mem hS hbd
  have he : sSup S=b := by
    by_contra hn
    have hlt : sSup S<b := lt_of_le_of_ne hsSup.1.2 hn
    obtain ⟨y,hy,hfy⟩ := hs (sSup S) ⟨lt_of_lt_of_le hx.1 hsSup.1.1,hlt⟩
    by_cases hyb : y≤b
    · have hh : y∈S := ⟨⟨le_trans hsSup.1.1 hy.le,hyb⟩,le_trans hsSup.2 hfy.le⟩
      exact (not_lt_of_ge (le_csSup hbd hh)) hy
    · have hfb : f y≤f b := by by_contra! h; exact hb ⟨y,lt_of_not_ge hyb,h⟩
      have hbm : b∈S := ⟨⟨hx.2.le,le_rfl⟩,le_trans hsSup.2 (le_trans hfy.le hfb)⟩
      exact (not_lt_of_ge (le_csSup hbd hbm)) hlt
  rw [he] at hsSup
  exact hsSup.2

theorem rising_sun_b {f : ℝ → ℝ} {a b : ℝ} (hab : a<b) (hf : Continuous f)
    (hs : ∀ x∈Ioo a b, Shadow f x) (hb : ¬Shadow f b) : f a≤f b := by
  have h := rising_sun_a hf hs hb
  have hc : IsClosed {x | f x≤f b} := isClosed_le hf continuous_const
  have hsub : Ioo a b⊆{x | f x≤f b} := h
  have H := closure_minimal hsub hc
  rw [closure_Ioo hab.ne] at H
  exact H ⟨le_rfl,hab.le⟩

theorem rising_sun_c {f : ℝ → ℝ} {a b : ℝ} (hab : a<b) (hf : Continuous f)
    (hs : ∀ x∈Ioo a b, Shadow f x) (ha : ¬Shadow f a) (hb : ¬Shadow f b) : f a=f b := by
  apply le_antisymm (rising_sun_b hab hf hs hb)
  by_contra! hn
  exact ha ⟨b,hab,hn⟩


-- 15–16. Reusable bisection construction.
def bisectStep (Bad : ℝ → ℝ → Prop) (p : ℝ × ℝ) : ℝ × ℝ :=
  if Bad p.1 ((p.1+p.2)/2) then (p.1,(p.1+p.2)/2) else ((p.1+p.2)/2,p.2)

def bisect (Bad : ℝ → ℝ → Prop) (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a,b)
  | n+1 => bisectStep Bad (bisect Bad a b n)

theorem bisect_spec (Bad : ℝ → ℝ → Prop) (a b : ℝ) (hab : a≤b)
    (hbad : Bad a b)
    (hsplit : ∀ u v, u≤v → Bad u v → Bad u ((u+v)/2) ∨ Bad ((u+v)/2) v) :
    ∀ n, let p := bisect Bad a b n
      a≤p.1 ∧ p.1≤p.2 ∧ p.2≤b ∧ Bad p.1 p.2 ∧
      p.2-p.1=(b-a)*(1/2:ℝ)^n := by
  intro n
  induction n with
  | zero => simp [bisect,hab,hbad]
  | succ n ih =>
    dsimp at ih ⊢
    rw [bisect,bisectStep,pow_succ]
    split
    · rename_i h
      refine ⟨ih.1,by dsimp; linarith [ih.2.1],by dsimp; linarith [ih.2.1,ih.2.2.1],h,?_⟩
      dsimp
      linarith [ih.2.2.2.2]
    · rename_i h
      have hh := (hsplit _ _ ih.2.1 ih.2.2.2.1).resolve_left h
      refine ⟨by dsimp; linarith [ih.1,ih.2.1],by dsimp; linarith [ih.2.1],ih.2.2.1,hh,?_⟩
      dsimp
      linarith [ih.2.2.2.2]

theorem bisection_local_contradiction (Bad : ℝ → ℝ → Prop) (a b : ℝ) (hab : a≤b)
    (hbad : Bad a b)
    (hsplit : ∀ u v, a≤u → u≤v → v≤b → Bad u v → Bad u ((u+v)/2) ∨ Bad ((u+v)/2) v)
    (hlocal : ∀ x∈Icc a b, ∃ δ>0, ∀ u v, a≤u → u≤x → x≤v → v≤b →
      v-u<δ → ¬Bad u v) : False := by
  -- Include the enclosing interval restrictions in the recursively tested predicate.
  let P := fun u v => a≤u ∧ u≤v ∧ v≤b ∧ Bad u v
  have hP : P a b := ⟨le_rfl,hab,le_rfl,hbad⟩
  have hsplit' : ∀ u v, u≤v → P u v → P u ((u+v)/2) ∨ P ((u+v)/2) v := by
    intro u v huv h
    rcases hsplit u v h.1 huv h.2.2.1 h.2.2.2 with h'|h'
    · exact Or.inl ⟨h.1,by linarith,by linarith [h.2.2.1],h'⟩
    · exact Or.inr ⟨by linarith [h.1],by linarith,h.2.2.1,h'⟩
  let u : ℕ → ℝ := fun n => (bisect P a b n).1
  let v : ℕ → ℝ := fun n => (bisect P a b n).2
  have H := bisect_spec P a b hab hP hsplit'
  have hu : Monotone u := monotone_nat_of_le_succ (by
    intro n
    change (bisect P a b n).1≤(bisect P a b (n+1)).1
    rw [bisect,bisectStep]
    split
    · exact le_rfl
    · dsimp; linarith [(H n).2.1])
  have hv : Antitone v := antitone_nat_of_succ_le (by
    intro n
    change (bisect P a b (n+1)).2≤(bisect P a b n).2
    rw [bisect,bisectStep]
    split
    · dsimp; linarith [(H n).2.1]
    · exact le_rfl)
  obtain ⟨x,hx⟩ := ex14_a u v hu hv (fun n => (H n).2.1)
  have hxD : x∈Icc a b := by simpa [u,v,bisect] using hx 0
  obtain ⟨δ,hd,Hδ⟩ := hlocal x hxD
  have ht : Tendsto (fun n : ℕ => (b-a)*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).const_mul (b-a)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hd)).exists
  have hwidth : v n-u n<δ := by rw [show v n-u n=(b-a)*(1/2:ℝ)^n from (H n).2.2.2.2]; exact hn
  exact Hδ (u n) (v n) (H n).1 (hx n).1 (hx n).2 (H n).2.2.1 hwidth (H n).2.2.2.1.2.2.2

theorem ex15 (f : ℝ → ℝ) (a b : ℝ) (hab : a≤b) (hf : ContinuousOn f (Icc a b))
    (ha : f a<0) (hb : 0<f b) :
    ∃ x∈Icc a b, f x=0 := by
  by_contra! hn
  let Bad := fun u v => f u<0 ∧ 0<f v
  apply bisection_local_contradiction Bad a b hab ⟨ha,hb⟩
  · intro u v hau huv hvb h
    let m := (u+v)/2
    have hm : m∈Icc a b := ⟨by dsimp [m]; linarith,by dsimp [m]; linarith⟩
    rcases lt_or_gt_of_ne (hn m hm) with h'|h'
    · exact Or.inr ⟨h',h.2⟩
    · exact Or.inl ⟨h.1,h'⟩
  · intro x hx
    rcases lt_or_gt_of_ne (hn x hx) with h|h
    · obtain ⟨δ,hd,H⟩ := relative_neg (hf x hx) h
      refine ⟨δ,hd,fun u v hu hux hxv hv hvu hbad => ?_⟩
      have hh := H v ⟨le_trans hx.1 hxv,hv⟩ (by rw [abs_of_nonneg (sub_nonneg.mpr hxv)]; linarith)
      linarith [hbad.2]
    · obtain ⟨δ,hd,H⟩ := relative_pos (hf x hx) h
      refine ⟨δ,hd,fun u v hu hux hxv hv hvu hbad => ?_⟩
      have hh := H u ⟨hu,le_trans hux hx.2⟩ (by rw [abs_of_nonpos (sub_nonpos.mpr hux)]; linarith)
      linarith [hbad.1]

theorem ex16 (f : ℝ → ℝ) (a b : ℝ) (hab : a≤b) (hf : ContinuousOn f (Icc a b)) :
    ∃ M, ∀ x∈Icc a b, f x≤M := by
  by_contra hn
  let Bad := fun u v => ¬∃ M : ℝ, ∀ x∈Icc u v, f x≤M
  apply bisection_local_contradiction Bad a b hab hn
  · intro u v _ huv _ hbad
    by_contra! hn
    obtain ⟨M,hM⟩ := not_not.mp hn.1
    obtain ⟨N,hN⟩ := not_not.mp hn.2
    apply hbad
    refine ⟨max M N,fun x hx => ?_⟩
    by_cases h : x≤(u+v)/2
    · exact le_trans (hM x ⟨hx.1,h⟩) (le_max_left ..)
    · exact le_trans (hN x ⟨le_of_not_ge h,hx.2⟩) (le_max_right ..)
  · intro x hx
    obtain ⟨δ,hd,H⟩ := local_bound (hf x hx)
    refine ⟨δ,hd,fun u v hu hux hxv hv hvu hbad => ?_⟩
    apply hbad
    refine ⟨f x+1,fun y hy => ?_⟩
    have hD : y∈Icc a b := ⟨le_trans hu hy.1,le_trans hy.2 hv⟩
    have hδ : |y-x| < δ := abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
    linarith [(abs_lt.mp (H y hD hδ)).2]

-- 18–19: set-theoretic limit superior and limit inferior.
def AlmostUpper (A : Set ℝ) : Set ℝ := {x | (A ∩ Ici x).Finite}
def AlmostLower (A : Set ℝ) : Set ℝ := {x | (A ∩ Iic x).Finite}
def limitSuperior (A : Set ℝ) := sInf (AlmostUpper A)
def limitInferior (A : Set ℝ) := sSup (AlmostLower A)

theorem almostUpper_mono {A : Set ℝ} {x y : ℝ} (h : x∈AlmostUpper A) (hle : x≤y) :
    y∈AlmostUpper A := h.subset (fun z hz => ⟨hz.1,le_trans hle hz.2⟩)

theorem almostLower_mono {A : Set ℝ} {x y : ℝ} (h : y∈AlmostLower A) (hle : x≤y) :
    x∈AlmostLower A := h.subset (fun z hz => ⟨hz.1,le_trans hz.2 hle⟩)

theorem ex18_b (A : Set ℝ) (hi : A.Infinite) (ha : BddAbove A) (hb : BddBelow A) :
    (AlmostUpper A).Nonempty ∧ BddBelow (AlmostUpper A) := by
  obtain ⟨M,hM⟩ := ha
  obtain ⟨m,hm⟩ := hb
  refine ⟨⟨M+1,?_⟩,⟨m,fun x hx => ?_⟩⟩
  · have he : A∩Ici (M+1)=∅ := by
      ext z; simp only [mem_inter_iff,mem_Ici,mem_empty_iff_false,iff_false]
      rintro ⟨hz,hz'⟩; linarith [hM hz]
    change (A∩Ici (M+1)).Finite
    rw [he]
    exact finite_empty
  · by_contra! h
    apply hi
    exact hx.subset (fun z hz => ⟨hz,le_trans h.le (hm hz)⟩)

theorem almostLower_exists (A : Set ℝ) (hi : A.Infinite) (ha : BddAbove A) (hb : BddBelow A) :
    (AlmostLower A).Nonempty ∧ BddAbove (AlmostLower A) := by
  obtain ⟨M,hM⟩ := ha
  obtain ⟨m,hm⟩ := hb
  refine ⟨⟨m-1,?_⟩,⟨M,fun x hx => ?_⟩⟩
  · have he : A∩Iic (m-1)=∅ := by
      ext z; simp only [mem_inter_iff,mem_Iic,mem_empty_iff_false,iff_false]
      rintro ⟨hz,hz'⟩; linarith [hm hz]
    change (A∩Iic (m-1)).Finite
    rw [he]
    exact finite_empty
  · by_contra! h
    apply hi
    exact hx.subset (fun z hz => ⟨hz,le_trans (hM hz) h.le⟩)

theorem almost_separation {A : Set ℝ} (hi : A.Infinite) {x y : ℝ}
    (hx : x∈AlmostLower A) (hy : y∈AlmostUpper A) : x<y := by
  by_contra! hn
  apply hi
  exact (hx.union hy).subset (fun z hz => by
    by_cases h : z≤x
    · exact Or.inl ⟨hz,h⟩
    · exact Or.inr ⟨hz,le_trans hn (le_of_not_ge h)⟩)

theorem ex19_a (A : Set ℝ) (hi : A.Infinite) (ha : BddAbove A) (hb : BddBelow A) :
    limitInferior A≤limitSuperior A :=
  le_csInf (ex18_b A hi ha hb).1 (fun y hy =>
    csSup_le (almostLower_exists A hi ha hb).1 (fun x hx => (almost_separation hi hx hy).le))

theorem ex19_b (A : Set ℝ) (hi : A.Infinite) (ha : BddAbove A) (hb : BddBelow A) :
    limitSuperior A≤sSup A := by
  by_contra! hn
  let x := (sSup A+limitSuperior A)/2
  have hx : x∈AlmostUpper A := by
    have he : A∩Ici x=∅ := by
      ext z; simp only [mem_inter_iff,mem_Ici,mem_empty_iff_false,iff_false]
      rintro ⟨hz,hzx⟩
      have hh := le_csSup ha hz
      dsimp [x] at hzx
      linarith
    change (A∩Ici x).Finite
    rw [he]; exact finite_empty
  have hh := csInf_le (ex18_b A hi ha hb).2 hx
  change limitSuperior A≤x at hh
  dsimp [x] at hh
  linarith

theorem ex19_d_lower (A : Set ℝ) (hi : A.Infinite) (ha : BddAbove A) (hb : BddBelow A) :
    sInf A≤limitInferior A := by
  by_contra! hn
  let x := (sInf A+limitInferior A)/2
  have hx : x∈AlmostLower A := by
    have he : A∩Iic x=∅ := by
      ext z; simp only [mem_inter_iff,mem_Iic,mem_empty_iff_false,iff_false]
      rintro ⟨hz,hzx⟩
      have hh := csInf_le hb hz
      dsimp [x] at hzx
      linarith
    change (A∩Iic x).Finite
    rw [he]; exact finite_empty
  have hh := le_csSup (almostLower_exists A hi ha hb).2 hx
  change x≤limitInferior A at hh
  dsimp [x] at hh
  linarith

theorem ex19_c (A : Set ℝ) (hi : A.Infinite) (ha : BddAbove A) (hb : BddBelow A)
    (h : limitSuperior A<sSup A) : ∃ x∈A, IsGreatest A x := by
  obtain ⟨x,hx,hxs⟩ := exists_lt_of_csInf_lt (ex18_b A hi ha hb).1 h
  obtain ⟨y,hy,hyx⟩ := exists_lt_of_lt_csSup hi.nonempty hxs
  have hfin : (A∩Ici x).Finite := hx
  have hne : (A∩Ici x).Nonempty := ⟨y,hy,hyx.le⟩
  obtain ⟨z,hz,Hz⟩ := hfin.isCompact.exists_isMaxOn hne continuousOn_id
  refine ⟨z,hz.1,hz.1,fun t ht => ?_⟩
  by_cases htx : x≤t
  · exact Hz ⟨ht,htx⟩
  · exact le_trans (le_of_not_ge htx) hz.2

theorem ex19_d_attain (A : Set ℝ) (hi : A.Infinite) (ha : BddAbove A) (hb : BddBelow A)
    (h : sInf A<limitInferior A) : ∃ x∈A, IsLeast A x := by
  obtain ⟨x,hx,hxs⟩ := exists_lt_of_lt_csSup (almostLower_exists A hi ha hb).1 h
  obtain ⟨y,hy,hyx⟩ := exists_lt_of_csInf_lt hi.nonempty hxs
  have hfin : (A∩Iic x).Finite := hx
  have hne : (A∩Iic x).Nonempty := ⟨y,hy,hyx.le⟩
  obtain ⟨z,hz,Hz⟩ := hfin.isCompact.exists_isMinOn hne continuousOn_id
  refine ⟨z,hz.1,hz.1,fun t ht => ?_⟩
  by_cases htx : t≤x
  · exact Hz ⟨ht,htx⟩
  · exact le_trans hz.2 (le_of_not_ge htx)

-- Almost bounds of intervals; the endpoint itself does not matter for
-- finiteness because a singleton is finite.
theorem almost_open_interval (a b : ℝ) (hab : a<b) :
    AlmostUpper (Ioo a b)=Ici b ∧ AlmostLower (Ioo a b)=Iic a := by
  constructor
  · ext x
    constructor
    · intro hx
      by_contra! hn
      have hlt : max a x<b := max_lt hab (lt_of_not_ge hn)
      have hi : (Ioo (max a x) b).Infinite := Ioo_infinite hlt
      apply hi
      exact hx.subset (fun y hy => ⟨⟨lt_of_le_of_lt (le_max_left ..) hy.1,hy.2⟩,le_trans (le_max_right ..) hy.1.le⟩)
    · intro hx
      have he : Ioo a b∩Ici x=∅ := by
        ext y; simp only [mem_inter_iff,mem_Ioo,mem_Ici,mem_empty_iff_false,iff_false]
        rintro ⟨⟨hy,hb'⟩,hyx⟩; linarith [show b≤x from hx]
      change (Ioo a b∩Ici x).Finite
      rw [he]; exact finite_empty
  · ext x
    constructor
    · intro hx
      by_contra! hn
      have hlt : a<min b x := lt_min hab (lt_of_not_ge hn)
      have hi : (Ioo a (min b x)).Infinite := Ioo_infinite hlt
      apply hi
      exact hx.subset (fun y hy => ⟨⟨hy.1,lt_of_lt_of_le hy.2 (min_le_left ..)⟩,le_trans hy.2.le (min_le_right ..)⟩)
    · intro hx
      have he : Ioo a b∩Iic x=∅ := by
        ext y; simp only [mem_inter_iff,mem_Ioo,mem_Iic,mem_empty_iff_false,iff_false]
        rintro ⟨⟨hy,hb'⟩,hyx⟩; linarith [show x≤a from hx]
      change (Ioo a b∩Iic x).Finite
      rw [he]; exact finite_empty

theorem A6_limit_bounds : limitSuperior A6=rootR ∧ limitInferior A6=rootL := by
  rw [A6_interval]
  have h := almost_open_interval rootL rootR (lt_trans roots_order.1 roots_order.2)
  simp [limitSuperior,limitInferior,h.1,h.2]

theorem A7_limit_bounds : limitSuperior A7=0 ∧ limitInferior A7=rootL := by
  rw [A7_interval]
  have h := almost_open_interval rootL 0 roots_order.1
  simp [limitSuperior,limitInferior,h.1,h.2]


end Exercises

namespace UniformAppendix

def UniformED (f : ℝ → ℝ) (A : Set ℝ) : Prop :=
  ∀ ε>0, ∃ δ>0, ∀ x∈A, ∀ y∈A, |x-y| < δ → |f x-f y| < ε

theorem uniform_iff (f : ℝ → ℝ) (A : Set ℝ) :
    UniformED f A ↔ UniformContinuousOn f A := by
  rw [Metric.uniformContinuousOn_iff]
  simp only [UniformED,Real.dist_eq]

-- The gluing lemma, including the cross-boundary case.
def Good (f : ℝ → ℝ) (ε a b : ℝ) :=
  ∃ δ>0, ∀ x∈Icc a b, ∀ y∈Icc a b, |x-y| < δ → |f x-f y| < ε

theorem glue_good {f : ℝ → ℝ} {ε a b c : ℝ} (hab : a≤b) (hbc : b≤c)
    (hf : ContinuousOn f (Icc a c)) (he : 0<ε)
    (h₁ : Good f ε a b) (h₂ : Good f ε b c) : Good f ε a c := by
  obtain ⟨δ₁,hd₁,H₁⟩ := h₁
  obtain ⟨δ₂,hd₂,H₂⟩ := h₂
  obtain ⟨δ₃,hd₃,H₃⟩ := Metric.continuousWithinAt_iff.mp (hf b ⟨hab,hbc⟩) (ε/2) (by positivity)
  let δ := min δ₁ (min δ₂ δ₃)
  have hd : 0<δ := lt_min hd₁ (lt_min hd₂ hd₃)
  refine ⟨δ,hd,fun x hx y hy hxy => ?_⟩
  have hδ₁ : δ≤δ₁ := min_le_left ..
  have hδ₂ : δ≤δ₂ := le_trans (min_le_right ..) (min_le_left ..)
  have hδ₃ : δ≤δ₃ := le_trans (min_le_right ..) (min_le_right ..)
  by_cases hxb : x≤b
  · by_cases hyb : y≤b
    · exact H₁ x ⟨hx.1,hxb⟩ y ⟨hy.1,hyb⟩ (lt_of_lt_of_le hxy hδ₁)
    · have hxy' := abs_lt.mp hxy
      have hxd : |x-b| < δ₃ := abs_lt.mpr ⟨by linarith [hxy'.1],by linarith⟩
      have hyd : |y-b| < δ₃ := abs_lt.mpr ⟨by linarith,by linarith [hxy'.1]⟩
      have hx' := H₃ hx (by simpa [Real.dist_eq] using hxd)
      have hy' := H₃ hy (by simpa [Real.dist_eq] using hyd)
      rw [Real.dist_eq] at hx' hy'
      have hh := abs_add_le (f x-f b) (f b-f y)
      rw [show f x-f b+(f b-f y)=f x-f y by ring,abs_sub_comm (f b) (f y)] at hh
      linarith
  · by_cases hyb : b≤y
    · exact H₂ x ⟨le_of_not_ge hxb,hx.2⟩ y ⟨hyb,hy.2⟩ (lt_of_lt_of_le hxy hδ₂)
    · have hxy' := abs_lt.mp hxy
      have hxd : |x-b| < δ₃ := abs_lt.mpr ⟨by linarith,by linarith [hxy'.2]⟩
      have hyd : |y-b| < δ₃ := abs_lt.mpr ⟨by linarith [hxy'.2],by linarith⟩
      have hx' := H₃ hx (by simpa [Real.dist_eq] using hxd)
      have hy' := H₃ hy (by simpa [Real.dist_eq] using hyd)
      rw [Real.dist_eq] at hx' hy'
      have hh := abs_add_le (f x-f b) (f b-f y)
      rw [show f x-f b+(f b-f y)=f x-f y by ring,abs_sub_comm (f b) (f y)] at hh
      linarith

theorem uniform_bisection (f : ℝ → ℝ) (a b : ℝ) (hab : a≤b)
    (hf : ContinuousOn f (Icc a b)) : UniformED f (Icc a b) := by
  intro ε he
  change Good f ε a b
  by_contra hn
  apply Exercises.bisection_local_contradiction (fun u v => ¬Good f ε u v) a b hab hn
  · intro u v hu huv hv hbad
    by_contra! hn
    apply hbad
    exact glue_good (by linarith) (by linarith) (hf.mono (Icc_subset_Icc hu hv)) he hn.1 hn.2
  · intro x hx
    obtain ⟨δ,hd,H⟩ := Metric.continuousWithinAt_iff.mp (hf x hx) (ε/2) (by positivity)
    refine ⟨δ,hd,fun u v hu hux hxv hv hvu hbad => ?_⟩
    apply hbad
    refine ⟨δ,hd,fun y hy z hz _ => ?_⟩
    have hyD : y∈Icc a b := ⟨le_trans hu hy.1,le_trans hy.2 hv⟩
    have hzD : z∈Icc a b := ⟨le_trans hu hz.1,le_trans hz.2 hv⟩
    have hyδ : |y-x| < δ := abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
    have hzδ : |z-x| < δ := abs_lt.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
    have h₁ := H hyD (by simpa [Real.dist_eq] using hyδ)
    have h₂ := H hzD (by simpa [Real.dist_eq] using hzδ)
    rw [Real.dist_eq] at h₁ h₂
    have hh := abs_add_le (f y-f x) (f x-f z)
    rw [show f y-f x+(f x-f z)=f y-f z by ring,abs_sub_comm (f x) (f z)] at hh
    linarith

theorem uniform_theorem1 (f : ℝ → ℝ) (a b : ℝ) (hab : a≤b)
    (hf : ContinuousOn f (Icc a b)) : UniformContinuousOn f (Icc a b) :=
  (uniform_iff ..).1 (uniform_bisection f a b hab hf)

-- Appendix 2(a,d): sum and composition.
theorem ex2_a {f g : ℝ → ℝ} {A : Set ℝ} (hf : UniformED f A) (hg : UniformED g A) :
    UniformED (fun x => f x+g x) A := by
  intro ε he
  obtain ⟨d,hd,H⟩ := hf (ε/2) (by positivity)
  obtain ⟨e,he',K⟩ := hg (ε/2) (by positivity)
  refine ⟨min d e,lt_min hd he',fun x hx y hy hxy => ?_⟩
  have h₁ := H x hx y hy (lt_of_lt_of_le hxy (min_le_left ..))
  have h₂ := K x hx y hy (lt_of_lt_of_le hxy (min_le_right ..))
  have hh := abs_add_le (f x-f y) (g x-g y)
  rw [show f x-f y+(g x-g y)=f x+g x-(f y+g y) by ring] at hh
  linarith

theorem ex2_b {f g : ℝ → ℝ} {A : Set ℝ} (hf : UniformED f A) (hg : UniformED g A)
    (hfb : Exercises.BoundedOn f A) (hgb : Exercises.BoundedOn g A) :
    UniformED (fun x => f x*g x) A := by
  obtain ⟨M,hM⟩ := hfb
  obtain ⟨N,hN⟩ := hgb
  intro ε he
  obtain ⟨d,hd,H⟩ := hf (ε/(2*(|N|+1))) (by positivity)
  obtain ⟨e,he',K⟩ := hg (ε/(2*(|M|+1))) (by positivity)
  refine ⟨min d e,lt_min hd he',fun x hx y hy hxy => ?_⟩
  have h₁ := (lt_div_iff₀ (by positivity : 0<2*(|N|+1))).mp (H x hx y hy (lt_of_lt_of_le hxy (min_le_left ..)))
  have h₂ := (lt_div_iff₀ (by positivity : 0<2*(|M|+1))).mp (K x hx y hy (lt_of_lt_of_le hxy (min_le_right ..)))
  have hMx : |f x|≤|M|+1 := by have hh := hM (mem_image_of_mem _ hx); linarith [le_abs_self M]
  have hNy : |g y|≤|N|+1 := by have hh := hN (mem_image_of_mem _ hy); linarith [le_abs_self N]
  have hh := abs_add_le (f x*(g x-g y)) (g y*(f x-f y))
  rw [show f x*(g x-g y)+g y*(f x-f y)=f x*g x-f y*g y by ring,abs_mul,abs_mul] at hh
  nlinarith [mul_le_mul_of_nonneg_right hMx (abs_nonneg (g x-g y)),mul_le_mul_of_nonneg_right hNy (abs_nonneg (f x-f y))]

theorem ex2_d {f g : ℝ → ℝ} {A B : Set ℝ} (hf : UniformED f A) (hg : UniformED g B)
    (h : MapsTo f A B) : UniformED (fun x => g (f x)) A := by
  intro ε he
  obtain ⟨d,hd,H⟩ := hg ε he
  obtain ⟨δ,hδ,K⟩ := hf d hd
  exact ⟨δ,hδ,fun x hx y hy hxy => H (f x) (h hx) (f y) (h hy) (K x hx y hy hxy)⟩

theorem square_not_uniform_nonneg : ¬UniformED (fun x => x^2) (Ici 0) := by
  intro h
  obtain ⟨δ,hd,H⟩ := h 1 one_pos
  let x := 1/δ+1
  let y := x+δ/2
  have hx : 0≤x := by dsimp [x]; positivity
  have hy : 0≤y := by dsimp [y]; positivity
  have hdis : |x-y| < δ := by dsimp [y]; rw [show x-(x+δ/2)=-(δ/2) by ring,abs_neg,abs_of_nonneg (by positivity)]; linarith
  have hh := H x hx y hy hdis
  have hδ : x*δ=1+δ := by dsimp [x]; field_simp <;> ring
  have H' := (abs_lt.mp hh).1
  dsimp [y] at H'
  nlinarith [sq_nonneg δ]

theorem ex2_c : ∃ f g : ℝ → ℝ, UniformED f (Ici 0) ∧ UniformED g (Ici 0) ∧
    ¬UniformED (fun x => f x*g x) (Ici 0) := by
  have h : UniformED id (Ici 0) := fun ε he => ⟨ε,he,fun x _ y _ hxy => hxy⟩
  refine ⟨id,id,h,h,?_⟩
  simpa [pow_two] using square_not_uniform_nonneg

theorem ex4_bounded_from_uniform {f : ℝ → ℝ} {a b : ℝ} (hab : a≤b)
    (hf : ContinuousOn f (Icc a b)) : ∃ M, ∀ x∈Icc a b, f x≤M := by
  obtain ⟨δ,hd,H⟩ := uniform_bisection f a b hab hf 1 one_pos
  obtain ⟨n,hn'⟩ := exists_nat_gt ((b-a)/δ)
  have hnp : 0<n := by
    have hh : 0≤(b-a)/δ := div_nonneg (sub_nonneg.mpr hab) hd.le
    exact_mod_cast (lt_of_le_of_lt hh hn')
  refine ⟨f a+n,fun x hx => ?_⟩
  let t := (x-a)/n
  have ht : 0≤t := div_nonneg (sub_nonneg.mpr hx.1) (by positivity)
  have htd : t<δ := by
    dsimp [t]
    have hh := (div_lt_iff₀ hd).mp hn'
    apply (div_lt_iff₀ (by positivity : 0<(n:ℝ))).2
    linarith [hx.2]
  have hstep : ∀ k≤n, f (a+(k:ℝ)*t)≤f a+k := by
    intro k
    induction k with
    | zero => intro; simp
    | succ k ih =>
      intro hk
      have hk' : (k:ℝ)+1≤n := by exact_mod_cast hk
      have hnt : (n:ℝ)*t=x-a := by dsimp [t]; field_simp <;> ring
      have hD₁ : a+(k:ℝ)*t∈Icc a b := ⟨by linarith [mul_nonneg (show 0≤(k:ℝ) by positivity) ht],by nlinarith [mul_le_mul_of_nonneg_right (show (k:ℝ)≤n by linarith) ht,hx.2]⟩
      have hD₂ : a+((k:ℝ)+1)*t∈Icc a b := ⟨by linarith [mul_nonneg (show 0≤(k:ℝ)+1 by positivity) ht],by nlinarith [mul_le_mul_of_nonneg_right hk' ht,hx.2]⟩
      have hdist : |a+((k:ℝ)+1)*t-(a+(k:ℝ)*t)| < δ := by
        rw [show a+((k:ℝ)+1)*t-(a+(k:ℝ)*t)=t by ring,abs_of_nonneg ht]
        exact htd
      have hh := (abs_lt.mp (H _ hD₂ _ hD₁ hdist)).2
      push_cast
      linarith [ih (by omega)]
  have he : a+(n:ℝ)*t=x := by dsimp [t]; field_simp <;> ring
  simpa [he] using hstep n le_rfl

end UniformAppendix
end
end Spivak.Calculus.Chapter08
