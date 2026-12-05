import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Piecewise
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.ByContra

/-!
# Chapter 6. Continuous Functions
Source: Michael Spivak, Calculus, pp. 113–119.
Standalone module, using the same punctured epsilon-delta convention as Chapter 5.
For partial functions, extension is expressed using an explicit domain.
-/
namespace Spivak.Calculus.Chapter06
open Set Filter Topology
noncomputable section
open Classical

def Limit (f : ℝ → ℝ) (a l : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, 0 < |x-a| → |x-a| < δ → |f x-l| < ε

def ContinuousAtED (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, |x-a| < δ → |f x-f a| < ε

def RightLimit (f : ℝ → ℝ) (a l : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, 0 < x-a → x-a < δ → |f x-l| < ε

def LeftLimit (f : ℝ → ℝ) (a l : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, 0 < a-x → a-x < δ → |f x-l| < ε

def OpenContinuous (f : ℝ → ℝ) (a b : ℝ) :=
  ∀ x ∈ Ioo a b, ContinuousAt f x

def ClosedContinuous (f : ℝ → ℝ) (a b : ℝ) :=
  OpenContinuous f a b ∧ RightLimit f a (f a) ∧ LeftLimit f b (f b)

def Extension (D : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ F : ℝ → ℝ, Continuous F ∧ EqOn F f D

def Removable (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ l, Limit f a l ∧ l ≠ f a

theorem limit_iff_tendsto (f : ℝ → ℝ) (a l : ℝ) :
    Limit f a l ↔ Tendsto f (𝓝[≠] a) (𝓝 l) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  simp only [Limit,Real.dist_eq,mem_compl_iff,mem_singleton_iff,abs_pos,sub_ne_zero]

theorem continuousAt_iff_ED (f : ℝ → ℝ) (a : ℝ) :
    ContinuousAt f a ↔ ContinuousAtED f a := by
  rw [ContinuousAt,Metric.tendsto_nhds_nhds]
  simp [ContinuousAtED,Real.dist_eq]

theorem continuousAt_iff_limit (f : ℝ → ℝ) (a : ℝ) :
    ContinuousAt f a ↔ Limit f a (f a) := by
  rw [continuousAt_iff_ED]
  constructor
  · intro h ε he
    obtain ⟨δ,hd,H⟩ := h ε he
    exact ⟨δ,hd,fun x _ hx => H x hx⟩
  · intro h ε he
    obtain ⟨δ,hd,H⟩ := h ε he
    refine ⟨δ,hd,fun x hx => ?_⟩
    by_cases hxa : x=a
    · subst x; simpa using he
    · exact H x (abs_pos.mpr (sub_ne_zero.mpr hxa)) hx

theorem limit_unique {f : ℝ → ℝ} {a l m : ℝ}
    (hl : Limit f a l) (hm : Limit f a m) : l=m :=
  tendsto_nhds_unique ((limit_iff_tendsto ..).1 hl) ((limit_iff_tendsto ..).1 hm)

theorem limit_congr {f g : ℝ → ℝ} {a l : ℝ} (h : ∀ x≠a, f x=g x) :
    Limit f a l ↔ Limit g a l := by
  constructor <;> intro H ε he <;> obtain ⟨δ,hd,K⟩ := H ε he
  · exact ⟨δ,hd,fun x hp hx => by rw [←h x (sub_ne_zero.mp (abs_pos.mp hp))]; exact K x hp hx⟩
  · exact ⟨δ,hd,fun x hp hx => by rw [h x (sub_ne_zero.mp (abs_pos.mp hp))]; exact K x hp hx⟩

-- Theorem 1: algebraic closure of continuity.
theorem theorem1_add {f g : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) : ContinuousAt (fun x => f x+g x) a :=
  hf.add hg

theorem theorem1_mul {f g : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) : ContinuousAt (fun x => f x*g x) a :=
  hf.mul hg

theorem theorem1_inv {g : ℝ → ℝ} {a : ℝ}
    (hg : ContinuousAt g a) (hn : g a≠0) : ContinuousAt (fun x => 1/g x) a :=
  continuousAt_const.div hg hn

theorem theorem1_div {f g : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) (hn : g a≠0) :
    ContinuousAt (fun x => f x/g x) a := hf.div hg hn

-- Theorem 2: the epsilon-delta proof of composition.
theorem theorem2_comp {f g : ℝ → ℝ} {a : ℝ}
    (hg : ContinuousAt g a) (hf : ContinuousAt f (g a)) :
    ContinuousAt (fun x => f (g x)) a := by
  apply (continuousAt_iff_ED ..).2
  intro ε he
  obtain ⟨d,hd,H⟩ := (continuousAt_iff_ED ..).1 hf ε he
  obtain ⟨δ,hδ,K⟩ := (continuousAt_iff_ED ..).1 hg d hd
  exact ⟨δ,hδ,fun x hx => H (g x) (K x hx)⟩

theorem theorem3_pos {f : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt f a) (h : 0 < f a) :
    ∃ δ > 0, ∀ x : ℝ, |x-a| < δ → 0 < f x := by
  obtain ⟨δ,hd,H⟩ := (continuousAt_iff_ED ..).1 hf (f a) h
  refine ⟨δ,hd,fun x hx => ?_⟩
  have hh := (abs_lt.mp (H x hx)).1
  linarith

theorem theorem3_neg {f : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt f a) (h : f a < 0) :
    ∃ δ > 0, ∀ x : ℝ, |x-a| < δ → f x < 0 := by
  obtain ⟨δ,hd,H⟩ := (continuousAt_iff_ED ..).1 hf (-f a) (by linarith)
  refine ⟨δ,hd,fun x hx => ?_⟩
  have hh := (abs_lt.mp (H x hx)).2
  linarith

-- Examples in the text.
theorem constant_continuous (c : ℝ) : Continuous (fun _ : ℝ => c) := continuous_const
theorem identity_continuous : Continuous (id : ℝ → ℝ) := continuous_id
theorem square_continuous : Continuous (fun x : ℝ => x^2) := by fun_prop

theorem rational_polynomial_continuous (p q : Polynomial ℝ) (a : ℝ) (hq : q.eval a≠0) :
    ContinuousAt (fun x => p.eval x/q.eval x) a := by
  exact p.continuous.continuousAt.div q.continuous.continuousAt hq

theorem nested_sine_continuous :
    Continuous (fun x : ℝ => Real.sin (x^2+Real.sin (x+Real.sin (x^3)^2))) := by fun_prop

def oscillatory (x : ℝ) := x*Real.sin (1/x)

theorem oscillatory_continuous : Continuous oscillatory := by
  apply continuous_iff_continuousAt.mpr
  intro a
  by_cases ha : a=0
  · subst a
    apply (continuousAt_iff_ED ..).2
    intro ε he
    refine ⟨ε,he,fun x hx => ?_⟩
    simp only [oscillatory,zero_mul,sub_zero] at *
    rw [abs_mul]
    exact lt_of_le_of_lt
      (by simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (1/x)) (abs_nonneg x)) hx
  · unfold oscillatory
    fun_prop (disch := assumption)

def rationalPart (x : ℝ) := if Irrational x then 0 else x
def rationalSign (x : ℝ) : ℝ := if Irrational x then -1 else 1

theorem rational_near (a δ : ℝ) (hd : 0 < δ) :
    ∃ x : ℝ, ¬Irrational x ∧ 0 < |x-a| ∧ |x-a| < δ := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show a<a+δ by linarith)
  refine ⟨q,fun h => h ⟨q,rfl⟩,?_,?_⟩
  all_goals rw [abs_of_pos (by linarith : 0<(q:ℝ)-a)] <;> linarith

theorem irrational_near (a δ : ℝ) (hd : 0 < δ) :
    ∃ x : ℝ, Irrational x ∧ 0 < |x-a| ∧ |x-a| < δ := by
  obtain ⟨x,hi,hx,hx'⟩ := exists_irrational_btwn (show a<a+δ by linarith)
  refine ⟨x,hi,?_,?_⟩
  all_goals rw [abs_of_pos (by linarith : 0<x-a)] <;> linarith

theorem bounded_by_id_continuous {f : ℝ → ℝ} (h : ∀ x, |f x| ≤ |x|) :
    ContinuousAt f 0 := by
  have h0 : f 0=0 := by
    have hh := h 0
    simp only [abs_zero] at hh
    exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
  apply (continuousAt_iff_ED ..).2
  intro ε he
  refine ⟨ε,he,fun x hx => ?_⟩
  simpa [h0] using lt_of_le_of_lt (h x) (by simpa using hx : |x| < ε)

theorem rationalPart_continuous_iff (a : ℝ) : ContinuousAt rationalPart a ↔ a=0 := by
  constructor
  · intro h
    by_contra hn
    have he : 0 < |a|/4 := div_pos (abs_pos.mpr hn) (by norm_num)
    obtain ⟨δ,hd,H⟩ := (continuousAt_iff_ED ..).1 h _ he
    obtain ⟨x,hx,_,hxd⟩ := rational_near a (min δ (|a|/4)) (lt_min hd he)
    obtain ⟨y,hy,_,hyd⟩ := irrational_near a δ hd
    have h₁ := H x (lt_of_lt_of_le hxd (min_le_left ..))
    have h₂ := H y hyd
    simp [rationalPart,hx] at h₁
    simp [rationalPart,hy] at h₂
    have ht := abs_add_le (a-x) (x-rationalPart a)
    rw [show a-x+(x-rationalPart a)=a-rationalPart a by ring,abs_sub_comm a x] at ht
    have ht' := abs_add_le (a-rationalPart a) (rationalPart a)
    rw [sub_add_cancel] at ht'
    change |x-rationalPart a| < |a|/4 at h₁
    change |rationalPart a| < |a|/4 at h₂
    linarith [lt_of_lt_of_le hxd (min_le_right ..)]
  · rintro rfl
    apply bounded_by_id_continuous
    intro x
    unfold rationalPart
    split <;> simp [abs_nonneg]

theorem rationalSign_nowhere (a : ℝ) : ¬ContinuousAt rationalSign a := by
  intro h
  obtain ⟨δ,hd,H⟩ := (continuousAt_iff_ED ..).1 h (1/2) (by norm_num)
  obtain ⟨x,hx,_,hxd⟩ := rational_near a δ hd
  obtain ⟨y,hy,_,hyd⟩ := irrational_near a δ hd
  have h₁ := H x hxd
  have h₂ := H y hyd
  simp [rationalSign,hx] at h₁
  simp [rationalSign,hy] at h₂
  have k₁ := abs_lt.mp h₁
  have k₂ := abs_lt.mp h₂
  linarith [k₁.1,k₁.2,k₂.1,k₂.2]

namespace Exercises

-- 1. Continuous extensions.
theorem ex1_i : Extension {x | x≠2} (fun x => (x^2-4)/(x-2)) := by
  refine ⟨fun x => x+2,by fun_prop,?_⟩
  intro x hx
  have hn : x-2≠0 := sub_ne_zero.mpr hx
  change x+2=(x^2-4)/(x-2)
  field_simp [hn]
  <;> ring

theorem ex1_ii : ¬Extension {x | x≠0} (fun x => |x|/x) := by
  rintro ⟨F,hF,h⟩
  obtain ⟨δ,hd,H⟩ := (continuousAt_iff_ED ..).1 (hF.continuousAt (x:=0)) (1/2) (by norm_num)
  let x := δ/2
  have hp : 0<x := by dsimp [x]; positivity
  have hx : |x-0| < δ := by rw [sub_zero,abs_of_pos hp]; dsimp [x]; linarith
  have hy : |-x-0| < δ := by simpa using hx
  have h₁ := H x hx
  have h₂ := H (-x) hy
  have hf₁ := h (show x∈{x : ℝ | x≠0} from hp.ne')
  have hf₂ := h (show -x∈{x : ℝ | x≠0} from neg_ne_zero.mpr hp.ne')
  change F x=|x|/x at hf₁
  change F (-x)=|-x|/(-x) at hf₂
  rw [abs_of_pos hp,div_self hp.ne'] at hf₁
  rw [abs_neg,abs_of_pos hp,div_neg,div_self hp.ne'] at hf₂
  rw [hf₁] at h₁
  rw [hf₂] at h₂
  have hh₁ := abs_lt.mp h₁
  have hh₂ := abs_lt.mp h₂
  linarith [hh₁.1,hh₁.2,hh₂.1,hh₂.2]

theorem ex1_iii : Extension {x | Irrational x} (fun _ => 0) :=
  ⟨fun _ => 0,continuous_const,fun _ _ => rfl⟩

-- 3–5.
theorem ex3_a {f : ℝ → ℝ} (h : ∀ x, |f x| ≤ |x|) : ContinuousAt f 0 :=
  bounded_by_id_continuous h

theorem ex3_b :
    ∃ f : ℝ → ℝ, (∀ x, |f x| ≤ |x|) ∧ ∀ a, ContinuousAt f a ↔ a=0 := by
  refine ⟨rationalPart,?_,rationalPart_continuous_iff⟩
  intro x; unfold rationalPart; split <;> simp [abs_nonneg]

theorem ex3_c {f g : ℝ → ℝ} (hg : ContinuousAt g 0) (h0 : g 0=0)
    (h : ∀ x, |f x| ≤ |g x|) : ContinuousAt f 0 := by
  have hf : f 0=0 := by
    have hh := h 0
    rw [h0,abs_zero] at hh
    exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
  apply (continuousAt_iff_ED ..).2
  intro ε he
  obtain ⟨δ,hd,H⟩ := (continuousAt_iff_ED ..).1 hg ε he
  refine ⟨δ,hd,fun x hx => ?_⟩
  have hh := H x hx
  rw [h0,sub_zero] at hh
  rw [hf,sub_zero]
  exact lt_of_le_of_lt (h x) hh

theorem ex4 : ∃ f : ℝ → ℝ, (∀ a, ¬ContinuousAt f a) ∧ Continuous (fun x => |f x|) := by
  refine ⟨rationalSign,rationalSign_nowhere,?_⟩
  have hh : (fun x => |rationalSign x|)=(fun _ : ℝ => (1:ℝ)) := by
    funext x; unfold rationalSign; split <;> norm_num
  rw [hh]
  exact continuous_const

theorem ex5 (a : ℝ) : ∃ f : ℝ → ℝ, ∀ b, ContinuousAt f b ↔ b=a := by
  refine ⟨fun x => rationalPart (x-a),fun b => ?_⟩
  constructor
  · intro h
    have hc : ContinuousAt (fun x : ℝ => x+a) (b-a) := by fun_prop
    have H := theorem2_comp hc (show ContinuousAt (fun x => rationalPart (x-a)) ((b-a)+a) from by
      convert h using 1 <;> ring)
    have HE : (fun x : ℝ => rationalPart ((x+a)-a))=rationalPart := by
      funext x; rw [add_sub_cancel_right]
    rw [HE] at H
    have hh := (rationalPart_continuous_iff (b-a)).1 H
    linarith
  · intro he
    subst b
    have hc : ContinuousAt (fun x : ℝ => x-a) a := by fun_prop
    apply theorem2_comp hc
    rw [sub_self]
    exact (rationalPart_continuous_iff 0).2 rfl

-- 7. Additive functions are continuous everywhere if continuous at zero.
theorem ex7 {f : ℝ → ℝ} (hadd : ∀ x y, f (x+y)=f x+f y)
    (h0 : ContinuousAt f 0) : Continuous f := by
  have hz : f 0=0 := by
    have hh := hadd 0 0
    simp only [zero_add] at hh
    linarith
  apply continuous_iff_continuousAt.mpr
  intro a
  apply (continuousAt_iff_ED ..).2
  intro ε he
  obtain ⟨δ,hd,H⟩ := (continuousAt_iff_ED ..).1 h0 ε he
  refine ⟨δ,hd,fun x hx => ?_⟩
  have hh := H (x-a) (by simpa using hx)
  rw [hz,sub_zero] at hh
  have heq := hadd (x-a) a
  rw [show x-a+a=x by ring] at heq
  rw [show f x-f a=f (x-a) by linarith]
  exact hh

-- 8. A nonzero translate of a zero is locally nonzero.
theorem ex8 {f : ℝ → ℝ} {a α : ℝ} (hf : ContinuousAt f a) (h0 : f a=0) (ha : α≠0) :
    ∃ δ > 0, ∀ x : ℝ, |x-a| < δ → f x+α≠0 := by
  obtain ⟨δ,hd,H⟩ := (continuousAt_iff_ED ..).1 hf |α| (abs_pos.mpr ha)
  refine ⟨δ,hd,fun x hx h => ?_⟩
  have hh := H x hx
  rw [h0,sub_zero,show f x= -α by linarith,abs_neg] at hh
  exact (lt_irrefl _ hh)

-- 9. Failure of continuity: strict, fixed error arbitrarily close.
theorem ex9_a {f : ℝ → ℝ} {a : ℝ} (h : ¬ContinuousAt f a) :
    ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ, |x-a| < δ ∧ ε < |f x-f a| := by
  rw [continuousAt_iff_ED,ContinuousAtED] at h
  push_neg at h
  obtain ⟨ε,he,H⟩ := h
  refine ⟨ε/2,by positivity,fun δ hd => ?_⟩
  obtain ⟨x,hx,hxx⟩ := H δ hd
  exact ⟨x,hx,by linarith⟩

theorem ex9_b {f : ℝ → ℝ} {a : ℝ} (h : ¬ContinuousAt f a) :
    ∃ ε > 0,
      (∀ δ > 0, ∃ x : ℝ, |x-a| < δ ∧ f x<f a-ε) ∨
      (∀ δ > 0, ∃ x : ℝ, |x-a| < δ ∧ f a+ε<f x) := by
  obtain ⟨ε,he,H⟩ := ex9_a h
  refine ⟨ε,he,?_⟩
  by_cases hleft : ∀ δ > 0, ∃ x : ℝ, |x-a| < δ ∧ f x<f a-ε
  · exact Or.inl hleft
  · right
    push_neg at hleft
    obtain ⟨d,hd,K⟩ := hleft
    intro δ hδ
    obtain ⟨x,hx,hh⟩ := H (min d δ) (lt_min hd hδ)
    refine ⟨x,lt_of_lt_of_le hx (min_le_right ..),?_⟩
    have hk := K x (lt_of_lt_of_le hx (min_le_left ..))
    rw [lt_abs] at hh
    rcases hh with hh|hh <;> linarith

-- 10. Absolute value, even/odd and positive/negative parts.
theorem ex10_a {f : ℝ → ℝ} {a : ℝ} (h : ContinuousAt f a) :
    ContinuousAt (fun x => |f x|) a := h.abs

def evenPart (f : ℝ → ℝ) (x : ℝ) := (f x+f (-x))/2
def oddPart (f : ℝ → ℝ) (x : ℝ) := (f x-f (-x))/2

theorem ex10_b {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (evenPart f) ∧ Continuous (oddPart f) ∧
    (∀ x, evenPart f (-x)=evenPart f x) ∧
    (∀ x, oddPart f (-x)= -oddPart f x) ∧
    (∀ x, f x=evenPart f x+oddPart f x) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold evenPart; fun_prop
  · unfold oddPart; fun_prop
  · intro x; simp only [evenPart,neg_neg]; ring
  · intro x; simp only [oddPart,neg_neg]; ring
  · intro x; unfold evenPart oddPart; ring

theorem ex10_c {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => max (f x) (g x)) ∧ Continuous (fun x => min (f x) (g x)) :=
  ⟨hf.max hg,hf.min hg⟩

theorem ex10_d {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ g h : ℝ → ℝ, Continuous g ∧ Continuous h ∧
      (∀ x, 0≤g x) ∧ (∀ x, 0≤h x) ∧ (∀ x, f x=g x-h x) := by
  refine ⟨fun x => max (f x) 0,fun x => max (-f x) 0,hf.max continuous_const,
    hf.neg.max continuous_const,fun x => le_max_right ..,fun x => le_max_right ..,?_⟩
  intro x
  dsimp
  rcases le_or_gt (f x) 0 with h|h
  · rw [max_eq_right h,max_eq_left (by linarith)]
    ring
  · rw [max_eq_left h.le,max_eq_right (by linarith)]
    ring

-- 11. Reciprocal as a composition.
theorem ex11 {g : ℝ → ℝ} {a : ℝ} (hg : ContinuousAt g a) (hn : g a≠0) :
    ContinuousAt (fun x => 1/g x) a :=
  theorem2_comp hg (continuousAt_const.div continuousAt_id hn)

-- 12. A continuous outer function preserves limits.
theorem ex12_a {f g : ℝ → ℝ} {a l : ℝ} (hf : ContinuousAt f l) (hg : Limit g a l) :
    Limit (fun x => f (g x)) a (f l) := by
  intro ε he
  obtain ⟨d,hd,H⟩ := (continuousAt_iff_ED ..).1 hf ε he
  obtain ⟨δ,hδ,K⟩ := hg d hd
  exact ⟨δ,hδ,fun x hp hx => H (g x) (K x hp hx)⟩

theorem ex12_b : ∃ f g : ℝ → ℝ, Limit g 0 0 ∧
    Limit (fun x => f (g x)) 0 0 ∧ f 0≠0 := by
  refine ⟨fun x => if x=0 then 1 else 0,id,?_,?_,by norm_num⟩
  · exact (continuousAt_iff_limit ..).1 continuousAt_id
  · intro ε he
    refine ⟨1,one_pos,fun x hp _ => ?_⟩
    have hn : x≠0 := by simpa using hp
    simp [hn,he]

-- 13. Extend a closed interval function by clamping the input.
theorem ex13_a {f : ℝ → ℝ} {a b : ℝ} (hab : a≤b) (hf : ContinuousOn f (Icc a b)) :
    Extension (Icc a b) f := by
  refine ⟨fun x => f (projIcc a b hab x),?_,?_⟩
  · exact hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun x => (projIcc a b hab x).property)
  · intro x hx
    change f (↑(projIcc a b hab x))=f x
    rw [projIcc_of_mem hab hx]

theorem ex13_b : ContinuousOn (fun x : ℝ => 1/x) (Ioo 0 1) ∧
    ¬Extension (Ioo 0 1) (fun x => 1/x) := by
  constructor
  · apply continuousOn_const.div continuousOn_id
    intro x hx
    exact (show 0<x from hx.1).ne'
  · rintro ⟨F,hF,h⟩
    obtain ⟨δ,hd,H⟩ := (continuousAt_iff_ED ..).1 (hF.continuousAt (x:=0)) 1 one_pos
    let x := min (min δ 1) (1/(|F 0|+2))/2
    have hp : 0<x := by dsimp [x]; positivity
    have hxd : x<δ := by dsimp [x]; linarith [min_le_left (min δ 1) (1/(|F 0|+2)),min_le_left δ (1:ℝ)]
    have hx1 : x<1 := by dsimp [x]; linarith [min_le_left (min δ 1) (1/(|F 0|+2)),min_le_right δ (1:ℝ)]
    have hx2 : x<1/(|F 0|+2) := by dsimp [x]; linarith [min_le_right (min δ 1) (1/(|F 0|+2)),show 0<1/(|F 0|+2) by positivity]
    have hh := H x (by simpa [abs_of_pos hp] using hxd)
    have heq := h (show x∈Ioo (0:ℝ) 1 from ⟨hp,hx1⟩)
    change F x=1/x at heq
    rw [heq] at hh
    have hbound := (abs_lt.mp hh).2
    have hx3 := (lt_div_iff₀ (by positivity : 0 < |F 0|+2)).mp hx2
    have hx4 := (div_lt_iff₀ hp).mp (show 1/x<F 0+1 by linarith)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (F 0)) hp.le]

-- 14(a). Pasting at a matching boundary value.
theorem ex14_a {g h : ℝ → ℝ} {a : ℝ} (hg : ContinuousAt g a) (hh : ContinuousAt h a)
    (heq : g a=h a) : ContinuousAt (fun x => if a≤x then g x else h x) a := by
  apply (continuousAt_iff_ED ..).2
  intro ε he
  obtain ⟨d,hd,H⟩ := (continuousAt_iff_ED ..).1 hg ε he
  obtain ⟨e,he',K⟩ := (continuousAt_iff_ED ..).1 hh ε he
  refine ⟨min d e,lt_min hd he',fun x hx => ?_⟩
  simp only [if_pos (le_refl a)]
  split
  · exact H x (lt_of_lt_of_le hx (min_le_left ..))
  · rw [heq]
    exact K x (lt_of_lt_of_le hx (min_le_right ..))

-- 15. Sign persistence from one side, including the endpoint.
theorem ex15_right_pos {f : ℝ → ℝ} {a : ℝ} (hf : RightLimit f a (f a)) (h : 0<f a) :
    ∃ δ > 0, ∀ x : ℝ, 0≤x-a → x-a<δ → 0<f x := by
  obtain ⟨δ,hd,H⟩ := hf (f a) h
  refine ⟨δ,hd,fun x hp hx => ?_⟩
  rcases eq_or_lt_of_le hp with he|he
  · have hxa : x=a := by linarith
    simpa [hxa] using h
  · have hh := (abs_lt.mp (H x he hx)).1
    linarith

theorem ex15_right_neg {f : ℝ → ℝ} {a : ℝ} (hf : RightLimit f a (f a)) (h : f a<0) :
    ∃ δ > 0, ∀ x : ℝ, 0≤x-a → x-a<δ → f x<0 := by
  obtain ⟨δ,hd,H⟩ := hf (-f a) (by linarith)
  refine ⟨δ,hd,fun x hp hx => ?_⟩
  rcases eq_or_lt_of_le hp with he|he
  · have hxa : x=a := by linarith
    simpa [hxa] using h
  · have hh := (abs_lt.mp (H x he hx)).2
    linarith

theorem ex15_left_pos {f : ℝ → ℝ} {a : ℝ} (hf : LeftLimit f a (f a)) (h : 0<f a) :
    ∃ δ > 0, ∀ x : ℝ, 0≤a-x → a-x<δ → 0<f x := by
  obtain ⟨δ,hd,H⟩ := hf (f a) h
  refine ⟨δ,hd,fun x hp hx => ?_⟩
  rcases eq_or_lt_of_le hp with he|he
  · have hxa : x=a := by linarith
    simpa [hxa] using h
  · have hh := (abs_lt.mp (H x he hx)).1
    linarith

theorem ex15_left_neg {f : ℝ → ℝ} {a : ℝ} (hf : LeftLimit f a (f a)) (h : f a<0) :
    ∃ δ > 0, ∀ x : ℝ, 0≤a-x → a-x<δ → f x<0 := by
  obtain ⟨δ,hd,H⟩ := hf (-f a) (by linarith)
  refine ⟨δ,hd,fun x hp hx => ?_⟩
  rcases eq_or_lt_of_le hp with he|he
  · have hxa : x=a := by linarith
    simpa [hxa] using h
  · have hh := (abs_lt.mp (H x he hx)).2
    linarith

-- 16(b): replace the value at the point by the punctured limit.
def repair (f : ℝ → ℝ) (a l : ℝ) (x : ℝ) := if x=a then l else f x

theorem ex16_b {f : ℝ → ℝ} {a l : ℝ} (hl : Limit f a l) :
    ContinuousAt (repair f a l) a := by
  apply (continuousAt_iff_limit ..).2
  have h : ∀ x≠a, f x=repair f a l x := by intro x hx; simp [repair,hx]
  simpa [repair] using (limit_congr h).1 hl

theorem ex16_a_removable : Removable (repair oscillatory 0 1) 0 := by
  refine ⟨0,?_,by norm_num [repair]⟩
  have h : ∀ x≠(0:ℝ), oscillatory x=repair oscillatory 0 1 x := by intro x hx; simp [repair,hx]
  apply (limit_congr h).1
  simpa [oscillatory] using (continuousAt_iff_limit ..).1 (oscillatory_continuous.continuousAt (x:=0))


-- 14(b). Closed-interval pasting via a union of closed sets.
theorem ex14_b {g h : ℝ → ℝ} {a b c : ℝ} (hab : a≤b) (hbc : b≤c)
    (hg : ContinuousOn g (Icc a b)) (hh : ContinuousOn h (Icc b c)) (heq : g b=h b) :
    ContinuousOn (fun x => if x≤b then g x else h x) (Icc a c) := by
  let f : ℝ → ℝ := fun x => if x≤b then g x else h x
  have hgl : ContinuousOn f (Icc a b) := hg.congr (fun x hx => by simp [f,hx.2])
  have hhr : ContinuousOn f (Icc b c) := hh.congr (fun x hx => by
    dsimp [f]
    by_cases hx' : x≤b
    · have he : x=b := le_antisymm hx' hx.1
      subst x; simp [heq]
    · simp [hx'])
  have H := hgl.union_of_isClosed hhr isClosed_Icc isClosed_Icc
  have hs : Icc a b ∪ Icc b c=Icc a c := by
    ext x
    constructor
    · rintro (hx|hx)
      · exact ⟨hx.1,le_trans hx.2 hbc⟩
      · exact ⟨le_trans hab hx.1,hx.2⟩
    · intro hx
      by_cases hxb : x≤b
      · exact Or.inl ⟨hx.1,hxb⟩
      · exact Or.inr ⟨le_of_not_ge hxb,hx.2⟩
  rwa [hs] at H

-- 16(d). A function which has a finite punctured limit everywhere
-- has a continuous limit-value function.
theorem ex16_d {f g : ℝ → ℝ} (h : ∀ a, Limit f a (g a)) : Continuous g := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply (continuousAt_iff_ED ..).2
  intro ε he
  obtain ⟨δ,hd,H⟩ := h a (ε/2) (by positivity)
  refine ⟨δ,hd,fun x hx => ?_⟩
  by_cases hxa : x=a
  · subst x; simpa using he
  obtain ⟨d,hd',K⟩ := h x (ε/2) (by positivity)
  let r := min d (min (δ-|x-a|) |x-a|)/2
  have hr : 0<r := by
    dsimp [r]
    exact div_pos (lt_min hd' (lt_min (sub_pos.mpr hx) (abs_pos.mpr (sub_ne_zero.mpr hxa)))) (by norm_num)
  let y := x+r
  have hyx : |y-x|=r := by dsimp [y]; rw [show x+r-x=r by ring,abs_of_pos hr]
  have hyr : |y-x| < d := by rw [hyx]; dsimp [r]; linarith [min_le_left d (min (δ-|x-a|) |x-a|)]
  have hr₁ : r<δ-|x-a| := by
    dsimp [r]; linarith [min_le_right d (min (δ-|x-a|) |x-a|),min_le_left (δ-|x-a|) |x-a|]
  have hr₂ : r < |x-a| := by
    dsimp [r]; linarith [min_le_right d (min (δ-|x-a|) |x-a|),min_le_right (δ-|x-a|) |x-a|,abs_pos.mpr (sub_ne_zero.mpr hxa)]
  have hya : y≠a := by
    intro heq
    have htmp : |y-x|=|x-a| := by rw [heq,abs_sub_comm]
    linarith
  have hyad : |y-a| < δ := by
    have ht := abs_add_le (y-x) (x-a)
    rw [show y-x+(x-a)=y-a by ring,hyx] at ht
    linarith
  have h₁ := H y (abs_pos.mpr (sub_ne_zero.mpr hya)) hyad
  have h₂ := K y (by rw [hyx]; exact hr) hyr
  have ht := abs_add_le (g x-f y) (f y-g a)
  rw [show g x-f y+(f y-g a)=g x-g a by ring,abs_sub_comm (g x) (f y)] at ht
  linarith

-- The difference between the original function and its limit-value
-- function tends to zero at every punctured point.
theorem removable_difference_limit {f g : ℝ → ℝ} (h : ∀ a, Limit f a (g a)) (a : ℝ) :
    Limit (fun x => f x-g x) a 0 := by
  have hf := (limit_iff_tendsto ..).1 (h a)
  have hg := (limit_iff_tendsto ..).1 ((continuousAt_iff_limit ..).1
    ((ex16_d h).continuousAt (x:=a)))
  simpa using (limit_iff_tendsto ..).2 (hf.sub hg)

-- 16(e). In fact the set of discontinuities is at most countable:
-- the positive error level sets are discrete subsets of the real line.
theorem ex16_e_countable {f g : ℝ → ℝ} (h : ∀ a, Limit f a (g a)) :
    {a : ℝ | ¬ContinuousAt f a}.Countable := by
  let S : ℕ → Set ℝ := fun n => {x | 1/(n+1:ℝ) ≤ |f x-g x|}
  have hS : ∀ n, (S n).Countable := by
    intro n
    apply IsLindelof.countable_of_isDiscrete (HereditarilyLindelofSpace.isLindelof (S n))
    rw [isDiscrete_iff_forall_exists_isOpen]
    intro x hx
    obtain ⟨δ,hd,H⟩ := removable_difference_limit h x (1/(n+1:ℝ)) (by positivity)
    refine ⟨Metric.ball x δ,Metric.isOpen_ball,?_⟩
    ext y
    constructor
    · intro hy
      have hdist : |y-x| < δ := by simpa [Metric.mem_ball,Real.dist_eq] using hy.1
      by_contra hn
      have hne : y≠x := by simpa using hn
      have hh := H y (abs_pos.mpr (sub_ne_zero.mpr hne)) hdist
      have hmem : 1/(n+1:ℝ)≤|f y-g y| := hy.2
      simp only [sub_zero] at hh
      linarith
    · intro hy
      have he : y=x := hy
      subst y
      exact ⟨by simpa using hd,hx⟩
  apply (Set.countable_iUnion hS).mono
  intro x hx
  have hn : f x≠g x := by
    intro he
    apply hx
    apply (continuousAt_iff_limit ..).2
    rw [he]
    exact h x
  have hp : 0 < |f x-g x| := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨n,hn'⟩ := exists_nat_gt (1/|f x-g x|)
  apply mem_iUnion.mpr
  refine ⟨n,?_⟩
  change 1/(n+1:ℝ)≤|f x-g x|
  apply (div_le_iff₀ (by positivity : 0<(n+1:ℝ))).2
  have hh := (div_lt_iff₀ hp).mp hn'
  nlinarith

theorem ex16_e : ¬∃ f : ℝ → ℝ, ∀ a, Removable f a := by
  rintro ⟨f,h⟩
  choose g hg hne using h
  have hh := ex16_e_countable hg
  have he : {a : ℝ | ¬ContinuousAt f a}=univ := by
    ext x
    simp only [mem_setOf_eq,mem_univ,iff_true]
    intro hc
    exact hne x (limit_unique (hg x) ((continuousAt_iff_limit ..).1 hc))
  rw [he] at hh
  exact Cardinal.not_countable_real hh

-- Thomae's function: the denominator is taken from the normalized rational.
def thomae (x : ℝ) : ℝ :=
  if h : ∃ q : ℚ, (q:ℝ)=x then 1/((Classical.choose h).den:ℝ) else 0

theorem thomae_rat (q : ℚ) : thomae q=1/(q.den:ℝ) := by
  unfold thomae
  rw [dif_pos (show ∃ r : ℚ, (r:ℝ)=(q:ℝ) from ⟨q,rfl⟩)]
  have h := Classical.choose_spec (show ∃ r : ℚ, (r:ℝ)=(q:ℝ) from ⟨q,rfl⟩)
  have he : Classical.choose (show ∃ r : ℚ, (r:ℝ)=(q:ℝ) from ⟨q,rfl⟩)=q := by exact_mod_cast h
  rw [he]

theorem thomae_irrational (x : ℝ) (hx : Irrational x) : thomae x=0 := by
  unfold thomae
  apply dif_neg
  rintro ⟨q,hq⟩
  exact hx ⟨q,hq⟩

-- Local finiteness of rational numbers of bounded denominator.
theorem finite_rat_bounded (M : ℝ) (N : ℕ) :
    {x : ℝ | ∃ q : ℚ, (q:ℝ)=x ∧ |x| ≤ M ∧ q.den≤N}.Finite := by
  obtain ⟨K,hK⟩ := exists_nat_gt (|M| *(N:ℝ))
  let A : Set ℤ := Icc (-(K:ℤ)) (K:ℤ)
  let B : Set ℕ := Icc 0 N
  have hA : A.Finite := Set.finite_Icc _ _
  have hB : B.Finite := Set.finite_Icc _ _
  have H := (hA.prod hB).image (fun p : ℤ × ℕ => (p.1:ℝ)/(p.2:ℝ))
  apply H.subset
  rintro x ⟨q,rfl,hq,hden⟩
  refine ⟨(q.num,q.den),⟨?_,⟨Nat.zero_le _,hden⟩⟩,?_⟩
  · have hd : 0<(q.den:ℝ) := by exact_mod_cast q.den_pos
    rw [Rat.cast_def,abs_div,abs_of_pos hd] at hq
    have hn := (div_le_iff₀ hd).mp hq
    have hden' : (q.den:ℝ)≤N := by exact_mod_cast hden
    have hM : 0≤M := le_trans (by positivity) hq
    have hn' : |(q.num:ℝ)| ≤  |M| *(N:ℝ) := by
      rw [abs_of_nonneg hM]
      exact le_trans hn (mul_le_mul_of_nonneg_left hden' hM)
    have hh := abs_le.mp (le_trans hn' hK.le)
    exact ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
  · exact (Rat.cast_def q).symm

theorem thomae_limit (a : ℝ) : Limit thomae a 0 := by
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  let S : Set ℝ := {x : ℝ | ∃ q : ℚ, (q:ℝ)=x ∧ |x| ≤ |a|+1 ∧ q.den≤N} \ {a}
  have hS : S.Finite := (finite_rat_bounded (|a|+1) N).subset (fun _ hx => hx.1)
  have ha : a∈Sᶜ := by simp [S]
  have hn : Sᶜ∈𝓝 a := hS.isClosed.isOpen_compl.mem_nhds ha
  obtain ⟨δ,hd,H⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨min δ 1,lt_min hd one_pos,fun x hp hx => ?_⟩
  have hxm : x∈Sᶜ := H (by simpa [Metric.mem_ball,Real.dist_eq] using lt_of_lt_of_le hx (min_le_left ..))
  by_cases hxirr : Irrational x
  · rw [thomae_irrational x hxirr,sub_zero,abs_zero]; exact he
  · have hxrat : ∃ q : ℚ, (q:ℝ)=x := by
      by_contra! hn
      apply hxirr
      rintro ⟨q,hq⟩
      exact hn q hq
    obtain ⟨q,hq⟩ := hxrat
    have hqden : N<q.den := by
      by_contra! hle
      have hb : |x| ≤ |a|+1 := by
        have hh := abs_add_le (x-a) a
        rw [sub_add_cancel] at hh
        linarith [lt_of_lt_of_le hx (min_le_right ..)]
      apply hxm
      exact ⟨⟨q,hq,hb,hle⟩,by simpa using sub_ne_zero.mp (abs_pos.mp hp)⟩
    rw [←hq,thomae_rat,sub_zero,abs_of_nonneg (by positivity)]
    have hdq : 0<(q.den:ℝ) := by exact_mod_cast q.den_pos
    apply (div_lt_iff₀ hdq).2
    have hh := (div_lt_iff₀ he).mp hN
    have hdq' : (N:ℝ)<q.den := by exact_mod_cast hqden
    nlinarith [mul_lt_mul_of_pos_right hdq' he]

theorem thomae_continuous_iff (a : ℝ) : ContinuousAt thomae a ↔ Irrational a := by
  constructor
  · intro h
    have he := limit_unique (thomae_limit a) ((continuousAt_iff_limit ..).1 h)
    by_contra hn
    have hr : ∃ q : ℚ, (q:ℝ)=a := by
      by_contra! hq
      apply hn
      rintro ⟨q,hq'⟩
      exact hq q hq'
    obtain ⟨q,rfl⟩ := hr
    rw [thomae_rat] at he
    have hp : 0<1/(q.den:ℝ) := by positivity
    linarith
  · intro h
    apply (continuousAt_iff_limit ..).2
    rw [thomae_irrational a h]
    exact thomae_limit a

theorem ex16_c (g : ℝ → ℝ) (h : ∀ a, Limit thomae a (g a)) : g=fun _ => 0 := by
  funext x
  exact limit_unique (h x) (thomae_limit x)

theorem ex1_iv : ¬Extension {x | ∃ q : ℚ, (q:ℝ)=x} thomae := by
  rintro ⟨F,hF,h⟩
  have hF0 : F 0=1 := by
    have hh := h (show (0:ℝ)∈{x | ∃ q : ℚ, (q:ℝ)=x} from ⟨0,by norm_num⟩)
    change F 0=thomae 0 at hh
    have ht := thomae_rat (0:ℚ)
    norm_num at ht
    rw [hh,ht]
  obtain ⟨δ,hd,H⟩ := (continuousAt_iff_ED ..).1 (hF.continuousAt (x:=0)) (1/2) (by norm_num)
  obtain ⟨d,hd',K⟩ := thomae_limit 0 (1/2) (by norm_num)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (0:ℝ)<min δ d by positivity)
  have h₁ := H q (by simpa [abs_of_pos hq] using lt_of_lt_of_le hq' (min_le_left ..))
  have h₂ := K q (by rw [sub_zero,abs_of_pos hq]; exact hq)
    (by simpa [abs_of_pos hq] using lt_of_lt_of_le hq' (min_le_right ..))
  have he := h (show (q:ℝ)∈{x | ∃ q : ℚ, (q:ℝ)=x} from ⟨q,rfl⟩)
  change F q=thomae q at he
  rw [he,hF0] at h₁
  have hb := abs_lt.mp h₁
  have hc := abs_lt.mp h₂
  linarith [hb.1,hc.2]


-- 6. Prescribed discontinuity sets.
def reciprocalSet : Set ℝ := Set.range (fun n : ℕ => 1/(n+1:ℝ))
def reciprocalSpike (x : ℝ) : ℝ := if x∈reciprocalSet then x else 0
def reciprocalIndicator (x : ℝ) : ℝ := if x∈reciprocalSet then 1 else 0

theorem reciprocal_pos {x : ℝ} (hx : x∈reciprocalSet) : 0<x := by
  obtain ⟨n,rfl⟩ := hx
  positivity

theorem finite_reciprocal_above (ε : ℝ) (he : 0<ε) :
    {x∈reciprocalSet | ε≤x}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  let S : Set ℝ := (fun n : ℕ => 1/(n+1:ℝ)) '' (Iio N)
  have hs : S.Finite := (Set.finite_Iio N).image _
  apply hs.subset
  rintro x ⟨⟨n,rfl⟩,hx⟩
  have hpos : 0<(n+1:ℝ) := by positivity
  have hh := (le_div_iff₀ hpos).mp hx
  have hn : n<N := by
    by_contra! hn
    have hn' : (N:ℝ)≤n := by exact_mod_cast hn
    have hN' := (div_lt_iff₀ he).mp hN
    nlinarith [mul_le_mul_of_nonneg_right hn' he.le]
  exact ⟨n,hn,rfl⟩

theorem finite_reciprocal_puncture (a : ℝ) (ha : 0<a) :
    ∃ δ > 0, ∀ x : ℝ, 0 < |x-a| → |x-a| < δ → x∉reciprocalSet := by
  let S : Set ℝ := {x∈reciprocalSet | a/2≤x} \ {a}
  have hs : S.Finite := (finite_reciprocal_above (a/2) (by positivity)).subset (fun _ hx => hx.1)
  have hmem : a∈Sᶜ := by simp [S]
  obtain ⟨d,hd,H⟩ := Metric.mem_nhds_iff.mp (hs.isClosed.isOpen_compl.mem_nhds hmem)
  refine ⟨min d (a/2),lt_min hd (by positivity),fun x hp hx hrec => ?_⟩
  have hxm : x∈Sᶜ := H (by simpa [Metric.mem_ball,Real.dist_eq] using lt_of_lt_of_le hx (min_le_left ..))
  apply hxm
  have hb : a/2≤x := by
    have hh := abs_lt.mp (lt_of_lt_of_le hx (min_le_right ..))
    linarith [hh.1]
  exact ⟨⟨hrec,hb⟩,by simpa using sub_ne_zero.mp (abs_pos.mp hp)⟩

theorem reciprocal_puncture (a : ℝ) (ha : a≠0) :
    ∃ δ > 0, ∀ x : ℝ, 0 < |x-a| → |x-a| < δ → x∉reciprocalSet := by
  rcases lt_or_gt_of_ne ha with h|h
  · refine ⟨-a,by linarith,fun x hp hx hr => ?_⟩
    have hh := (abs_lt.mp hx).2
    linarith [reciprocal_pos hr]
  · exact finite_reciprocal_puncture a h

theorem reciprocalSpike_limit (a : ℝ) : Limit reciprocalSpike a 0 := by
  by_cases ha : a=0
  · subst a
    intro ε he
    refine ⟨ε,he,fun x hp hx => ?_⟩
    unfold reciprocalSpike
    split
    · simpa using hx
    · simpa using he
  · obtain ⟨δ,hd,H⟩ := reciprocal_puncture a ha
    intro ε he
    exact ⟨δ,hd,fun x hp hx => by simp [reciprocalSpike,H x hp hx,he]⟩

theorem ex6_a : ∃ f : ℝ → ℝ, ∀ a, ¬ContinuousAt f a ↔ a∈reciprocalSet := by
  refine ⟨reciprocalSpike,fun a => ?_⟩
  constructor
  · intro hn
    by_contra hrec
    apply hn
    apply (continuousAt_iff_limit ..).2
    simpa [reciprocalSpike,hrec] using reciprocalSpike_limit a
  · intro ha hc
    have he := limit_unique (reciprocalSpike_limit a) ((continuousAt_iff_limit ..).1 hc)
    simp [reciprocalSpike,ha] at he
    linarith [reciprocal_pos ha]

theorem ex6_b : ∃ f : ℝ → ℝ, ∀ a, ¬ContinuousAt f a ↔ a∈reciprocalSet ∨ a=0 := by
  refine ⟨reciprocalIndicator,fun a => ?_⟩
  constructor
  · intro hn
    by_contra! hh
    obtain ⟨δ,hd,H⟩ := reciprocal_puncture a hh.2
    apply hn
    apply (continuousAt_iff_limit ..).2
    intro ε he
    exact ⟨δ,hd,fun x hp hx => by simp [reciprocalIndicator,H x hp hx,hh.1,he]⟩
  · rintro (hrec|rfl) hc
    · have hn : a≠0 := (reciprocal_pos hrec).ne'
      obtain ⟨δ,hd,H⟩ := reciprocal_puncture a hn
      have hl : Limit reciprocalIndicator a 0 := by
        intro ε he
        exact ⟨δ,hd,fun x hp hx => by simp [reciprocalIndicator,H x hp hx,he]⟩
      have he := limit_unique hl ((continuousAt_iff_limit ..).1 hc)
      norm_num [reciprocalIndicator,hrec] at he
    · have h0 : (0:ℝ)∉reciprocalSet := by intro hh; linarith [reciprocal_pos hh]
      obtain ⟨δ,hd,H⟩ := (continuousAt_iff_ED ..).1 hc (1/2) (by norm_num)
      obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
      let x : ℝ := 1/(n+1:ℝ)
      have hx : x∈reciprocalSet := ⟨n,rfl⟩
      have hp : 0<x := reciprocal_pos hx
      have hxd : x<δ := by
        dsimp [x]
        apply (div_lt_iff₀ (by positivity : 0<(n+1:ℝ))).2
        have hh := (div_lt_iff₀ hd).mp hn
        nlinarith
      have hh := H x (by simpa [abs_of_pos hp] using hxd)
      norm_num [reciprocalIndicator,hx,h0] at hh

-- Main example and 16(a): no point value can repair the sine oscillation.
theorem sin_inv_no_limit : ¬∃ l, Limit (fun x => Real.sin (1/x)) 0 l := by
  rintro ⟨l,hl⟩
  obtain ⟨δ,hd,H⟩ := hl (1/2) (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt ((1/δ+Real.pi)/(2*Real.pi))
  let t := Real.pi/2+(n:ℝ)*(2*Real.pi)
  let u := -Real.pi/2+(n:ℝ)*(2*Real.pi)
  have hπ := Real.pi_pos
  have hN := (div_lt_iff₀ (by positivity : 0<2*Real.pi)).mp hn
  have ht : 1/δ<t := by dsimp [t]; linarith
  have hu : 1/δ<u := by dsimp [u]; linarith
  have htp : 0<t := lt_trans (by positivity) ht
  have hup : 0<u := lt_trans (by positivity) hu
  have htd : 1/t<δ := by
    apply (div_lt_iff₀ htp).2
    have hh := (div_lt_iff₀ hd).mp ht
    linarith
  have hud : 1/u<δ := by
    apply (div_lt_iff₀ hup).2
    have hh := (div_lt_iff₀ hd).mp hu
    linarith
  have h₁ := H (1/t) (by rw [sub_zero,abs_of_pos (show 0<1/t by positivity)]; positivity)
    (by rwa [sub_zero,abs_of_pos (show 0<1/t by positivity)])
  have h₂ := H (1/u) (by rw [sub_zero,abs_of_pos (show 0<1/u by positivity)]; positivity)
    (by rwa [sub_zero,abs_of_pos (show 0<1/u by positivity)])
  have hst : Real.sin t=1 := by dsimp [t]; rw [Real.sin_add_nat_mul_two_pi,Real.sin_pi_div_two]
  have hsu : Real.sin u= -1 := by
    dsimp [u]; rw [Real.sin_add_nat_mul_two_pi,neg_div,Real.sin_neg,Real.sin_pi_div_two]
  simp [one_div,htp.ne',hst] at h₁
  simp [one_div,hup.ne',hsu] at h₂
  have hh₁ := abs_lt.mp h₁
  have hh₂ := abs_lt.mp h₂
  linarith [hh₁.1,hh₁.2,hh₂.1,hh₂.2]

theorem ex16_a_not_removable : ¬Removable (repair (fun x => Real.sin (1/x)) 0 1) 0 := by
  rintro ⟨l,hl,_⟩
  apply sin_inv_no_limit
  refine ⟨l,?_⟩
  apply (limit_congr (g:=repair (fun x => Real.sin (1/x)) 0 1) _).2 hl
  intro x hx
  simp [repair,hx]


-- Closed-interval definition agrees with Mathlib's relativized continuity.
theorem closedContinuous_iff {f : ℝ → ℝ} {a b : ℝ} (hab : a<b) :
    ClosedContinuous f a b ↔ ContinuousOn f (Icc a b) := by
  constructor
  · rintro ⟨hi,hr,hl⟩ x hx
    rcases eq_or_lt_of_le hx.1 with hxa|hxa
    · subst x
      rw [Metric.continuousWithinAt_iff]
      intro ε he
      obtain ⟨δ,hd,H⟩ := hr ε he
      refine ⟨δ,hd,fun y hy hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      rcases eq_or_lt_of_le hy.1 with hya|hya
      · subst y; simpa using he
      · have hp : 0<y-a := sub_pos.mpr hya
        exact H y hp (by simpa [abs_of_pos hp] using hdist)
    · rcases eq_or_lt_of_le hx.2 with hxb|hxb
      · subst x
        rw [Metric.continuousWithinAt_iff]
        intro ε he
        obtain ⟨δ,hd,H⟩ := hl ε he
        refine ⟨δ,hd,fun y hy hdist => ?_⟩
        rw [Real.dist_eq] at hdist ⊢
        rcases eq_or_lt_of_le hy.2 with hyb|hyb
        · subst y; simpa using he
        · have hn : y-b<0 := sub_neg.mpr hyb
          exact H y (by linarith) (by simpa [abs_of_neg hn,neg_sub] using hdist)
      · exact (hi x ⟨hxa,hxb⟩).continuousWithinAt
  · intro hf
    refine ⟨?_,?_,?_⟩
    · intro x hx
      exact (hf x ⟨hx.1.le,hx.2.le⟩).continuousAt
        (Icc_mem_nhds hx.1 hx.2)
    · intro ε he
      obtain ⟨δ,hd,H⟩ := Metric.continuousWithinAt_iff.mp (hf a ⟨le_rfl,hab.le⟩) ε he
      refine ⟨min δ (b-a),lt_min hd (sub_pos.mpr hab),fun x hp hx => ?_⟩
      have hxa : a<x := sub_pos.mp hp
      have hxb : x<b := by linarith [lt_of_lt_of_le hx (min_le_right ..)]
      have hh := H (show x∈Icc a b from ⟨hxa.le,hxb.le⟩)
        (by simpa [Real.dist_eq,abs_of_pos hp] using lt_of_lt_of_le hx (min_le_left ..))
      simpa [Real.dist_eq] using hh
    · intro ε he
      obtain ⟨δ,hd,H⟩ := Metric.continuousWithinAt_iff.mp (hf b ⟨hab.le,le_rfl⟩) ε he
      refine ⟨min δ (b-a),lt_min hd (sub_pos.mpr hab),fun x hp hx => ?_⟩
      have hxb : x<b := sub_pos.mp hp
      have hxa : a<x := by linarith [lt_of_lt_of_le hx (min_le_right ..)]
      have hn : x-b<0 := sub_neg.mpr hxb
      have hh := H (show x∈Icc a b from ⟨hxa.le,hxb.le⟩)
        (by simpa [Real.dist_eq,abs_of_neg hn,neg_sub] using lt_of_lt_of_le hx (min_le_left ..))
      simpa [Real.dist_eq] using hh

-- 2. Continuity of the floor and fractional-part functions (Chapter 4,
-- Problem 17). The square-root interpolation is continuous at integers too.
def floorReal (x : ℝ) : ℝ := (⌊x⌋:ℤ)
def frac (x : ℝ) : ℝ := Int.fract x
def floorInterpolant (x : ℝ) := floorReal x+Real.sqrt (frac x)

theorem floor_noninteger (a : ℝ) (ha : a≠(⌊a⌋:ℝ)) :
    ContinuousAt floorReal a := by
  have h : ContinuousOn floorReal (Ico (⌊a⌋:ℝ) ((⌊a⌋:ℝ)+1)) :=
    continuousOn_floor (α:=ℝ) ⌊a⌋
  exact h.continuousAt (Ico_mem_nhds ((Int.floor_le a).lt_of_ne ha.symm) (Int.lt_floor_add_one a))

theorem floor_not_continuous_int (n : ℤ) : ¬ContinuousAt floorReal n := by
  intro h
  have H : Tendsto floorReal (𝓝[<] (n:ℝ)) (𝓝 (n:ℝ)) := by
    have hh := h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (n:ℝ)))
    simpa [floorReal] using hh
  have K := tendsto_floor_left' (α:=ℝ) n
  have he := tendsto_nhds_unique H K
  linarith

theorem floor_continuous_iff (a : ℝ) :
    ContinuousAt floorReal a ↔ ¬∃ n : ℤ, (n:ℝ)=a := by
  constructor
  · intro h
    rintro ⟨n,rfl⟩
    exact floor_not_continuous_int n h
  · intro h
    apply floor_noninteger
    intro he
    exact h ⟨⌊a⌋,he.symm⟩

theorem frac_continuous_iff (a : ℝ) :
    ContinuousAt frac a ↔ ¬∃ n : ℤ, (n:ℝ)=a := by
  constructor
  · intro h
    apply (floor_continuous_iff a).1
    have H := continuousAt_id.sub h
    have he : (fun x : ℝ => x-frac x)=floorReal := by
      funext x
      change x-(x-(⌊x⌋:ℝ))=(⌊x⌋:ℝ)
      ring
    change ContinuousAt (fun x : ℝ => x-frac x) a at H
    rw [he] at H
    exact H
  · intro h
    apply continuousAt_fract
    intro he
    exact h ⟨⌊a⌋,he.symm⟩

theorem sqrt_frac_continuous_iff (a : ℝ) :
    ContinuousAt (fun x => Real.sqrt (frac x)) a ↔ ¬∃ n : ℤ, (n:ℝ)=a := by
  constructor
  · intro h
    apply (frac_continuous_iff a).1
    have H := h.pow 2
    have he : (fun x => Real.sqrt (frac x)^2)=frac := by
      funext x; exact Real.sq_sqrt (Int.fract_nonneg x)
    rwa [he] at H
  · intro h
    exact Real.continuous_sqrt.continuousAt.comp ((frac_continuous_iff a).2 h)

theorem floorInterpolant_continuous : Continuous floorInterpolant := by
  apply continuous_iff_continuousAt.mpr
  intro a
  by_cases ha : ∃ n : ℤ, (n:ℝ)=a
  · obtain ⟨n,rfl⟩ := ha
    have hright := (tendsto_floor_right' (α:=ℝ) n).add ((tendsto_fract_right' (α:=ℝ) n).sqrt)
    have hleft := (tendsto_floor_left' (α:=ℝ) n).add ((tendsto_fract_left' (α:=ℝ) n).sqrt)
    have hr : Tendsto floorInterpolant (𝓝[≥] (n:ℝ)) (𝓝 (floorInterpolant n)) := by
      simpa [floorInterpolant,floorReal,frac] using hright
    have hl : Tendsto floorInterpolant (𝓝[<] (n:ℝ)) (𝓝 (floorInterpolant n)) := by
      convert hleft using 1 <;> simp [floorInterpolant,floorReal,frac] <;> ring
    have H := hr.sup hl
    rw [←nhdsWithin_union,show Ici (n:ℝ) ∪ Iio (n:ℝ)=univ by ext x; simp; exact le_or_gt _ _] at H
    simpa [ContinuousAt] using H
  · exact ((floor_continuous_iff a).2 ha).add ((sqrt_frac_continuous_iff a).2 ha)


-- Remaining floor compositions in Exercise 2, on their ordinary domains.
def reciprocalFloor (x : ℝ) := floorReal (1/x)
def reciprocalOfFloor (x : ℝ) := 1/reciprocalFloor x

theorem reciprocalFloor_continuous_iff (a : ℝ) (ha : a≠0) :
    ContinuousAt reciprocalFloor a ↔ ¬∃ n : ℤ, (n:ℝ)=1/a := by
  have H : ContinuousAt (fun x : ℝ => 1/x) a := continuousAt_const.div continuousAt_id ha
  constructor
  · intro h
    have ha' : 1/a≠0 := by positivity
    have K : ContinuousAt (fun x : ℝ => 1/x) (1/a) := continuousAt_const.div continuousAt_id ha'
    have h' : ContinuousAt reciprocalFloor (1/(1/a)) := by simpa using h
    have HH := theorem2_comp K h'
    have he : (fun x : ℝ => reciprocalFloor (1/x))=floorReal := by
      funext x; simp [reciprocalFloor,one_div]
    rw [he] at HH
    exact (floor_continuous_iff _).1 HH
  · intro h
    exact theorem2_comp (f:=floorReal) (g:=fun x : ℝ => 1/x) H ((floor_continuous_iff _).2 h)

theorem reciprocalOfFloor_continuous_iff (a : ℝ) (ha : a≠0) (hf : reciprocalFloor a≠0) :
    ContinuousAt reciprocalOfFloor a ↔ ¬∃ n : ℤ, (n:ℝ)=1/a := by
  constructor
  · intro h
    have hn : reciprocalOfFloor a≠0 := by unfold reciprocalOfFloor; positivity
    have H := theorem1_inv h hn
    have he : (fun x => 1/reciprocalOfFloor x)=reciprocalFloor := by
      funext x; simp [reciprocalOfFloor,one_div]
    rw [he] at H
    exact (reciprocalFloor_continuous_iff a ha).1 H
  · intro h
    exact theorem1_inv ((reciprocalFloor_continuous_iff a ha).2 h) hf

-- Decimal-expansion exercises (Chapter 4, Problem 19).
-- The digit index is zero-based after the decimal point. At zero the
-- ordinary all-zero expansion is used; otherwise terminating positive
-- magnitudes may be represented by trailing nines.
def decimalDigit (x : ℝ) (n : ℕ) : ℤ :=
  if x=0 then 0 else (⌈|x| * 10^(n+1)⌉-1)%10
def sevenPositions (x : ℝ) : Set ℕ := {n | decimalDigit x n=7}
def digitCount (x : ℝ) : ℝ := (sevenPositions x).ncard
def infiniteSeven (x : ℝ) : ℝ := if (sevenPositions x).Infinite then 1 else 0
def firstOne (x : ℝ) : ℝ := if h : ∃ n, decimalDigit x n=1 then Nat.find h+1 else 0
def truncateSeven (x : ℝ) : ℝ :=
  if h : ∃ n, decimalDigit x n=7 then
    ((⌈|x| * 10^(Nat.find h+1)⌉-1:ℤ):ℝ)/10^(Nat.find h+1)*(if x<0 then -1 else 1)
  else x
def decimalExercise : Fin 6 → ℝ → ℝ
  | 0 => fun x => decimalDigit x 0
  | 1 => fun x => decimalDigit x 1
  | 2 => digitCount
  | 3 => infiniteSeven
  | 4 => truncateSeven
  | 5 => firstOne

-- Away from the decimal grid, any specified digit is locally constant.
theorem digit_locally_constant (a : ℝ) (n : ℕ)
    (ha : a≠0) (hgrid : ¬∃ k : ℤ, (k:ℝ)=|a| * 10^(n+1)) :
    ∃ δ > 0, ∀ x : ℝ, |x-a| < δ → decimalDigit x n=decimalDigit a n := by
  let t : ℝ := 10^(n+1)
  let k : ℤ := ⌈|a| *t⌉
  have ht : 0<t := by dsimp [t]; positivity
  have hk := Int.ceil_eq_iff.mp (show ⌈|a| *t⌉=k from rfl)
  have hku : |a| *t<(k:ℝ) := by
    apply lt_of_le_of_ne hk.2
    intro he
    exact hgrid ⟨k,he.symm⟩
  let δ := min (|a|/2) (min (|a| *t-((k:ℝ)-1)) ((k:ℝ)-|a| *t)/t)
  have hδ : 0<δ := by
    dsimp [δ]
    exact lt_min (div_pos (abs_pos.mpr ha) (by norm_num))
      (div_pos (lt_min (sub_pos.mpr hk.1) (sub_pos.mpr hku)) ht)
  refine ⟨δ,hδ,fun x hx => ?_⟩
  have hxa : x≠0 := by
    intro he; subst x
    have hh : |0-a| < |a|/2 := lt_of_lt_of_le hx (min_le_left ..)
    rw [zero_sub,abs_neg] at hh
    linarith [abs_nonneg a]
  have hd : |x-a| *t<min (|a| *t-((k:ℝ)-1)) ((k:ℝ)-|a| *t) := by
    have hh := lt_of_lt_of_le hx (min_le_right ..)
    exact (lt_div_iff₀ ht).mp hh
  have hdist : |(|x| *t)-(|a| *t)| < min (|a| *t-((k:ℝ)-1)) ((k:ℝ)-|a| *t) := by
    rw [←sub_mul,abs_mul,abs_of_pos ht]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_abs_sub_abs_le_abs_sub x a) ht.le) hd
  have hl := abs_lt.mp hdist
  have hlow := min_le_left (|a| *t-((k:ℝ)-1)) ((k:ℝ)-|a| *t)
  have hhigh := min_le_right (|a| *t-((k:ℝ)-1)) ((k:ℝ)-|a| *t)
  have heq : ⌈|x| *t⌉=k := Int.ceil_eq_iff.mpr ⟨by linarith [hl.1],by linarith [hl.2]⟩
  simp only [decimalDigit,if_neg hxa,if_neg ha]
  change (⌈|x| *t⌉-1)%10=(⌈|a| *t⌉-1)%10
  rw [heq]

theorem digit_continuous_off_grid (a : ℝ) (n : ℕ)
    (ha : a≠0) (hgrid : ¬∃ k : ℤ, (k:ℝ)=|a| * 10^(n+1)) :
    ContinuousAt (fun x => (decimalDigit x n:ℝ)) a := by
  obtain ⟨δ,hd,H⟩ := digit_locally_constant a n ha hgrid
  apply (continuousAt_iff_ED ..).2
  intro ε he
  refine ⟨δ,hd,fun x hx => ?_⟩
  dsimp
  rw [H x hx]
  simpa using he

theorem digit_continuous_zero (n : ℕ) :
    ContinuousAt (fun x => (decimalDigit x n:ℝ)) 0 := by
  apply (continuousAt_iff_ED ..).2
  intro ε he
  let t : ℝ := 10^(n+1)
  have ht : 0<t := by dsimp [t]; positivity
  refine ⟨1/t,by positivity,fun x hx => ?_⟩
  by_cases h : x=0
  · subst x; simpa using he
  · have hx' : |x|<1/t := by simpa using hx
    have hxt : |x| *t<1 := (lt_div_iff₀ ht).mp hx'
    have hp : 0 < |x| *t := mul_pos (abs_pos.mpr h) ht
    have hc : ⌈|x| *t⌉=(1:ℤ) := Int.ceil_eq_iff.mpr ⟨by simpa using hp,by simpa using hxt.le⟩
    change |(decimalDigit x n:ℝ)-(decimalDigit 0 n:ℝ)| < ε
    have hh : decimalDigit x n=0 := by
      simp only [decimalDigit,if_neg h]
      change (⌈|x| *t⌉-1)%10=0
      rw [hc]
      norm_num
    rw [hh]
    have hz : decimalDigit 0 n=0 := by simp [decimalDigit]
    rw [hz]
    simpa using he

-- At each nonzero grid point the recurring-nine digit changes on
-- the side where the magnitude increases.
theorem digit_not_continuous_grid (a : ℝ) (n : ℕ) (ha : a≠0)
    (hgrid : ∃ k : ℤ, (k:ℝ)=|a| * 10^(n+1)) :
    ¬ContinuousAt (fun x => (decimalDigit x n:ℝ)) a := by
  rintro h
  obtain ⟨k,hk⟩ := hgrid
  let t : ℝ := 10^(n+1)
  change (k:ℝ)=|a| *t at hk
  have ht : 0<t := by dsimp [t]; positivity
  obtain ⟨d,hd,H⟩ := (continuousAt_iff_ED ..).1 h (1/2) (by norm_num)
  let r := min d (1/t)/2
  have hr : 0<r := by dsimp [r]; positivity
  have hrd : r<d := by dsimp [r]; linarith [min_le_left d (1/t)]
  have hrt : r<1/t := by dsimp [r]; linarith [min_le_right d (1/t),show 0<1/t by positivity]
  let x := if 0<a then a+r else a-r
  have hxabs : |x|=|a|+r := by
    dsimp [x]
    split
    · rw [abs_of_pos (by linarith),abs_of_pos ‹0<a›]
    · have hn : a<0 := lt_of_le_of_ne (le_of_not_gt ‹¬0<a›) ha
      rw [abs_of_neg (by linarith),abs_of_neg hn]
      ring
  have hxdis : |x-a|=r := by
    dsimp [x]
    split
    · rw [show a+r-a=r by ring,abs_of_pos hr]
    · rw [show a-r-a= -r by ring,abs_neg,abs_of_pos hr]
  have hxn : x≠0 := by
    intro hz
    rw [hz,abs_zero] at hxabs
    linarith [abs_nonneg a]
  have hca : ⌈|a| *t⌉=k := by rw [←hk]; simp
  have hcx : ⌈|x| *t⌉=k+1 := by
    apply Int.ceil_eq_iff.mpr
    push_cast
    rw [hxabs]
    have hrt' := (lt_div_iff₀ ht).mp hrt
    constructor <;> nlinarith [mul_pos hr ht]
  have h1 : decimalDigit a n=(k-1)%10 := by
    simp only [decimalDigit,if_neg ha]
    change (⌈|a| *t⌉-1)%10=(k-1)%10
    rw [hca]
  have h2 : decimalDigit x n=k%10 := by
    simp only [decimalDigit,if_neg hxn]
    change (⌈|x| *t⌉-1)%10=k%10
    rw [hcx]
    ring_nf
  have hh := H x (by rwa [hxdis])
  change |(decimalDigit x n:ℝ)-(decimalDigit a n:ℝ)| < 1/2 at hh
  rw [h1,h2] at hh
  have he : (k%10:ℤ)≠(k-1)%10 := by omega
  have hdif : (1:ℤ)≤|(k%10:ℤ)-(k-1)%10| := by
    have hne : (k%10:ℤ)-(k-1)%10≠0 := sub_ne_zero.mpr he
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · rw [abs_of_neg hlt]; omega
    · rw [abs_of_pos hgt]; omega
  have hreal : (1:ℝ)≤|(↑(k%10):ℝ)-(↑((k-1)%10):ℝ)| := by exact_mod_cast hdif
  linarith

theorem digit_continuous_iff (a : ℝ) (n : ℕ) :
    ContinuousAt (fun x => (decimalDigit x n:ℝ)) a ↔
      a=0 ∨ ¬∃ k : ℤ, (k:ℝ)=|a| * 10^(n+1) := by
  constructor
  · intro h
    by_cases ha : a=0
    · exact Or.inl ha
    · right
      intro hg
      exact digit_not_continuous_grid a n ha hg h
  · rintro (rfl|h)
    · exact digit_continuous_zero n
    · by_cases ha : a=0
      · subst a; exact digit_continuous_zero n
      · exact digit_continuous_off_grid a n ha h

-- Explicitly named statement of the unsolved classification task, not
-- a theorem claiming that the decimal continuity analysis is complete.
def DecimalContinuityClassification (S : Fin 6 → Set ℝ) : Prop :=
  ∀ i a, ContinuousAt (decimalExercise i) a ↔ a∈S i

end Exercises
end
end Spivak.Calculus.Chapter06

#print axioms Spivak.Calculus.Chapter06.continuousAt_iff_limit
#print axioms Spivak.Calculus.Chapter06.theorem2_comp
#print axioms Spivak.Calculus.Chapter06.theorem3_pos
#print axioms Spivak.Calculus.Chapter06.Exercises.ex16_d
#print axioms Spivak.Calculus.Chapter06.Exercises.ex16_e
#print axioms Spivak.Calculus.Chapter06.Exercises.thomae_limit
#print axioms Spivak.Calculus.Chapter06.Exercises.ex6_b
