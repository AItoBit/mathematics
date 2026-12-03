import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.ByContra

/-!
# Chapter 5. Limits
Source: Michael Spivak, *Calculus*, pp. 90–112.
The epsilon-delta definition excludes the approach point. All angles are radians.
For partial functions the punctured domain must contain an entire sufficiently
small punctured interval; real division in Lean is total, so nonzero hypotheses
are recorded where the ordinary quotient would otherwise be undefined.
-/
namespace Spivak.Calculus.Chapter05
open Set Filter Topology
open scoped BigOperators
noncomputable section
open Classical

def Limit (f : ℝ → ℝ) (a l : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, 0 < |x-a| → |x-a| < δ → |f x-l| < ε

def PartialLimit (D : Set ℝ) (f : ℝ → ℝ) (a l : ℝ) : Prop :=
  (∃ δ > 0, ∀ x, 0 < |x-a| → |x-a| < δ → x ∈ D) ∧ Limit f a l

def HasLimit (f : ℝ → ℝ) (a : ℝ) : Prop := ∃ l, Limit f a l

def RightLimit (f : ℝ → ℝ) (a l : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, 0 < x-a → x-a < δ → |f x-l| < ε

def LeftLimit (f : ℝ → ℝ) (a l : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, 0 < a-x → a-x < δ → |f x-l| < ε

def TopLimit (f : ℝ → ℝ) (l : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℝ, ∀ x > N, |f x-l| < ε

def BotLimit (f : ℝ → ℝ) (l : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℝ, ∀ x < N, |f x-l| < ε

def InfiniteLimit (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ N : ℝ, ∃ δ > 0, ∀ x : ℝ, 0 < |x-a| → |x-a| < δ → N < f x

def RightInfinite (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ N : ℝ, ∃ δ > 0, ∀ x : ℝ, 0 < x-a → x-a < δ → N < f x

def LeftInfinite (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ N : ℝ, ∃ δ > 0, ∀ x : ℝ, 0 < a-x → a-x < δ → N < f x

def TopInfinite (f : ℝ → ℝ) : Prop := ∀ N : ℝ, ∃ M : ℝ, ∀ x > M, N < f x

def BotInfinite (f : ℝ → ℝ) : Prop := ∀ N : ℝ, ∃ M : ℝ, ∀ x < M, N < f x

theorem limit_iff_tendsto (f : ℝ → ℝ) (a l : ℝ) :
    Limit f a l ↔ Tendsto f (𝓝[≠] a) (𝓝 l) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  simp only [Limit, Real.dist_eq, mem_compl_iff, mem_singleton_iff, abs_pos, sub_ne_zero]

theorem right_iff_tendsto (f : ℝ → ℝ) (a l : ℝ) :
    RightLimit f a l ↔ Tendsto f (𝓝[>] a) (𝓝 l) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  constructor <;> intro h ε he
  · obtain ⟨δ,hd,H⟩ := h ε he
    refine ⟨δ,hd,?_⟩
    intro x hx hxd
    have hp : 0<x-a := sub_pos.mpr hx
    rw [Real.dist_eq, abs_of_pos hp] at hxd
    simpa [Real.dist_eq] using H x hp hxd
  · obtain ⟨δ,hd,H⟩ := h ε he
    refine ⟨δ,hd,?_⟩
    intro x hx hxd
    have hh := H (show x ∈ Ioi a from sub_pos.mp hx)
      (by simpa [Real.dist_eq, abs_of_pos hx] using hxd)
    simpa [Real.dist_eq] using hh

theorem left_iff_tendsto (f : ℝ → ℝ) (a l : ℝ) :
    LeftLimit f a l ↔ Tendsto f (𝓝[<] a) (𝓝 l) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  constructor <;> intro h ε he
  · obtain ⟨δ,hd,H⟩ := h ε he
    refine ⟨δ,hd,?_⟩
    intro x hx hxd
    have hp : x-a<0 := sub_neg.mpr hx
    rw [Real.dist_eq, abs_of_neg hp, neg_sub] at hxd
    simpa [Real.dist_eq] using H x (sub_pos.mpr hx) hxd
  · obtain ⟨δ,hd,H⟩ := h ε he
    refine ⟨δ,hd,?_⟩
    intro x hx hxd
    have hn : x-a<0 := by linarith
    have hh := H (show x ∈ Iio a from sub_pos.mp hx)
      (by simpa [Real.dist_eq,abs_of_neg hn,neg_sub] using hxd)
    simpa [Real.dist_eq] using hh

theorem top_iff_tendsto (f : ℝ → ℝ) (l : ℝ) :
    TopLimit f l ↔ Tendsto f atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop]
  constructor <;> intro h ε he
  · obtain ⟨N,H⟩ := h ε he
    refine ⟨N+1,?_⟩
    intro x hx
    simpa [Real.dist_eq] using H x (by linarith)
  · obtain ⟨N,H⟩ := h ε he
    exact ⟨N,fun x hx => by simpa [Real.dist_eq] using H x hx.le⟩

theorem bot_iff_top (f : ℝ → ℝ) (l : ℝ) :
    BotLimit f l ↔ TopLimit (fun x => f (-x)) l := by
  constructor <;> intro h ε he
  · obtain ⟨N,H⟩ := h ε he
    exact ⟨-N,fun x hx => H (-x) (by linarith)⟩
  · obtain ⟨N,H⟩ := h ε he
    refine ⟨-N,fun x hx => ?_⟩
    simpa using H (-x) (by linarith)

theorem of_continuousAt {f : ℝ → ℝ} {a : ℝ} (h : ContinuousAt f a) :
    Limit f a (f a) :=
  (limit_iff_tendsto ..).2 (h.tendsto.mono_left nhdsWithin_le_nhds)

theorem limit_const (a c : ℝ) : Limit (fun _ => c) a c := by
  intro ε he
  exact ⟨1,one_pos,fun x _ _ => by simpa using he⟩

theorem limit_id (a : ℝ) : Limit id a a := by
  intro ε he
  exact ⟨ε,he,fun x _ hx => hx⟩

theorem limit_negation (f : ℝ → ℝ) (a l : ℝ) :
    ¬ Limit f a l ↔ ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ,
      0 < |x-a| ∧ |x-a| < δ ∧ ε ≤ |f x-l| := by
  unfold Limit
  push_neg
  rfl

-- Theorem 1, with a concrete punctured point a + min(δ₁,δ₂)/2.
theorem limit_unique {f : ℝ → ℝ} {a l m : ℝ}
    (hl : Limit f a l) (hm : Limit f a m) : l=m := by
  by_contra h
  have hp : 0 < |l-m|/2 := div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num)
  obtain ⟨d,hd,H⟩ := hl _ hp
  obtain ⟨e,he,K⟩ := hm _ hp
  let x := a+min d e/2
  have hx : |x-a|=min d e/2 := by
    dsimp [x]
    rw [show a+min d e/2-a=min d e/2 by ring,abs_of_pos (by positivity)]
  have hpos : 0 < |x-a| := by rw [hx]; positivity
  have hxd : |x-a| < d := by rw [hx]; linarith [min_le_left d e]
  have hxe : |x-a| < e := by rw [hx]; linarith [min_le_right d e]
  have hh := abs_add_le (l-f x) (f x-m)
  rw [show l-f x+(f x-m)=l-m by ring,abs_sub_comm l (f x)] at hh
  linarith [H x hpos hxd,K x hpos hxe]

-- Lemma on numerical estimates (p. 101).
theorem estimate_add (x y u v ε : ℝ)
    (hx : |x-u| < ε/2) (hy : |y-v| < ε/2) :
    |(x+y)-(u+v)| < ε := by
  rw [show x+y-(u+v)=x-u+(y-v) by ring]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

theorem estimate_mul (x y u v ε : ℝ) (he : 0 < ε)
    (hx : |x-u| < min 1 (ε/(2*(|v|+1))))
    (hy : |y-v| < ε/(2*(|u|+1))) : |x*y-u*v| < ε := by
  have h₁ := lt_of_lt_of_le hx (min_le_left _ _)
  have h₂ := lt_of_lt_of_le hx (min_le_right _ _)
  have hb : |x| < 1+|u| := by
    have hh := abs_add_le (x-u) u
    rw [sub_add_cancel] at hh
    linarith
  have h₃ := (lt_div_iff₀ (by positivity : 0<2*(|v|+1))).mp h₂
  have h₄ := (lt_div_iff₀ (by positivity : 0<2*(|u|+1))).mp hy
  have A := mul_le_mul_of_nonneg_right hb.le (abs_nonneg (y-v))
  have B := mul_le_mul_of_nonneg_right (show |v| ≤ |v|+1 by linarith) (abs_nonneg (x-u))
  rw [show x*y-u*v=x*(y-v)+v*(x-u) by ring]
  have H := abs_add_le (x*(y-v)) (v*(x-u))
  rw [abs_mul,abs_mul] at H
  nlinarith

theorem estimate_inv (y v ε : ℝ) (hv : v≠0) (he : 0 < ε)
    (hy : |y-v| < min (|v|/2) (ε*|v|^2/2)) :
    y≠0 ∧ |1/y-1/v| < ε := by
  have h₁ := lt_of_lt_of_le hy (min_le_left _ _)
  have h₂ := lt_of_lt_of_le hy (min_le_right _ _)
  have hpos : 0 < |v| := abs_pos.mpr hv
  have hb : |v|/2 < |y| := by
    have hh := abs_add_le (v-y) y
    rw [sub_add_cancel,abs_sub_comm v y] at hh
    linarith
  have hn : y≠0 := by
    intro h; subst y; simp at hb; linarith
  refine ⟨hn,?_⟩
  rw [show 1/y-1/v=(v-y)/(y*v) by field_simp [hn,hv] <;> ring,abs_div,abs_mul,abs_sub_comm v y]
  apply (div_lt_iff₀ (by positivity : 0 < |y| *|v|)).2
  have hh := mul_lt_mul_of_pos_right hb (show 0 < ε*|v| by positivity)
  nlinarith

-- Theorem 2 and derived algebraic laws.
theorem limit_add {f g : ℝ → ℝ} {a l m : ℝ}
    (hf : Limit f a l) (hg : Limit g a m) :
    Limit (fun x => f x+g x) a (l+m) := by
  intro ε he
  obtain ⟨d,hd,H⟩ := hf (ε/2) (by positivity)
  obtain ⟨e,he',K⟩ := hg (ε/2) (by positivity)
  refine ⟨min d e,lt_min hd he',?_⟩
  intro x hp hx
  exact estimate_add _ _ _ _ _ (H x hp (lt_of_lt_of_le hx (min_le_left ..)))
    (K x hp (lt_of_lt_of_le hx (min_le_right ..)))

theorem limit_mul {f g : ℝ → ℝ} {a l m : ℝ}
    (hf : Limit f a l) (hg : Limit g a m) :
    Limit (fun x => f x*g x) a (l*m) := by
  intro ε he
  obtain ⟨d,hd,H⟩ := hf (min 1 (ε/(2*(|m|+1)))) (lt_min one_pos (by positivity))
  obtain ⟨e,he',K⟩ := hg (ε/(2*(|l|+1))) (by positivity)
  refine ⟨min d e,lt_min hd he',?_⟩
  intro x hp hx
  exact estimate_mul _ _ _ _ _ he (H x hp (lt_of_lt_of_le hx (min_le_left ..)))
    (K x hp (lt_of_lt_of_le hx (min_le_right ..)))

theorem limit_inv {f : ℝ → ℝ} {a l : ℝ} (hf : Limit f a l) (hl : l≠0) :
    Limit (fun x => 1/f x) a (1/l) := by
  intro ε he
  obtain ⟨δ,hd,H⟩ := hf (min (|l|/2) (ε*|l|^2/2))
    (lt_min (by positivity) (by positivity))
  exact ⟨δ,hd,fun x hp hx => (estimate_inv _ _ _ hl he (H x hp hx)).2⟩

theorem limit_eventually_nonzero {f : ℝ → ℝ} {a l : ℝ} (hf : Limit f a l) (hl : l≠0) :
    ∃ δ > 0, ∀ x, 0 < |x-a| → |x-a| < δ → f x≠0 := by
  obtain ⟨δ,hd,H⟩ := hf (|l|/2) (by positivity)
  refine ⟨δ,hd,fun x hp hx hz => ?_⟩
  have hh := H x hp hx
  rw [hz,zero_sub,abs_neg] at hh
  linarith [abs_nonneg l]

theorem limit_sub {f g : ℝ → ℝ} {a l m : ℝ}
    (hf : Limit f a l) (hg : Limit g a m) : Limit (fun x => f x-g x) a (l-m) :=
  (limit_iff_tendsto ..).2 ((limit_iff_tendsto ..).1 hf |>.sub ((limit_iff_tendsto ..).1 hg))

theorem limit_div {f g : ℝ → ℝ} {a l m : ℝ}
    (hf : Limit f a l) (hg : Limit g a m) (hm : m≠0) :
    Limit (fun x => f x/g x) a (l/m) :=
  (limit_iff_tendsto ..).2 ((limit_iff_tendsto ..).1 hf |>.div ((limit_iff_tendsto ..).1 hg) hm)

theorem limit_pow {f : ℝ → ℝ} {a l : ℝ} (hf : Limit f a l) (n : ℕ) :
    Limit (fun x => f x^n) a (l^n) :=
  (limit_iff_tendsto ..).2 (((limit_iff_tendsto ..).1 hf).pow n)

theorem limit_congr {f g : ℝ → ℝ} {a l d : ℝ} (hd : 0 < d)
    (h : ∀ x, 0 < |x-a| → |x-a| < d → f x=g x) :
    Limit f a l ↔ Limit g a l := by
  constructor <;> intro H ε he <;> obtain ⟨e,he',K⟩ := H ε he
  · refine ⟨min d e,lt_min hd he',?_⟩
    intro x hp hx
    rw [←h x hp (lt_of_lt_of_le hx (min_le_left ..))]
    exact K x hp (lt_of_lt_of_le hx (min_le_right ..))
  · refine ⟨min d e,lt_min hd he',?_⟩
    intro x hp hx
    rw [h x hp (lt_of_lt_of_le hx (min_le_left ..))]
    exact K x hp (lt_of_lt_of_le hx (min_le_right ..))

theorem limit_congr_ne {f g : ℝ → ℝ} {a l : ℝ}
    (h : ∀ x ≠ a, f x=g x) : Limit f a l ↔ Limit g a l :=
  limit_congr one_pos (fun x hp _ => h x (sub_ne_zero.mp (abs_pos.mp hp)))

theorem limit_bounded {f : ℝ → ℝ} {a l : ℝ} (h : Limit f a l) :
    ∃ δ > 0, ∃ M : ℝ, ∀ x, 0 < |x-a| → |x-a| < δ → |f x| < M := by
  obtain ⟨δ,hd,H⟩ := h 1 one_pos
  refine ⟨δ,hd,|l|+1,?_⟩
  intro x hp hx
  have hh := abs_add_le (f x-l) l
  rw [sub_add_cancel] at hh
  linarith [H x hp hx]

theorem limit_mul_bounded {f g : ℝ → ℝ} {a M : ℝ}
    (hf : Limit f a 0) (hg : ∀ x, |g x| ≤ M) : Limit (fun x => f x*g x) a 0 := by
  intro ε he
  have hM : 0≤M := le_trans (abs_nonneg _) (hg 0)
  obtain ⟨d,hd,H⟩ := hf (ε/(M+1)) (by positivity)
  refine ⟨d,hd,?_⟩
  intro x hp hx
  have hh := H x hp hx
  rw [sub_zero] at hh ⊢
  rw [abs_mul]
  have hh' := (lt_div_iff₀ (by positivity : 0<M+1)).mp hh
  have H' := mul_le_mul_of_nonneg_left (hg x) (abs_nonneg (f x))
  nlinarith [abs_nonneg (f x)]

theorem example_x_sin_inv : Limit (fun x => x*Real.sin (1/x)) 0 0 :=
  limit_mul_bounded (limit_id 0) (fun _ => Real.abs_sin_le_one _)

theorem example_xsq_sin_inv : Limit (fun x => x^2*Real.sin (1/x)) 0 0 := by
  apply limit_mul_bounded (M:=1) _ (fun _ => Real.abs_sin_le_one _)
  simpa using limit_pow (limit_id 0) 2

theorem example_sqrt_abs_sin_inv : Limit (fun x => Real.sqrt |x| *Real.sin (1/x)) 0 0 := by
  apply limit_mul_bounded (M:=1) _ (fun _ => Real.abs_sin_le_one _)
  have h : ContinuousAt (fun x : ℝ => Real.sqrt |x|) 0 := by fun_prop
  simpa using of_continuousAt h


namespace Exercises

-- 1. Algebraic limits, with removability at a puncture.
theorem ex1_i : Limit (fun x => (x^2-1)/(x+1)) 1 0 := by
  have h : ContinuousAt (fun x : ℝ => (x^2-1)/(x+1)) 1 := by fun_prop (disch := norm_num)
  convert of_continuousAt h using 1 <;> norm_num

theorem ex1_ii : Limit (fun x => (x^3-8)/(x-2)) 2 12 := by
  apply (limit_congr_ne (g:=fun x => x^2+2*x+4) _).2
  · have h : ContinuousAt (fun x : ℝ => x^2+2*x+4) 2 := by fun_prop
    convert of_continuousAt h using 1 <;> norm_num
  · intro x hx
    field_simp [sub_ne_zero.mpr hx]
    <;> ring

theorem ex1_iii : Limit (fun x => (x^3-8)/(x-2)) 3 19 := by
  have h : ContinuousAt (fun x : ℝ => (x^3-8)/(x-2)) 3 := by fun_prop (disch := norm_num)
  convert of_continuousAt h using 1 <;> norm_num

theorem ex1_iv (y : ℝ) (n : ℕ) :
    Limit (fun x => (x^n-y^n)/(x-y)) y (n*y^(n-1)) := by
  apply (limit_iff_tendsto ..).2
  refine (hasDerivAt_pow n y).tendsto_slope.congr (fun x => ?_)
  exact slope_def_field _ _ _

theorem ex1_v (x : ℝ) (n : ℕ) :
    Limit (fun y => (x^n-y^n)/(x-y)) x (n*x^(n-1)) := by
  apply (limit_congr_ne (g:=fun y => (y^n-x^n)/(y-x)) _).2 (ex1_iv x n)
  intro y hy
  rw [← neg_div_neg_eq, neg_sub,neg_sub]

theorem ex1_vi (a : ℝ) (ha : 0<a) :
    Limit (fun h => (Real.sqrt (a+h)-Real.sqrt a)/h) 0 (1/(2*Real.sqrt a)) := by
  have H : ContinuousAt (fun h : ℝ => 1/(Real.sqrt (a+h)+Real.sqrt a)) 0 := by
    fun_prop (disch := (simp; positivity))
  have hS : Limit (fun h => 1/(Real.sqrt (a+h)+Real.sqrt a)) 0 (1/(2*Real.sqrt a)) := by
    convert of_continuousAt H using 1 <;> simp <;> ring
  apply (limit_congr (d:=a) ha _).2 hS
  intro x hp hx
  rw [sub_zero] at hp hx
  have hxn : x≠0 := abs_pos.mp hp
  have hax : 0<a+x := by have := (abs_lt.mp hx).1; linarith
  have hsa : 0<Real.sqrt a := Real.sqrt_pos.2 ha
  have hden : Real.sqrt (a+x)+Real.sqrt a ≠ 0 := by positivity
  field_simp [hxn,hden]
  nlinarith [Real.sq_sqrt hax.le,Real.sq_sqrt ha.le]

-- 2. Rationalization (the ordinary square roots are defined locally).
theorem ex2_i : Limit (fun x => (1-Real.sqrt x)/(1-x)) 1 (1/2) := by
  have H : ContinuousAt (fun x : ℝ => 1/(1+Real.sqrt x)) 1 := by fun_prop (disch := norm_num)
  apply (limit_congr (d:=1) one_pos _).2
  · convert of_continuousAt H using 1 <;> norm_num
  · intro x hp hx
    have hxn : 1-x≠0 := by intro h; have := abs_pos.mp hp; apply this; linarith
    have hx0 : 0≤x := by have := (abs_lt.mp hx).1; linarith
    have hden : 1+Real.sqrt x≠0 := by positivity
    field_simp [hxn,hden]
    nlinarith [Real.sq_sqrt hx0]

theorem ex2_ii : Limit (fun x => (1-Real.sqrt (1-x^2))/x) 0 0 := by
  have H : ContinuousAt (fun x : ℝ => x/(1+Real.sqrt (1-x^2))) 0 := by fun_prop (disch := norm_num)
  apply (limit_congr (d:=1) one_pos _).2
  · convert of_continuousAt H using 1 <;> norm_num
  · intro x hp hx
    rw [sub_zero] at hp hx
    have hn := abs_pos.mp hp
    have h₀ : 0≤1-x^2 := by
      have hh := abs_lt.mp hx
      nlinarith [mul_pos (show 0<1-x by linarith [hh.2]) (show 0<1+x by linarith [hh.1])]
    have hd : 1+Real.sqrt (1-x^2)≠0 := by positivity
    field_simp [hn,hd]
    nlinarith [Real.sq_sqrt h₀]

theorem ex2_iii : Limit (fun x => (1-Real.sqrt (1-x^2))/x^2) 0 (1/2) := by
  have H : ContinuousAt (fun x : ℝ => 1/(1+Real.sqrt (1-x^2))) 0 := by fun_prop (disch := norm_num)
  apply (limit_congr (d:=1) one_pos _).2
  · convert of_continuousAt H using 1 <;> norm_num
  · intro x hp hx
    rw [sub_zero] at hp hx
    have hn := abs_pos.mp hp
    have h₀ : 0≤1-x^2 := by
      have hh := abs_lt.mp hx
      nlinarith [mul_pos (show 0<1-x by linarith [hh.2]) (show 0<1+x by linarith [hh.1])]
    have hd : 1+Real.sqrt (1-x^2)≠0 := by positivity
    field_simp [hn,hd]
    nlinarith [Real.sq_sqrt h₀]

-- 3. Explicit epsilon-delta witnesses for several textbook examples.
theorem ex3_i (a ε : ℝ) (he : 0<ε) :
    ∃ δ > 0, ∀ x : ℝ, 0 < |x-a| → |x-a| < δ → |x^4-a^4| < ε :=
  limit_pow (limit_id a) 4 ε he

theorem ex3_ii (ε : ℝ) (he : 0<ε) :
    ∀ x : ℝ, |x-1| < min (1/2) (ε/2) → |1/x-1| < ε := by
  intro x hx
  have hh := estimate_inv x 1 ε one_ne_zero he (by simpa using hx)
  simpa using hh.2

theorem ex3_iii : Limit (fun x => x^4+1/x) 1 2 := by
  convert limit_add (limit_pow (limit_id 1) 4) (limit_inv (limit_id 1) one_ne_zero) using 1 <;> norm_num

theorem ex3_iv (ε : ℝ) (he : 0 < ε) (x : ℝ) (hx : |x| < ε) :
    |x/(1+Real.sin x^2)| < ε := by
  have hp : 0<1+Real.sin x^2 := by positivity
  rw [abs_div,abs_of_pos hp]
  apply (div_lt_iff₀ hp).2
  nlinarith [sq_nonneg (Real.sin x)]

theorem ex3_iv_delta : Limit (fun x => x/(1+Real.sin x^2)) 0 0 := by
  intro ε he
  exact ⟨ε,he,fun x _ hx => by simpa using ex3_iv ε he x (by simpa using hx)⟩

theorem ex3_v (ε : ℝ) (he : 0<ε) (x : ℝ) (hx : |x| < ε^2) :
    Real.sqrt |x| < ε := by
  have hs := Real.sq_sqrt (abs_nonneg x)
  have hnn := Real.sqrt_nonneg |x|
  by_contra hn
  have hh := mul_nonneg (show 0≤Real.sqrt |x|-ε by linarith)
    (show 0≤Real.sqrt |x|+ε by positivity)
  nlinarith

theorem ex3_vi : Limit Real.sqrt 1 1 := by
  simpa using of_continuousAt (Real.continuous_sqrt.continuousAt (x:=1))

-- 6. Given quantitative hypotheses, derive each limit law.
def FCondition (f : ℝ → ℝ) := ∀ ε > 0, ∀ x : ℝ,
  0 < |x-2| → |x-2| < Real.sin (ε^2/9)^2+ε → |f x-2| < ε
def GCondition (g : ℝ → ℝ) := ∀ ε > 0, ∀ x : ℝ,
  0 < |x-2| → |x-2| < ε^2 → |g x-4| < ε

theorem fCondition_limit {f : ℝ → ℝ} (h : FCondition f) : Limit f 2 2 := by
  intro ε he
  exact ⟨Real.sin (ε^2/9)^2+ε,by positivity,h ε he⟩
theorem gCondition_limit {g : ℝ → ℝ} (h : GCondition g) : Limit g 2 4 := by
  intro ε he
  exact ⟨ε^2,by positivity,h ε he⟩
theorem ex6_i {f g : ℝ → ℝ} (hf : FCondition f) (hg : GCondition g) :
    Limit (fun x => f x+g x) 2 6 := by
  convert limit_add (fCondition_limit hf) (gCondition_limit hg) using 1 <;> norm_num
theorem ex6_ii {f g : ℝ → ℝ} (hf : FCondition f) (hg : GCondition g) :
    Limit (fun x => f x*g x) 2 8 := by
  convert limit_mul (fCondition_limit hf) (gCondition_limit hg) using 1 <;> norm_num
theorem ex6_iii {g : ℝ → ℝ} (hg : GCondition g) :
    Limit (fun x => 1/g x) 2 (1/4) :=
  limit_inv (gCondition_limit hg) (by norm_num)
theorem ex6_iv {f g : ℝ → ℝ} (hf : FCondition f) (hg : GCondition g) :
    Limit (fun x => f x/g x) 2 (1/2) := by
  convert limit_div (fCondition_limit hf) (gCondition_limit hg) (by norm_num) using 1 <;> norm_num

-- 7. Halving delta does not necessarily halve the error.
theorem ex7 :
    (∀ x : ℝ, 0 < |x| → |x| < 1 → |(3/4:ℝ)| < 1) ∧
      ¬ (∀ x : ℝ, 0 < |x| → |x| < 1/2 → |(3/4:ℝ)| < 1/2) := by
  constructor
  · intros; norm_num
  · intro h
    have := h (1/4) (by norm_num) (by norm_num)
    norm_num at this

def signStep (x : ℝ) := if x<0 then (-1:ℝ) else 1

theorem limit_right_left {f : ℝ → ℝ} {a l : ℝ} :
    Limit f a l ↔ RightLimit f a l ∧ LeftLimit f a l := by
  constructor
  · intro h
    constructor <;> intro ε he <;> obtain ⟨δ,hd,H⟩ := h ε he
    · exact ⟨δ,hd,fun x hp hx => H x (by rwa [abs_of_pos hp]) (by rwa [abs_of_pos hp])⟩
    · refine ⟨δ,hd,fun x hp hx => ?_⟩
      have hn : x-a<0 := by linarith
      apply H x <;> rw [abs_of_neg hn,neg_sub] <;> assumption
  · rintro ⟨hr,hl⟩ ε he
    obtain ⟨d,hd,H⟩ := hr ε he
    obtain ⟨e,he',K⟩ := hl ε he
    refine ⟨min d e,lt_min hd he',?_⟩
    intro x hp hx
    rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp hp)) with hn|hn
    · have hh : x-a<0 := by linarith
      rw [abs_of_neg hh,neg_sub] at hx
      exact K x (by linarith) (lt_of_lt_of_le hx (min_le_right ..))
    · have hh : 0<x-a := by linarith
      rw [abs_of_pos hh] at hx
      exact H x hh (lt_of_lt_of_le hx (min_le_left ..))

theorem right_sign : RightLimit signStep 0 1 := by
  intro ε he
  refine ⟨1,one_pos,fun x hp _ => ?_⟩
  simp [signStep,show ¬ x<0 by linarith,he]
theorem left_sign : LeftLimit signStep 0 (-1) := by
  intro ε he
  refine ⟨1,one_pos,fun x hp _ => ?_⟩
  simp [signStep,show x<0 by linarith,he]

theorem no_sign_limit : ¬HasLimit signStep 0 := by
  rintro ⟨l,hl⟩
  have hr := (right_iff_tendsto ..).1 (limit_right_left.mp hl).1
  have hL := (left_iff_tendsto ..).1 (limit_right_left.mp hl).2
  have h₁ := tendsto_nhds_unique hr ((right_iff_tendsto ..).1 right_sign)
  have h₂ := tendsto_nhds_unique hL ((left_iff_tendsto ..).1 left_sign)
  linarith

-- 8. Nonexistent limits can cancel; multiplication by zero can hide them.
theorem ex8_a : ∃ f g : ℝ → ℝ, ¬HasLimit f 0 ∧ ¬HasLimit g 0 ∧
    HasLimit (fun x => f x+g x) 0 := by
  refine ⟨signStep,fun x => -signStep x,no_sign_limit,?_,0,?_⟩
  · rintro ⟨l,hl⟩
    apply no_sign_limit
    refine ⟨-l,?_⟩
    have h := ((limit_iff_tendsto ..).1 hl).neg
    simpa using (limit_iff_tendsto ..).2 h
  · simpa using limit_const 0 0

theorem ex8_a_product : ∃ f g : ℝ → ℝ, ¬HasLimit f 0 ∧ ¬HasLimit g 0 ∧
    HasLimit (fun x => f x*g x) 0 := by
  refine ⟨signStep,signStep,no_sign_limit,no_sign_limit,1,?_⟩
  have h : (fun x => signStep x*signStep x)=(fun _ => (1:ℝ)) := by
    funext x
    unfold signStep
    split <;> norm_num
  rw [h]
  exact limit_const 0 1

theorem ex8_b {f g : ℝ → ℝ} {a : ℝ} (hf : HasLimit f a)
    (hs : HasLimit (fun x => f x+g x) a) : HasLimit g a := by
  obtain ⟨l,hl⟩ := hf
  obtain ⟨m,hm⟩ := hs
  refine ⟨m-l,?_⟩
  convert limit_sub hm hl using 1
  funext x; ring

theorem ex8_c {f g : ℝ → ℝ} {a : ℝ} (hf : HasLimit f a) (hg : ¬HasLimit g a) :
    ¬HasLimit (fun x => f x+g x) a := fun h => hg (ex8_b hf h)

theorem ex8_d : ∃ f g : ℝ → ℝ, HasLimit f 0 ∧ ¬HasLimit g 0 ∧
    HasLimit (fun x => f x*g x) 0 := by
  refine ⟨fun _ => 0,signStep,⟨0,limit_const 0 0⟩,no_sign_limit,0,?_⟩
  simpa using limit_const 0 0

-- 9–11. Translation, centering and locality.
theorem ex9 (f : ℝ → ℝ) (a l : ℝ) :
    Limit f a l ↔ Limit (fun h => f (a+h)) 0 l := by
  constructor <;> intro h ε he <;> obtain ⟨δ,hd,H⟩ := h ε he
  · refine ⟨δ,hd,fun x hp hx => ?_⟩
    apply H (a+x)
    · simpa [show a+x-a=x by ring] using hp
    · simpa [show a+x-a=x by ring] using hx
  · refine ⟨δ,hd,fun x hp hx => ?_⟩
    have hh := H (x-a) (by simpa using hp) (by simpa using hx)
    simpa [show a+(x-a)=x by ring] using hh

theorem ex10_a (f : ℝ → ℝ) (a l : ℝ) :
    Limit f a l ↔ Limit (fun x => f x-l) a 0 := by simp [Limit]
theorem ex10_b (f : ℝ → ℝ) (a l : ℝ) :
    Limit f 0 l ↔ Limit (fun x => f (x-a)) a l := by
  have h := ex9 (fun x => f (x-a)) a l
  simpa [show ∀ x : ℝ, a+x-a=x by intro; ring] using h.symm

theorem ex11 {f g : ℝ → ℝ} {a l δ : ℝ} (hd : 0<δ)
    (h : ∀ x, 0 < |x-a| → |x-a| < δ → f x=g x) :
    Limit f a l ↔ Limit g a l := limit_congr hd h

-- 12–13. Order and squeeze, with eventual order allowed.
theorem ex12 {f g : ℝ → ℝ} {a l m d : ℝ} (hd : 0<d)
    (hf : Limit f a l) (hg : Limit g a m)
    (h : ∀ x, 0 < |x-a| → |x-a| < d → f x≤g x) : l≤m := by
  by_contra hn
  have he : 0<(l-m)/2 := by linarith
  obtain ⟨u,hu,H⟩ := hf _ he
  obtain ⟨v,hv,K⟩ := hg _ he
  let δ := min d (min u v)
  have hδ : 0<δ := by dsimp [δ]; positivity
  let x := a+δ/2
  have hx : |x-a|=δ/2 := by dsimp [x]; rw [show a+δ/2-a=δ/2 by ring,abs_of_pos (by positivity)]
  have hp : 0 < |x-a| := by rw [hx]; positivity
  have hxd : |x-a| < d := by rw [hx]; linarith [min_le_left d (min u v)]
  have hxu : |x-a| < u := by rw [hx]; linarith [min_le_right d (min u v), min_le_left u v]
  have hxv : |x-a| < v := by rw [hx]; linarith [min_le_right d (min u v), min_le_right u v]
  have h₁ := abs_lt.mp (H x hp hxu)
  have h₂ := abs_lt.mp (K x hp hxv)
  linarith [h x hp hxd,h₁.1,h₂.2]

theorem ex12_c : ∃ f g : ℝ → ℝ, (∀ x, f x<g x) ∧ Limit f 0 0 ∧ Limit g 0 0 := by
  refine ⟨fun _ => 0,fun x => if x=0 then 1 else x^2,?_,limit_const 0 0,?_⟩
  · intro x
    change 0 < (if x=0 then 1 else x^2)
    split
    · norm_num
    · exact sq_pos_of_ne_zero ‹x≠0›
  · apply (limit_congr_ne (g:=fun x => x^2) _).2
    · simpa using limit_pow (limit_id 0) 2
    · intro x hx; simp [hx]

theorem ex13 {f g h : ℝ → ℝ} {a l : ℝ}
    (hf : Limit f a l) (hh : Limit h a l)
    (hfg : ∀ x, f x≤g x) (hgh : ∀ x, g x≤h x) : Limit g a l := by
  intro ε he
  obtain ⟨d,hd,H⟩ := hf ε he
  obtain ⟨e,he',K⟩ := hh ε he
  refine ⟨min d e,lt_min hd he',?_⟩
  intro x hp hx
  have h₁ := abs_lt.mp (H x hp (lt_of_lt_of_le hx (min_le_left ..)))
  have h₂ := abs_lt.mp (K x hp (lt_of_lt_of_le hx (min_le_right ..)))
  exact abs_lt.mpr ⟨by linarith [hfg x,h₁.1],by linarith [hgh x,h₂.2]⟩

-- 14. Nonzero scaling of the argument.
theorem scale_argument {f : ℝ → ℝ} {l b : ℝ} (hf : Limit f 0 l) (hb : b≠0) :
    Limit (fun x => f (b*x)) 0 l := by
  intro ε he
  obtain ⟨δ,hd,H⟩ := hf ε he
  refine ⟨δ/|b|,by positivity,?_⟩
  intro x hp hx
  rw [sub_zero] at hp hx
  apply H (b*x)
  · rw [sub_zero,abs_mul]; positivity
  · rw [sub_zero,abs_mul]
    have hh := (lt_div_iff₀ (abs_pos.mpr hb)).mp hx
    linarith [mul_comm |b| |x|]

theorem ex14_a {f : ℝ → ℝ} {l b : ℝ}
    (hf : Limit (fun x => f x/x) 0 l) (hb : b≠0) :
    Limit (fun x => f (b*x)/x) 0 (b*l) := by
  apply (limit_congr_ne (g:=fun x => b*(f (b*x)/(b*x))) _).2
  · exact limit_mul (limit_const 0 b) (scale_argument hf hb)
  · intro x hx
    field_simp [hb,hx]

-- 16. Absolute value, maximum and minimum.
theorem ex16_a {f : ℝ → ℝ} {a l : ℝ} (hf : Limit f a l) :
    Limit (fun x => |f x|) a |l| :=
  (limit_iff_tendsto ..).2 ((limit_iff_tendsto ..).1 hf).abs
theorem ex16_max {f g : ℝ → ℝ} {a l m : ℝ} (hf : Limit f a l) (hg : Limit g a m) :
    Limit (fun x => max (f x) (g x)) a (max l m) :=
  (limit_iff_tendsto ..).2 (((limit_iff_tendsto ..).1 hf).max ((limit_iff_tendsto ..).1 hg))
theorem ex16_min {f g : ℝ → ℝ} {a l m : ℝ} (hf : Limit f a l) (hg : Limit g a m) :
    Limit (fun x => min (f x) (g x)) a (min l m) :=
  (limit_iff_tendsto ..).2 (((limit_iff_tendsto ..).1 hf).min ((limit_iff_tendsto ..).1 hg))

-- 17. The reciprocal near zero is unbounded.
theorem ex17_a : ¬HasLimit (fun x => 1/x) 0 := by
  rintro ⟨l,hl⟩
  obtain ⟨δ,hd,M,H⟩ := limit_bounded hl
  let x := min δ (1/(|M|+1))/2
  have hx : 0<x := by dsimp [x]; positivity
  have hxd : x<δ := by dsimp [x]; linarith [min_le_left δ (1/(|M|+1))]
  have hxs : x<1/(|M|+1) := by
    dsimp [x]; linarith [min_le_right δ (1/(|M|+1)),show 0<1/(|M|+1) by positivity]
  have hh := H x (by simpa [abs_of_pos hx] using hx) (by simpa [abs_of_pos hx] using hxd)
  rw [abs_of_pos (by positivity : 0<1/x)] at hh
  have h₁ := (lt_div_iff₀ (by positivity : 0 < |M|+1)).mp hxs
  have h₂ := (div_lt_iff₀ hx).mp hh
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self M) hx.le]

theorem ex17_b : ¬HasLimit (fun x => 1/(x-1)) 1 := by
  rintro ⟨l,hl⟩
  apply ex17_a
  exact ⟨l,(ex10_b (fun x => 1/x) 1 l).2 hl⟩

theorem ex18 {f : ℝ → ℝ} {a l : ℝ} (h : Limit f a l) :
    ∃ δ > 0, ∃ M : ℝ, ∀ x, 0 < |x-a| → |x-a| < δ → |f x| < M := limit_bounded h

-- 19–20. Both rational and irrational points occur in every punctured interval.
def rationalIndicator (x : ℝ) := if ∃ q : ℚ, (q:ℝ)=x then (1:ℝ) else 0
def rationalSigned (x : ℝ) := if ∃ q : ℚ, (q:ℝ)=x then x else -x

theorem rational_near (a δ : ℝ) (hd : 0<δ) :
    ∃ x : ℝ, (∃ q : ℚ, (q:ℝ)=x) ∧ 0 < |x-a| ∧ |x-a| < δ := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show a<a+δ by linarith)
  refine ⟨q,⟨q,rfl⟩,?_,?_⟩
  all_goals rw [abs_of_pos (by linarith : 0<(q:ℝ)-a)] <;> linarith

theorem irrational_near (a δ : ℝ) (hd : 0<δ) :
    ∃ x : ℝ, Irrational x ∧ 0 < |x-a| ∧ |x-a| < δ := by
  obtain ⟨x,hi,hx,hx'⟩ := exists_irrational_btwn (show a<a+δ by linarith)
  refine ⟨x,hi,?_,?_⟩
  all_goals rw [abs_of_pos (by linarith : 0<x-a)] <;> linarith

theorem ex19 (a : ℝ) : ¬HasLimit rationalIndicator a := by
  rintro ⟨l,hl⟩
  obtain ⟨d,hd,H⟩ := hl (1/4) (by norm_num)
  obtain ⟨x,hx,hxp,hxd⟩ := rational_near a d hd
  obtain ⟨y,hy,hyp,hyd⟩ := irrational_near a d hd
  have hy' : ¬∃ q : ℚ, (q:ℝ)=y := by
    rintro ⟨q,rfl⟩
    exact hy (by exact ⟨q,rfl⟩)
  have h₁ := H x hxp hxd
  have h₂ := H y hyp hyd
  simp [rationalIndicator,hx] at h₁
  simp [rationalIndicator,hy'] at h₂
  have h₃ := abs_lt.mp h₁
  have h₄ := abs_lt.mp h₂
  linarith [h₃.1,h₃.2,h₄.1,h₄.2]

theorem ex20 (a : ℝ) (ha : a≠0) : ¬HasLimit rationalSigned a := by
  rintro ⟨l,hl⟩
  have he : 0 < |a|/4 := by positivity
  obtain ⟨d,hd,H⟩ := hl (|a|/4) he
  obtain ⟨x,hx,hxp,hxd⟩ := rational_near a (min d (|a|/4)) (lt_min hd he)
  obtain ⟨y,hy,hyp,hyd⟩ := irrational_near a (min d (|a|/4)) (lt_min hd he)
  have hy' : ¬∃ q : ℚ, (q:ℝ)=y := by
    rintro ⟨q,rfl⟩
    exact hy ⟨q,rfl⟩
  have h₁ := H x hxp (lt_of_lt_of_le hxd (min_le_left ..))
  have h₂ := H y hyp (lt_of_lt_of_le hyd (min_le_left ..))
  simp [rationalSigned,hx] at h₁
  simp [rationalSigned,hy'] at h₂
  have h₃ := abs_add_le (a-x) (x-l)
  have h₄ := abs_add_le (a-y) (y+l)
  rw [show a-x+(x-l)=a-l by ring,abs_sub_comm a x] at h₃
  rw [show a-y+(y+l)=a+l by ring,abs_sub_comm a y] at h₄
  have hh : |y+l|=|-y-l| := by rw [←abs_neg]; ring_nf
  rw [←hh] at h₂
  have H' := abs_add_le (a-l) (a+l)
  rw [show a-l+(a+l)=2*a by ring,abs_mul,show |(2:ℝ)|=2 by norm_num] at H'
  linarith [lt_of_lt_of_le hxd (min_le_right ..),lt_of_lt_of_le hyd (min_le_right ..)]

-- 21 and 22.
theorem ex21_a {g : ℝ → ℝ} (hg : Limit g 0 0) :
    Limit (fun x => g x*Real.sin (1/x)) 0 0 :=
  limit_mul_bounded hg (fun _ => Real.abs_sin_le_one _)
theorem ex21_b {f g : ℝ → ℝ} {M : ℝ} (hf : Limit f 0 0)
    (hg : ∀ x, |g x| ≤ M) : Limit (fun x => f x*g x) 0 0 := limit_mul_bounded hf hg

theorem ex22 (f : ℝ → ℝ) :
    (∀ g : ℝ → ℝ, ¬HasLimit g 0 → ¬HasLimit (fun x => f x+g x) 0) ↔ HasLimit f 0 := by
  constructor
  · intro h
    by_contra hn
    have hneg : ¬HasLimit (fun x => -f x) 0 := by
      rintro ⟨l,hl⟩
      apply hn
      refine ⟨-l,?_⟩
      simpa using (limit_iff_tendsto ..).2 ((limit_iff_tendsto ..).1 hl).neg
    apply h _ hneg
    exact ⟨0,by simpa using limit_const 0 0⟩
  · intro hf g hg
    exact ex8_c hf hg

theorem ex23_a {f g : ℝ → ℝ} {l : ℝ} (hf : Limit f 0 l) (hl : l≠0)
    (hg : ¬HasLimit g 0) : ¬HasLimit (fun x => f x*g x) 0 := by
  rintro ⟨m,hm⟩
  obtain ⟨δ,hd,H⟩ := limit_eventually_nonzero hf hl
  apply hg
  have he : ∀ x, 0 < |x-0| → |x-0| < δ → (f x*g x)/f x=g x := by
    intro x hp hx
    field_simp [H x hp hx]
  exact ⟨m/l,(limit_congr hd he).1 (limit_div hm hf hl)⟩

-- 25. Equivalent definitions, with explicit rescaling.
theorem ex25_i (f : ℝ → ℝ) (a l : ℝ) :
    Limit f a l ↔ ∀ δ > 0, ∃ ε > 0, ∀ x : ℝ, 0 < |x-a| → |x-a| < ε → |f x-l| < δ := Iff.rfl
theorem ex25_ii (f : ℝ → ℝ) (a l : ℝ) :
    Limit f a l ↔ ∀ δ > 0, ∃ ε > 0, ∀ x : ℝ, 0 < |x-a| → |x-a| < ε → |f x-l| ≤ δ := by
  constructor
  · intro h δ hd
    obtain ⟨e,he,H⟩ := h δ hd
    exact ⟨e,he,fun x hp hx => (H x hp hx).le⟩
  · intro h δ hd
    obtain ⟨e,he,H⟩ := h (δ/2) (by positivity)
    exact ⟨e,he,fun x hp hx => lt_of_le_of_lt (H x hp hx) (by linarith)⟩
theorem ex25_iii (f : ℝ → ℝ) (a l : ℝ) :
    Limit f a l ↔ ∀ δ > 0, ∃ ε > 0, ∀ x : ℝ, 0 < |x-a| → |x-a| < ε → |f x-l| < 5*δ := by
  constructor
  · intro h δ hd
    exact h (5*δ) (by positivity)
  · intro h δ hd
    obtain ⟨e,he,H⟩ := h (δ/5) (by positivity)
    exact ⟨e,he,fun x hp hx => by linarith [H x hp hx]⟩
theorem ex25_iv (f : ℝ → ℝ) (a l : ℝ) :
    Limit f a l ↔ ∀ δ > 0, ∃ ε > 0, ∀ x : ℝ, 0 < |x-a| → |x-a| < ε/10 → |f x-l| < δ := by
  constructor
  · intro h δ hd
    obtain ⟨e,he,H⟩ := h δ hd
    exact ⟨10*e,by positivity,fun x hp hx => H x hp (by linarith)⟩
  · intro h δ hd
    obtain ⟨e,he,H⟩ := h δ hd
    exact ⟨e/10,by positivity,H⟩

-- 26. Quantifier reversal and reversal of implication are incorrect.
theorem ex26_a :
    (∀ δ > 0, ∃ ε > 0, ∀ x : ℝ, 0 < |x| → |x| < δ → |signStep x| < ε) ∧
      ¬HasLimit signStep 0 := by
  refine ⟨?_,no_sign_limit⟩
  intro δ hd
  refine ⟨2,by norm_num,fun x _ _ => ?_⟩
  unfold signStep
  split <;> norm_num

theorem ex26_b :
    Limit (fun _ => 0) 0 0 ∧
      ¬(∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, |(0:ℝ)| < ε → 0 < |x| ∧ |x| < δ) := by
  refine ⟨limit_const 0 0,?_⟩
  intro h
  obtain ⟨δ,hd,H⟩ := h 1 one_pos
  have := (H 0 (by norm_num)).1
  norm_num at this

-- 29–30. Two-sided and one-sided limits.
theorem ex29 {f : ℝ → ℝ} {a l : ℝ} :
    Limit f a l ↔ RightLimit f a l ∧ LeftLimit f a l := limit_right_left
theorem ex30_i (f : ℝ → ℝ) (l : ℝ) :
    RightLimit f 0 l ↔ LeftLimit (fun x => f (-x)) 0 l := by
  constructor <;> intro h ε he <;> obtain ⟨δ,hd,H⟩ := h ε he
  · exact ⟨δ,hd,fun x hp hx => H (-x) (by linarith) (by linarith)⟩
  · refine ⟨δ,hd,fun x hp hx => ?_⟩
    simpa using H (-x) (by linarith) (by linarith)
theorem ex30_ii (f : ℝ → ℝ) (l : ℝ) :
    Limit (fun x => f |x|) 0 l ↔ RightLimit f 0 l := by
  constructor
  · intro h ε he
    obtain ⟨δ,hd,H⟩ := h ε he
    refine ⟨δ,hd,fun x hp hx => ?_⟩
    have hxp : 0<x := by linarith
    simpa [abs_of_pos hxp] using H x (by simpa [abs_of_pos hxp] using hxp) (by simpa [abs_of_pos hxp] using hx)
  · intro h ε he
    obtain ⟨δ,hd,H⟩ := h ε he
    exact ⟨δ,hd,fun x hp hx => H |x| (by simpa using hp) (by simpa using hx)⟩

theorem ex30_iii (f : ℝ → ℝ) (l : ℝ) :
    Limit (fun x => f (x^2)) 0 l ↔ RightLimit f 0 l := by
  constructor
  · intro h ε he
    obtain ⟨δ,hd,H⟩ := h ε he
    refine ⟨δ^2,by positivity,?_⟩
    intro x hp hx
    have hxp : 0<x := by linarith
    have hsp : 0<Real.sqrt x := Real.sqrt_pos.2 hxp
    have hs := Real.sq_sqrt hxp.le
    have hsd : Real.sqrt x<δ := by
      by_contra hn
      nlinarith [mul_nonneg (show 0≤Real.sqrt x-δ by linarith) (show 0≤Real.sqrt x+δ by linarith)]
    have hh := H (Real.sqrt x) (by simpa [abs_of_pos hsp] using hsp)
      (by simpa [abs_of_pos hsp] using hsd)
    simpa [hs] using hh
  · intro h ε he
    obtain ⟨δ,hd,H⟩ := h ε he
    refine ⟨Real.sqrt δ,Real.sqrt_pos.2 hd,?_⟩
    intro x hp hx
    rw [sub_zero] at hp hx
    have h₁ : 0<x^2 := sq_pos_of_ne_zero (abs_pos.mp hp)
    have h₂ : x^2<δ := by
      have hs := Real.sq_sqrt hd.le
      have ha : |x|^2=x^2 := sq_abs x
      nlinarith [mul_pos (show 0<Real.sqrt δ-|x| by linarith) (show 0<Real.sqrt δ+|x| by positivity)]
    exact H (x^2) (by simpa using h₁) (by simpa using h₂)

theorem ex10_d : ∃ f : ℝ → ℝ, HasLimit (fun x => f (x^2)) 0 ∧ ¬HasLimit f 0 :=
  ⟨signStep,⟨1,(ex30_iii signStep 1).2 right_sign⟩,no_sign_limit⟩

-- 31. Separation of the two sides.
theorem ex31 {f : ℝ → ℝ} {a l m : ℝ} (hl : LeftLimit f a l) (hr : RightLimit f a m)
    (h : l<m) : ∃ δ > 0, ∀ x y : ℝ, x<a → a<y → |x-a| < δ → |y-a| < δ → f x<f y := by
  have he : 0<(m-l)/2 := by linarith
  obtain ⟨d,hd,H⟩ := hl _ he
  obtain ⟨e,he',K⟩ := hr _ he
  refine ⟨min d e,lt_min hd he',?_⟩
  intro x y hx hy hxd hyd
  rw [abs_of_neg (sub_neg.mpr hx),neg_sub] at hxd
  rw [abs_of_pos (sub_pos.mpr hy)] at hyd
  have h₁ := abs_lt.mp (H x (by linarith) (lt_of_lt_of_le hxd (min_le_left ..)))
  have h₂ := abs_lt.mp (K y (by linarith) (lt_of_lt_of_le hyd (min_le_right ..)))
  linarith [h₁.2,h₂.1]


-- 15. Trigonometric limits. Mathlib additionally establishes alpha = 1
-- for radian measure, using the derivative of sine.
theorem sinc_limit : Limit (fun x => Real.sin x/x) 0 1 := by
  apply (limit_congr_ne (g:=Real.sinc) _).2
  · simpa using of_continuousAt (Real.continuous_sinc.continuousAt (x:=0))
  · intro x hx
    exact (Real.sinc_of_ne_zero hx).symm

theorem ex15_i : Limit (fun x => Real.sin (2*x)/x) 0 2 := by
  simpa using ex14_a sinc_limit (b:=2) (by norm_num)

theorem sin_scaled_limit (b : ℝ) : Limit (fun x => Real.sin (b*x)/x) 0 b := by
  by_cases hb : b=0
  · subst b
    simpa using limit_const 0 0
  · simpa using ex14_a sinc_limit hb

theorem ex15_ii (a b : ℝ) (hb : b≠0) :
    Limit (fun x => Real.sin (a*x)/Real.sin (b*x)) 0 (a/b) := by
  apply (limit_congr_ne (g:=fun x => (Real.sin (a*x)/x)/(Real.sin (b*x)/x)) _).2
    (limit_div (sin_scaled_limit a) (sin_scaled_limit b) hb)
  intro x hx
  by_cases hs : Real.sin (b*x)=0
  · simp [hs]
  · field_simp [hx,hs]

theorem ex15_iii : Limit (fun x => Real.sin (2*x)^2/x) 0 0 := by
  have hs : Limit (fun x => Real.sin (2*x)) 0 0 := by
    have H : ContinuousAt (fun x : ℝ => Real.sin (2*x)) 0 := by fun_prop
    simpa using of_continuousAt H
  apply (limit_congr_ne (g:=fun x => (Real.sin (2*x)/x)*Real.sin (2*x)) _).2
  · simpa using limit_mul ex15_i hs
  · intro x hx; ring

theorem ex15_iv : Limit (fun x => Real.sin (2*x)^2/x^2) 0 4 := by
  convert limit_pow ex15_i 2 using 1
  · funext x; rw [div_pow]
  · norm_num

theorem ex15_v : Limit (fun x => (1-Real.cos x)/x^2) 0 (1/2) := by
  have hs := limit_pow (sin_scaled_limit (1/2)) 2
  have hh := limit_mul (limit_const 0 2) hs
  apply (limit_congr_ne (g:=fun x => 2*(Real.sin ((1/2)*x)/x)^2) _).2
  · convert hh using 1 <;> norm_num
  · intro x hx
    have h := Real.cos_two_mul' (x/2)
    have h' := Real.sin_sq_add_cos_sq (x/2)
    have hcos : 1-Real.cos x=2*Real.sin (x/2)^2 := by
      rw [show 2*(x/2)=x by ring] at h
      linarith
    dsimp
    rw [hcos,show (1/2:ℝ)*x=x/2 by ring,div_pow]
    ring

theorem ex15_vi : Limit (fun x => (Real.tan x^2+2*x)/(x+x^2)) 0 2 := by
  have hc : Limit Real.cos 0 1 := by simpa using of_continuousAt (Real.continuous_cos.continuousAt (x:=0))
  have ht : Limit (fun x => Real.tan x/x) 0 1 := by
    apply (limit_congr_ne (g:=fun x => (Real.sin x/x)/Real.cos x) _).2
    · simpa using limit_div sinc_limit hc one_ne_zero
    · intro x hx
      simp [Real.tan_eq_sin_div_cos,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
  have ht0 : Limit Real.tan 0 0 := by
    have hs : Limit Real.sin 0 0 := by simpa using of_continuousAt (Real.continuous_sin.continuousAt (x:=0))
    change Limit (fun x => Real.tan x) 0 0
    simpa [Real.tan_eq_sin_div_cos] using limit_div hs hc one_ne_zero
  have hn := limit_add (limit_mul ht ht0) (limit_const 0 2)
  have hd := limit_add (limit_const 0 1) (limit_id 0)
  apply (limit_congr (d:=1) one_pos (g:=fun x => ((Real.tan x/x)*Real.tan x+2)/(1+x)) _).2
  · convert limit_div hn hd (by norm_num) using 1 <;> norm_num
  · intro x hp hx
    rw [sub_zero] at hp hx
    have hxn := abs_pos.mp hp
    have h1 : 1+x≠0 := by intro h; have := (abs_lt.mp hx).1; linarith
    have h2 : x+x^2≠0 := by
      rw [show x+x^2=x*(1+x) by ring]
      exact mul_ne_zero hxn h1
    field_simp [hxn,h1,h2]
    <;> ring

theorem ex15_vii : Limit (fun x => x*Real.sin x/(1-Real.cos x)) 0 2 := by
  have H := limit_div sinc_limit ex15_v (by norm_num)
  apply (limit_congr_ne (g:=fun x => (Real.sin x/x)/((1-Real.cos x)/x^2)) _).2
  · convert H using 1 <;> norm_num
  · intro x hx
    by_cases hh : 1-Real.cos x=0
    · simp [hh]
    · field_simp [hx,hh]

theorem ex15_viii (x : ℝ) :
    Limit (fun h => (Real.sin (x+h)-Real.sin x)/h) 0 (Real.cos x) := by
  have h := (Real.hasDerivAt_sin x).tendsto_slope
  have hh := (limit_iff_tendsto ..).2 h
  have h' := (ex9 (slope Real.sin x) x (Real.cos x)).1 hh
  apply (limit_congr_ne (g:=fun h => slope Real.sin x (x+h)) _).2 h'
  intro y hy
  dsimp
  rw [slope_def_field,show x+y-x=y by ring]

theorem ex15_ix : Limit (fun x => Real.sin (x^2-1)/(x-1)) 1 2 := by
  have H : ContinuousAt (fun x : ℝ => Real.sinc (x^2-1)*(x+1)) 1 := by fun_prop
  apply (limit_congr (d:=1) one_pos (g:=fun x => Real.sinc (x^2-1)*(x+1)) _).2
  · convert of_continuousAt H using 1 <;> norm_num
  · intro x hp hx
    have hn := sub_ne_zero.mpr (sub_ne_zero.mp (abs_pos.mp hp))
    have hplus : x+1≠0 := by intro h; have := (abs_lt.mp hx).1; linarith
    have hs : x^2-1≠0 := by
      rw [show x^2-1=(x-1)*(x+1) by ring]
      exact mul_ne_zero hn hplus
    dsimp
    rw [Real.sinc_of_ne_zero hs]
    field_simp [hn,hs]
    <;> ring

theorem ex15_x : Limit (fun x => x^2*(3+Real.sin x)/(x+Real.sin x)^2) 0 (3/4) := by
  have H : ContinuousAt (fun x : ℝ => (3+Real.sin x)/(1+Real.sinc x)^2) 0 := by
    fun_prop (disch := norm_num)
  apply (limit_congr_ne (g:=fun x => (3+Real.sin x)/(1+Real.sinc x)^2) _).2
  · convert of_continuousAt H using 1 <;> norm_num
  · intro x hx
    dsimp
    rw [Real.sinc_of_ne_zero hx]
    by_cases hh : x+Real.sin x=0
    · have he : 1+Real.sin x/x=0 := by field_simp [hx]; linarith
      simp [hh,he]
    · have he : 1+Real.sin x/x≠0 := by
        intro h; apply hh; field_simp [hx] at h; linarith
      field_simp [hx,hh,he]
      <;> ring

theorem ex15_xi : Limit (fun x => (x^2-1)^3*Real.sin (1/(x-1))^3) 1 0 := by
  apply limit_mul_bounded (M:=1)
  · have H : ContinuousAt (fun x : ℝ => (x^2-1)^3) 1 := by fun_prop
    convert of_continuousAt H using 1 <;> norm_num
  · intro x
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _) 

-- 23(b). An infinite magnitude of f also preserves nonconvergence.
theorem ex23_b {f g : ℝ → ℝ} (hf : InfiniteLimit (fun x => |f x|) 0)
    (hg : ¬HasLimit g 0) : ¬HasLimit (fun x => f x*g x) 0 := by
  rintro ⟨l,hl⟩
  obtain ⟨d,hd,M,H⟩ := limit_bounded hl
  apply hg
  refine ⟨0,?_⟩
  intro ε he
  obtain ⟨e,he',K⟩ := hf ((|M|+1)/ε)
  refine ⟨min d e,lt_min hd he',?_⟩
  intro x hp hx
  have h₁ := H x hp (lt_of_lt_of_le hx (min_le_left ..))
  have h₂ := K x hp (lt_of_lt_of_le hx (min_le_right ..))
  rw [abs_mul] at h₁
  have hh := (div_lt_iff₀ he).mp h₂
  rw [sub_zero]
  by_contra hn
  have hh' := mul_le_mul_of_nonneg_left (le_of_not_gt hn) (abs_nonneg (f x))
  nlinarith [le_abs_self M]

-- 24. General finite exceptional-set construction, which also proves
-- convergence of Thomae-type functions when the finite-set bound holds.
theorem finite_exception_limit (f : ℝ → ℝ) (a : ℝ)
    (h : ∀ ε > 0, ({x | ε ≤ |f x|} : Set ℝ).Finite) : Limit f a 0 := by
  intro ε he
  let S : Set ℝ := {x | ε ≤ |f x|} \ {a}
  have hS : S.Finite := (h ε he).subset (by intro x hx; exact hx.1)
  have hc : IsClosed S := hS.isClosed
  have ha : a∈Sᶜ := by simp [S]
  have hn : Sᶜ ∈ 𝓝 a := hc.isOpen_compl.mem_nhds ha
  obtain ⟨δ,hd,H⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨δ,hd,fun x hp hx => ?_⟩
  have hxm : x∈Sᶜ := H (by simpa [Metric.mem_ball,Real.dist_eq] using hx)
  rw [sub_zero]
  by_contra hn'
  apply hxm
  exact ⟨le_of_not_gt hn', by simpa using sub_ne_zero.mp (abs_pos.mp hp)⟩

-- 32. Rational polynomial limits at infinity, with the nonzero
-- denominator and actual degrees explicitly represented.
open Polynomial in
theorem ex32_lt (P Q : Polynomial ℝ) (h : P.degree<Q.degree) :
    TopLimit (fun x => P.eval x/Q.eval x) 0 :=
  (top_iff_tendsto ..).2 (P.div_tendsto_atTop_zero_of_degree_lt Q h)

open Polynomial in
theorem ex32_eq (P Q : Polynomial ℝ) (h : P.degree=Q.degree) :
    TopLimit (fun x => P.eval x/Q.eval x) (P.leadingCoeff/Q.leadingCoeff) :=
  (top_iff_tendsto ..).2 (P.div_tendsto_atTop_leadingCoeff_div_of_degree_eq Q h)

-- 34 and 36. Inversion at positive/negative infinity.
theorem ex34 (f : ℝ → ℝ) (l : ℝ) :
    RightLimit (fun x => f (1/x)) 0 l ↔ TopLimit f l := by
  rw [right_iff_tendsto,top_iff_tendsto]
  constructor
  · intro h
    have H := h.comp (tendsto_inv_atTop_nhdsGT_zero (𝕜:=ℝ))
    simpa [Function.comp_def,one_div] using H
  · intro h
    have H := h.comp (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
    simpa [Function.comp_def,one_div] using H

theorem ex36_b (f : ℝ → ℝ) (l : ℝ) :
    TopLimit f l ↔ BotLimit (fun x => f (-x)) l := by
  rw [bot_iff_top]
  simp

theorem ex36_c (f : ℝ → ℝ) (l : ℝ) :
    LeftLimit (fun x => f (1/x)) 0 l ↔ BotLimit f l := by
  rw [left_iff_tendsto,bot_iff_top,top_iff_tendsto]
  constructor
  · intro h
    have H := h.comp (tendsto_inv_atBot_nhdsLT_zero (𝕜:=ℝ))
    have h' : Tendsto f atBot (𝓝 l) := by simpa [Function.comp_def,one_div] using H
    exact h'.comp tendsto_neg_atTop_atBot
  · intro h
    have h' : Tendsto f atBot (𝓝 l) := by
      simpa [Function.comp_def] using h.comp (tendsto_neg_atBot_atTop (G:=ℝ))
    simpa [Function.comp_def,one_div] using h'.comp (tendsto_inv_nhdsLT_zero (𝕜:=ℝ))

-- 35. Sine at infinity and the transformed sinc function.
theorem ex35_i : TopLimit (fun x => Real.sin x/x) 0 := by
  intro ε he
  refine ⟨1/ε,fun x hx => ?_⟩
  have hxp : 0<x := lt_trans (by positivity) hx
  rw [sub_zero,abs_div,abs_of_pos hxp]
  apply (div_lt_iff₀ hxp).2
  have hh := (div_lt_iff₀ he).mp hx
  nlinarith [Real.abs_sin_le_one x]

theorem ex35_ii : TopLimit (fun x => x*Real.sin (1/x)) 1 := by
  apply (ex34 ..).1
  have h : RightLimit (fun x => Real.sin x/x) 0 1 := (limit_right_left.mp sinc_limit).1
  convert h using 1
  funext x
  simp [one_div,div_eq_mul_inv,mul_comm]

-- 37. Infinite limits, with the necessary local nonvanishing of the
-- denominator (otherwise the ordinary quotient is not defined).
theorem ex37_a : InfiniteLimit (fun x => 1/(x-3)^2) 3 := by
  intro N
  refine ⟨min 1 (1/(|N|+1)),by positivity,?_⟩
  intro x hp hx
  have h1 := lt_of_lt_of_le hx (min_le_left ..)
  have h2 := lt_of_lt_of_le hx (min_le_right ..)
  have hs : 0<(x-3)^2 := sq_pos_of_ne_zero (abs_pos.mp hp)
  have hh := (lt_div_iff₀ (by positivity : 0 < |N|+1)).mp h2
  have hsq : (x-3)^2=|x-3|^2 := (sq_abs _).symm
  apply (lt_div_iff₀ hs).2
  rw [hsq]
  have hmul := mul_le_mul_of_nonneg_right (le_abs_self N) (sq_nonneg |x-3|)
  have hb := mul_lt_mul_of_pos_right h1 (show 0 < |x-3| *(|N|+1) by positivity)
  nlinarith

theorem ex37_b {f g : ℝ → ℝ} {a e d : ℝ} (he : 0<e) (hd : 0<d)
    (hf : ∀ x, e<f x) (hg : Limit g a 0)
    (hn : ∀ x, 0 < |x-a| → |x-a| < d → g x≠0) :
    InfiniteLimit (fun x => f x/|g x|) a := by
  intro N
  obtain ⟨δ,hδ,H⟩ := hg (e/(|N|+1)) (by positivity)
  refine ⟨min d δ,lt_min hd hδ,?_⟩
  intro x hp hx
  have hb := H x hp (lt_of_lt_of_le hx (min_le_right ..))
  rw [sub_zero] at hb
  have hpos := abs_pos.mpr (hn x hp (lt_of_lt_of_le hx (min_le_left ..)))
  have hh := (lt_div_iff₀ (by positivity : 0 < |N|+1)).mp hb
  apply (lt_div_iff₀ hpos).2
  nlinarith [hf x,mul_le_mul_of_nonneg_right (le_abs_self N) hpos.le]

-- 38. One-sided infinite limit and reciprocal change of variables.
theorem ex38_b : RightInfinite (fun x => 1/x) 0 := by
  intro N
  refine ⟨1/(|N|+1),by positivity,?_⟩
  intro x hp hx
  rw [sub_zero] at hp hx
  apply (lt_div_iff₀ hp).2
  have hh := (lt_div_iff₀ (by positivity : 0 < |N|+1)).mp hx
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self N) hp.le]

theorem ex38_c (f : ℝ → ℝ) :
    RightInfinite f 0 ↔ TopInfinite (fun x => f (1/x)) := by
  constructor
  · intro h N
    obtain ⟨δ,hd,H⟩ := h N
    refine ⟨1/δ,fun x hx => ?_⟩
    have hxp : 0<x := lt_trans (by positivity) hx
    apply H (1/x)
    · simpa using (show 0<1/x by positivity)
    · rw [sub_zero]
      apply (div_lt_iff₀ hxp).2
      have hh := (div_lt_iff₀ hd).mp hx
      nlinarith
  · intro h N
    obtain ⟨M,H⟩ := h N
    refine ⟨1/(|M|+1),by positivity,?_⟩
    intro x hp hx
    rw [sub_zero] at hp hx
    have hh := (lt_div_iff₀ (by positivity : 0 < |M|+1)).mp hx
    have hm : M<1/x := by
      apply (lt_div_iff₀ hp).2
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self M) hp.le]
    simpa [one_div] using H (1/x) hm

-- 39(ii). Simple divergent lower bound.
theorem ex39_ii : TopInfinite (fun x => x*(1+Real.sin x^2)) := by
  intro N
  refine ⟨max 0 N,fun x hx => ?_⟩
  have hxp : 0<x := lt_of_le_of_lt (le_max_left ..) hx
  have hxn : N<x := lt_of_le_of_lt (le_max_right ..) hx
  nlinarith [mul_nonneg hxp.le (sq_nonneg (Real.sin x))]

-- 40. Perimeter formula and its limiting value.
def polygonPerimeter (r : ℝ) (n : ℕ) := 2*r*n*Real.sin (Real.pi/n)
theorem ex40_side (r t : ℝ) (hr : 0≤r) :
    Real.sqrt ((r-r*Real.cos (2*t))^2+(r*Real.sin (2*t))^2) =
      2*r*|Real.sin t| := by
  have h := Real.sin_sq_add_cos_sq (2*t)
  have h' := Real.cos_two_mul' t
  have h'' := Real.sin_sq_add_cos_sq t
  have H : (r-r*Real.cos (2*t))^2+(r*Real.sin (2*t))^2=(2*r*Real.sin t)^2 := by
    linear_combination r^2*h-2*r^2*h'+(-2)*r^2*h''
  rw [H,Real.sqrt_sq_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤2*r)]

theorem ex40_b (r : ℝ) :
    Tendsto (polygonPerimeter r) atTop (𝓝 (2*Real.pi*r)) := by
  have h := (Real.continuous_sinc.continuousAt (x:=0)).tendsto
  have ht : Tendsto (fun n : ℕ => Real.pi/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have H := (h.comp ht).const_mul (2*r*Real.pi)
  have HE : (fun n : ℕ => 2*r*Real.pi*Real.sinc (Real.pi/(n:ℝ))) =ᶠ[atTop]
      polygonPerimeter r := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hnr : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    rw [Real.sinc_of_ne_zero (div_ne_zero Real.pi_ne_zero hnr)]
    unfold polygonPerimeter
    field_simp [hnr,Real.pi_ne_zero]
    <;> ring
  convert H.congr' HE using 1 <;> simp <;> ring

-- 41. The proposed square-root witness is not a real-number expression
-- in the usual domain when epsilon>a^2.
theorem ex41 (a ε : ℝ) (h : a^2<ε) : ¬∃ y : ℝ, y^2=a^2-ε := by
  rintro ⟨y,hy⟩
  nlinarith [sq_nonneg y]


-- 4 and 27. Floor and fractional-part functions.
theorem floor_right (n : ℤ) : RightLimit (fun x => (⌊x⌋:ℝ)) n n := by
  apply (right_iff_tendsto ..).2
  exact (tendsto_floor_right' (α:=ℝ) n).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

theorem floor_left (n : ℤ) : LeftLimit (fun x => (⌊x⌋:ℝ)) n (n-1) :=
  (left_iff_tendsto ..).2 (tendsto_floor_left' (α:=ℝ) n)

theorem floor_no_limit_int (n : ℤ) : ¬HasLimit (fun x => (⌊x⌋:ℝ)) n := by
  rintro ⟨l,hl⟩
  have h₁ := tendsto_nhds_unique ((right_iff_tendsto ..).1 (limit_right_left.mp hl).1)
    ((right_iff_tendsto ..).1 (floor_right n))
  have h₂ := tendsto_nhds_unique ((left_iff_tendsto ..).1 (limit_right_left.mp hl).2)
    ((left_iff_tendsto ..).1 (floor_left n))
  linarith

theorem frac_right (n : ℤ) : RightLimit (fun x : ℝ => Int.fract x) n 0 := by
  apply (right_iff_tendsto ..).2
  exact (tendsto_fract_right' (α:=ℝ) n).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

theorem frac_left (n : ℤ) : LeftLimit (fun x : ℝ => Int.fract x) n 1 :=
  (left_iff_tendsto ..).2 (tendsto_fract_left' (α:=ℝ) n)

theorem frac_noninteger (a : ℝ) (ha : a≠(⌊a⌋:ℝ)) :
    Limit (fun x : ℝ => Int.fract x) a (Int.fract a) :=
  of_continuousAt (continuousAt_fract ha)

theorem frac_no_limit_int (n : ℤ) : ¬HasLimit (fun x : ℝ => Int.fract x) n := by
  rintro ⟨l,hl⟩
  have h₁ := tendsto_nhds_unique ((right_iff_tendsto ..).1 (limit_right_left.mp hl).1)
    ((right_iff_tendsto ..).1 (frac_right n))
  have h₂ := tendsto_nhds_unique ((left_iff_tendsto ..).1 (limit_right_left.mp hl).2)
    ((left_iff_tendsto ..).1 (frac_left n))
  linarith

-- 5 and 28: exact decimal conventions, retained as explicit function
-- definitions rather than making unproved classification claims.
def decimalDigit (recurringNines : Bool) (x : ℝ) (n : ℕ) : ℤ :=
  if recurringNines then (⌈|x| * 10^(n+1)⌉-1)%10 else ⌊|x| * 10^(n+1)⌋%10

def sevenPositions (b : Bool) (x : ℝ) : Set ℕ := {n | decimalDigit b x n=7}
def decimalCountSeven (b : Bool) (x : ℝ) : ℝ := (sevenPositions b x).ncard
def decimalInfiniteSeven (b : Bool) (x : ℝ) : ℝ :=
  if (sevenPositions b x).Infinite then 1 else 0
def firstOnePosition (b : Bool) (x : ℝ) : ℕ :=
  if h : ∃ n, decimalDigit b x n=1 then Nat.find h+1 else 0
def truncateSeven (b : Bool) (x : ℝ) : ℝ :=
  if h : ∃ n, decimalDigit b x n=7 then
    (if b then ((⌈|x| * 10^(Nat.find h+1)⌉-1 : ℤ):ℝ)
      else (⌊|x| * 10^(Nat.find h+1)⌋:ℝ))/10^(Nat.find h+1) * (if x<0 then -1 else 1)
  else x

-- 24. Disjoint finite level sets: use positive indices n+1.
theorem ex24 (A : ℕ → Set ℝ) (hA : ∀ n, (A n).Finite)
    (f : ℝ → ℝ) (hf : ∀ x, f x=0 ∨ ∃ n : ℕ, x∈A n ∧ f x=1/(n+1:ℝ))
    (a : ℝ) : Limit f a 0 := by
  apply finite_exception_limit
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  have H : (⋃ n : Fin N, A n.val).Finite := Set.finite_iUnion (fun n => hA n.val)
  apply H.subset
  intro x hx
  change ε≤|f x| at hx
  rcases hf x with hz|⟨n,hn,heq⟩
  · rw [hz,abs_zero] at hx
    linarith
  · have hpos : 0<(n+1:ℝ) := by positivity
    rw [heq,abs_of_pos (by positivity)] at hx
    have hh := (le_div_iff₀ hpos).mp hx
    have hl : n<N := by
      by_contra! h
      have h' : (N:ℝ)≤n := by exact_mod_cast h
      have hh' := (div_lt_iff₀ he).mp hN
      nlinarith [mul_le_mul_of_nonneg_right h' he.le]
    exact mem_iUnion.mpr ⟨⟨n,hl⟩,hn⟩

-- 32: existence iff the denominator degree is at least the numerator.
open Polynomial in
theorem ex32_iff (P Q : Polynomial ℝ) (hQ : Q≠0) :
    (∃ l, TopLimit (fun x => P.eval x/Q.eval x) l) ↔ P.degree≤Q.degree := by
  constructor
  · rintro ⟨l,hl⟩
    by_contra! h
    have h₁ := P.abs_div_tendsto_atTop_atTop_of_degree_gt Q h hQ
    have h₂ := ((top_iff_tendsto ..).1 hl).abs
    exact not_tendsto_nhds_of_tendsto_atTop h₁ _ h₂
  · intro h
    rcases lt_or_eq_of_le h with h|h
    · exact ⟨0,ex32_lt P Q h⟩
    · exact ⟨_,ex32_eq P Q h⟩

open Polynomial in
theorem ex36_a_lt (P Q : Polynomial ℝ) (h : P.degree<Q.degree) :
    BotLimit (fun x => P.eval x/Q.eval x) 0 := by
  apply (bot_iff_top ..).2
  apply (top_iff_tendsto ..).2
  exact (P.div_tendsto_atBot_zero_of_degree_lt Q h).comp tendsto_neg_atTop_atBot

open Polynomial in
theorem ex36_a_eq (P Q : Polynomial ℝ) (h : P.degree=Q.degree) :
    BotLimit (fun x => P.eval x/Q.eval x) (P.leadingCoeff/Q.leadingCoeff) := by
  apply (bot_iff_top ..).2
  apply (top_iff_tendsto ..).2
  exact (P.div_tendsto_atBot_leadingCoeff_div_of_degree_eq Q h).comp tendsto_neg_atTop_atBot

theorem top_zero_bounded (f : ℝ → ℝ) (M : ℝ) (hM : 0≤M) (h : ∀ x, |f x| ≤ M) :
    TopLimit (fun x => f x/x) 0 := by
  intro ε he
  refine ⟨(M+1)/ε,fun x hx => ?_⟩
  have hp : 0<x := lt_trans (by positivity) hx
  rw [sub_zero,abs_div,abs_of_pos hp]
  apply (div_lt_iff₀ hp).2
  have hh := (div_lt_iff₀ he).mp hx
  nlinarith [h x]

-- 33(i), (ii), and (iii): divide numerator and denominator by x.
theorem ex33_i : TopLimit (fun x => (x+Real.sin x^3)/(5*x+6)) (1/5) := by
  have h₁ := (top_iff_tendsto ..).1
    (top_zero_bounded (fun x => Real.sin x^3) 1 zero_le_one (fun x => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)))
  have h₂ : Tendsto (fun x : ℝ => 6/x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have H := (h₁.const_add 1).div (h₂.const_add 5) (by norm_num)
  apply (top_iff_tendsto ..).2
  convert H.congr' (f₂:=fun x : ℝ => (x+Real.sin x^3)/(5*x+6)) ?_ using 1
  · norm_num
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have h₃ : 5*x+6≠0 := by positivity
    have h₄ : 5+6/x≠0 := by positivity
    change (1+Real.sin x^3/x)/(5+6/x)=(x+Real.sin x^3)/(5*x+6)
    field_simp [hx.ne',h₃,h₄]
    <;> ring

theorem ex33_ii : TopLimit (fun x => x*Real.sin x/(x^2+5)) 0 := by
  intro ε he
  obtain ⟨N,H⟩ := ex35_i ε he
  refine ⟨max 1 N,fun x hx => ?_⟩
  have hp : 0<x := by linarith [le_max_left (1:ℝ) N]
  have hh := H x (lt_of_le_of_lt (le_max_right ..) hx)
  rw [sub_zero,abs_div,abs_of_pos hp] at hh
  rw [sub_zero,abs_div,abs_mul,abs_of_pos hp,abs_of_pos (by positivity : 0<x^2+5)]
  have hh' := (div_lt_iff₀ hp).mp hh
  apply (div_lt_iff₀ (by positivity : 0<x^2+5)).2
  nlinarith [mul_lt_mul_of_pos_left hh' hp]

theorem top_sqrt_difference (c : ℝ) :
    TopLimit (fun x => Real.sqrt (x^2+c*x)-x) (c/2) := by
  have hz : Tendsto (fun x : ℝ => c/x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hh : Tendsto (fun x : ℝ => Real.sqrt (1+c/x)) atTop (𝓝 1) := by
    simpa using (hz.const_add 1).sqrt
  have H := (tendsto_const_nhds (x:=c)).div (hh.add_const 1) (by norm_num)
  apply (top_iff_tendsto ..).2
  convert H.congr' (f₂:=fun x : ℝ => Real.sqrt (x^2+c*x)-x) ?_ using 1
  · norm_num
  · filter_upwards [eventually_gt_atTop (|c|+1)] with x hx
    have hp : 0<x := by linarith [abs_nonneg c]
    have hn : 0≤1+c/x := by
      have hc : -x≤c := by linarith [neg_abs_le c]
      have Hc : -1 ≤ c/x := (le_div_iff₀ hp).2 (by linarith)
      linarith
    have hs : Real.sqrt (x^2+c*x)=x*Real.sqrt (1+c/x) := by
      rw [show x^2+c*x=x^2*(1+c/x) by field_simp [hp.ne'] <;> ring,
        Real.sqrt_mul (sq_nonneg x),Real.sqrt_sq_eq_abs,abs_of_pos hp]
    have hd : Real.sqrt (1+c/x)+1≠0 := by positivity
    change c/(Real.sqrt (1+c/x)+1)=Real.sqrt (x^2+c*x)-x
    rw [hs]
    apply (div_eq_iff hd).2
    have he := Real.sq_sqrt hn
    have hmul : x*(Real.sqrt (1+c/x))^2=x+c := by rw [he]; field_simp [hp.ne'] <;> ring
    linear_combination -hmul

theorem ex33_iii : TopLimit (fun x => Real.sqrt (x^2+x)-x) (1/2) := by
  simpa using top_sqrt_difference 1

theorem ex39_v : TopLimit (fun x => Real.sqrt (x^2+2*x)-x) 1 := by
  convert top_sqrt_difference 2 using 1 <;> norm_num

-- 39(vii): positive tail and a square-root bound.
theorem ex39_vii : TopLimit (fun x => Real.sqrt |x|/x) 0 := by
  intro ε he
  refine ⟨1/ε^2,fun x hx => ?_⟩
  have hp : 0<x := lt_trans (by positivity) hx
  change |Real.sqrt |x|/x-0| < ε
  rw [sub_zero,abs_of_pos hp,abs_of_nonneg (by positivity : 0≤Real.sqrt x/x)]
  apply (div_lt_iff₀ hp).2
  have hh := (div_lt_iff₀ (by positivity : 0<ε^2)).mp hx
  have hs := Real.sq_sqrt hp.le
  have hsp : 0<Real.sqrt x := Real.sqrt_pos.2 hp
  by_contra hn
  have hmul := mul_le_mul_of_nonneg_right (le_of_not_gt hn) (Real.sqrt_nonneg x)
  have hmul' := mul_le_mul_of_nonneg_right (le_of_not_gt hn) (show 0≤ε*x by positivity)
  nlinarith [mul_pos he hp]


-- Oscillatory counterexamples in the main text and at infinity.
theorem sin_inv_no_limit : ¬HasLimit (fun x => Real.sin (1/x)) 0 := by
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

theorem sin_sq_zero_large (N : ℝ) : ∃ x > N, Real.sin x=0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (N/Real.pi)
  refine ⟨n*Real.pi,(div_lt_iff₀ Real.pi_pos).mp hn,Real.sin_nat_mul_pi n⟩

theorem sin_sq_one_large (N : ℝ) : ∃ x > N, Real.sin x=1 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (N/(2*Real.pi))
  refine ⟨Real.pi/2+n*(2*Real.pi),?_,?_⟩
  · have h := (div_lt_iff₀ (by positivity : 0<2*Real.pi)).mp hn
    linarith [Real.pi_pos]
  · rw [Real.sin_add_nat_mul_two_pi,Real.sin_pi_div_two]

theorem ex39_iii : ¬∃ l, TopLimit (fun x => x*Real.sin x^2) l := by
  rintro ⟨l,hl⟩
  obtain ⟨N,H⟩ := hl 1 one_pos
  obtain ⟨x,hx,hs⟩ := sin_sq_zero_large N
  obtain ⟨y,hy,ht⟩ := sin_sq_one_large (max N (|l|+2))
  have h₁ := H x hx
  have h₂ := H y (lt_of_le_of_lt (le_max_left ..) hy)
  simp [hs] at h₁
  simp [ht] at h₂
  have hh := abs_lt.mp h₂
  linarith [le_max_right N (|l|+2),le_abs_self l,hh.2]

theorem ex39_iv : TopInfinite (fun x => x^2*Real.sin (1/x)) := by
  intro N
  obtain ⟨M,H⟩ := ex35_ii (1/2) (by norm_num)
  refine ⟨max M (max 0 (2*N)),fun x hx => ?_⟩
  have hp : 0<x := by linarith [le_max_right M (max 0 (2*N)),le_max_left (0:ℝ) (2*N)]
  have hn : 2*N<x := by linarith [le_max_right M (max 0 (2*N)),le_max_right (0:ℝ) (2*N)]
  have hh := abs_lt.mp (H x (lt_of_le_of_lt (le_max_left ..) hx))
  have hmul := mul_lt_mul_of_pos_left (show 1/2<x*Real.sin (1/x) by linarith [hh.1]) hp
  nlinarith

-- Exercise 14(b): if b=0, the actual point value f(0) matters.
theorem ex14_b_zero (f : ℝ → ℝ) (h : f 0=0) :
    Limit (fun x => f (0*x)/x) 0 0 := by
  simpa [h] using limit_const 0 0

-- Exercise 31 converse fails even when both one-sided limits exist.
theorem ex31_converse_counterexample :
    (∀ x y : ℝ, x<0 → 0<y → x<y) ∧ LeftLimit id 0 0 ∧ RightLimit id 0 0 := by
  exact ⟨fun x y hx hy => lt_trans hx hy,
    (limit_right_left.mp (limit_id 0)).2,(limit_right_left.mp (limit_id 0)).1⟩

-- 10(c): odd cubing is a local change of variable in both directions.
theorem ex10_c (f : ℝ → ℝ) (l : ℝ) :
    Limit f 0 l ↔ Limit (fun x => f (x^3)) 0 l := by
  constructor
  · intro h ε he
    obtain ⟨δ,hd,H⟩ := h ε he
    refine ⟨min 1 δ,lt_min one_pos hd,?_⟩
    intro x hp hx
    rw [sub_zero] at hp hx
    apply H (x^3)
    · rw [sub_zero,abs_pow]; positivity
    · rw [sub_zero,abs_pow]
      have h₁ := lt_of_lt_of_le hx (min_le_left ..)
      have h₂ := lt_of_lt_of_le hx (min_le_right ..)
      have h₃ : |x|^3≤|x| := by
        nlinarith [mul_nonneg (abs_nonneg x) (show 0≤1-|x|^2 by
          nlinarith [mul_nonneg (show 0≤1-|x| by linarith) (show 0≤1+|x| by positivity)])]
      linarith
  · intro h ε he
    obtain ⟨δ,hd,H⟩ := h ε he
    refine ⟨δ^3,by positivity,?_⟩
    intro x hp hx
    rw [sub_zero] at hp hx
    have hx' := abs_lt.mp hx
    have hc : ContinuousOn (fun y : ℝ => y^3) (Icc (-δ) δ) := by fun_prop
    have hh := intermediate_value_Icc (show -δ≤δ by linarith) hc
    have hm : x∈Icc ((-δ)^3) (δ^3) := by
      constructor <;> nlinarith [hx'.1,hx'.2]
    obtain ⟨y,hy,hyx⟩ := hh hm
    have hn : y≠0 := by
      intro hz; subst y; simp at hyx; subst x; simp at hp
    have hyl : -δ<y := by
      have hle := hy.1
      by_contra! hn'; have heq : y= -δ := le_antisymm hn' hle
      rw [heq] at hyx; nlinarith [hx'.1]
    have hyu : y<δ := by
      have hle := hy.2
      by_contra! hn'; have heq : y=δ := le_antisymm hle hn'
      rw [heq] at hyx; linarith [hx'.2]
    have hY := H y (by simpa [abs_pos] using hn)
      (by simpa using abs_lt.mpr ⟨hyl,hyu⟩)
    simpa [hyx] using hY

-- 33(iv) has no finite limit: at arbitrarily large sine zeros it equals
-- one, while at arbitrarily large sine maxima it approaches two.
theorem ex33_iv : ¬∃ l, TopLimit (fun x => x^2*(1+Real.sin x^2)/(x+Real.sin x)^2) l := by
  rintro ⟨l,hl⟩
  obtain ⟨N,H⟩ := hl (1/8) (by norm_num)
  obtain ⟨x,hx,hs⟩ := sin_sq_zero_large (max N 1)
  obtain ⟨y,hy,ht⟩ := sin_sq_one_large (max N 20)
  have hp : 0<x := by linarith [le_max_right N (1:ℝ)]
  have hpy : 20<y := lt_of_le_of_lt (le_max_right ..) hy
  have h₁ := H x (lt_of_le_of_lt (le_max_left ..) hx)
  have h₂ := H y (lt_of_le_of_lt (le_max_left ..) hy)
  have h1 : x^2*(1+Real.sin x^2)/(x+Real.sin x)^2=1 := by
    rw [hs]; simp [show x^2≠0 by positivity]
  have h2 : 3/2 < y^2*(1+Real.sin y^2)/(y+Real.sin y)^2 := by
    rw [ht]
    apply (lt_div_iff₀ (by positivity : 0<(y+1)^2)).2
    nlinarith [mul_pos (show 0<y-20 by linarith) (show 0<y+20 by linarith)]
  change |x^2*(1+Real.sin x^2)/(x+Real.sin x)^2-l| < 1/8 at h₁
  change |y^2*(1+Real.sin y^2)/(y+Real.sin y)^2-l| < 1/8 at h₂
  rw [h1] at h₁
  have h₃ := abs_lt.mp h₁
  have h₄ := abs_lt.mp h₂
  linarith [h₃.1,h₄.2]

-- 39(i) and (vi) diverge positively.
theorem ex39_i : TopInfinite (fun x => (x^3+4*x-7)/(7*x^2-x+1)) := by
  intro N
  refine ⟨max 2 (8*(|N|+1)),fun x hx => ?_⟩
  have hp : 2<x := lt_of_le_of_lt (le_max_left ..) hx
  have hN : 8*(|N|+1)<x := lt_of_le_of_lt (le_max_right ..) hx
  have hd : 0<7*x^2-x+1 := by nlinarith [sq_nonneg (x-1)]
  apply (lt_div_iff₀ hd).2
  have hM : N<x/8 := by linarith [le_abs_self N]
  have hh := mul_lt_mul_of_pos_right hM hd
  nlinarith [mul_pos (show 0<x-2 by linarith) (show 0<x^2+1 by positivity),
    mul_pos (show 0<x-2 by linarith) (show 0<x+2 by linarith)]

theorem ex39_vi : TopInfinite (fun x => x*(Real.sqrt (x+2)-Real.sqrt x)) := by
  intro N
  refine ⟨max 1 (4*(|N|+1)^2),fun x hx => ?_⟩
  have hp : 1<x := lt_of_le_of_lt (le_max_left ..) hx
  have hn : 4*(|N|+1)^2<x := lt_of_le_of_lt (le_max_right ..) hx
  have hs := Real.sq_sqrt (show 0≤x by linarith)
  have hs' := Real.sq_sqrt (show 0≤x+2 by linarith)
  have hsn := Real.sqrt_nonneg x
  have hsn' := Real.sqrt_nonneg (x+2)
  have hb : Real.sqrt (x+2) ≤ 2*Real.sqrt x := by
    by_contra! h
    nlinarith [mul_pos (show 0<Real.sqrt (x+2)-2*Real.sqrt x by linarith)
      (show 0<Real.sqrt (x+2)+2*Real.sqrt x by positivity)]
  have hsp : 0<Real.sqrt x := Real.sqrt_pos.2 (by linarith)
  have hd : 0<Real.sqrt (x+2)+Real.sqrt x := by positivity
  have hrat : x*(Real.sqrt (x+2)-Real.sqrt x)=2*x/(Real.sqrt (x+2)+Real.sqrt x) := by
    apply (eq_div_iff hd.ne').2
    have hh : (Real.sqrt (x+2)-Real.sqrt x)*(Real.sqrt (x+2)+Real.sqrt x)=2 := by nlinarith
    linear_combination x*hh
  change N < x*(Real.sqrt (x+2)-Real.sqrt x)
  rw [hrat]
  apply (lt_div_iff₀ hd).2
  have hq : 2*(|N|+1)<Real.sqrt x := by
    by_contra! h
    nlinarith [mul_nonneg (show 0≤2*(|N|+1)-Real.sqrt x by linarith)
      (show 0≤2*(|N|+1)+Real.sqrt x by positivity)]
  have hbound := mul_le_mul_of_nonneg_left (show Real.sqrt (x+2)+Real.sqrt x≤3*Real.sqrt x by linarith) (abs_nonneg N)
  nlinarith [mul_lt_mul_of_pos_right hq hsp,mul_le_mul_of_nonneg_right (le_abs_self N) hd.le]


end Exercises
end
end Spivak.Calculus.Chapter05

#print axioms Spivak.Calculus.Chapter05.limit_unique
#print axioms Spivak.Calculus.Chapter05.limit_mul
#print axioms Spivak.Calculus.Chapter05.limit_inv
#print axioms Spivak.Calculus.Chapter05.Exercises.ex19
#print axioms Spivak.Calculus.Chapter05.Exercises.ex24
#print axioms Spivak.Calculus.Chapter05.Exercises.ex32_iff
#print axioms Spivak.Calculus.Chapter05.Exercises.ex40_b
