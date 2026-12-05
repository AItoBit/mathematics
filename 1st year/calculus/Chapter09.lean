import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic

/-! # Spivak, Calculus, Chapter 9: Derivatives
The derivative is represented by a punctured difference-quotient limit.
Mathlib's totalized derivative is used only with explicit differentiability
hypotheses when existence matters. -/

open Set Filter Topology
namespace Spivak.Calculus.Chapter09
noncomputable section

def Quotient (f : ℝ → ℝ) (a h : ℝ) := (f (a+h)-f a)/h
def HasDerivative (f : ℝ → ℝ) (a d : ℝ) :=
  Tendsto (Quotient f a) (𝓝[≠] 0) (𝓝 d)

theorem derivative_iff (f : ℝ → ℝ) (a d : ℝ) :
    HasDerivative f a d ↔ HasDerivAt f d a := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  unfold HasDerivative Quotient
  have E : (fun t : ℝ => (f (a+t)-f a)/t) = (fun t => t⁻¹ • (f (a+t)-f a)) := by
    funext t; simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [E]

def DerivativeGraph (f : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | HasDerivative f p.1 p.2}

def Tangent (f : ℝ → ℝ) (a x : ℝ) := f a + deriv f a * (x-a)

theorem derivative_unique {f : ℝ → ℝ} {a d e : ℝ}
    (hd : HasDerivative f a d) (he : HasDerivative f a e) : d=e :=
  ((derivative_iff ..).mp hd).unique ((derivative_iff ..).mp he)

theorem theorem1 {f : ℝ → ℝ} {a d : ℝ} (h : HasDerivative f a d) :
    ContinuousAt f a := ((derivative_iff ..).mp h).continuousAt

theorem constant (a c : ℝ) : HasDerivative (fun _ => c) a 0 := by
  apply (derivative_iff ..).mpr
  simpa using (hasDerivAt_const a c)

theorem affine (a c b : ℝ) : HasDerivAt (fun x : ℝ => c*x+b) c a := by
  simpa using ((hasDerivAt_id a).const_mul c).add_const b

theorem power (n : ℕ) (a : ℝ) :
    HasDerivAt (fun x : ℝ => x^n) (n*a^(n-1)) a := by
  simpa using (hasDerivAt_pow n a)

theorem square (a : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*a) a := by
  simpa using power 2 a

theorem cube (a : ℝ) : HasDerivAt (fun x : ℝ => x^3) (3*a^2) a := by
  simpa using power 3 a

theorem square_tangent (a x : ℝ) :
    x^2 = Tangent (fun t => t^2) a x ↔ x=a := by
  rw [Tangent, (square a).deriv]
  constructor
  · intro h; nlinarith [sq_nonneg (x-a)]
  · rintro rfl; ring

theorem cube_tangent (a x : ℝ) :
    x^3 = Tangent (fun t => t^3) a x ↔ x=a ∨ x= -2*a := by
  rw [Tangent, (cube a).deriv]
  constructor
  · intro h
    have hh : (x-a)*(x-a)*(x+2*a)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with h1|h2
    · rcases mul_eq_zero.mp h1 with h1|h1 <;> left <;> linarith
    · right; linarith
  · rintro (rfl|rfl) <;> ring

theorem abs_not_differentiable : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 :=
  not_differentiableAt_abs_zero

theorem abs_positive {a : ℝ} (h : 0<a) : HasDerivAt (abs : ℝ → ℝ) 1 a :=
  hasDerivAt_abs_pos h

theorem abs_negative {a : ℝ} (h : a<0) : HasDerivAt (abs : ℝ → ℝ) (-1) a :=
  hasDerivAt_abs_neg h

theorem continuous_not_differentiable :
    ∃ f : ℝ → ℝ, Continuous f ∧ ¬ DifferentiableAt ℝ f 0 :=
  ⟨abs, continuous_abs, abs_not_differentiable⟩

namespace Exercises

-- 1–4: elementary derivatives and intersections.
theorem ex1a {a : ℝ} (ha : a≠0) :
    HasDerivative (fun x => 1/x) a (-1/a^2) := by
  apply (derivative_iff ..).mpr
  simpa [one_div, neg_div] using hasDerivAt_inv ha

theorem ex1b {a x : ℝ} (ha : a≠0) (hx : x≠0) :
    1/x = Tangent (fun t => 1/t) a x ↔ x=a := by
  rw [Tangent, ((derivative_iff ..).mp (ex1a ha)).deriv]
  constructor
  · intro h
    field_simp [ha,hx] at h
    nlinarith
  · rintro rfl; ring

theorem ex2a {a : ℝ} (ha : a≠0) :
    HasDerivAt (fun x : ℝ => 1/x^2) (-2/a^3) a := by
  convert (hasDerivAt_const a (1:ℝ)).div (square a) (pow_ne_zero _ ha) using 1
  field_simp [ha]
  <;> ring

theorem ex2b {a x : ℝ} (ha : a≠0) (hx : x≠0) :
    1/x^2 = Tangent (fun t => 1/t^2) a x ↔ x=a ∨ x= -a/2 := by
  rw [Tangent, (ex2a ha).deriv]
  constructor
  · intro h
    field_simp [ha,hx] at h
    have hh : (x-a)*(x-a)*(2*x+a)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with h1|h2
    · rcases mul_eq_zero.mp h1 with h1|h1 <;> left <;> linarith
    · right; linarith
  · rintro (rfl|h)
    · ring
    · rw [h]; field_simp [ha]; ring

theorem ex3 {a : ℝ} (ha : 0<a) :
    HasDerivAt Real.sqrt (1/(2*Real.sqrt a)) a := by
  simpa [one_div] using Real.hasDerivAt_sqrt ha.ne'

theorem ex4 (n : ℕ) (a : ℝ) : HasDerivAt (fun x : ℝ => x^n) (n*a^(n-1)) a := power n a

-- 6–10: translations, scaling, periodicity and substitution.
theorem ex6a {f : ℝ → ℝ} {a d : ℝ} (h : HasDerivAt f d a) (c : ℝ) :
    HasDerivAt (fun x => f x+c) d a := h.add_const c

theorem ex6b {f : ℝ → ℝ} {a d : ℝ} (h : HasDerivAt f d a) (c : ℝ) :
    HasDerivAt (fun x => c*f x) (c*d) a := h.const_mul c

theorem ex7 (x : ℝ) :
    deriv (fun t : ℝ => t^3) (x^2) = 3*x^4 ∧
    deriv (fun t : ℝ => (t^2)^3) x = 6*x^5 := by
  constructor
  · rw [(cube (x^2)).deriv]; ring
  · have h : (fun t : ℝ => (t^2)^3) = fun t => t^6 := by ext t; ring
    rw [h, (power 6 x).deriv]; norm_num

theorem ex8a {f : ℝ → ℝ} {x c d : ℝ} (h : HasDerivAt f d (x+c)) :
    HasDerivAt (fun t => f (t+c)) d x := by
  simpa [Function.comp_def] using h.comp x ((hasDerivAt_id x).add_const c)

theorem ex8b {f : ℝ → ℝ} {x c d : ℝ} (h : HasDerivAt f d (c*x)) :
    HasDerivAt (fun t => f (c*t)) (c*d) x := by
  simpa [Function.comp_def, mul_comm] using h.comp x ((hasDerivAt_id x).const_mul c)

theorem ex8c {f : ℝ → ℝ} (hf : Differentiable ℝ f) {a : ℝ}
    (hp : Function.Periodic f a) : Function.Periodic (deriv f) a := by
  intro x
  have h := ex8a (c:=a) (hf (x+a)).hasDerivAt
  have he : (fun t => f (t+a)) = f := funext hp
  rw [he] at h
  exact h.deriv.symm

theorem ex9i (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t+3)^5) (5*(x+3)^4) x := by
  exact ex8a (by simpa using power 5 (x+3))

theorem ex9ii (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t-3)^5) (5*(x-3)^4) x := by
  simpa [sub_eq_add_neg] using ex8a (c:= -3) (by simpa using power 5 (x-3))

theorem ex9iii (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t+2)^7) (7*(x+2)^6) x := by
  exact ex8a (by simpa using power 7 (x+2))

theorem ex10 {g : ℝ → ℝ} {x t d : ℝ} (h : HasDerivAt g d (t+x)) :
    HasDerivAt (fun u => g (t+u)) d x ∧ HasDerivAt (fun u => g (u+x)) d t := by
  exact ⟨by simpa [add_comm] using ex8a (x:=x) (c:=t) (by simpa [add_comm] using h), ex8a h⟩

-- 11–12: kinematic laws.
theorem ex11a {c : ℝ} (hc : c≠0) :
    ¬ ∃ k : ℝ, ∀ t : ℝ, 0<t → deriv (fun x => c*x^2) t = k*(c*t^2) := by
  rintro ⟨k,h⟩
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  rw [((square 1).const_mul c).deriv] at h1
  rw [((square 2).const_mul c).deriv] at h2
  norm_num at h1 h2
  apply hc
  linarith

theorem ex11b (a t : ℝ) :
    deriv (deriv (fun x => (a/2)*x^2)) t = a ∧
    (deriv (fun x => (a/2)*x^2) t)^2 = 2*a*((a/2)*t^2) := by
  have he : deriv (fun x : ℝ => (a/2)*x^2) = fun x => a*x := by
    funext x; rw [((square x).const_mul (a/2)).deriv]; ring
  rw [he]
  constructor
  · simpa using ((hasDerivAt_id t).const_mul a).deriv
  · ring

theorem ex11c :
    (16:ℝ)*5^2=400 ∧ (32:ℝ)*5=160 ∧ (32:ℝ)*(5/2)=160/2 ∧ (16:ℝ)*(5/2)^2=100 := by norm_num

def AtSpeedLimit (L a : ℝ → ℝ) := ∀ t, HasDerivAt a (L (a t)) t

theorem ex12b {L a : ℝ → ℝ} (h : AtSpeedLimit L a) :
    AtSpeedLimit L (fun t => a (t-1)) := by
  intro t
  simpa [sub_eq_add_neg] using ex8a (c:= -1) (h (t-1))

theorem ex12c {L a : ℝ → ℝ} (h : AtSpeedLimit L a) (d : ℝ) :
    AtSpeedLimit L (fun t => a t-d) ↔ ∀ t, L (a t-d)=L (a t) := by
  constructor
  · intro H t; exact (H t).unique ((h t).sub_const d)
  · intro H t; rw [H t]; exact (h t).sub_const d

-- 15: domination by a function with zero derivative.
theorem ex15b {f g : ℝ → ℝ} (hg0 : g 0=0) (hg : HasDerivative g 0 0)
    (hf : ∀ x, |f x| ≤ |g x|) : HasDerivative f 0 0 := by
  have hf0 : f 0=0 := by have := hf 0; rw [hg0,abs_zero] at this; exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  have H : Tendsto (fun x => |Quotient f 0 x|) (𝓝[≠] 0) (𝓝 0) := by
    apply squeeze_zero (fun _ => abs_nonneg _) (fun x => ?_) (by simpa using hg.abs)
    simp only [Quotient, zero_add, hf0, hg0, sub_zero, abs_div]
    exact div_le_div_of_nonneg_right (hf x) (abs_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using H)

theorem ex15a {f : ℝ → ℝ} (hf : ∀ x, |f x|≤x^2) : HasDerivative f 0 0 := by
  apply ex15b (g:=fun x => x^2) (by norm_num)
  · apply (derivative_iff ..).mpr
    simpa using square 0
  · intro x; simpa [abs_of_nonneg (sq_nonneg x)] using hf x

def rationalSquare (x : ℝ) : ℝ := by
  classical
  exact if ∃ q : ℚ, (q:ℝ)=x then x^2 else 0

theorem ex14 : HasDerivative rationalSquare 0 0 := by
  apply ex15a
  intro x
  unfold rationalSquare
  split <;> simp [abs_of_nonneg (sq_nonneg x), sq_nonneg]

theorem oscillatory_square : HasDerivative (fun x => x^2 * Real.sin (1/x)) 0 0 := by
  apply ex15a
  intro x
  rw [abs_mul,abs_of_nonneg (sq_nonneg x)]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (1/x)) (sq_nonneg x)

-- 19(b): equality at the base point is essential.
theorem ex19b : ∃ f g h : ℝ → ℝ,
    (∀ x, f x≤g x ∧ g x≤h x) ∧ HasDerivAt f 0 0 ∧ HasDerivAt h 0 0 ∧
    ¬ DifferentiableAt ℝ g 0 := by
  refine ⟨fun _ => 0, fun x => min |x| 1, fun _ => 1, ?_, hasDerivAt_const 0 0, hasDerivAt_const 0 1, ?_⟩
  · intro x; exact ⟨le_min (abs_nonneg _) zero_le_one, min_le_right _ _⟩
  · intro h
    have he : (abs : ℝ → ℝ) =ᶠ[𝓝 0] (fun x => min |x| 1) := by
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with x hx
      have hh : |x|<1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
      simp [min_eq_left hh.le]
    exact abs_not_differentiable (h.hasDerivAt.congr_of_eventuallyEq he).differentiableAt

theorem ex20a (a x : ℝ) :
    x^4-Tangent (fun t => t^4) a x = (x-a)^2*(x^2+2*a*x+3*a^2) := by
  rw [Tangent, (power 4 a).deriv]
  norm_num
  <;> ring

theorem ex21a {f : ℝ → ℝ} {a d : ℝ} :
    HasDerivAt f d a ↔ Tendsto (fun x => (f x-f a)/(x-a)) (𝓝[≠] a) (𝓝 d) := by
  rw [hasDerivAt_iff_tendsto_slope]
  have E : slope f a = (fun t => (f t-f a)/(t-a)) := by
    funext t; simp [slope, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [E]

theorem ex21b {f g : ℝ → ℝ} {a d : ℝ} (hf : HasDerivAt f d a)
    (he : g =ᶠ[𝓝 a] f) : HasDerivAt g d a := hf.congr_of_eventuallyEq he

theorem ex23 {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (he : ∀ x, f (-x)=f x) (x : ℝ) : deriv f x = -deriv f (-x) := by
  have H := ex8b (x:=x) (c:= -1) (f:=f) (d:=deriv f (-x)) (by simpa only [neg_one_mul] using (hf (-x)).hasDerivAt)
  simpa [he, neg_one_mul] using H.deriv

theorem ex24 {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (he : ∀ x, f (-x)= -f x) (x : ℝ) : deriv f x = deriv f (-x) := by
  have H := ex8b (x:=x) (c:= -1) (f:=f) (d:=deriv f (-x)) (by simpa only [neg_one_mul] using (hf (-x)).hasDerivAt)
  have E : (fun t => f (-1*t)) = fun t => -f t := by funext t; simp [he]
  rw [E] at H
  have H' := H.unique ((hf x).hasDerivAt.neg)
  linarith

theorem ex27 (n k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ => t^n) x = (n.descFactorial k : ℝ)*x^(n-k) :=
  iteratedDeriv_pow n k

theorem ex26i (x : ℝ) : iteratedDeriv 2 (fun t : ℝ => t^3) x = 6*x := by
  rw [ex27]; norm_num [Nat.descFactorial]

theorem ex26ii (x : ℝ) : iteratedDeriv 2 (fun t : ℝ => t^5) x = 20*x^3 := by
  rw [ex27]; norm_num [Nat.descFactorial]

theorem ex26iii {f : ℝ → ℝ} (h : deriv f = fun t => t^4) (x : ℝ) :
    deriv (deriv f) x = 4*x^3 := by rw [h, (power 4 x).deriv]; norm_num

theorem ex26iv (x : ℝ) : deriv (deriv (fun t : ℝ => (t-3)^5)) x = 20*(x-3)^3 := by
  have E : deriv (fun t : ℝ => (t-3)^5) = fun t => 5*(t-3)^4 := funext fun t => (ex9ii t).deriv
  rw [E]
  have H : HasDerivAt (fun t : ℝ => (t-3)^4) (4*(x-3)^3) x := by
    simpa [sub_eq_add_neg] using ex8a (c:= -3) (by simpa using power 4 (x-3))
  rw [(H.const_mul 5).deriv]; ring

-- 13: gluing two one-sided derivatives.
theorem ex13 {f g : ℝ → ℝ} {a d : ℝ} (he : f a=g a)
    (hf : HasDerivWithinAt f d (Iic a) a)
    (hg : HasDerivWithinAt g d (Ici a) a) :
    HasDerivAt (fun x => if x≤a then f x else g x) d a := by
  let h := fun x => if x≤a then f x else g x
  have hl : HasDerivWithinAt h d (Iic a) a :=
    hf.congr (fun x hx => if_pos hx) (if_pos le_rfl)
  have hr : HasDerivWithinAt h d (Ici a) a := by
    apply hg.congr
    · intro x hx
      change (if x≤a then f x else g x)=g x
      split
      · rename_i hxa
        rw [le_antisymm hxa hx, he]
      · rfl
    · simp [h,he]
  have H := hl.union hr
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at H

-- 16: power-law domination for exponent greater than one.
theorem ex16 {f : ℝ → ℝ} {α : ℝ} (hα : 1<α)
    (hf : ∀ x, |f x|≤|x|^α) : HasDerivative f 0 0 := by
  have hf0 : f 0=0 := by
    have H := hf 0
    rw [abs_zero, Real.zero_rpow (by linarith : α≠0)] at H
    exact abs_eq_zero.mp (le_antisymm H (abs_nonneg _))
  have T : Tendsto (fun x : ℝ => |x|^(α-1)) (𝓝[≠] 0) (𝓝 0) := by
    have C : ContinuousAt (fun x : ℝ => |x|^(α-1)) 0 :=
      (Real.continuous_rpow_const (by linarith : 0≤α-1)).comp continuous_abs |>.continuousAt
    have H := C.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0)
    simpa [Function.comp_def, Real.zero_rpow (by linarith : α-1≠0)] using H
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ T
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x≠0 := hx
  have hp := abs_pos.mpr hx'
  rw [Real.norm_eq_abs, Quotient, zero_add, hf0, sub_zero, abs_div]
  calc
    |f x| / |x| ≤ |x|^α / |x| := div_le_div_of_nonneg_right (hf x) hp.le
    _ = |x|^(α-1) := by rw [Real.rpow_sub hp, Real.rpow_one]

-- 19(a): squeeze the difference-quotient error, not its signed value.
theorem ex19a {f g h : ℝ → ℝ} {a d : ℝ}
    (hfg : f a=g a) (hgh : g a=h a)
    (hle : ∀ x, f x≤g x ∧ g x≤h x)
    (hf : HasDerivAt f d a) (hh : HasDerivAt h d a) :
    HasDerivAt g d a := by
  rw [hasDerivAt_iff_isLittleO] at hf hh ⊢
  rw [Asymptotics.isLittleO_iff] at hf hh ⊢
  intro c hc
  filter_upwards [hf hc, hh hc] with x hx hy
  simp only [Real.norm_eq_abs, smul_eq_mul] at hx hy ⊢
  have H := hle x
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

-- 22(a): the centered quotient.
theorem ex22a {f : ℝ → ℝ} {a d : ℝ} (hf : HasDerivative f a d) :
    Tendsto (fun h => (f (a+h)-f (a-h))/(2*h)) (𝓝[≠] 0) (𝓝 d) := by
  have hn : Tendsto (fun h : ℝ => -h) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (continuous_neg.continuousAt (x:= (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      simpa using hh
  have H := (hf.add (hf.comp hn)).div_const 2
  have E : (fun h => (Quotient f a h + Quotient f a (-h))/2) =ᶠ[𝓝[≠] 0]
      (fun h => (f (a+h)-f (a-h))/(2*h)) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hn' : h≠0 := hh
    simp only [Quotient, sub_eq_add_neg]
    field_simp
    <;> ring
  have H' := H.congr' E
  convert H' using 1 <;> ring


-- 5: the greatest-integer function has derivative zero off the integers.
theorem ex5_noninteger {x : ℝ} (hx : x ≠ (⌊x⌋ : ℝ)) :
    HasDerivAt (fun t : ℝ => (⌊t⌋ : ℝ)) 0 x := by
  apply (hasDerivAt_const x (⌊x⌋ : ℝ)).congr_of_eventuallyEq
  filter_upwards [Ico_mem_nhds ((Int.floor_le x).lt_of_ne hx.symm) (Int.lt_floor_add_one x)] with t ht
  exact_mod_cast Int.floor_eq_on_Ico _ _ ht

theorem ex5_integer (n : ℤ) :
    ¬ DifferentiableAt ℝ (fun t : ℝ => (⌊t⌋ : ℝ)) (n:ℝ) := by
  intro h
  have H := h.continuousAt.continuousWithinAt (s:=Iio (n:ℝ))
  have L := tendsto_floor_left' (α:=ℝ) n
  have E := tendsto_nhds_unique H L
  simp at E
  linarith

-- A continuous cusp with a differentiable first derivative away from zero.
theorem signed_square_derivative (x : ℝ) :
    HasDerivAt (fun t : ℝ => t*|t|) (2*|x|) x := by
  by_cases hx : x=0
  · subst x
    apply (derivative_iff ..).mp
    convert ex15a (f:=fun t => t*|t|) (fun t => by rw [abs_mul, abs_abs, ← sq, sq_abs]) using 1 <;> simp
  · have H := (hasDerivAt_id x).mul (hasDerivAt_abs hx)
    rcases lt_or_gt_of_ne hx with h|h
    · have H' := (hasDerivAt_id x).mul (hasDerivAt_abs_neg h)
      convert H' using 1
      simp [abs_of_neg h]; ring
    · have H' := (hasDerivAt_id x).mul (hasDerivAt_abs_pos h)
      convert H' using 1
      simp [abs_of_pos h]; ring


-- 17: a sublinear lower bound forces the magnitude of the slope to diverge.
theorem ex17 {f : ℝ → ℝ} {β : ℝ} (hb : 0<β) (hb' : β<1)
    (hf0 : f 0=0) (hf : ∀ x, |x|^β≤|f x|) :
    ¬ DifferentiableAt ℝ f 0 := by
  intro hd
  have H := (derivative_iff ..).mpr hd.hasDerivAt
  have L : Tendsto (fun x => |Quotient f 0 x|) (𝓝[>] 0) (𝓝 |deriv f 0|) :=
    H.abs.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))
  have T := tendsto_rpow_neg_nhdsGT_zero (y:=β-1) (by linarith)
  have U : Tendsto (fun x => |Quotient f 0 x|) (𝓝[>] 0) atTop := by
    apply tendsto_atTop_mono' _ _ T
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hp : 0<x := hx
    rw [Quotient,zero_add,hf0,sub_zero,abs_div,abs_of_pos hp,Real.rpow_sub hp,Real.rpow_one]
    exact div_le_div_of_nonneg_right (by simpa [abs_of_pos hp] using hf x) hp.le
  exact not_tendsto_nhds_of_tendsto_atTop U _ L


-- 20(b): the polynomial residual has a double root at the tangency point.
open Polynomial in
theorem ex20b (p : ℝ[X]) (a : ℝ) :
    (X-C a)^2 ∣ p-C (p.eval a)-C (p.derivative.eval a)*(X-C a) := by
  let r := p-C (p.eval a)-C (p.derivative.eval a)*(X-C a)
  have E : r.eval a=0 := by simp [r]
  have D : r.derivative.eval a=0 := by simp [r, derivative_mul]
  have h : X-C a ∣ r := dvd_iff_isRoot.mpr E
  obtain ⟨q,hq⟩ := h
  have Q : q.eval a=0 := by
    rw [hq, derivative_mul] at D
    simpa using D
  obtain ⟨u,hu⟩ := dvd_iff_isRoot.mpr Q
  refine ⟨u,?_⟩
  change r = _
  rw [hq,hu]
  ring

-- Oscillations of sin(1/x) yield different limiting slopes arbitrarily near zero.
theorem sine_hits (c δ : ℝ) (hc : c∈Icc (-1) 1) (hδ : 0<δ) :
    ∃ x : ℝ, 0<x ∧ x<δ ∧ Real.sin (1/x)=c := by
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
  · simp only [one_div,inv_inv]
    dsimp [T,t]
    rw [Real.sin_add_nat_mul_two_pi,Real.sin_arcsin hc.1 hc.2]

theorem oscillatory_not_differentiable :
    ¬ DifferentiableAt ℝ (fun x => x*Real.sin (1/x)) 0 := by
  intro hd
  have H := (derivative_iff ..).mpr hd.hasDerivAt
  have E : ∀ᶠ h in 𝓝[≠] (0:ℝ), Quotient (fun x => x*Real.sin (1/x)) 0 h = Real.sin (1/h) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hn : h≠0 := hh
    simp [Quotient, hn, mul_div_cancel_left₀]
  have L := H.congr' E
  have B := Metric.tendsto_nhds.mp L (1/2) (by norm_num)
  rw [eventually_nhdsWithin_iff] at B
  obtain ⟨δ,hδ,hB⟩ := Metric.eventually_nhds_iff.mp B
  obtain ⟨x,hx,hxd,hxe⟩ := sine_hits 1 δ (by norm_num) hδ
  obtain ⟨y,hy,hyd,hye⟩ := sine_hits (-1) δ (by norm_num) hδ
  have X := hB (by simpa [Real.dist_eq,abs_of_pos hx] using hxd) (show x∈({0}ᶜ : Set ℝ) from hx.ne')
  have Y := hB (by simpa [Real.dist_eq,abs_of_pos hy] using hyd) (show y∈({0}ᶜ : Set ℝ) from hy.ne')
  rw [hxe,Real.dist_eq,abs_lt] at X
  rw [hye,Real.dist_eq,abs_lt] at Y
  linarith


-- 29: truncated powers and their derivatives.
def positivePower (n : ℕ) (x : ℝ) : ℝ := if x≤0 then 0 else x^n

theorem positivePower_derivative {n : ℕ} (hn : 2≤n) (x : ℝ) :
    HasDerivAt (positivePower n) (n*positivePower (n-1) x) x := by
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · rw [positivePower, if_pos hx.le, mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp [positivePower, (show y<0 from hy).le]
  · rw [positivePower, if_pos le_rfl, mul_zero]
    have H : HasDerivAt (fun y : ℝ => y^n) 0 0 := by
      convert power n 0 using 1
      simp [zero_pow (show n-1≠0 by omega)]
    exact ex13 (by simp [zero_pow (show n≠0 by omega)]) (hasDerivAt_const 0 (0:ℝ)).hasDerivWithinAt H.hasDerivWithinAt
  · rw [positivePower, if_neg (not_le.mpr hx)]
    apply (power n x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp [positivePower, not_le.mpr (show 0<y from hy)]

theorem positivePower_one_not_differentiable :
    ¬ DifferentiableAt ℝ (positivePower 1) 0 := by
  intro h
  have hl : HasDerivWithinAt (positivePower 1) 0 (Iic 0) 0 :=
    (hasDerivAt_const 0 (0:ℝ)).hasDerivWithinAt.congr (fun x hx => by simp [positivePower, (show x≤0 from hx)]) (by simp [positivePower])
  have hr : HasDerivWithinAt (positivePower 1) 1 (Ici 0) 0 := by
    apply (hasDerivAt_id (0:ℝ)).hasDerivWithinAt.congr
    · intro x hx
      rcases eq_or_lt_of_le (show 0≤x from hx) with hh|hh
      · simp [← hh, positivePower]
      · simp [positivePower, not_le.mpr hh]
    · simp [positivePower]
  have A := hl.derivWithin (uniqueDiffWithinAt_Iic 0)
  have B := hr.derivWithin (uniqueDiffWithinAt_Ici 0)
  have C := h.hasDerivAt.hasDerivWithinAt (s:=Iic 0) |>.derivWithin (uniqueDiffWithinAt_Iic 0)
  have D := h.hasDerivAt.hasDerivWithinAt (s:=Ici 0) |>.derivWithin (uniqueDiffWithinAt_Ici 0)
  linarith

theorem ex29_formula (n k : ℕ) (hk : k<n) :
    iteratedDeriv k (positivePower n) = fun x => (n.descFactorial k : ℝ)*positivePower (n-k) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih (by omega)]
    funext x
    rw [((positivePower_derivative (n:=n-k) (by omega) x).const_mul (n.descFactorial k : ℝ)).deriv]
    rw [Nat.descFactorial_succ, Nat.cast_mul, show n-(k+1)=n-k-1 by omega]
    ring

theorem ex29 (n : ℕ) (hn : 0<n) :
    ¬ DifferentiableAt ℝ (iteratedDeriv (n-1) (positivePower n)) 0 := by
  rw [ex29_formula n (n-1) (by omega), show n-(n-1)=1 by omega]
  intro h
  have hp : (n.descFactorial (n-1) : ℝ)≠0 := by
    exact_mod_cast (ne_of_gt (Nat.descFactorial_pos.mpr (by omega : n-1≤n)))
  have H := h.const_mul ((n.descFactorial (n-1) : ℝ)⁻¹)
  apply positivePower_one_not_differentiable
  have E : (fun x => (n.descFactorial (n-1) : ℝ)⁻¹ * ((n.descFactorial (n-1) : ℝ)*positivePower 1 x)) = positivePower 1 := by
    funext x; field_simp
  rwa [E] at H


theorem signed_square_second_fails :
    ¬ DifferentiableAt ℝ (deriv (fun x : ℝ => x*|x|)) 0 := by
  have E : deriv (fun x : ℝ => x*|x|) = fun x => 2*|x| :=
    funext fun x => (signed_square_derivative x).deriv
  rw [E]
  intro h
  have H := h.const_mul (1/2 : ℝ)
  apply abs_not_differentiable
  have he : (fun x : ℝ => 1/2*(2*|x|)) = abs := by funext x; ring
  rwa [he] at H

-- 28(a): |x|³ has two derivatives but not a third at zero.
theorem abs_cube_derivative (x : ℝ) :
    HasDerivAt (fun t : ℝ => |t|^3) (3*x*|x|) x := by
  have H := hasDerivAt_abs_rpow x (p:=3) (by norm_num)
  convert H using 1
  · funext t; norm_num [Real.rpow_natCast]
  · norm_num [Real.rpow_natCast] <;> ring

theorem ex28a_second (x : ℝ) :
    HasDerivAt (deriv (fun t : ℝ => |t|^3)) (6*|x|) x := by
  have E : deriv (fun t : ℝ => |t|^3) = fun t => 3*(t*|t|) := by
    funext t; rw [(abs_cube_derivative t).deriv]; ring
  rw [E]
  convert (signed_square_derivative x).const_mul 3 using 1 <;> ring

theorem ex28a_third_fails :
    ¬ DifferentiableAt ℝ (deriv (deriv (fun t : ℝ => |t|^3))) 0 := by
  have E : deriv (deriv (fun t : ℝ => |t|^3)) = fun t => 6*|t| :=
    funext fun t => (ex28a_second t).deriv
  rw [E]
  intro h
  have H := h.const_mul (1/6 : ℝ)
  apply abs_not_differentiable
  have he : (fun x : ℝ => 1/6*(6*|x|)) = abs := by funext x; ring
  rwa [he] at H

-- 25: reflection parity alternates whenever the successive derivatives exist.
theorem ex25_even {f : ℝ → ℝ} (hf : ∀ k, Differentiable ℝ (iteratedDeriv k f))
    (he : ∀ x, f (-x)=f x) (k : ℕ) (x : ℝ) :
    iteratedDeriv k f (-x) = (-1:ℝ)^k * iteratedDeriv k f x := by
  induction k generalizing x with
  | zero => simpa using he x
  | succ k ih =>
    rw [iteratedDeriv_succ, pow_succ]
    have H := ex8b (f:=iteratedDeriv k f) (x:=x) (c:= -1) (d:=deriv (iteratedDeriv k f) (-x))
      (by simpa only [neg_one_mul] using (hf k (-x)).hasDerivAt)
    have E : (fun t => iteratedDeriv k f (-1*t)) = fun t => (-1:ℝ)^k*iteratedDeriv k f t := by
      funext t; simpa only [neg_one_mul] using ih t
    rw [E] at H
    have Q := H.unique ((hf k x).hasDerivAt.const_mul ((-1:ℝ)^k))
    linarith


-- 28(b): signed quartic, with three derivatives and no fourth at zero.
theorem signed_quartic_derivative (x : ℝ) :
    HasDerivAt (fun t : ℝ => t*|t|^3) (4*|x|^3) x := by
  convert (hasDerivAt_id x).mul (abs_cube_derivative x) using 1
  simp only [id_eq, one_mul]
  rw [show x*(3*x*|x|)=3*x^2*|x| by ring, ← sq_abs x]
  ring

theorem ex28b_second (x : ℝ) :
    HasDerivAt (deriv (fun t : ℝ => t*|t|^3)) (12*x*|x|) x := by
  have E : deriv (fun t : ℝ => t*|t|^3) = fun t => 4*|t|^3 :=
    funext fun t => (signed_quartic_derivative t).deriv
  rw [E]
  convert (abs_cube_derivative x).const_mul 4 using 1 <;> ring

theorem ex28b_third (x : ℝ) :
    HasDerivAt (deriv (deriv (fun t : ℝ => t*|t|^3))) (24*|x|) x := by
  have E : deriv (deriv (fun t : ℝ => t*|t|^3)) = fun t => 12*(t*|t|) := by
    funext t; rw [(ex28b_second t).deriv]; ring
  rw [E]
  convert (signed_square_derivative x).const_mul 12 using 1 <;> ring

theorem ex28b_fourth_fails :
    ¬ DifferentiableAt ℝ (deriv (deriv (deriv (fun t : ℝ => t*|t|^3)))) 0 := by
  have E : deriv (deriv (deriv (fun t : ℝ => t*|t|^3))) = fun t => 24*|t| :=
    funext fun t => (ex28b_third t).deriv
  rw [E]
  intro h
  have H := h.const_mul (1/24 : ℝ)
  apply abs_not_differentiable
  have he : (fun x : ℝ => 1/24*(24*|x|)) = abs := by funext x; ring
  rwa [he] at H

-- 18: Thomae's function, using the denominator of the reduced rational.
open Classical in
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

theorem rational_approx_below (a : ℝ) (ha : Irrational a) (N : ℕ) (hN : 0<N) :
    ∃ q : ℚ, (q:ℝ)<a ∧ a-(q:ℝ)<1/(N:ℝ) ∧ q.den≤N := by
  let m := ⌊a*(N:ℝ)⌋
  let q : ℚ := Rat.divInt m (N:ℤ)
  have hp : 0<(N:ℝ) := by exact_mod_cast hN
  have he : (q:ℝ)=(m:ℝ)/(N:ℝ) := by
    change ((Rat.divInt m (N:ℤ):ℚ):ℝ) = _
    rw [Rat.cast_divInt,Int.cast_natCast]
  have hle : (q:ℝ)≤a := by
    rw [he,div_le_iff₀ hp]
    exact Int.floor_le _
  have hlt : (q:ℝ)<a := lt_of_le_of_ne hle (fun h => ha ⟨q,h⟩)
  refine ⟨q,hlt,?_,?_⟩
  · rw [he, sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hp]
    simpa [m,add_comm] using Int.lt_floor_add_one (a*(N:ℝ))
  · have hd := Rat.den_dvd m (N:ℤ)
    have hz : (0:ℤ)<N := by exact_mod_cast hN
    have H := Int.le_of_dvd hz hd
    exact_mod_cast H

theorem ex18 (a : ℝ) : ¬ DifferentiableAt ℝ thomae a := by
  intro hd
  by_cases ha : Irrational a
  · have H := (ex21a.mp hd.hasDerivAt)
    have ha0 := thomae_irrational a ha
    have B := Metric.tendsto_nhds.mp H (1/4) (by norm_num)
    rw [eventually_nhdsWithin_iff] at B
    obtain ⟨δ,hδ,hB⟩ := Metric.eventually_nhds_iff.mp B
    obtain ⟨x,hxi,hxa,hxd⟩ := exists_irrational_btwn (show a<a+δ by linarith)
    have X := hB (show dist x a<δ by rw [Real.dist_eq,abs_of_pos (by linarith)]; linarith)
      (show x∈({a}ᶜ : Set ℝ) from ne_of_gt hxa)
    rw [thomae_irrational x hxi,ha0,sub_self,zero_div,Real.dist_eq] at X
    obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
    have hp : 0<(N:ℝ) := lt_trans (by positivity) hN
    obtain ⟨q,hqa,hqδ,hqd⟩ := rational_approx_below a ha N (by exact_mod_cast hp)
    have hsmall : 1/(N:ℝ)<δ := by
      apply (div_lt_iff₀ hp).mpr
      have := (div_lt_iff₀ hδ).mp hN
      nlinarith
    have Y := hB (show dist (q:ℝ) a<δ by rw [Real.dist_eq,abs_of_neg (by linarith)]; linarith)
      (show (q:ℝ)∈({a}ᶜ : Set ℝ) from hqa.ne)
    have hden : 0<(q.den:ℝ) := by exact_mod_cast q.den_pos
    have hbound : a-(q:ℝ) < 1/(q.den:ℝ) := lt_of_lt_of_le hqδ
      (one_div_le_one_div_of_le hden (by exact_mod_cast hqd))
    have hs : (1/(q.den:ℝ))/((q:ℝ)-a) < -1 := by
      apply (div_lt_iff_of_neg (by linarith : (q:ℝ)-a<0)).mpr
      linarith
    rw [thomae_rat,ha0,sub_zero,Real.dist_eq,abs_lt] at Y
    rw [abs_lt] at X
    linarith
  · obtain ⟨q,hq⟩ := exists_rat_of_not_irrational ha
    subst a
    have hp : 0<1/(q.den:ℝ) := by positivity
    obtain ⟨δ,hδ,H⟩ := Metric.continuousAt_iff.mp hd.continuousAt (1/(q.den:ℝ)) hp
    obtain ⟨x,hxi,hxa,hxd⟩ := exists_irrational_btwn (show (q:ℝ)<q+δ by linarith)
    have K := H (show dist x (q:ℝ)<δ by rw [Real.dist_eq,abs_of_pos (by linarith)]; linarith)
    rw [thomae_irrational x hxi,thomae_rat,Real.dist_eq,zero_sub,abs_neg,abs_of_pos hp] at K
    exact (lt_irrefl _ K)


-- 22(b): a genuine joint right-hand limit, in epsilon-delta form.
theorem ex22b {f : ℝ → ℝ} {a d : ℝ} (hf : HasDerivAt f d a) :
    ∀ ε>0, ∃ δ>0, ∀ h k : ℝ, 0<h → h<δ → 0<k → k<δ →
      |(f (a+h)-f (a-k))/(h+k)-d|<ε := by
  intro ε hε
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hf
  obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp (hf (show 0<ε/2 by linarith))
  refine ⟨δ,hδ,?_⟩
  intro h k hh hhd hk hkd
  have A := H (show dist (a+h) a<δ by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hh]; exact hhd)
  have B := H (show dist (a-k) a<δ by rw [Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos hk]; exact hkd)
  simp only [Real.norm_eq_abs, smul_eq_mul] at A B
  have A' : |f (a+h)-f a-h*d|≤ε/2*h := by
    simpa [add_sub_cancel_left,abs_of_pos hh] using A
  have B' : |f (a-k)-f a+k*d|≤ε/2*k := by
    simpa [sub_sub_cancel_left,abs_of_pos hk,sub_eq_add_neg,neg_mul] using B
  have E : (f (a+h)-f (a-k))/(h+k)-d =
      ((f (a+h)-f a-h*d)-(f (a-k)-f a+k*d))/(h+k) := by
    field_simp [show h+k≠0 by positivity]; ring
  rw [E,abs_div,abs_of_pos (show 0<h+k by positivity)]
  apply (div_lt_iff₀ (show 0<h+k by positivity)).mpr
  have C := abs_sub_le (f (a+h)-f a-h*d) 0 (f (a-k)-f a+k*d)
  simp only [sub_zero,zero_sub,abs_neg] at C
  nlinarith [mul_pos hε hh,mul_pos hε hk]

theorem ex25_odd {f : ℝ → ℝ} (hf : ∀ k, Differentiable ℝ (iteratedDeriv k f))
    (he : ∀ x, f (-x)= -f x) (k : ℕ) (x : ℝ) :
    iteratedDeriv k f (-x) = (-1:ℝ)^(k+1) * iteratedDeriv k f x := by
  induction k generalizing x with
  | zero => simpa using he x
  | succ k ih =>
    rw [iteratedDeriv_succ, pow_succ]
    have H := ex8b (f:=iteratedDeriv k f) (x:=x) (c:= -1) (d:=deriv (iteratedDeriv k f) (-x))
      (by simpa only [neg_one_mul] using (hf k (-x)).hasDerivAt)
    have E : (fun t => iteratedDeriv k f (-1*t)) = fun t => (-1:ℝ)^(k+1)*iteratedDeriv k f t := by
      funext t; simpa only [neg_one_mul] using ih t
    rw [E] at H
    have Q := H.unique ((hf k x).hasDerivAt.const_mul ((-1:ℝ)^(k+1)))
    linarith


-- Textbook-style direct quotient calculations for the first examples.
theorem square_direct (a : ℝ) : HasDerivative (fun x => x^2) a (2*a) := by
  have T : Tendsto (fun h : ℝ => 2*a+h) (𝓝[≠] 0) (𝓝 (2*a)) := by
    have C : Continuous (fun h : ℝ => 2*a+h) := by fun_prop
    simpa using C.continuousAt (x:= (0:ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn : h≠0 := hh
  simp only [Quotient]
  field_simp
  ring

theorem cube_direct (a : ℝ) : HasDerivative (fun x => x^3) a (3*a^2) := by
  have T : Tendsto (fun h : ℝ => 3*a^2+3*a*h+h^2) (𝓝[≠] 0) (𝓝 (3*a^2)) := by
    have C : Continuous (fun h : ℝ => 3*a^2+3*a*h+h^2) := by fun_prop
    simpa using C.continuousAt (x:= (0:ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn : h≠0 := hh
  simp only [Quotient]
  field_simp
  ring

theorem ex6a_direct {f : ℝ → ℝ} {a d : ℝ} (h : HasDerivative f a d) (c : ℝ) :
    HasDerivative (fun x => f x+c) a d := by
  apply h.congr'
  exact Eventually.of_forall fun x => by simp [Quotient]

theorem ex8a_direct {f : ℝ → ℝ} {a d c : ℝ} (h : HasDerivative f (a+c) d) :
    HasDerivative (fun x => f (x+c)) a d := by
  apply h.congr'
  exact Eventually.of_forall fun x => by simp [Quotient,add_right_comm]

-- The vertical-tangent examples have no finite derivative.
theorem sqrt_abs_not_differentiable :
    ¬ DifferentiableAt ℝ (fun x : ℝ => Real.sqrt |x|) 0 := by
  apply ex17 (β:=1/2) (by norm_num) (by norm_num)
  · simp
  · intro x
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]

def realCubeRoot (x : ℝ) := if x<0 then -(|x|^(1/3:ℝ)) else |x|^(1/3:ℝ)

theorem cube_root_not_differentiable :
    ¬ DifferentiableAt ℝ realCubeRoot 0 := by
  apply ex17 (β:=1/3) (by norm_num) (by norm_num)
  · simp [realCubeRoot, Real.zero_rpow (by norm_num : (1/3:ℝ)≠0)]
  · intro x
    unfold realCubeRoot
    split <;> simp [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]


-- Existence of every derivative below the order of the first failure.
theorem ex29_exists (n k : ℕ) (hk : k+1<n) :
    Differentiable ℝ (iteratedDeriv k (positivePower n)) := by
  rw [ex29_formula n k (by omega)]
  intro x
  exact ((positivePower_derivative (n:=n-k) (by omega) x).const_mul _).differentiableAt

theorem ex27_binomial (n k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ => t^n) x =
      (k.factorial:ℝ)*(n.choose k:ℝ)*x^(n-k) := by
  rw [ex27,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]

def bent (x : ℝ) := if x≤0 then x^2 else x

theorem bent_not_differentiable : ¬ DifferentiableAt ℝ bent 0 := by
  intro h
  have L : HasDerivWithinAt bent 0 (Iic 0) 0 := by
    apply (show HasDerivAt (fun t : ℝ => t^2) 0 0 from by simpa using square 0).hasDerivWithinAt.congr
    · intro x hx; simp [bent,show x≤0 from hx]
    · simp [bent]
  have R : HasDerivWithinAt bent 1 (Ici 0) 0 := by
    apply (hasDerivAt_id (0:ℝ)).hasDerivWithinAt.congr
    · intro x hx
      rcases eq_or_lt_of_le (show 0≤x from hx) with h0|hp
      · simp [← h0,bent]
      · simp [bent,not_le.mpr hp]
    · simp [bent]
  have A := L.derivWithin (uniqueDiffWithinAt_Iic 0)
  have B := R.derivWithin (uniqueDiffWithinAt_Ici 0)
  have C := h.hasDerivAt.hasDerivWithinAt (s:=Iic 0) |>.derivWithin (uniqueDiffWithinAt_Iic 0)
  have D := h.hasDerivAt.hasDerivWithinAt (s:=Ici 0) |>.derivWithin (uniqueDiffWithinAt_Ici 0)
  linarith

-- Chapter 9's derivative notation is evaluated only at a specified point.
theorem ex7_values :
    deriv (fun x : ℝ => x^3) 9=243 ∧
    deriv (fun x : ℝ => x^3) 25=1875 ∧
    deriv (fun x : ℝ => x^3) 36=3888 := by
  rw [(cube 9).deriv,(cube 25).deriv,(cube 36).deriv]
  norm_num


theorem ex1a_direct {a : ℝ} (ha : a≠0) :
    HasDerivative (fun x => 1/x) a (-1/a^2) := by
  have C : ContinuousAt (fun h : ℝ => -1/(a*(a+h))) 0 := by
    apply continuousAt_const.div (by fun_prop)
    simp [ha]
  have T := C.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0)
  have T' : Tendsto (fun h : ℝ => -1/(a*(a+h))) (𝓝[≠] 0) (𝓝 (-1/a^2)) := by
    simpa [pow_two] using T
  apply T'.congr'
  have C' : ContinuousAt (fun h : ℝ => a+h) 0 := by fun_prop
  have H : ∀ᶠ h in 𝓝[≠] (0:ℝ), a+h≠0 := (C'.eventually_ne (by simpa using ha)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, H] with h hh hha
  have hn : h≠0 := hh
  simp only [Quotient]
  field_simp
  ring

theorem ex6b_direct {f : ℝ → ℝ} {a d : ℝ} (h : HasDerivative f a d) (c : ℝ) :
    HasDerivative (fun x => c*f x) a (c*d) := by
  have H := (tendsto_const_nhds (x:=c) (f:=𝓝[≠] (0:ℝ))).mul h
  apply H.congr'
  exact Eventually.of_forall fun x => by simp [Quotient, ← mul_sub, mul_div_assoc]


end Exercises

#print axioms derivative_iff
#print axioms theorem1
#print axioms Exercises.ex15a
#print axioms Exercises.ex19a
#print axioms Exercises.ex27

end
end Spivak.Calculus.Chapter09
