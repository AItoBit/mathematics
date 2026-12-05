import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra

/-!
# Chapter 4. Graphs
Michael Spivak, Calculus, pp. 56–89, including Appendices 1–3.
Graphs are sets, with explicit domains for partial functions.
Angles are in radians. Sketch exercises are represented by exact loci.
Checked with Lean 4.28.0 and Mathlib v4.28.0.
Sketches are exact sets rather than rendered drawings.
-/
namespace Spivak.Calculus.Chapter04
open Set
noncomputable section

open Classical

abbrev Point := ℝ × ℝ

def graph (D : Set ℝ) (f : ℝ → ℝ) : Set Point :=
  {p | p.1 ∈ D ∧ p.2 = f p.1}

def distSq (p q : Point) : ℝ := (p.1-q.1)^2+(p.2-q.2)^2
def distance (p q : Point) : ℝ := Real.sqrt (distSq p q)

theorem distance_sq (p q : Point) : distance p q ^ 2 = distSq p q := by
  apply Real.sq_sqrt
  unfold distSq
  positivity

theorem vertical_test (D : Set ℝ) (f : ℝ → ℝ) (x y z : ℝ)
    (hy : (x,y) ∈ graph D f) (hz : (x,z) ∈ graph D f) : y = z :=
  hy.2.trans hz.2.symm

theorem square_increasing (x y : ℝ) (hx : 0 ≤ x) (h : x < y) :
    x^2 < y^2 := by nlinarith

def circle (a b r : ℝ) : Set Point :=
  {p | (p.1-a)^2+(p.2-b)^2 = r^2}

theorem circle_distance (a b r x y : ℝ) (hr : 0 ≤ r) :
    (x,y) ∈ circle a b r ↔ distance (x,y) (a,b) = r := by
  change (x-a)^2+(y-b)^2 = r^2 ↔ Real.sqrt ((x-a)^2+(y-b)^2) = r
  constructor
  · intro h
    rw [h, Real.sqrt_sq_eq_abs, abs_of_nonneg hr]
  · intro h
    have hh := Real.sq_sqrt (show 0 ≤ (x-a)^2+(y-b)^2 by positivity)
    rw [h] at hh
    exact hh.symm

def ellipse (a c : ℝ) : Set Point :=
  {p | distance p (-c,0) + distance p (c,0) = 2*a}

def hyperbola (a c : ℝ) : Set Point :=
  {p | |distance p (-c,0) - distance p (c,0)| = 2*a}

def ellipseEquation (a c : ℝ) : Set Point :=
  {p | p.1^2/a^2 + p.2^2/(a^2-c^2) = 1}

def hyperbolaEquation (a c : ℝ) : Set Point :=
  {p | p.1^2/a^2 - p.2^2/(c^2-a^2) = 1}

-- Derive the Cartesian ellipse equation from the focal definition.
theorem ellipse_forward (a c x y : ℝ) (ha : 0 < a) (hc : 0 ≤ c) (hac : c < a)
    (h : (x,y) ∈ ellipse a c) : (x,y) ∈ ellipseEquation a c := by
  let u := distance (x,y) (-c,0)
  let v := distance (x,y) (c,0)
  change u+v=2*a at h
  have hu : u^2=(x+c)^2+y^2 := by
    have hh := distance_sq (x,y) (-c,0)
    change u^2=(x-(-c))^2+(y-0)^2 at hh
    convert hh using 1 <;> ring
  have hv : v^2=(x-c)^2+y^2 := by
    have hh := distance_sq (x,y) (c,0)
    change v^2=(x-c)^2+(y-0)^2 at hh
    convert hh using 1 <;> ring
  have hd : a*v=a^2-c*x := by
    nlinarith [congrArg (fun t : ℝ => t^2) h,
      congrArg (fun t : ℝ => t*v) h]
  have hp : (a*v)^2=(a^2-c*x)^2 := congrArg (fun t : ℝ => t^2) hd
  have hq : a^2*v^2=a^2*((x-c)^2+y^2) := by rw [hv]
  have hden : a^2-c^2 ≠ 0 := by nlinarith
  change x^2/a^2+y^2/(a^2-c^2)=1
  field_simp
  <;> nlinarith [hp,hq]

-- Focal equivalence statements, with nondegenerate parameters.
def EllipseEquivalence : Prop :=
  ∀ a c : ℝ, 0 ≤ c → c < a → ellipse a c = ellipseEquation a c

def HyperbolaEquivalence : Prop :=
  ∀ a c : ℝ, 0 < a → a < c → hyperbola a c = hyperbolaEquation a c

theorem ellipse_reverse (a c x y : ℝ) (ha : 0 < a) (hc : 0 ≤ c) (hac : c < a)
    (h : (x,y) ∈ ellipseEquation a c) : (x,y) ∈ ellipse a c := by
  change x^2/a^2+y^2/(a^2-c^2)=1 at h
  have hden : 0 < a^2-c^2 := by nlinarith
  have hx : x^2/a^2 ≤ 1 := by
    linarith [div_nonneg (sq_nonneg y) hden.le]
  have hx' : x^2 ≤ a^2 := by
    have hh := (div_le_iff₀ (show 0<a^2 by positivity)).mp hx
    linarith
  have hxlo : -a ≤ x := by
    by_contra hn
    have hh := mul_pos (show 0 < -x-a by linarith) (show 0 < -x+a by linarith)
    nlinarith
  have hxhi : x ≤ a := by
    by_contra hn
    have hh := mul_pos (show 0 < x-a by linarith) (show 0 < x+a by linarith)
    nlinarith
  have hcp : -a^2 ≤ c*x := by
    nlinarith [mul_nonneg hc (show 0≤x+a by linarith), mul_nonneg ha.le (sub_nonneg.mpr hac.le)]
  have hcm : c*x ≤ a^2 := by
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hxhi), mul_nonneg ha.le (sub_nonneg.mpr hac.le)]
  have hh : x^2*(a^2-c^2)+y^2*a^2=a^2*(a^2-c^2) := by
    field_simp [ne_of_gt hden,ne_of_gt ha] at h
    nlinarith
  have hv : (x-c)^2+y^2=((a^2-c*x)/a)^2 := by
    field_simp [ne_of_gt ha]
    nlinarith [hh]
  have hu : (x+c)^2+y^2=((a^2+c*x)/a)^2 := by
    field_simp [ne_of_gt ha]
    nlinarith [hh]
  change Real.sqrt ((x-(-c))^2+(y-0)^2)+Real.sqrt ((x-c)^2+(y-0)^2)=2*a
  rw [sub_neg_eq_add, sub_zero, hu,hv,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,
    abs_of_nonneg (div_nonneg (by linarith) ha.le),
    abs_of_nonneg (div_nonneg (by linarith) ha.le)]
  field_simp [ne_of_gt ha]
  <;> ring

theorem ellipse_equivalence : EllipseEquivalence := by
  intro a c hc hac
  have ha : 0<a := lt_of_le_of_lt hc hac
  ext p
  rcases p with ⟨x,y⟩
  exact ⟨ellipse_forward a c x y ha hc hac, ellipse_reverse a c x y ha hc hac⟩

def oscillation (k : ℕ) : Set Point :=
  graph {x | x ≠ 0} (fun x => x^k * Real.sin (1/x))

def jumpLeft : Set Point := graph univ (fun x => if x < 1 then x^2 else 2)
def jumpRight : Set Point := graph univ (fun x => if x ≤ 1 then x^2 else 2)
def rationalIndicator : Set Point :=
  graph univ (fun x => if ∃ q : ℚ, (q : ℝ) = x then 1 else 0)

namespace Exercises

-- 1. Intervals and inequalities
theorem ex1_i (x : ℝ) : |x-3| < 1 ↔ x ∈ Ioo (2:ℝ) 4 := by
  rw [abs_lt]
  change -1 < x-3 ∧ x-3 < 1 ↔ 2 < x ∧ x < 4
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem ex1_ii (x : ℝ) : |x-3| ≤ 1 ↔ x ∈ Icc (2:ℝ) 4 := by
  rw [abs_le]
  change -1 ≤ x-3 ∧ x-3 ≤ 1 ↔ 2 ≤ x ∧ x ≤ 4
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem ex1_iii (x a e : ℝ) : |x-a| < e ↔ x ∈ Ioo (a-e) (a+e) := by
  rw [abs_lt]
  change -e < x-a ∧ x-a < e ↔ a-e < x ∧ x < a+e
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem ex1_iv (x : ℝ) : |x^2-1| < 1/2 ↔ 1/2 < x^2 ∧ x^2 < 3/2 := by
  rw [abs_lt]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem ex1_v (x : ℝ) : 1/(1+x^2) ≥ 1/5 ↔ x^2 ≤ 4 := by
  rw [ge_iff_le, le_div_iff₀ (by positivity : 0 < 1+x^2)]
  constructor <;> intro h <;> linarith

theorem ex1_vi (x a : ℝ) : 1/(1+x^2) ≤ a ↔ 1 ≤ a*(1+x^2) :=
  div_le_iff₀ (by positivity)

theorem ex1_vii (x : ℝ) : x^2+1 ≥ 2 ↔ x ≤ -1 ∨ 1 ≤ x := by
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    nlinarith [mul_pos (show 0 < x+1 by linarith) (show 0 < 1-x by linarith)]
  · rintro (h|h) <;> nlinarith

theorem ex1_viii (x : ℝ) :
    (x+1)*(x-1)*(x-2)>0 ↔ (-1<x ∧ x<1) ∨ 2<x := by
  constructor
  · intro h
    rcases lt_trichotomy x (-1) with h₁|h₁|h₁
    · have hp := mul_pos_of_neg_of_neg (show x+1<0 by linarith) (show x-1<0 by linarith)
      have := mul_neg_of_pos_of_neg hp (show x-2<0 by linarith)
      linarith
    · subst x; norm_num at h
    · by_cases h₂ : x<1
      · exact Or.inl ⟨h₁,h₂⟩
      · right
        by_contra hn
        have hp := mul_nonneg (show 0≤x+1 by linarith) (show 0≤x-1 by linarith)
        have := mul_nonpos_of_nonneg_of_nonpos hp (show x-2≤0 by linarith)
        linarith
  · rintro (⟨h₁,h₂⟩|h)
    · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
    · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

-- 2. Parametrization of intervals
theorem ex2_closed (a b x : ℝ) (h : a < b) :
    x ∈ Icc a b ↔ ∃ t ∈ Icc (0:ℝ) 1, x = (1-t)*a+t*b := by
  constructor
  · intro hx
    have hd : 0 < b-a := sub_pos.mpr h
    refine ⟨(x-a)/(b-a), ⟨div_nonneg (sub_nonneg.mpr hx.1) hd.le, ?_⟩, ?_⟩
    · apply (div_le_iff₀ hd).2
      linarith [hx.2]
    · field_simp
      <;> ring
  · rintro ⟨t,ht,rfl⟩
    exact ⟨by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr h.le)],
      by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h.le)]⟩

theorem ex2_open (a b x : ℝ) (h : a < b) :
    x ∈ Ioo a b ↔ ∃ t ∈ Ioo (0:ℝ) 1, x = (1-t)*a+t*b := by
  constructor
  · intro hx
    have hd : 0 < b-a := sub_pos.mpr h
    refine ⟨(x-a)/(b-a), ⟨div_pos (sub_pos.mpr hx.1) hd, ?_⟩, ?_⟩
    · apply (div_lt_iff₀ hd).2
      linarith [hx.2]
    · field_simp
      <;> ring
  · rintro ⟨t,ht,rfl⟩
    exact ⟨by nlinarith [mul_pos ht.1 (sub_pos.mpr h)],
      by nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr h)]⟩

-- 3–5. Exact planar loci for sketching, preserving the reciprocal domain.
def ex3 (a b : ℝ) : Fin 10 → Set Point
  | 0 => {p | p.1 > p.2}
  | 1 => {p | p.1+a > p.2+b}
  | 2 => {p | p.2 < p.1^2}
  | 3 => {p | p.2 ≤ p.1^2}
  | 4 => {p | |p.1-p.2| < 1}
  | 5 => {p | |p.1+p.2| < 1}
  | 6 => {p | ∃ n : ℤ, p.1+p.2 = n}
  | 7 => {p | p.1+p.2 ≠ 0 ∧ ∃ n : ℤ, 1/(p.1+p.2) = n}
  | 8 => {p | (p.1-1)^2+(p.2-2)^2 < 1}
  | 9 => {p | p.1^2 < p.2 ∧ p.2 < p.1^4}

def ex4 : Fin 8 → Set Point
  | 0 => {p | |p.1|+|p.2|=1}
  | 1 => {p | |p.1|-|p.2|=1}
  | 2 => {p | |p.1-1|=|p.2-1|}
  | 3 => {p | |1-p.1|=|p.2-1|}
  | 4 => {p | p.1^2+p.2^2=0}
  | 5 => {p | p.1*p.2=0}
  | 6 => {p | p.1^2-2*p.1+p.2^2=4}
  | 7 => {p | p.1^2=p.2^2}

theorem ex4_circle (x y : ℝ) :
    x^2-2*x+y^2=4 ↔ (x-1)^2+y^2=5 := by
  constructor <;> intro h <;> nlinarith

theorem ex4_diagonals (x y : ℝ) : x^2=y^2 ↔ x=y ∨ x= -y := by
  constructor
  · intro h
    have h' : (x-y)*(x+y)=0 := by nlinarith
    rcases mul_eq_zero.mp h' with h'|h'
    · left; linarith
    · right; linarith
  · rintro (rfl|h)
    · rfl
    · rw [h]; ring

def ex5 (a b : ℝ) : Fin 4 → Set Point
  | 0 => {p | p.1=p.2^2}
  | 1 => {p | p.2^2/a^2-p.1^2/b^2=1}
  | 2 => {p | p.1=|p.2|}
  | 3 => {p | p.1=Real.sin p.2}

-- 6–8. Straight lines
def line (A B C : ℝ) : Set Point := {p | A*p.1+B*p.2+C=0}
def pointSlope (a b m x : ℝ) := m*(x-a)+b

theorem ex6_a (a b m : ℝ) : pointSlope a b m a = b := by simp [pointSlope]
theorem ex6_b (a b c d : ℝ) (h : a ≠ c) :
    pointSlope a b ((d-b)/(c-a)) c = d := by
  unfold pointSlope
  have hn : c-a ≠ 0 := sub_ne_zero.mpr h.symm
  field_simp [hn]
  <;> ring

theorem ex7_nonvertical (A B C x y : ℝ) (h : B ≠ 0) :
    (x,y) ∈ line A B C ↔ y = -(A*x+C)/B := by
  change A*x+B*y+C=0 ↔ _
  rw [eq_div_iff h]
  constructor <;> intro hh <;> linarith

theorem ex7_vertical (A C x y : ℝ) (h : A ≠ 0) :
    (x,y) ∈ line A 0 C ↔ x = -C/A := by
  change A*x+0*y+C=0 ↔ _
  rw [eq_div_iff h]
  constructor <;> intro hh <;> linarith

theorem ex8_a (m n : ℝ) (h : m*n = -1) :
    (1-1:ℝ)^2+(m-n)^2=(1+m^2)+(1+n^2) := by nlinarith

theorem ex8_b (A B C D : ℝ) :
    B*D+(-A)*(-C)=0 ↔ A*C+B*D=0 := by
  constructor <;> intro h <;> nlinarith

-- 9. Euclidean triangle inequality and the squared Cauchy identity.
theorem cauchyIdentity (x y u v : ℝ) :
    (x^2+y^2)*(u^2+v^2)-(x*u+y*v)^2=(x*v-y*u)^2 := by ring

theorem ex9_a (x y u v : ℝ) :
    Real.sqrt ((x+u)^2+(y+v)^2) ≤
      Real.sqrt (x^2+y^2)+Real.sqrt (u^2+v^2) := by
  let a := Real.sqrt (x^2+y^2)
  let b := Real.sqrt (u^2+v^2)
  let c := Real.sqrt ((x+u)^2+(y+v)^2)
  have ha : a^2=x^2+y^2 := Real.sq_sqrt (by positivity)
  have hb : b^2=u^2+v^2 := Real.sq_sqrt (by positivity)
  have hc : c^2=(x+u)^2+(y+v)^2 := Real.sq_sqrt (by positivity)
  have han : 0≤a := Real.sqrt_nonneg _
  have hbn : 0≤b := Real.sqrt_nonneg _
  have hcn : 0≤c := Real.sqrt_nonneg _
  have hp : (a*b)^2=(x^2+y^2)*(u^2+v^2) := by rw [mul_pow,ha,hb]
  have hdot : x*u+y*v ≤ a*b := by
    by_contra hn
    have hpos : 0≤a*b := mul_nonneg han hbn
    have hh := mul_pos (show 0 < x*u+y*v-a*b by linarith) (show 0 < x*u+y*v+a*b by linarith)
    nlinarith [cauchyIdentity x y u v, sq_nonneg (x*v-y*u)]
  change c ≤ a+b
  by_contra hn
  have hh := mul_pos (show 0<c-(a+b) by linarith) (show 0<c+(a+b) by linarith)
  nlinarith

theorem ex9_b (p q r : Point) : distance p r ≤ distance p q+distance q r := by
  have h := ex9_a (p.1-q.1) (p.2-q.2) (q.1-r.1) (q.2-r.2)
  unfold distance distSq
  have h₁ : (p.1-q.1)+(q.1-r.1)=p.1-r.1 := by ring
  have h₂ : (p.2-q.2)+(q.2-r.2)=p.2-r.2 := by ring
  rw [h₁,h₂] at h
  exact h

-- 10–14. Function graphs and symmetry.
def ex10 : Fin 4 → Set Point
  | 0 => graph {x | x≠0} (fun x => x+1/x)
  | 1 => graph {x | x≠0} (fun x => x-1/x)
  | 2 => graph {x | x≠0} (fun x => x^2+1/x^2)
  | 3 => graph {x | x≠0} (fun x => x^2-1/x^2)

theorem ex11_even (f : ℝ → ℝ) (h : ∀ x, f (-x)=f x) (x y : ℝ) :
    (x,y) ∈ graph univ f ↔ (-x,y) ∈ graph univ f := by simp [graph,h]

theorem ex11_odd (f : ℝ → ℝ) (h : ∀ x, f (-x)= -f x) (x y : ℝ) :
    (x,y) ∈ graph univ f ↔ (-x,-y) ∈ graph univ f := by simp [graph,h]

theorem ex11_periodic (f : ℝ → ℝ) (a : ℝ) (h : ∀ x, f (x+a)=f x) (x y : ℝ) :
    (x,y) ∈ graph univ f ↔ (x+a,y) ∈ graph univ f := by simp [graph,h]

theorem ex11_nonnegative (f : ℝ → ℝ) (h : ∀ x, 0 ≤ f x)
    (p : Point) (hp : p ∈ graph univ f) : 0 ≤ p.2 := by
  rw [hp.2]
  exact h p.1

def rootGraph (n : ℕ) : Set Point :=
  {p | p.2^n=p.1 ∧ (Even n → 0≤p.2)}

def ex13 : Fin 4 → Set Point
  | 0 => graph univ abs
  | 1 => graph univ (fun x => x^2)
  | 2 => graph univ (fun x => |Real.sin x|)
  | 3 => graph univ (fun x => Real.sin x ^ 2)

def ex14 (f : ℝ → ℝ) (c : ℝ) : Fin 10 → Set Point
  | 0 => graph univ (fun x => f x+c)
  | 1 => graph univ (fun x => f (x+c))
  | 2 => graph univ (fun x => c*f x)
  | 3 => graph univ (fun x => f (c*x))
  | 4 => graph {x | x≠0} (fun x => f (1/x))
  | 5 => graph univ (fun x => f |x|)
  | 6 => graph univ (fun x => |f x|)
  | 7 => graph univ (fun x => max (f x) 0)
  | 8 => graph univ (fun x => min (f x) 0)
  | 9 => graph univ (fun x => max (f x) 1)

-- 15–16. Completing squares; degenerate conics are not excluded silently.
theorem ex15 (a b c x : ℝ) (ha : a≠0) :
    a*x^2+b*x+c=a*(x+b/(2*a))^2+c-b^2/(4*a) := by
  field_simp
  <;> ring

theorem ex16 (A B C D E x y : ℝ) (ha : A≠0) (hc : C≠0) :
    A*x^2+B*x+C*y^2+D*y+E =
      A*(x+B/(2*A))^2+C*(y+D/(2*C))^2+E-B^2/(4*A)-D^2/(4*C) := by
  field_simp
  <;> ring

theorem ex16_degenerate (A B D E x y : ℝ) (hD : D ≠ 0) :
    A*x^2+B*x+D*y+E=0 ↔ y=-(A*x^2+B*x+E)/D := by
  rw [eq_div_iff hD]
  constructor <;> intro h <;> linarith

-- A point and a directrix at the same height give a vertical line,
-- not a nondegenerate parabola.
theorem directrix_degenerate (a b x y : ℝ) :
    (x-a)^2+(y-b)^2=(y-b)^2 ↔ x=a := by
  constructor <;> intro h <;> nlinarith

-- 17–20. Floor, nearest integer and decimal digit functions.
def frac (x : ℝ) : ℝ := x-(⌊x⌋ : ℝ)
def nearestIntegerDistance (x : ℝ) := min (frac x) (1-frac x)

def ex17 : Fin 6 → Set Point
  | 0 => graph univ (fun x => (⌊x⌋ : ℝ))
  | 1 => graph univ frac
  | 2 => graph univ (fun x => Real.sqrt (frac x))
  | 3 => graph univ (fun x => (⌊x⌋ : ℝ)+Real.sqrt (frac x))
  | 4 => graph {x | x≠0} (fun x => (⌊1/x⌋ : ℝ))
  | 5 => graph {x | x≠0 ∧ (⌊1/x⌋ : ℤ)≠0} (fun x => 1/(⌊1/x⌋ : ℝ))

def ex18 : Fin 5 → ℝ → ℝ
  | 0 => nearestIntegerDistance
  | 1 => fun x => nearestIntegerDistance (2*x)
  | 2 => fun x => nearestIntegerDistance x+nearestIntegerDistance (2*x)/2
  | 3 => fun x => nearestIntegerDistance (4*x)
  | 4 => fun x => nearestIntegerDistance x+nearestIntegerDistance (2*x)/2+nearestIntegerDistance (4*x)/4

-- Ceiling minus one selects the recurring-nine convention at terminating decimals.
def decimalDigit (x : ℝ) (n : ℕ) : ℤ :=
  (⌈|x| * 10^(n+1)⌉-1) % 10

def sevenPositions (x : ℝ) : Set ℕ := {n | decimalDigit x n = 7}
def countSevens (x : ℝ) : ℕ := (sevenPositions x).ncard
def infiniteSevens (x : ℝ) : ℝ := if (sevenPositions x).Infinite then 1 else 0
def firstDigitPosition (x : ℝ) (d : ℤ) : ℕ :=
  if h : ∃ n, decimalDigit x n=d then Nat.find h+1 else 0
def truncateAfterSeven (x : ℝ) : ℝ :=
  if h : ∃ n, decimalDigit x n=7 then
    ((⌈|x| * 10^(Nat.find h+1)⌉-1 : ℤ) : ℝ)/10^(Nat.find h+1) * (if x<0 then -1 else 1)
  else x

def thomaeGraph : Set Point :=
  graph univ (fun x => if h : ∃ q : ℚ, (q : ℝ)=x then
    1/((Classical.choose h).den : ℝ) else 0)

-- 21. Focus-directrix parabola. The focus must not lie on the directrix.
theorem ex21_a (x : ℝ) :
    distSq (x,x^2) (0,1/4)=(x^2+1/4)^2 := by unfold distSq; ring

theorem ex21_b (a b g x y : ℝ) (h : b≠g) :
    (x-a)^2+(y-b)^2=(y-g)^2 ↔
      y=((x-a)^2+b^2-g^2)/(2*(b-g)) := by
  rw [eq_div_iff (by intro he; apply h; linarith : 2*(b-g)≠0)]
  constructor <;> intro hh <;> nlinarith

-- 22. Squared distance to a line and its attained minimum.
theorem ex22_a (c d m x : ℝ) :
    distSq (c,d) (x,m*x)=x^2*(m^2+1)+x*(-2*m*d-2*c)+d^2+c^2 := by
  unfold distSq; ring

theorem ex22_complete (c d m b x : ℝ) :
    distSq (c,d) (x,m*x+b) =
      (m^2+1)*(x-(c+m*(d-b))/(m^2+1))^2+(c*m+b-d)^2/(m^2+1) := by
  unfold distSq
  field_simp
  <;> ring

theorem ex22_min (c d m b : ℝ) :
    ∃ x, ∀ y : ℝ, distSq (c,d) (x,m*x+b) ≤ distSq (c,d) (y,m*y+b) := by
  refine ⟨(c+m*(d-b))/(m^2+1), ?_⟩
  intro y
  simp only [ex22_complete, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
  have hh : 0≤(m^2+1)*(y-(c+m*(d-b))/(m^2+1))^2 := by positivity
  linarith

-- 23. Rotation by minus forty-five degrees.
def rotate45 (x y : ℝ) : Point := ((x+y)/Real.sqrt 2,(-x+y)/Real.sqrt 2)

theorem ex23 (x y : ℝ) :
    (rotate45 x y).1^2/2-(rotate45 x y).2^2/2=1 ↔ x*y=1 := by
  have hs : Real.sqrt 2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := by positivity
  unfold rotate45
  dsimp
  rw [div_pow, div_pow,hs]
  constructor <;> intro h <;> nlinarith

end Exercises

namespace Vectors

def add (v w : Point) : Point := (v.1+w.1,v.2+w.2)
def scale (a : ℝ) (v : Point) : Point := (a*v.1,a*v.2)
def dot (v w : Point) : ℝ := v.1*w.1+v.2*w.2
def det (v w : Point) : ℝ := v.1*w.2-v.2*w.1
def length (v : Point) : ℝ := Real.sqrt (dot v v)
def rotate (t : ℝ) (v : Point) : Point :=
  (v.1*Real.cos t-v.2*Real.sin t,v.1*Real.sin t+v.2*Real.cos t)

theorem add_comm (v w : Point) : add v w=add w v := by
  apply Prod.ext <;> simp [add, _root_.add_comm]
theorem add_assoc (u v w : Point) : add (add u v) w=add u (add v w) := by
  apply Prod.ext <;> simp [add, _root_.add_assoc]
theorem scale_assoc (a b : ℝ) (v : Point) : scale a (scale b v)=scale (a*b) v := by
  apply Prod.ext <;> simp [scale,mul_assoc]
theorem scale_one (v : Point) : scale 1 v=v := by
  apply Prod.ext <;> simp [scale]
theorem scale_zero (v : Point) : scale 0 v=(0,0) := by
  apply Prod.ext <;> simp [scale]
theorem add_inverse (v : Point) : add v (scale (-1) v)=(0,0) := by
  apply Prod.ext <;> simp [add,scale]

-- Appendix 1, problem 1.
theorem rotate_e1 (t : ℝ) : rotate t (1,0)=(Real.cos t,Real.sin t) := by simp [rotate]
theorem rotate_e2 (t : ℝ) : rotate t (0,1)=(-Real.sin t,Real.cos t) := by simp [rotate]
theorem rotate_add (t : ℝ) (v w : Point) :
    rotate t (add v w)=add (rotate t v) (rotate t w) := by
  apply Prod.ext <;> simp [rotate,add] <;> ring
theorem rotate_scale (t a : ℝ) (v : Point) :
    rotate t (scale a v)=scale a (rotate t v) := by
  apply Prod.ext <;> simp [rotate,scale] <;> ring

-- Appendix 1, problem 2.
theorem dot_perp (v : Point) : dot v (-v.2,v.1)=0 := by unfold dot; dsimp; ring
theorem dot_comm (v w : Point) : dot v w=dot w v := by unfold dot; ring
theorem dot_add (u v w : Point) : dot u (add v w)=dot u v+dot u w := by
  unfold dot add; dsimp; ring
theorem dot_scale (a : ℝ) (u v : Point) : dot (scale a u) v=a*dot u v := by
  unfold dot scale; dsimp; ring
theorem dot_self_nonneg (v : Point) : 0≤dot v v := by
  unfold dot
  nlinarith [sq_nonneg v.1,sq_nonneg v.2]
theorem dot_self_zero (v : Point) : dot v v=0 ↔ v=(0,0) := by
  constructor
  · intro h
    unfold dot at h
    apply Prod.ext <;> dsimp <;> nlinarith [sq_nonneg v.1,sq_nonneg v.2]
  · rintro rfl
    norm_num [dot]
theorem length_sq (v : Point) : length v^2=dot v v :=
  Real.sq_sqrt (dot_self_nonneg v)
theorem length_triangle (v w : Point) : length (add v w)≤length v+length w := by
  simpa [length,dot,add,pow_two] using Exercises.ex9_a v.1 v.2 w.1 w.2
theorem polarization (v w : Point) :
    dot v w=(length (add v w)^2-length (add v (scale (-1) w))^2)/4 := by
  rw [length_sq,length_sq]
  unfold dot add scale
  dsimp
  ring

-- Appendix 1, problems 3–7.
theorem rotate_dot (t : ℝ) (v w : Point) :
    dot (rotate t v) (rotate t w)=dot v w := by
  unfold dot rotate
  dsimp
  have h := Real.sin_sq_add_cos_sq t
  linear_combination (v.1*w.1+v.2*w.2)*h

theorem det_swap (v w : Point) : det w v= -det v w := by unfold det; ring
theorem det_add_right (u v w : Point) : det u (add v w)=det u v+det u w := by
  unfold det add; dsimp; ring
theorem det_add_left (u v w : Point) : det (add u v) w=det u w+det v w := by
  unfold det add; dsimp; ring
theorem det_scale_left (a : ℝ) (v w : Point) : det (scale a v) w=a*det v w := by
  unfold det scale; dsimp; ring
theorem det_scale_right (a : ℝ) (v w : Point) : det v (scale a w)=a*det v w := by
  unfold det scale; dsimp; ring
theorem rotate_det (t : ℝ) (v w : Point) :
    det (rotate t v) (rotate t w)=det v w := by
  unfold det rotate
  dsimp
  have h := Real.sin_sq_add_cos_sq t
  linear_combination (v.1*w.2-v.2*w.1)*h

theorem dot_angle (r s t : ℝ) :
    dot (r,0) (s*Real.cos t,s*Real.sin t)=r*s*Real.cos t := by
  unfold dot; dsimp; ring
theorem det_angle (r s t : ℝ) :
    det (r,0) (s*Real.cos t,s*Real.sin t)=r*s*Real.sin t := by
  unfold det; dsimp; ring

def parallelogramArea (v w : Point) := |det v w|
theorem axis_area (r x y : ℝ) (hr : 0≤r) :
    parallelogramArea (r,0) (x,y)=r*|y| := by
  simp [parallelogramArea,det,abs_mul,abs_of_nonneg hr]

end Vectors

namespace ConicSections
-- Appendix 2: algebraic intersection in the original Cartesian frame.
def cone (C x y z : ℝ) : Prop := z^2=C^2*(x^2+y^2)
def cylinder (C x y _z : ℝ) : Prop := x^2+y^2=C^2
def plane (M B x _y z : ℝ) : Prop := z=M*x+B

theorem cone_plane (C M B x y : ℝ) :
    cone C x y (M*x+B) ↔
      C^2*y^2+(C^2-M^2)*x^2-2*M*B*x-B^2=0 := by
  unfold cone
  constructor <;> intro h <;> nlinarith

theorem cone_plane_change (C M B α β x y : ℝ) :
    cone C (α*x+β) y (M*(α*x+β)+B) ↔
      C^2*y^2+(C^2-M^2)*(α*x+β)^2-
        2*M*B*(α*x+β)-B^2=0 :=
  cone_plane C M B (α*x+β) y

theorem cylinder_plane (C α β x y z : ℝ) :
    cylinder C (α*x+β) y z ↔ (α*x+β)^2+y^2=C^2 := Iff.rfl

-- The focus construction requires tangency hypotheses; this is its
-- algebraic distance-sum step, not a proof of the geometric tangency.
theorem cylinder_focus_sum (d₁ d₂ z z₁ z₂ : ℝ)
    (h₁ : d₁=z-z₁) (h₂ : d₂=z₂-z) : d₁+d₂=z₂-z₁ := by linarith

end ConicSections

namespace Polar

-- Appendix 3. Signed radial coordinates; angles measured in radians.
def cartesian (r t : ℝ) : Point := (r*Real.cos t,r*Real.sin t)
def polarGraph (D : Set ℝ) (f : ℝ → ℝ) : Set Point :=
  {p | ∃ t ∈ D, p=cartesian (f t) t}
theorem radius_sq (r t : ℝ) :
    (cartesian r t).1^2+(cartesian r t).2^2=r^2 := by
  unfold cartesian
  dsimp
  linear_combination r^2*Real.sin_sq_add_cos_sq t

theorem cosine_circle (t : ℝ) :
    (cartesian (Real.cos t) t).1^2+(cartesian (Real.cos t) t).2^2 =
      (cartesian (Real.cos t) t).1 := by
  rw [radius_sq]
  unfold cartesian
  dsimp
  ring

-- Focus-based ellipse and its polar equation.
theorem ellipse_polar (a e r t : ℝ) (ha : a≠0)
    (h : (2*a-r)^2=(r*Real.cos t+2*e*a)^2+(r*Real.sin t)^2) :
    r*(1+e*Real.cos t)=(1-e^2)*a := by
  have hh := radius_sq r t
  change (r*Real.cos t)^2+(r*Real.sin t)^2=r^2 at hh
  have h' : 4*a*(r*(1+e*Real.cos t)-(1-e^2)*a)=0 := by
    linear_combination -h-hh
  rcases mul_eq_zero.mp h' with h'|h'
  · exact False.elim (ha (by linarith))
  · linarith

-- 1. Polar distance formula.
theorem ex1 (r s t u : ℝ) :
    distSq (cartesian r t) (cartesian s u)=r^2+s^2-2*r*s*Real.cos (t-u) := by
  unfold distSq cartesian
  dsimp
  rw [Real.cos_sub]
  linear_combination r^2*Real.sin_sq_add_cos_sq t+s^2*Real.sin_sq_add_cos_sq u

-- 2. Graph symmetries expressed as coordinate identities.
theorem reflect_angle (r t : ℝ) :
    cartesian r (-t)=((cartesian r t).1,-(cartesian r t).2) := by
  apply Prod.ext <;> simp [cartesian,Real.cos_neg,Real.sin_neg]

-- 3. Six polar curves.
def ex3 (a : ℝ) : Fin 6 → Set Point
  | 0 => polarGraph univ (fun t => a*Real.sin t)
  | 1 => polarGraph {t | Real.cos t≠0} (fun t => a/Real.cos t)
  | 2 => polarGraph univ (fun t => Real.cos (2*t))
  | 3 => polarGraph univ (fun t => Real.cos (3*t))
  | 4 => polarGraph univ (fun t => |Real.cos (2*t)|)
  | 5 => polarGraph univ (fun t => |Real.cos (3*t)|)

-- 4. Cartesian equations for sine circle, secant line, and rose.
theorem sine_circle (a t : ℝ) :
    (cartesian (a*Real.sin t) t).1^2+(cartesian (a*Real.sin t) t).2^2 =
      a*(cartesian (a*Real.sin t) t).2 := by
  rw [radius_sq]
  unfold cartesian; dsimp; ring
theorem secant_line (a t : ℝ) (h : Real.cos t≠0) :
    (cartesian (a/Real.cos t) t).1=a := by
  unfold cartesian; dsimp; field_simp
theorem rose_equation (t : ℝ) :
    let p := cartesian (Real.cos (2*t)) t
    (p.1^2+p.2^2)^3=(p.1^2-p.2^2)^2 := by
  dsimp
  rw [radius_sq]
  unfold cartesian
  dsimp
  have he : Real.cos t^2-Real.sin t^2=Real.cos (2*t) := by
    rw [Real.cos_two_mul']
  calc
    (Real.cos (2*t)^2)^3 = (Real.cos (2*t)^2*(Real.cos t^2-Real.sin t^2))^2 := by rw [he]; ring
    _ = _ := by ring

-- 5–7. Unified conic equation. Signed radius is handled by the
-- squared identity; a zero denominator is excluded for the polar function.
def conicGraph (l e : ℝ) :=
  polarGraph {t | 1+e*Real.cos t≠0} (fun t => l/(1+e*Real.cos t))

theorem ex6 (a r t : ℝ) :
    r=a-r*Real.cos t ↔ a=r*(1+Real.cos t) := by
  constructor <;> intro h <;> nlinarith

theorem ex7 (l e r t : ℝ) (h : r*(1+e*Real.cos t)=l) :
    (1-e^2)*(cartesian r t).1^2+(cartesian r t).2^2 =
      l^2-2*l*e*(cartesian r t).1 := by
  have hh := radius_sq r t
  unfold cartesian at *
  dsimp at *
  have he : l=r+e*(r*Real.cos t) := by nlinarith
  rw [he]
  ring_nf at hh ⊢
  linarith

-- 8. Cardioid and its implicit polynomial.
def cardioid := polarGraph univ (fun t => 1-Real.sin t)
theorem cardioid_cartesian (t : ℝ) :
    let p := cartesian (1-Real.sin t) t
    (p.1^2+p.2^2+p.2)^2=p.1^2+p.2^2 := by
  dsimp
  have h := radius_sq (1-Real.sin t) t
  unfold cartesian at *
  dsimp at *
  rw [h]
  ring

-- 9. Limaçons.
def ex9 : Fin 3 → Set Point
  | 0 => polarGraph univ (fun t => 1-Real.sin t/2)
  | 1 => polarGraph univ (fun t => 1-2*Real.sin t)
  | 2 => polarGraph univ (fun t => 2+Real.cos t)

-- 10. Lemniscate: Cartesian polynomial and product of focal distances.
def lemniscate (a : ℝ) : Set Point :=
  {p | (p.1^2+p.2^2)^2=2*a^2*(p.1^2-p.2^2)}
theorem focal_product_identity (a x y : ℝ) :
    distSq (x,y) (a,0)*distSq (x,y) (-a,0) =
      (x^2+y^2)^2-2*a^2*(x^2-y^2)+a^4 := by
  unfold distSq; dsimp; ring

theorem lemniscate_foci (a x y : ℝ) :
    (x,y) ∈ lemniscate a ↔
      distSq (x,y) (a,0)*distSq (x,y) (-a,0)=a^4 := by
  rw [focal_product_identity]
  change (x^2+y^2)^2=2*a^2*(x^2-y^2) ↔ (x^2+y^2)^2-2*a^2*(x^2-y^2)+a^4=a^4
  constructor <;> intro h <;> linarith

end Polar
end
end Spivak.Calculus.Chapter04

#print axioms Spivak.Calculus.Chapter04.ellipse_equivalence
#print axioms Spivak.Calculus.Chapter04.Exercises.ex9_b
#print axioms Spivak.Calculus.Chapter04.Vectors.rotate_det
#print axioms Spivak.Calculus.Chapter04.Polar.ex1
#print axioms Spivak.Calculus.Chapter04.Polar.lemniscate_foci
