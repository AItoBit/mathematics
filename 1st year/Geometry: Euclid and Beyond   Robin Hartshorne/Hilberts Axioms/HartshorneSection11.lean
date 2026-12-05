import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.FieldSimp

/-! # Hartshorne §11 — Intersection of Lines and Circles
Exact Cartesian intersection formulas and convexity of open disks.
-/
namespace Hartshorne.Hilbert.Section11

/-- Proposition 11.6 in normalized coordinates. A horizontal line at
height h strictly inside the radius meets the circle in two distinct points. -/
theorem line_circle_two (r h : ℝ) (hi : h^2 < r^2) :
    ∃ x y : ℝ, x < y ∧ x^2+h^2 = r^2 ∧ y^2+h^2 = r^2 := by
  have hp : 0 < r^2-h^2 := sub_pos.mpr hi
  let s := Real.sqrt (r^2-h^2)
  have hs : 0 < s := Real.sqrt_pos.2 hp
  have he : s^2 = r^2-h^2 := Real.sq_sqrt hp.le
  exact ⟨-s,s,by linarith,by nlinarith only [he],by linarith⟩

/-- Subtracting the two circle equations gives the radical axis when the
centers are (0,0) and (d,0). -/
theorem radical_axis (r s d x y : ℝ) (hd : d ≠ 0)
    (h₁ : x^2+y^2 = r^2) (h₂ : (x-d)^2+y^2 = s^2) :
    x = (r^2+d^2-s^2)/(2*d) := by
  apply (eq_div_iff (mul_ne_zero (by norm_num) hd)).2
  nlinarith only [h₁,h₂]

/-- For the abscissa on the radical axis, positive height squared gives
two distinct circle intersections. -/
theorem circle_circle_two (r s d x : ℝ) (haxis : 2*d*x = r^2+d^2-s^2)
    (hi : x^2 < r^2) :
    ∃ y : ℝ, 0 < y ∧ x^2+y^2 = r^2 ∧ (x-d)^2+y^2 = s^2 ∧
      x^2+(-y)^2 = r^2 ∧ (x-d)^2+(-y)^2 = s^2 := by
  let y := Real.sqrt (r^2-x^2)
  have he : y^2 = r^2-x^2 := Real.sq_sqrt (sub_pos.mpr hi).le
  exact ⟨y,Real.sqrt_pos.2 (sub_pos.mpr hi),by linarith,
    by nlinarith only [haxis,he],by nlinarith only [he],by nlinarith only [haxis,he]⟩

/-- Between the internal and external tangency thresholds the two circles
intersect. The squared inequalities avoid introducing absolute-value cases. -/
theorem circle_circle_strict (r s d : ℝ) (hd : 0 < d)
    (hlo : (r-d)^2 < s^2) (hhi : s^2 < (r+d)^2) :
    ∃ x y : ℝ, 0 < y ∧ x^2+y^2 = r^2 ∧ (x-d)^2+y^2 = s^2 ∧
      x^2+(-y)^2 = r^2 ∧ (x-d)^2+(-y)^2 = s^2 := by
  let x := (r^2+d^2-s^2)/(2*d)
  have hd' : 0 < 2*d := by linarith
  have he : x*(2*d) = r^2+d^2-s^2 := div_mul_cancel₀ _ hd'.ne'
  have hl : -r < x := by
    apply (lt_div_iff₀ hd').2
    nlinarith only [hhi]
  have hr : x < r := by
    apply (div_lt_iff₀ hd').2
    nlinarith only [hlo]
  have hp := mul_pos (sub_pos.mpr hr) (show 0 < r+x by linarith)
  have hsq : x^2 < r^2 := by nlinarith only [hp]
  obtain ⟨y,hy,h₁,h₂,h₃,h₄⟩ :=
    circle_circle_two r s d x (by linarith only [he]) hsq
  exact ⟨x,y,hy,h₁,h₂,h₃,h₄⟩

/-- Exercise 11.1(a). The open disk is convex. -/
theorem disk_convex (x y u v t r : ℝ) (ht : 0 ≤ t) (h' : t ≤ 1)
    (ha : x^2+y^2 < r^2) (hb : u^2+v^2 < r^2) :
    (t*x+(1-t)*u)^2+(t*y+(1-t)*v)^2 < r^2 := by
  have he : (t*x+(1-t)*u)^2+(t*y+(1-t)*v)^2 =
      t*(x^2+y^2)+(1-t)*(u^2+v^2)-t*(1-t)*((x-u)^2+(y-v)^2) := by ring
  rw [he]
  have hp := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr h'))
    (add_nonneg (sq_nonneg (x-u)) (sq_nonneg (y-v)))
  rcases eq_or_lt_of_le ht with hzero | hpos
  · simp [← hzero,hb]
  · have h₁ := mul_lt_mul_of_pos_left ha hpos
    have h₂ := mul_le_mul_of_nonneg_left hb.le (sub_nonneg.mpr h')
    linarith

end Hartshorne.Hilbert.Section11
