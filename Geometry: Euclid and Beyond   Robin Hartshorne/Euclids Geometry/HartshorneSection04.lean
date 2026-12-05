import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

/-! # Hartshorne §4 — Construction of the Regular Pentagon

Analytic verification of the equally spaced unit-circle vertices, the
golden-section equation, and the normalized configuration of Exercise 4.7.
-/
namespace Hartshorne.Euclid.Section04

noncomputable def vertex (k : ℕ) : ℝ × ℝ :=
  (Real.cos (k*(2*Real.pi/5)), Real.sin (k*(2*Real.pi/5)))

theorem vertex_on_circle (k : ℕ) : (vertex k).1^2+(vertex k).2^2 = 1 := by
  exact (add_comm _ _).trans (Real.sin_sq_add_cos_sq _)

theorem closing_vertex : vertex 5 = vertex 0 := by
  have he : (5:ℝ)*(2*Real.pi/5) = 2*Real.pi := by ring
  simp [vertex, he]

/-- For adjacent vertices the squared chord length is independent of the index.
Together with closing_vertex this includes the fifth side. -/
theorem equal_chords (k : ℕ) :
    ((vertex (k+1)).1-(vertex k).1)^2+((vertex (k+1)).2-(vertex k).2)^2 =
      2-2*Real.cos (2*Real.pi/5) := by
  let a : ℝ := k*(2*Real.pi/5)
  let s : ℝ := 2*Real.pi/5
  have ha : ((k+1:ℕ):ℝ)*(2*Real.pi/5) = a+s := by push_cast; dsimp [a,s]; ring
  simp only [vertex, ha]
  change (Real.cos (a+s)-Real.cos a)^2+(Real.sin (a+s)-Real.sin a)^2 =
    2-2*Real.cos s
  have hc := Real.cos_sub (a+s) a
  rw [show a+s-a = s by ring] at hc
  nlinarith only [hc, Real.sin_sq_add_cos_sq (a+s), Real.sin_sq_add_cos_sq a]

/-- The five vertex indices give distinct points. -/
theorem distinct_vertices : Function.Injective (fun i : Fin 5 => vertex i.val) := by
  intro i j hij
  let s : ℝ := 2*Real.pi/5
  let a : ℝ := (i.val:ℝ)*s
  let b : ℝ := (j.val:ℝ)*s
  have hs : 0 < s := by dsimp [s]; positivity
  have hc : Real.cos a = Real.cos b := congrArg Prod.fst hij
  have hn : Real.sin a = Real.sin b := congrArg Prod.snd hij
  have hcos : Real.cos (a-b) = 1 := by
    rw [Real.cos_sub, ← hc, ← hn]
    nlinarith only [Real.sin_sq_add_cos_sq a]
  have hi : (i.val:ℝ) < 5 := by exact_mod_cast i.isLt
  have hj : (j.val:ℝ) < 5 := by exact_mod_cast j.isLt
  have ha : 0 ≤ a ∧ a < 2*Real.pi := by
    constructor
    · exact mul_nonneg (Nat.cast_nonneg _) hs.le
    · calc
        a < 5*s := mul_lt_mul_of_pos_right hi hs
        _ = _ := by dsimp [s]; ring
  have hb : 0 ≤ b ∧ b < 2*Real.pi := by
    constructor
    · exact mul_nonneg (Nat.cast_nonneg _) hs.le
    · calc
        b < 5*s := mul_lt_mul_of_pos_right hj hs
        _ = _ := by dsimp [s]; ring
  have he : a-b = 0 := (Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [ha.1,hb.2]) (by linarith [ha.2,hb.1])).mp hcos
  apply Fin.ext
  have hc' : (i.val:ℝ) = (j.val:ℝ) := mul_right_cancel₀ hs.ne' (sub_eq_zero.mp he)
  exact_mod_cast hc'

/-- The smaller positive segment in the golden section of a unit interval. -/
theorem golden_section :
    let g := (Real.sqrt 5-1)/2
    0 < g ∧ g < 1 ∧ g^2 = 1-g := by
  dsimp only
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg 5
  have hl : 1 < Real.sqrt 5 := by nlinarith
  have hu : Real.sqrt 5 < 3 := by nlinarith
  exact ⟨by linarith, by linarith, by nlinarith only [h]⟩

/-- Exercise 4.7. In the normalization with base endpoints (-1,0) and (1,0),
DE has length 1; EF and DF are the two indicated golden-section lengths.
The third equality verifies that F lies on the circumcircle. -/
theorem exercise07_normalized :
    let s := Real.sqrt 3
    let f := Real.sqrt 5 / 2
    (1:ℝ)^2 = (f+1/2)*(f-1/2) ∧
    (f-1/2) > 0 ∧ f^2+(s/2-s/3)^2 = 4/3 := by
  dsimp only
  have h₃ := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h₅ := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg 5
  exact ⟨by nlinarith only [h₅], by nlinarith, by nlinarith only [h₃,h₅]⟩

end Hartshorne.Euclid.Section04
