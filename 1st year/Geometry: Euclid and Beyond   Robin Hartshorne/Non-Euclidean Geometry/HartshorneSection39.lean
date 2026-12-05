import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

/-! # Hartshorne §39 — The Poincaré model

Positive height under real Möbius transformations of positive determinant.
-/

namespace Hartshorne.Section39

noncomputable def heightAfterMobius (a b c d x y : ℝ) : ℝ :=
  (a * d - b * c) * y / ((c * x + d) ^ 2 + (c * y) ^ 2)

theorem heightAfterMobius_pos (a b c d x y : ℝ)
    (hy : 0 < y) (hdet : 0 < a * d - b * c) :
    0 < heightAfterMobius a b c d x y := by
  unfold heightAfterMobius
  apply div_pos (mul_pos hdet hy)
  by_cases hc : c = 0
  · have hd : d ≠ 0 := by
      intro hd
      simp [hc, hd] at hdet
    simpa [hc] using (sq_pos_of_ne_zero hd)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero hc hy.ne'))

theorem mobius_im (a b c d x y : ℝ) :
    (((⟨a * x + b, a * y⟩ : ℂ) / ⟨c * x + d, c * y⟩).im) =
      heightAfterMobius a b c d x y := by
  rw [Complex.div_im, ← sub_div, Complex.normSq_apply]
  unfold heightAfterMobius
  dsimp only
  congr 1 <;> ring

end Hartshorne.Section39
