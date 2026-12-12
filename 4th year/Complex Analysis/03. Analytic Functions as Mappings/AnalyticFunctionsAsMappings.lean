import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Ahlfors, Complex Analysis, Chapter 3 -/

open Set

namespace Ahlfors.Chapter03

/-- Section 1.3, Exercise 3. -/
theorem connected_closure {X : Type*} [TopologicalSpace X] {S : Set X}
    (h : IsConnected S) : IsConnected (closure S) :=
  h.closure

/-- Section 1.5, Exercise 3, with the codomain taken to be the image. -/
noncomputable def compact_embedding_homeomorph {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hc : Continuous f) (hi : Function.Injective f) :
    X ≃ₜ range f :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective f hi) (hc.subtype_mk _)

/-- The nonvanishing-derivative criterion for conformality. -/
theorem analytic_conformal {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hd : deriv f z ≠ 0) : ConformalAt f z :=
  hf.differentiableAt.conformalAt hd

/-- The finite-coordinate formula for Definition 12. -/
noncomputable def crossRatio (x y z w : ℂ) : ℂ :=
  ((x - z) * (y - w)) / ((x - w) * (y - z))

noncomputable def mobius (a b c d z : ℂ) : ℂ :=
  (a * z + b) / (c * z + d)

theorem mobius_sub {a b c d x y : ℂ}
    (hx : c * x + d ≠ 0) (hy : c * y + d ≠ 0) :
    mobius a b c d x - mobius a b c d y =
      (a * d - b * c) * (x - y) / ((c * x + d) * (c * y + d)) := by
  unfold mobius
  field_simp
  ring

/-- Theorem 12 when all four points and their images are finite. -/
theorem crossRatio_mobius {a b c d x y z w : ℂ}
    (hdet : a * d - b * c ≠ 0)
    (hx : c * x + d ≠ 0) (hy : c * y + d ≠ 0)
    (hz : c * z + d ≠ 0) (hw : c * w + d ≠ 0)
    (hxw : x ≠ w) (hyz : y ≠ z) :
    crossRatio (mobius a b c d x) (mobius a b c d y)
        (mobius a b c d z) (mobius a b c d w) = crossRatio x y z w := by
  unfold crossRatio
  rw [mobius_sub hx hz, mobius_sub hy hw, mobius_sub hx hw, mobius_sub hy hz]
  field_simp [hdet, hx, hy, hz, hw, sub_ne_zero.mpr hxw, sub_ne_zero.mpr hyz]
  all_goals ring

/-- Section 3.2, Exercise 1. -/
theorem normalize_three_points :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      c * 0 + d ≠ 0 ∧ c * Complex.I + d ≠ 0 ∧ c * (-Complex.I) + d ≠ 0 ∧
      mobius a b c d 0 = 1 ∧ mobius a b c d Complex.I = -1 ∧
      mobius a b c d (-Complex.I) = 0 := by
  refine ⟨-Complex.I, 1, 3 * Complex.I, 1, ?_⟩
  have h : Complex.I * Complex.I = -1 := Complex.I_mul_I
  constructor
  · intro he
    have hi := congrArg Complex.im he
    norm_num [Complex.mul_im, Complex.sub_im] at hi
  · have hp : 3 * Complex.I * Complex.I + 1 = -2 := by
      rw [mul_assoc, h]; norm_num
    have hm : 3 * Complex.I * -Complex.I + 1 = 4 := by
      rw [mul_neg, mul_assoc, h]; norm_num
    have hm' : -(3 * Complex.I * Complex.I) + 1 = 4 := by
      rw [mul_assoc, h]; norm_num
    simp [mobius, hp, hm, hm', h]; norm_num

end Ahlfors.Chapter03
