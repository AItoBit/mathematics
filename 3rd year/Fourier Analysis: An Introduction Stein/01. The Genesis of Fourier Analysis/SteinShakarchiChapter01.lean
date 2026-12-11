import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SteinShakarchi.Chapter01

/-- D'Alembert's unit-speed formula, with G a primitive of the initial velocity. -/
noncomputable def dAlembert (f G : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (f (x + t) + f (x - t) + (G (x + t) - G (x - t))) / 2

theorem initial_displacement (f G : ℝ → ℝ) (x : ℝ) : dAlembert f G x 0 = f x := by
  simp [dAlembert]

/-- An odd function with period 2L is odd about L. -/
theorem odd_periodic_reflection (f : ℝ → ℝ) (L t : ℝ)
    (ho : ∀ x, f (-x) = -f x) (hp : ∀ x, f (x + 2 * L) = f x) :
    f (L + t) = -f (L - t) := by
  rw [show L + t = -(L - t) + 2 * L by ring, hp, ho]

/-- The even primitive has the corresponding reflection symmetry. -/
theorem even_periodic_reflection (G : ℝ → ℝ) (L t : ℝ)
    (he : ∀ x, G (-x) = G x) (hp : ∀ x, G (x + 2 * L) = G x) :
    G (L + t) = G (L - t) := by
  rw [show L + t = -(L - t) + 2 * L by ring, hp, he]

theorem fixed_endpoints (f G : ℝ → ℝ) (L t : ℝ)
    (hfo : ∀ x, f (-x) = -f x) (hfp : ∀ x, f (x + 2 * L) = f x)
    (hGe : ∀ x, G (-x) = G x) (hGp : ∀ x, G (x + 2 * L) = G x) :
    dAlembert f G 0 t = 0 ∧ dAlembert f G L t = 0 := by
  constructor
  · simp [dAlembert, hfo, hGe]
  · rw [dAlembert, odd_periodic_reflection f L t hfo hfp,
      even_periodic_reflection G L t hGe hGp]
    ring

/-- For differentiable traveling profiles the time derivative uses opposite signs. -/
theorem traveling_time_derivative (F G : ℝ → ℝ) (x t a b : ℝ)
    (hF : HasDerivAt F a (x + t)) (hG : HasDerivAt G b (x - t)) :
    HasDerivAt (fun s => F (x + s) + G (x - s)) (a - b) t := by
  have hplus := (hasDerivAt_id t).const_add x
  have hminus := (hasDerivAt_id t).const_sub x
  have h := (hF.comp t hplus).add (hG.comp t hminus)
  simpa [Function.comp_def, id, sub_eq_add_neg] using h

theorem traveling_space_derivative (F G : ℝ → ℝ) (x t a b : ℝ)
    (hF : HasDerivAt F a (x + t)) (hG : HasDerivAt G b (x - t)) :
    HasDerivAt (fun s => F (s + t) + G (s - t)) (a + b) x := by
  have hplus := (hasDerivAt_id x).add_const t
  have hminus := (hasDerivAt_id x).sub_const t
  have h := (hF.comp x hplus).add (hG.comp x hminus)
  simpa [Function.comp_def, id] using h

/-- The twice differentiated traveling-wave sum satisfies u_tt = u_xx. -/
theorem traveling_wave_equation (F G F₁ G₁ F₂ G₂ : ℝ → ℝ)
    (hF : ∀ s, HasDerivAt F (F₁ s) s) (hG : ∀ s, HasDerivAt G (G₁ s) s)
    (hF₁ : ∀ s, HasDerivAt F₁ (F₂ s) s) (hG₁ : ∀ s, HasDerivAt G₁ (G₂ s) s)
    (x t : ℝ) :
    deriv (fun s => deriv (fun v => F (x + v) + G (x - v)) s) t =
      deriv (fun s => deriv (fun v => F (v + t) + G (v - t)) s) x := by
  have ht : (fun s => deriv (fun v => F (x + v) + G (x - v)) s) =
      fun s => F₁ (x + s) - G₁ (x - s) := by
    funext s
    exact (traveling_time_derivative F G x s _ _ (hF _) (hG _)).deriv
  have hx : (fun s => deriv (fun v => F (v + t) + G (v - t)) s) =
      fun s => F₁ (s + t) + G₁ (s - t) := by
    funext s
    exact (traveling_space_derivative F G s t _ _ (hF _) (hG _)).deriv
  have hp := (hF₁ (x + t)).comp t ((hasDerivAt_id t).const_add x)
  have hm := (hG₁ (x - t)).comp t ((hasDerivAt_id t).const_sub x)
  have htime : HasDerivAt (fun s => F₁ (x + s) - G₁ (x - s))
      (F₂ (x + t) + G₂ (x - t)) t := by
    simpa [Function.comp_def, id, sub_eq_add_neg] using hp.sub hm
  rw [ht, hx, htime.deriv,
    (traveling_space_derivative F₁ G₁ x t _ _ (hF₁ _) (hG₁ _)).deriv]

/-- The triangular initial displacement from the plucked-string example. -/
noncomputable def plucked (L p h x : ℝ) : ℝ :=
  if x ≤ p then x * h / p else h * (L - x) / (L - p)

theorem plucked_endpoints_peak (L p h : ℝ) (hp : 0 < p) (hL : p < L) :
    plucked L p h 0 = 0 ∧ plucked L p h p = h ∧ plucked L p h L = 0 := by
  refine ⟨by simp [plucked, hp.le], ?_, by simp [plucked, not_le.mpr hL]⟩
  simp [plucked, mul_comm p h, hp.ne']

/-- The radial Euler equation for positive-frequency powers with exponent n+2. -/
theorem radial_power_equation (n : ℕ) (r : ℝ) :
    r ^ 2 * deriv (fun x => deriv (fun s : ℝ => s ^ (n + 2)) x) r +
      r * deriv (fun x : ℝ => x ^ (n + 2)) r -
      ((n : ℝ) + 2) ^ 2 * r ^ (n + 2) = 0 := by
  have h₁ : (fun x => deriv (fun s : ℝ => s ^ (n + 2)) x) =
      fun x : ℝ => ((n : ℝ) + 2) * x ^ (n + 1) := by
    funext x
    simpa [Nat.cast_add, id, show n + 2 - 1 = n + 1 by rfl] using
      ((hasDerivAt_id x).pow (n + 2)).deriv
  have h₂ : deriv (fun x : ℝ => ((n : ℝ) + 2) * x ^ (n + 1)) r =
      ((n : ℝ) + 2) * (((n : ℝ) + 1) * r ^ n) := by
    simpa [Nat.cast_add, id] using (((hasDerivAt_id r).pow (n + 1)).const_mul ((n : ℝ) + 2)).deriv
  rw [h₁, h₂]
  have hh := congrFun h₁ r
  rw [hh, pow_succ r (n + 1), pow_succ r n]
  ring

/-- The sine coefficient stated in the plucked-string example. -/
noncomputable def pluckedCoefficient (h p : ℝ) (m : ℕ) : ℝ :=
  2 * h * Real.sin ((m : ℝ) * p) / ((m : ℝ) ^ 2 * p * (Real.pi - p))

theorem midpoint_missing_harmonics (h : ℝ) (k : ℕ) :
    pluckedCoefficient h (Real.pi / 2) (2 * k) = 0 := by
  unfold pluckedCoefficient
  rw [show ((2 * k : ℕ) : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi by rw [Nat.cast_mul, Nat.cast_ofNat]; ring,
    Real.sin_nat_mul_pi]
  simp

theorem third_point_missing_harmonics (h : ℝ) (k : ℕ) :
    pluckedCoefficient h (Real.pi / 3) (3 * k) = 0 := by
  unfold pluckedCoefficient
  rw [show ((3 * k : ℕ) : ℝ) * (Real.pi / 3) = (k : ℝ) * Real.pi by rw [Nat.cast_mul, Nat.cast_ofNat]; ring,
    Real.sin_nat_mul_pi]
  simp

/-- The initial velocity is the derivative of the primitive in the formula. -/
theorem initial_velocity (f G : ℝ → ℝ) (x df g : ℝ)
    (hf : HasDerivAt f df x) (hG : HasDerivAt G g x) :
    HasDerivAt (dAlembert f G x) g 0 := by
  have hp : HasDerivAt (fun y => (f y + G y) / 2) ((df + g) / 2) (x + 0) := by
    simpa [Pi.add_apply] using (hf.add hG).div_const 2
  have hm : HasDerivAt (fun y => (f y - G y) / 2) ((df - g) / 2) (x - 0) := by
    simpa [Pi.sub_apply] using (hf.sub hG).div_const 2
  have he : (fun s => (f (x + s) + G (x + s)) / 2 + (f (x - s) - G (x - s)) / 2) =
      dAlembert f G x := by
    funext s
    unfold dAlembert
    ring
  have h := traveling_time_derivative _ _ x 0 _ _ hp hm
  rw [he, show (df + g) / 2 - (df - g) / 2 = g by ring] at h
  exact h

end SteinShakarchi.Chapter01
