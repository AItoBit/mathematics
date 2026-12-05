import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import Mathlib.Topology.Order.MonotoneContinuity

/-! # Spivak, Calculus, Chapter 12: Inverse Functions

The five principal theorems, selected exercises, and basic parametric
curve formulas. Inverse functions are studied on the image of the given
domain. Relative derivatives account for endpoints.
-/

open Set Function Filter Topology

namespace Spivak.Calculus.Chapter12

/-- Theorem 1: the reversed graph on the image is single-valued exactly when
the original function is injective on its domain. -/
theorem theorem1_inverse_graph (f : ℝ → ℝ) (s : Set ℝ) :
    InjOn f s ↔ ∀ y ∈ f '' s, ∃! x, x ∈ s ∧ f x = y := by
  constructor
  · intro hi y hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨x, ⟨hx,rfl⟩, fun z hz => hi hz.1 hx hz.2⟩
  · intro h x hx z hz he
    obtain ⟨w,hw,hu⟩ := h (f x) (mem_image_of_mem f hx)
    exact (hu x ⟨hx,rfl⟩).trans (hu z ⟨hz,he.symm⟩).symm

/-- Theorem 2: a continuous injective function on an interval is strictly
increasing or strictly decreasing. -/
theorem theorem2_monotone {f : ℝ → ℝ} {s : Set ℝ} (hs : OrdConnected s)
    (hc : ContinuousOn f s) (hi : InjOn f s) :
    StrictMonoOn f s ∨ StrictAntiOn f s := by
  classical
  by_cases hm : StrictMonoOn f s
  · exact Or.inl hm
  · right
    unfold StrictMonoOn at hm
    push_neg at hm
    obtain ⟨a,ha,b,hb,hab,hab'⟩ := hm
    intro x hx y hy hxy
    let l := min a x
    let r := max b y
    have hl : l ∈ s := by
      dsimp [l]
      rcases le_total a x with h|h
      · simpa [min_eq_left h] using ha
      · simpa [min_eq_right h] using hx
    have hr : r ∈ s := by
      dsimp [r]
      rcases le_total b y with h|h
      · simpa [max_eq_right h] using hy
      · simpa [max_eq_left h] using hb
    have hsub : Icc l r ⊆ s := hs.out hl hr
    have ha' : a ∈ Icc l r := ⟨min_le_left _ _, hab.le.trans (le_max_left _ _)⟩
    have hb' : b ∈ Icc l r := ⟨(min_le_left _ _).trans hab.le, le_max_left _ _⟩
    have hx' : x ∈ Icc l r := ⟨min_le_right _ _, hxy.le.trans (le_max_right _ _)⟩
    have hy' : y ∈ Icc l r := ⟨(min_le_right _ _).trans hxy.le, le_max_right _ _⟩
    rcases (hc.mono hsub).strictMonoOn_of_injOn_Icc' (ha'.1.trans ha'.2) (hi.mono hsub) with h|h
    · exact (not_lt_of_ge hab' (h ha' hb' hab)).elim
    · exact h hx' hy' hxy

private theorem inverse_continuous_increasing {f g : ℝ → ℝ} {s : Set ℝ}
    (hs : OrdConnected s) (hc : ContinuousOn f s) (hm : StrictMonoOn f s)
    (hg : ∀ x ∈ s, g (f x) = x) : ContinuousOn g (f '' s) := by
  letI : OrdConnected s := hs
  let F : s → ℝ := fun x => f x
  have hr : range F = f '' s := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  have hpre : IsPreconnected (f '' s) := hs.isPreconnected.image f hc
  have he : Topology.IsEmbedding F :=
    (show StrictMono F from fun x y h => hm x.property y.property h).isEmbedding_of_ordConnected
      (hr ▸ hpre.ordConnected)
  rw [← hr, ← image_univ]
  apply he.isInducing.continuousOn_image_iff.mpr
  have hEq : g ∘ F = fun x : s => (x : ℝ) := by
    funext x
    exact hg x x.property
  rw [hEq]
  exact continuous_subtype_val.continuousOn

/-- Theorem 3: the inverse is continuous on the image of the interval. -/
theorem theorem3_continuous_inverse {f g : ℝ → ℝ} {s : Set ℝ}
    (hs : OrdConnected s) (hc : ContinuousOn f s) (hi : InjOn f s)
    (hg : ∀ x ∈ s, g (f x) = x) : ContinuousOn g (f '' s) := by
  rcases theorem2_monotone hs hc hi with hm|hm
  · exact inverse_continuous_increasing hs hc hm hg
  · have hn : StrictMonoOn (fun x => -f x) s := fun x hx y hy hxy => neg_lt_neg (hm hx hy hxy)
    have hng : ∀ x ∈ s, (fun t => g (-t)) (-f x) = x := by
      intro x hx
      simpa using hg x hx
    have hcont := inverse_continuous_increasing (f := fun x => -f x)
      (g := fun t => g (-t)) hs hc.neg hn hng
    have hmap : MapsTo (fun t : ℝ => -t) (f '' s) ((fun x => -f x) '' s) := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx,rfl⟩
    simpa [Function.comp_def] using hcont.comp continuous_neg.continuousOn hmap

/-- Theorem 4: an inverse cannot be differentiable where the original
derivative vanishes. -/
theorem theorem4_inverse_not_differentiable {f g : ℝ → ℝ} {b : ℝ}
    (hf : HasDerivAt f 0 (g b)) (hfg : ∀ᶠ y in 𝓝 b, f (g y) = y) :
    ¬ DifferentiableAt ℝ g b :=
  not_differentiableAt_of_local_left_inverse_hasDerivAt_zero hf hfg

/-- Theorem 4 for a derivative relative to the actual inverse domain. -/
theorem theorem4_within_interval {f g : ℝ → ℝ} {s : Set ℝ} {b : ℝ}
    (hb : b ∈ f '' s) (hu : UniqueDiffWithinAt ℝ (f '' s) b)
    (hg : ∀ x ∈ s, g (f x) = x) (hf : HasDerivWithinAt f 0 s (g b)) :
    ¬ DifferentiableWithinAt ℝ g (f '' s) b := by
  have hmap : MapsTo g (f '' s) s := by
    rintro y ⟨x,hx,rfl⟩
    simpa [hg x hx] using hx
  have he : f ∘ g =ᶠ[𝓝[f '' s] b] id := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨x,hx,rfl⟩ := hy
    simp [hg x hx]
  exact not_differentiableWithinAt_of_local_left_inverse_hasDerivWithinAt_zero hb hu hf hmap he

/-- Theorem 5 at an interior point of the image. -/
theorem theorem5_derivative_inverse {f g : ℝ → ℝ} {b d : ℝ}
    (hg : ContinuousAt g b) (hf : HasDerivAt f d (g b)) (hd : d ≠ 0)
    (hfg : ∀ᶠ y in 𝓝 b, f (g y) = y) : HasDerivAt g d⁻¹ b :=
  hf.of_local_left_inverse hg hd hfg

/-- Theorem 5 on the actual range, including one-sided derivatives at endpoints. -/
theorem theorem5_within_interval {f g : ℝ → ℝ} {s : Set ℝ} {b d : ℝ}
    (hs : OrdConnected s) (hc : ContinuousOn f s) (hi : InjOn f s)
    (hg : ∀ x ∈ s, g (f x) = x) (hb : b ∈ f '' s)
    (hf : HasDerivWithinAt f d s (g b)) (hd : d ≠ 0) :
    HasDerivWithinAt g d⁻¹ (f '' s) b := by
  have hright : ∀ y ∈ f '' s, f (g y) = y := by
    rintro y ⟨x,hx,rfl⟩
    rw [hg x hx]
  have hmap : MapsTo g (f '' s) s := by
    rintro y ⟨x,hx,rfl⟩
    simpa [hg x hx] using hx
  have hcont := theorem3_continuous_inverse hs hc hi hg b hb
  have hlim : Tendsto g (𝓝[(f '' s) \ {b}] b) (𝓝[s \ {g b}] (g b)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact hcont.mono diff_subset
    · filter_upwards [self_mem_nhdsWithin] with y hy
      refine ⟨hmap hy.1, ?_⟩
      intro he
      have hgy : g y = g b := by simpa using he
      have : y = b := by rw [← hright y hy.1, hgy, hright b hb]
      exact hy.2 (by simpa using this)
  have hsl := (hasDerivWithinAt_iff_tendsto_slope.mp hf).comp hlim
  have hinv := hsl.inv₀ hd
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply hinv.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  change (slope f (g b) (g y))⁻¹ = slope g b y
  rw [slope_def_field, slope_def_field, hright y hy.1, hright b hb, inv_div]

/-- At an interior point of the image, the interval theorem gives an
ordinary two-sided derivative. -/
theorem theorem5_on_interval {f g : ℝ → ℝ} {s : Set ℝ} {b d : ℝ}
    (hs : OrdConnected s) (hc : ContinuousOn f s) (hi : InjOn f s)
    (hg : ∀ x ∈ s, g (f x) = x) (hb : b ∈ interior (f '' s))
    (hf : HasDerivAt f d (g b)) (hd : d ≠ 0) :
    HasDerivAt g d⁻¹ b := by
  have hN : f '' s ∈ 𝓝 b := mem_interior_iff_mem_nhds.mp hb
  have hcont : ContinuousAt g b :=
    (theorem3_continuous_inverse hs hc hi hg b (interior_subset hb)).continuousAt hN
  apply theorem5_derivative_inverse hcont hf hd
  filter_upwards [hN] with y hy
  obtain ⟨x,hx,rfl⟩ := hy
  rw [hg x hx]

/-- The chapter's positive-base rational-power formula holds for real exponents. -/
theorem positive_real_power_derivative (a x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t ^ a) (a * x ^ (a - 1)) x :=
  Real.hasDerivAt_rpow_const (Or.inl hx.ne')

/-- Exercise 20: differentiate the reciprocal derivative formula.
The local equality can be obtained from Theorem 5 at nearby points. -/
theorem exercise20_inverse_second {f g : ℝ → ℝ} {b d e : ℝ}
    (hg : HasDerivAt g d⁻¹ b) (hf : HasDerivAt (deriv f) e (g b))
    (hval : deriv f (g b) = d) (hd : d ≠ 0)
    (hnear : (deriv g) =ᶠ[𝓝 b] (fun y => (deriv f (g y))⁻¹)) :
    HasDerivAt (deriv g) (-e / d^3) b := by
  have hcomp := hf.comp b hg
  have hinv := hcomp.inv (by change deriv f (g b) ≠ 0; rwa [hval])
  have hcoef : -(e * d⁻¹) / deriv f (g b) ^ 2 = -e / d^3 := by
    rw [hval]
    field_simp <;> ring
  exact (hcoef ▸ hinv).congr_of_eventuallyEq hnear

/-- Differentiate the local second-derivative formula to obtain the third
derivative of the inverse. Here `d`, `e` and `k` are the first, second
and third derivatives of the original function at the inverse image. -/
theorem exercise10_inverse_third {g u v : ℝ → ℝ} {b d e k : ℝ}
    (hg : HasDerivAt g d⁻¹ b) (hu : HasDerivAt u e (g b))
    (hv : HasDerivAt v k (g b)) (hud : u (g b) = d) (hve : v (g b) = e)
    (hd : d ≠ 0)
    (hnear : deriv (deriv g) =ᶠ[𝓝 b] (fun y => -v (g y) / (u (g y))^3)) :
    HasDerivAt (deriv (deriv g)) (3*e^2/d^5 - k/d^4) b := by
  have hden : (u ∘ g) b ^ 3 ≠ 0 := by
    simpa [Function.comp_def, hud] using pow_ne_zero 3 hd
  have hdiv := ((hv.comp b hg).neg).div ((hu.comp b hg).pow 3) hden
  have ha := hdiv.congr_of_eventuallyEq hnear
  convert ha using 1
  simp only [Pi.pow_apply, Pi.neg_apply, Function.comp_apply, hud, hve, Nat.cast_ofNat, Nat.reduceSub]
  field_simp
  ring

/-- Exercise 10(b): Schwarzian inversion, expressed in terms of the first
three derivatives at corresponding points. The inverse jet formulas supply
the three arguments on the left. -/
theorem exercise10_schwarzian_inverse (d e k : ℝ) (hd : d ≠ 0) :
    (3 * e^2 / d^5 - k / d^4) / d⁻¹ -
        (3/2 : ℝ) * ((-e / d^3) / d⁻¹)^2 =
      -(k / d - (3/2 : ℝ) * (e / d)^2) / d^2 := by
  field_simp
  <;> ring

end Spivak.Calculus.Chapter12

open Set Function Filter Topology

namespace Spivak.Calculus.Chapter12

/-- The real cube root, with its sign retained on negative arguments. -/
noncomputable def signedCubeRoot (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ (1/3 : ℝ) else -((-x) ^ (1/3 : ℝ))

private theorem nonnegative_cube_root_pow {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1/3 : ℝ))^3 = x := by
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hx]
  norm_num

theorem signedCubeRoot_pow (x : ℝ) : (signedCubeRoot x)^3 = x := by
  by_cases h : 0 ≤ x
  · simpa [signedCubeRoot, h] using nonnegative_cube_root_pow h
  · rw [signedCubeRoot, if_neg h]
    have hn := nonnegative_cube_root_pow (x := -x) (by linarith)
    linear_combination -hn

/-- Exercise 1(i): invert the output translation after taking a cube root. -/
theorem exercise1i :
    Function.LeftInverse (fun y => signedCubeRoot (y-1)) (fun x => x^3+1) ∧
      Function.RightInverse (fun y => signedCubeRoot (y-1)) (fun x => x^3+1) := by
  have hi : Injective (fun x : ℝ => x^3) := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).injective
  constructor
  · intro x
    change signedCubeRoot (x^3+1-1) = x
    rw [add_sub_cancel_right]
    exact hi (signedCubeRoot_pow _)
  · intro y
    change (signedCubeRoot (y-1))^3 + 1 = y
    rw [signedCubeRoot_pow, sub_add_cancel]

/-- Exercise 1(ii): invert the input translation by adding one afterwards. -/
theorem exercise1ii :
    Function.LeftInverse (fun y => signedCubeRoot y+1) (fun x => (x-1)^3) ∧
      Function.RightInverse (fun y => signedCubeRoot y+1) (fun x => (x-1)^3) := by
  have hi : Injective (fun x : ℝ => x^3) := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).injective
  constructor
  · intro x
    change signedCubeRoot ((x-1)^3)+1 = x
    have he : signedCubeRoot ((x-1)^3) = x-1 := hi (signedCubeRoot_pow _)
    rw [he, sub_add_cancel]
  · intro y
    change (signedCubeRoot y+1-1)^3 = y
    rw [add_sub_cancel_right, signedCubeRoot_pow]

/-- Exercise 1(iii): fix rationals and negate irrationals. -/
noncomputable def rationalFlip (x : ℝ) : ℝ := by
  classical
  exact if ∃ q : ℚ, (q : ℝ) = x then x else -x

theorem exercise1iii : Function.Involutive rationalFlip := by
  classical
  intro x
  by_cases h : ∃ q : ℚ, (q : ℝ) = x
  · simp [rationalFlip, h]
  · have hn : ¬ ∃ q : ℚ, (q : ℝ) = -x := by
      rintro ⟨q,hq⟩
      apply h
      use -q
      push_cast
      linarith
    simp [rationalFlip, h, hn]

/-- Exercise 3: the inverse of a strictly increasing function on its image
is strictly increasing. -/
theorem exercise3_increasing {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : StrictMonoOn f s) (hg : ∀ x ∈ s, g (f x) = x) :
    StrictMonoOn g (f '' s) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
  rw [hg x hx, hg y hy]
  by_contra! h'
  exact (not_lt_of_ge (hf.monotoneOn hy hx h')) h

/-- Exercise 3 for strictly decreasing maps. -/
theorem exercise3_decreasing {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : StrictAntiOn f s) (hg : ∀ x ∈ s, g (f x) = x) :
    StrictAntiOn g (f '' s) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
  rw [hg x hx, hg y hy]
  by_contra! h'
  exact (not_lt_of_ge (hf.antitoneOn hx hy h')) h

/-- Exercise 4: sums and compositions preserve strict increase. -/
theorem exercise4_sum_and_composition {f g : ℝ → ℝ} (hf : StrictMono f)
    (hg : StrictMono g) : StrictMono (fun x => f x + g x) ∧ StrictMono (f ∘ g) :=
  ⟨fun _ _ h => add_lt_add (hf h) (hg h), hf.comp hg⟩

/-- The product need not preserve strict increase, even for two identical maps. -/
theorem exercise4_product_counterexample :
    StrictMono (fun x : ℝ => x) ∧ ¬ StrictMono (fun x : ℝ => x*x) := by
  refine ⟨fun _ _ h => h, ?_⟩
  intro h
  have hh := h (show (-2 : ℝ) < -1 by norm_num)
  norm_num at hh

/-- Exercise 5(a): composition is injective and its inverse reverses the order. -/
theorem exercise5a {α β γ : Type*} {f : β → γ} {g : α → β} {u : γ → β} {v : β → α}
    (hf : LeftInverse u f) (hg : LeftInverse v g) :
    Injective (f ∘ g) ∧ LeftInverse (v ∘ u) (f ∘ g) := by
  exact ⟨hf.injective.comp hg.injective, fun x => by
    change v (u (f (g x))) = x
    rw [hf (g x), hg x]⟩

/-- Exercise 5(b): translate the argument of the original inverse. -/
theorem exercise5b {f g : ℝ → ℝ} (hg : LeftInverse g f) :
    LeftInverse (fun y => g (y-1)) (fun x => 1+f x) := by
  intro x
  change g (1 + f x - 1) = x
  rw [show 1 + f x - 1 = f x by ring]
  exact hg x

/-- Exercise 6: the nonsingular fractional-linear map is injective away
from its pole. -/
theorem exercise6_injective (a b c d : ℝ) (h : a*d-b*c ≠ 0) :
    InjOn (fun x => (a*x+b)/(c*x+d)) {x | c*x+d ≠ 0} := by
  intro x hx y hy hxy
  change c*x+d ≠ 0 at hx
  change c*y+d ≠ 0 at hy
  have he := (div_eq_div_iff hx hy).mp hxy
  have hz : (a*d-b*c)*(x-y) = 0 := by
    calc
      _ = (a*x+b)*(c*y+d)-(a*y+b)*(c*x+d) := by ring
      _ = 0 := sub_eq_zero.mpr he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h)

/-- Exercise 6: a zero determinant makes the fractional-linear map constant
on its natural domain. -/
theorem exercise6_degenerate (a b c d x y : ℝ) (h : a*d-b*c = 0)
    (hx : c*x+d ≠ 0) (hy : c*y+d ≠ 0) :
    (a*x+b)/(c*x+d) = (a*y+b)/(c*y+d) := by
  apply (div_eq_div_iff hx hy).mpr
  apply sub_eq_zero.mp
  calc
    _ = (a*d-b*c)*(x-y) := by ring
    _ = 0 := by rw [h, zero_mul]

/-- Exercise 6: the explicit inverse of a nonsingular fractional-linear map. -/
theorem exercise6_inverse (a b c d x : ℝ) (h : a*d-b*c ≠ 0)
    (hx : c*x+d ≠ 0) :
    let y := (a*x+b)/(c*x+d)
    c*y-a ≠ 0 ∧ (b-d*y)/(c*y-a) = x := by
  dsimp
  have hc : c*((a*x+b)/(c*x+d))-a = -(a*d-b*c)/(c*x+d) := by
    field_simp [hx]
    <;> ring
  have hb : b-d*((a*x+b)/(c*x+d)) = -(a*d-b*c)*x/(c*x+d) := by
    apply (eq_div_iff hx).mpr
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hx]
    ring
  rw [hc,hb]
  have hn : -(a*d-b*c) ≠ 0 := neg_ne_zero.mpr h
  refine ⟨div_ne_zero hn hx, ?_⟩
  field_simp [hx, hn]
  <;> ring

/-- Exercise 7(ii): injectivity holds on the whole real line. -/
theorem exercise7ii : StrictMono (fun x : ℝ => x^5 + x) := by
  apply strictMono_of_deriv_pos
  intro x
  have hd : HasDerivAt (fun x : ℝ => x^5+x) (5*x^4+1) x := by
    convert ((hasDerivAt_id x).pow 5).add (hasDerivAt_id x) using 1 <;> norm_num
  rw [hd.deriv]
  positivity

/-- Exercise 7(iii): injectivity holds exactly on intervals that do not
contain points on both sides of zero. -/
theorem exercise7iii (a b : ℝ) :
    InjOn (fun x : ℝ => (1+x^2)⁻¹) (Icc a b) ↔ 0 ≤ a ∨ b ≤ 0 := by
  constructor
  · intro hi
    by_contra! hn
    let t := min (-a) b
    have ht : 0 < t := lt_min (by linarith [hn.1]) hn.2
    have hl : t ≤ -a := min_le_left _ _
    have hr : t ≤ b := min_le_right _ _
    have hp : t ∈ Icc a b := ⟨by linarith [hn.1], hr⟩
    have hm : -t ∈ Icc a b := ⟨by linarith, by linarith [hn.2]⟩
    have heq := hi hp hm (by simp)
    linarith
  · intro h x hx y hy he
    change (1+x^2)⁻¹ = (1+y^2)⁻¹ at he
    have he' := congrArg Inv.inv he
    simp only [inv_inv] at he'
    have hz : (x-y)*(x+y) = 0 := by nlinarith
    rcases mul_eq_zero.mp hz with hz|hz
    · linarith
    · rcases h with ha|hb
      · linarith [ha.trans hx.1, ha.trans hy.1]
      · linarith [hx.2.trans hb, hy.2.trans hb]

/-- Exercise 9: apply the inverse derivative theorem with the roles reversed. -/
theorem exercise9 {f g : ℝ → ℝ} {x d : ℝ}
    (hc : ContinuousAt f x) (hd : HasDerivAt g d (f x)) (hn : d ≠ 0)
    (hi : LeftInverse g f) : HasDerivAt f d⁻¹ x :=
  hd.of_local_left_inverse hc hn (Eventually.of_forall hi)

/-- Exercise 12(b): the equation has no real point. -/
theorem exercise12b (x y : ℝ) : x^2+y^2 ≠ -1 := by
  nlinarith [sq_nonneg x, sq_nonneg y]

/-- Exercise 17: the inverse power rule in reciprocal derivative form. -/
theorem exercise17 {g : ℝ → ℝ} {n : ℕ} {x : ℝ} (hg : ContinuousAt g x)
    (he : ∀ᶠ y in 𝓝 x, g y ^ n = y)
    (hn : (n : ℝ) * (g x)^(n-1) ≠ 0) :
    HasDerivAt g ((n : ℝ) * (g x)^(n-1))⁻¹ x := by
  have hd : HasDerivAt (fun z : ℝ => z^n) ((n : ℝ) * (g x)^(n-1)) (g x) := by
    convert (hasDerivAt_id (g x)).pow n using 1 <;> simp
  exact hd.of_local_left_inverse hg hn he

/-- Exercise 18: a primitive for the inverse obtained by cancellation
in the product and chain rules. -/
theorem exercise18 {g F : ℝ → ℝ} {x d : ℝ} (hg : HasDerivAt g d x)
    (hF : HasDerivAt F x (g x)) :
    HasDerivAt (fun y => y*g y - F (g y)) (g x) x := by
  convert (((hasDerivAt_id x).mul hg).sub (hF.comp x hg)) using 1 <;> simp

/-- Exercise 21 as printed lacks a hypothesis on the first derivative.
The cubic has third derivative 6 at zero, while any inverse on a
neighborhood of zero fails to be differentiable there. -/
theorem exercise21_cube_counterexample {g : ℝ → ℝ}
    (hg : ∀ᶠ y in 𝓝 (0 : ℝ), g y ^ 3 = y) :
    HasDerivAt (deriv (deriv (fun x : ℝ => x^3))) 6 0 ∧
      ¬ DifferentiableAt ℝ g 0 := by
  have d1 (x : ℝ) : HasDerivAt (fun x : ℝ => x^3) (3*x^2) x := by
    simpa using (hasDerivAt_id x).pow 3
  have e1 : deriv (fun x : ℝ => x^3) = fun x => 3*x^2 := funext fun x => (d1 x).deriv
  have d2 (x : ℝ) : HasDerivAt (fun x : ℝ => 3*x^2) (6*x) x := by
    convert ((hasDerivAt_id x).pow 2).const_mul (3 : ℝ) using 1 <;> simp <;> ring
  have e2 : deriv (fun x : ℝ => 3*x^2) = fun x => 6*x := funext fun x => (d2 x).deriv
  constructor
  · rw [e1,e2]
    simpa using (hasDerivAt_id (0:ℝ)).const_mul (6:ℝ)
  · have h0 : g 0 ^ 3 = 0 := hg.self_of_nhds
    have hz : g 0 = 0 := eq_zero_of_pow_eq_zero h0
    apply not_differentiableAt_of_local_left_inverse_hasDerivAt_zero
      (f := fun x : ℝ => x^3)
    · simpa [hz] using d1 0
    · exact hg

/-- The signed cube root realizes the counterexample from Exercise 21. -/
theorem exercise21_concrete :
    Function.RightInverse signedCubeRoot (fun x : ℝ => x^3) ∧
    HasDerivAt (deriv (deriv (fun x : ℝ => x^3))) 6 0 ∧
    ¬ DifferentiableAt ℝ signedCubeRoot 0 :=
  ⟨signedCubeRoot_pow, exercise21_cube_counterexample (Eventually.of_forall signedCubeRoot_pow)⟩

end Spivak.Calculus.Chapter12

open Set Function Filter Topology

namespace Spivak.Calculus.Chapter12

private theorem quintic_derivative (x : ℝ) :
    HasDerivAt (fun t : ℝ => t^5+t) (5*x^4+1) x := by
  convert ((hasDerivAt_id x).pow 5).add (hasDerivAt_id x) using 1 <;> norm_num

private theorem quintic_surjective : Surjective (fun x : ℝ => x^5+x) := by
  intro y
  let a := |y|+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hl : (-a)^5 + (-a) ≤ y := by
    have hp : 0 ≤ a^5 := pow_nonneg ha.le _
    have hy := neg_abs_le y
    dsimp [a] at *
    nlinarith
  have hr : y ≤ a^5+a := by
    have hp : 0 ≤ a^5 := pow_nonneg ha.le _
    have hy := le_abs_self y
    dsimp [a] at *
    linarith
  have hc : Continuous (fun x : ℝ => x^5+x) := by fun_prop
  obtain ⟨x, _, hxy⟩ := intermediate_value_Icc (show -a ≤ a by linarith) hc.continuousOn
    (show y ∈ Icc ((-a)^5+(-a)) (a^5+a) from ⟨hl,hr⟩)
  exact ⟨x,hxy⟩

/-- Exercise 11(a,b): the implicit quintic equation has a globally
differentiable solution with the displayed derivative. -/
theorem exercise11_solution :
    ∃ f : ℝ → ℝ, (∀ x, f x ^ 5 + f x + x = 0) ∧
      ∀ x, HasDerivAt f (-(5*f x^4+1)⁻¹) x := by
  let q : ℝ → ℝ := fun x => x^5+x
  have hmono : StrictMono q := by
    apply strictMono_of_deriv_pos
    intro x
    rw [(quintic_derivative x).deriv]
    positivity
  have hsurj : Surjective q := quintic_surjective
  let e := Equiv.ofBijective q ⟨hmono.injective, hsurj⟩
  let g : ℝ → ℝ := e.symm
  have hright : RightInverse g q := e.apply_symm_apply
  have hleft : LeftInverse g q := e.symm_apply_apply
  have hm : Monotone g := fun x y h => by
    by_contra! hv
    have hh := hmono hv
    rw [hright x, hright y] at hh
    exact (not_lt_of_ge h) hh
  have hc : Continuous g := hm.continuous_of_surjective hleft.surjective
  have hd (x : ℝ) : HasDerivAt g (5*g x^4+1)⁻¹ x :=
    (quintic_derivative (g x)).of_local_left_inverse hc.continuousAt
      (by positivity) (Eventually.of_forall hright)
  refine ⟨fun x => g (-x), ?_, ?_⟩
  · intro x
    have hx := hright (-x)
    change g (-x)^5 + g (-x) = -x at hx
    linarith
  · intro x
    convert (hd (-x)).comp x ((hasDerivAt_id x).neg) using 1 <;>
      simp [Function.comp_def]

/-- Exercise 11(c): directly differentiate the defining identity. -/
theorem exercise11_implicit_derivative {f : ℝ → ℝ} {x d : ℝ}
    (hf : HasDerivAt f d x) (h : ∀ y, f y ^ 5 + f y + y = 0) :
    d = -(5*f x^4+1)⁻¹ := by
  have hdiff := ((hf.pow 5).add hf).add (hasDerivAt_id x)
  have he : (fun y => f y ^ 5 + f y + id y) = fun _ => 0 := funext h
  change HasDerivAt (fun y => f y ^ 5 + f y + id y) _ x at hdiff
  rw [he] at hdiff
  have hz := hdiff.unique (hasDerivAt_const x (0:ℝ))
  have hp : 5*f x^4+1 ≠ 0 := by positivity
  have hs : d * (5*f x^4+1) = -1 := by norm_num at hz; nlinarith only [hz]
  field_simp
  linarith

/-- Exercise 13(a): implicit differentiation of a circle branch. -/
theorem exercise13_circle {f : ℝ → ℝ} {x d : ℝ}
    (hf : HasDerivAt f d x)
    (h : ∀ᶠ y in 𝓝 x, y^2+f y^2=1) (hn : f x ≠ 0) :
    d = -x / f x := by
  have hdiff := ((hasDerivAt_id x).pow 2).add (hf.pow 2)
  have hc := hdiff.congr_of_eventuallyEq
    (show (fun _ : ℝ => (1:ℝ)) =ᶠ[𝓝 x] (fun y => id y ^ 2 + f y ^ 2) from h.mono fun _ hy => hy.symm)
  have hz := hc.unique (hasDerivAt_const x (1:ℝ))
  apply (eq_div_iff hn).2
  norm_num at hz
  nlinarith only [hz]

/-- Exercise 13(c): implicit differentiation of a cubic branch. -/
theorem exercise13_cubic {f : ℝ → ℝ} {x d : ℝ}
    (hf : HasDerivAt f d x) (h : ∀ᶠ y in 𝓝 x, f y ^ 3 - 3*f y = y) :
    d * (3*f x^2 - 3) = 1 := by
  have hdiff := (hf.pow 3).sub (hf.const_mul 3)
  have hc := hdiff.congr_of_eventuallyEq
    (show id =ᶠ[𝓝 x] (fun y => f y ^ 3 - 3*f y) from h.mono fun _ hy => hy.symm)
  have hz := hc.unique (hasDerivAt_id x)
  norm_num at hz
  nlinarith only [hz]

end Spivak.Calculus.Chapter12

open Set Function Filter Topology

namespace Spivak.Calculus.Chapter12

/-- An increasing and a decreasing function have at most one intersection. -/
theorem exercise22a {f g : ℝ → ℝ} (hf : StrictMono f) (hg : StrictAnti g)
    {x y : ℝ} (hx : f x = g x) (hy : f y = g y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact ((hf h).not_gt (by simpa only [← hx, ← hy] using hg h)).elim
  · exact h
  · exact ((hf h).not_gt (by simpa only [← hx, ← hy] using hg h)).elim

/-- Two continuous increasing functions whose intersections are precisely the integers. -/
theorem exercise22b :
    ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧ StrictMono f ∧ StrictMono g ∧
      ∀ x, f x = g x ↔ ∃ n : ℤ, (n : ℝ) = x := by
  let f : ℝ → ℝ := fun x => Real.pi * x
  let g : ℝ → ℝ := fun x => Real.pi * x + Real.sin (Real.pi * x) / 2
  have hf (x : ℝ) : HasDerivAt f Real.pi x := by
    simpa [f] using (hasDerivAt_id x).const_mul Real.pi
  have hg (x : ℝ) :
      HasDerivAt g (Real.pi + Real.cos (Real.pi * x) * Real.pi / 2) x := by
    simpa only [g, f] using (hf x).add (((Real.hasDerivAt_sin (f x)).comp x (hf x)).div_const 2)
  refine ⟨f, g, (show Differentiable ℝ f from fun x => (hf x).differentiableAt).continuous,
    (show Differentiable ℝ g from fun x => (hg x).differentiableAt).continuous,
    ?_, ?_, ?_⟩
  · intro x y h
    exact mul_lt_mul_of_pos_left h Real.pi_pos
  · apply strictMono_of_deriv_pos
    intro x
    rw [(hg x).deriv]
    have hcos : 0 ≤ Real.cos (Real.pi * x) + 1 := by linarith [Real.neg_one_le_cos (Real.pi * x)]
    nlinarith [mul_nonneg hcos Real.pi_pos.le, Real.pi_pos]
  · intro x
    change Real.pi*x = Real.pi*x + Real.sin (Real.pi*x)/2 ↔ _
    have he : (Real.pi*x = Real.pi*x + Real.sin (Real.pi*x)/2) ↔
        Real.sin (Real.pi*x) = 0 := by constructor <;> intro h <;> linarith
    rw [he, Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, mul_right_cancel₀ Real.pi_ne_zero (hn.trans (mul_comm _ _))⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n, mul_comm _ _⟩

/-- Continuous monotone functions with disjoint ranges. -/
theorem exercise22c :
    ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧ StrictMono f ∧ StrictAnti g ∧
      ∀ x, f x ≠ g x := by
  refine ⟨Real.exp, fun x => -Real.exp x, Real.continuous_exp, Real.continuous_exp.neg,
    fun _ _ h => Real.exp_lt_exp.mpr h, fun _ _ h => neg_lt_neg (Real.exp_lt_exp.mpr h), ?_⟩
  intro x h
  linarith [Real.exp_pos x]

/-- A continuous involution on the real line has a fixed point. -/
theorem exercise23a {f : ℝ → ℝ} (hc : Continuous f) (h : Involutive f) :
    ∃ x, f x = x := by
  have aux (a : ℝ) (ha : a ≤ f a) : ∃ x, f x = x := by
    have hk : Continuous (fun x => f x - x) := hc.sub continuous_id
    have hz : (0 : ℝ) ∈ Icc (f (f a) - f a) (f a - a) := by
      rw [h a]
      exact ⟨sub_nonpos.mpr ha, sub_nonneg.mpr ha⟩
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc' ha hk.continuousOn hz
    exact ⟨x, sub_eq_zero.mp hx⟩
  rcases le_total 0 (f 0) with h₀ | h₀
  · exact aux 0 h₀
  · exact aux (f 0) (by simpa only [h 0] using h₀)

/-- Every reflection across a point is an involution with that unique fixed point. -/
theorem exercise23b (a : ℝ) :
    Continuous (fun x : ℝ => 2*a-x) ∧ Involutive (fun x : ℝ => 2*a-x) ∧
      ∀ x : ℝ, 2*a-x=x ↔ x=a := by
  refine ⟨continuous_const.sub continuous_id, fun x => by ring, ?_⟩
  intro x
  constructor <;> intro h <;> linarith

/-- An increasing involution is the identity. -/
theorem exercise23c {f : ℝ → ℝ} (hf : StrictMono f) (h : Involutive f) :
    ∀ x, f x = x := by
  intro x
  rcases lt_trichotomy (f x) x with hx | hx | hx
  · have ht := hf hx
    rw [h x] at ht
    exact (hx.not_gt ht).elim
  · exact hx
  · have ht := hf hx
    rw [h x] at ht
    exact (hx.not_gt ht).elim

/-- Reflection across the antidiagonal produces a single-valued graph exactly
when the original graph is injective on its domain. -/
theorem exercise24 (f : ℝ → ℝ) (s : Set ℝ) :
    (∀ a b c : ℝ,
      (∃ x ∈ s, (a,b) = (-f x,-x)) →
      (∃ y ∈ s, (a,c) = (-f y,-y)) → b = c) ↔ InjOn f s := by
  constructor
  · intro h x hx y hy hxy
    have he : -x = -y := h (-f x) (-x) (-y) ⟨x,hx,rfl⟩ ⟨y,hy,by simp [hxy]⟩
    linarith
  · intro hf a b c hb hc
    obtain ⟨x,hx,hxx⟩ := hb
    obtain ⟨y,hy,hyy⟩ := hc
    have hfx := congrArg Prod.fst hxx
    have hfy := congrArg Prod.fst hyy
    change a = -f x at hfx
    change a = -f y at hfy
    have hxy := hf hx hy (by linarith : f x = f y)
    have hbx := congrArg Prod.snd hxx
    have hcy := congrArg Prod.snd hyy
    change b = -x at hbx
    change c = -y at hcy
    linarith

/-- A nondecreasing function that fails to increase strictly is constant on
a nondegenerate interval. -/
theorem exercise25a {f : ℝ → ℝ} (hm : Monotone f) (hs : ¬ StrictMono f) :
    ∃ a b : ℝ, a < b ∧ ∀ x ∈ Icc a b, f x = f a := by
  unfold StrictMono at hs
  push_neg at hs
  obtain ⟨a,b,hab,hf⟩ := hs
  exact ⟨a,b,hab,fun x hx => le_antisymm ((hm hx.2).trans hf) (hm hx.1)⟩

theorem exercise25b {f : ℝ → ℝ} (hm : Monotone f) (x : ℝ) : 0 ≤ deriv f x :=
  hm.deriv_nonneg

/-- Differentiability is explicit because Lean's totalized deriv returns zero
at points where a function has no derivative. -/
theorem exercise25c {f : ℝ → ℝ} (hd : Differentiable ℝ f)
    (hn : ∀ x, 0 ≤ deriv f x) : Monotone f :=
  monotone_of_deriv_nonneg hd hn

/-- A positive decreasing function has a continuous strictly decreasing
minorant that is asymptotically negligible relative to the original function. -/
theorem exercise26b {f : ℝ → ℝ} (hf : ∀ x, 0 < f x) (hm : Antitone f) :
    ∃ g : ℝ → ℝ, Continuous g ∧ StrictAnti g ∧ (∀ x, 0 < g x ∧ g x ≤ f x) ∧
      Tendsto (fun x => g x / f x) atTop (𝓝 0) := by
  let S (x : ℝ) := range (fun y : ℝ => f y + |x-y|)
  let m (x : ℝ) := sInf (S x)
  have hne (x : ℝ) : (S x).Nonempty := ⟨_, mem_range_self x⟩
  have hbd (x : ℝ) : BddBelow (S x) := by
    refine ⟨0, ?_⟩
    rintro z ⟨y,rfl⟩
    exact add_nonneg (hf y).le (abs_nonneg _)
  have hle (x y : ℝ) : m x ≤ f y + |x-y| := csInf_le (hbd x) (mem_range_self y)
  have hup (x : ℝ) : m x ≤ f x := by simpa using hle x x
  have hp (x : ℝ) : 0 < m x := by
    apply lt_of_lt_of_le (lt_min (hf (x+1)) zero_lt_one)
    apply le_csInf (hne x)
    rintro z ⟨y,rfl⟩
    by_cases hy : y ≤ x+1
    · linarith [min_le_left (f (x+1)) 1, hm hy, abs_nonneg (x-y)]
    · linarith [min_le_right (f (x+1)) 1, abs_nonneg (x-y), neg_le_abs (x-y), hf y]
  have htri (x y : ℝ) : m x - m y ≤ |x-y| := by
    have hh : m x - |x-y| ≤ m y := by
      apply le_csInf (hne y)
      rintro z ⟨t,rfl⟩
      have ht : |x-t| ≤ |x-y| + |y-t| := by
        have e : x-t = (x-y)+(y-t) := by ring
        simpa only [← e] using abs_add_le (x-y) (y-t)
      linarith [hle x t]
    linarith
  have hmc : Continuous m := by
    have hlip : LipschitzWith 1 m := LipschitzWith.of_dist_le_mul fun x y => by
      simp only [Real.dist_eq, NNReal.coe_one, one_mul]
      apply abs_le.mpr
      refine ⟨?_, htri x y⟩
      have hh := htri y x
      rw [abs_sub_comm y x] at hh
      linarith
    exact hlip.continuous
  have hma : Antitone m := by
    intro x y hxy
    apply le_csInf (hne x)
    rintro z ⟨t,rfl⟩
    have ht : t ≤ t+(y-x) := by linarith
    have hshift : y-(t+(y-x)) = x-t := by ring
    have hz := hle y (t+(y-x))
    rw [hshift] at hz
    linarith [hm ht]
  let q (x : ℝ) := (1+Real.exp x)⁻¹
  have hqp (x : ℝ) : 0 < q x := inv_pos.mpr (by positivity)
  have hq1 (x : ℝ) : q x ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.exp_pos x])
  have hqa : StrictAnti q := by
    intro x y h
    exact (inv_lt_inv₀ (show 0 < 1 + Real.exp y by positivity)
      (show 0 < 1 + Real.exp x by positivity)).mpr (by linarith [Real.exp_lt_exp.mpr h])
  have hqc : Continuous q := (continuous_const.add Real.continuous_exp).inv₀ (by intro x; exact ne_of_gt (show 0 < 1 + Real.exp x by positivity))
  refine ⟨fun x => m x * q x, hmc.mul hqc, ?_, ?_, ?_⟩
  · intro x y hxy
    exact (mul_le_mul_of_nonneg_right (hma hxy.le) (hqp y).le).trans_lt
      (mul_lt_mul_of_pos_left (hqa hxy) (hp x))
  · intro x
    refine ⟨mul_pos (hp x) (hqp x), ?_⟩
    calc m x * q x ≤ m x * 1 := mul_le_mul_of_nonneg_left (hq1 x) (hp x).le
         _ = m x := mul_one _
         _ ≤ f x := hup x
  · have htop : Tendsto (fun x : ℝ => 1 + Real.exp x) atTop atTop :=
      tendsto_atTop_mono (fun x => by linarith : ∀ x : ℝ, Real.exp x ≤ 1 + Real.exp x)
        Real.tendsto_exp_atTop
    have hqt : Tendsto q atTop (𝓝 0) := tendsto_inv_atTop_zero.comp htop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hqt ?_ ?_
    · intro x
      exact div_nonneg (mul_nonneg (hp x).le (hqp x).le) (hf x).le
    · intro x
      apply (div_le_iff₀ (hf x)).mpr
      rw [mul_comm (q x)]
      exact mul_le_mul_of_nonneg_right (hup x) (hqp x).le

theorem exercise26a {f : ℝ → ℝ} (hf : ∀ x, 0 < f x) (hm : StrictAnti f) :
    ∃ g : ℝ → ℝ, Continuous g ∧ StrictAnti g ∧ ∀ x, 0 < g x ∧ g x ≤ f x := by
  obtain ⟨g,hc,ha,hb,_⟩ := exercise26b hf hm.antitone
  exact ⟨g,hc,ha,hb⟩

end Spivak.Calculus.Chapter12

namespace Spivak.Calculus.Chapter12.Parametric

open Set Filter
open scoped Topology

theorem component_limits {α : Type*} {L : Filter α} {c : α → ℝ × ℝ} {p : ℝ × ℝ} :
    Tendsto c L (𝓝 p) ↔
      Tendsto (fun t => (c t).1) L (𝓝 p.1) ∧
      Tendsto (fun t => (c t).2) L (𝓝 p.2) :=
  ⟨fun h => ⟨h.fst_nhds, h.snd_nhds⟩, fun ⟨h₁,h₂⟩ => h₁.prodMk_nhds h₂⟩

theorem component_derivative {u v : ℝ → ℝ} {t du dv : ℝ}
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun x => (u x, v x)) (du,dv) t :=
  hu.prodMk hv

theorem curve_add {c e : ℝ → ℝ × ℝ} {t : ℝ} {dc de : ℝ × ℝ}
    (hc : HasDerivAt c dc t) (he : HasDerivAt e de t) :
    HasDerivAt (fun x => c x + e x) (dc + de) t :=
  hc.add he

theorem curve_smul {a : ℝ → ℝ} {c : ℝ → ℝ × ℝ} {t da : ℝ} {dc : ℝ × ℝ}
    (ha : HasDerivAt a da t) (hc : HasDerivAt c dc t) :
    HasDerivAt (fun x => a x • c x) (da • c t + a t • dc) t := by
  simpa only [add_comm] using ha.smul hc

theorem curve_reparametrize {p : ℝ → ℝ} {c : ℝ → ℝ × ℝ} {t dp : ℝ} {dc : ℝ × ℝ}
    (hp : HasDerivAt p dp t) (hc : HasDerivAt c dc (p t)) :
    HasDerivAt (c ∘ p) (dp • dc) t :=
  hc.scomp t hp

/-- Coordinate dot product for plane curves. -/
noncomputable def dot (p q : ℝ × ℝ) : ℝ := p.1*q.1 + p.2*q.2

/-- Coordinate determinant for plane curves. -/
noncomputable def det (p q : ℝ × ℝ) : ℝ := p.1*q.2 - p.2*q.1

theorem curve_dot {u v x y : ℝ → ℝ} {t du dv dx dy : ℝ}
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t)
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) :
    HasDerivAt (fun z => dot (u z,v z) (x z,y z))
      (dot (du,dv) (x t,y t) + dot (u t,v t) (dx,dy)) t := by
  convert (hu.mul hx).add (hv.mul hy) using 1
  simp only [dot]
  ring

theorem curve_det {u v x y : ℝ → ℝ} {t du dv dx dy : ℝ}
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t)
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) :
    HasDerivAt (fun z => det (u z,v z) (x z,y z))
      (det (du,dv) (x t,y t) + det (u t,v t) (dx,dy)) t := by
  convert (hu.mul hy).sub (hv.mul hx) using 1
  simp only [det]
  ring

/-- The tangent line to the graph in the two equivalent descriptions of exercise 1. -/
theorem exercise1_graph_tangent (f : ℝ → ℝ) (a d : ℝ) :
    (range fun x : ℝ => (x, f a + (x-a)*d)) =
      range fun s : ℝ => (a+s, f a + s*d) := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨x-a, ?_⟩
    apply Prod.ext <;> simp
  · rintro ⟨s,rfl⟩
    refine ⟨a+s, ?_⟩
    apply Prod.ext <;> simp

theorem exercise1_graph_velocity {f : ℝ → ℝ} {a d : ℝ} (hf : HasDerivAt f d a) :
    HasDerivAt (fun x => (x, f x)) (1,d) a :=
  (hasDerivAt_id a).prodMk hf

/-- Exercise 2: a zero-velocity parametrization of the graph of absolute value. -/
noncomputable def corner (t : ℝ) : ℝ × ℝ := (t * |t|, t^2)

theorem exercise2_graph (t : ℝ) : (corner t).2 = |(corner t).1| := by
  simp [corner, abs_mul, ← pow_two, sq_abs]

theorem exercise2_zero_velocity : HasDerivAt corner (0,0) 0 := by
  have hu : HasDerivAt (fun t : ℝ => t * |t|) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field]
    have hl : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
      have h : ContinuousAt (fun t : ℝ => |t|) 0 := continuous_abs.continuousAt
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ (0 : ℝ) := ht
    simp only [abs_zero, mul_zero, sub_zero]
    field_simp
  simpa [corner] using hu.prodMk ((hasDerivAt_id (0 : ℝ)).pow 2)

/-- Exercises 3(a,b): a parametric curve becomes a graph on an invertible
horizontal chart, and its slope is the quotient of the component velocities. -/
theorem exercise3_graph {u v g : ℝ → ℝ} (h : Function.LeftInverse g u) (t : ℝ) :
    (u t, v t) = (u t, (v ∘ g) (u t)) := by
  simp [h t]

theorem exercise3_slope {u v g : ℝ → ℝ} {t du dv : ℝ}
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) (hne : du ≠ 0)
    (hgt : g (u t) = t) (hg : ContinuousAt g (u t))
    (h : ∀ᶠ x in 𝓝 (u t), u (g x) = x) :
    HasDerivAt (v ∘ g) (dv / du) (u t) := by
  have hug : HasDerivAt u du (g (u t)) := hgt.symm ▸ hu
  have hd := hug.of_local_left_inverse hg hne h
  have hvg : HasDerivAt v dv (g (u t)) := hgt.symm ▸ hv
  simpa [div_eq_mul_inv] using hvg.comp (u t) hd

/-- Exercise 3(c): differentiate the local slope quotient and divide by
the horizontal velocity to recover the graph's second derivative. -/
theorem exercise3_second_derivative {u v f : ℝ → ℝ} {t du dv ddu ddv ddf : ℝ}
    (hu : HasDerivAt u du t) (hud : HasDerivAt (deriv u) ddu t)
    (hv : HasDerivAt v dv t) (hvd : HasDerivAt (deriv v) ddv t)
    (hf : HasDerivAt (deriv f) ddf (u t)) (hne : du ≠ 0)
    (h : (fun z => deriv v z / deriv u z) =ᶠ[𝓝 t] ((deriv f) ∘ u)) :
    ddf = (du*ddv-dv*ddu)/du^3 := by
  have hq := hvd.div hud (hu.deriv.symm ▸ hne)
  have hq' := hq.congr_of_eventuallyEq h.symm
  have he := (hf.comp t hu).unique hq'
  rw [hu.deriv, hv.deriv] at he
  apply (eq_div_iff (pow_ne_zero _ hne)).2
  calc
    ddf * du^3 = (ddf * du) * du^2 := by ring
    _ = du*ddv-dv*ddu := by rw [he]; field_simp

/-- Exercise 5: a local distance minimum makes the displacement orthogonal
to the tangent velocity. -/
theorem exercise5_min {u v : ℝ → ℝ} {t du dv x y : ℝ}
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t)
    (hm : IsLocalMin (fun z => (u z-x)^2+(v z-y)^2) t) :
    (u t-x)*du+(v t-y)*dv = 0 := by
  have hd := ((hu.sub_const x).pow 2).add ((hv.sub_const y).pow 2)
  have hz := hm.hasDerivAt_eq_zero hd
  norm_num at hz
  nlinarith

/-- Exercise 5: the same orthogonality holds at a local distance maximum. -/
theorem exercise5_max {u v : ℝ → ℝ} {t du dv x y : ℝ}
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t)
    (hm : IsLocalMax (fun z => (u z-x)^2+(v z-y)^2) t) :
    (u t-x)*du+(v t-y)*dv = 0 := by
  have hd := ((hu.sub_const x).pow 2).add ((hv.sub_const y).pow 2)
  have hz := hm.hasDerivAt_eq_zero hd
  norm_num at hz
  nlinarith

noncomputable def polar (f : ℝ → ℝ) (t : ℝ) : ℝ × ℝ :=
  (f t * Real.cos t, f t * Real.sin t)

/-- Exercise 6(a): the horizontal and vertical velocities, whose quotient is the slope. -/
theorem exercise6_polar_velocity {f : ℝ → ℝ} {t d : ℝ} (hf : HasDerivAt f d t) :
    HasDerivAt (polar f)
      (d * Real.cos t - f t * Real.sin t, d * Real.sin t + f t * Real.cos t) t := by
  convert (hf.mul (Real.hasDerivAt_cos t)).prodMk (hf.mul (Real.hasDerivAt_sin t)) using 1
  ext <;> ring

theorem exercise6_tangent_slope {f : ℝ → ℝ} {t d : ℝ} (hf : HasDerivAt f d t)
    (h : d * Real.cos t - f t * Real.sin t ≠ 0) :
    deriv (fun x => (polar f x).1) t ≠ 0 ∧
      deriv (fun x => (polar f x).2) t / deriv (fun x => (polar f x).1) t =
        (f t * Real.cos t + d * Real.sin t) / (-f t * Real.sin t + d * Real.cos t) := by
  have h₁ : HasDerivAt (fun x => (polar f x).1)
      (d * Real.cos t - f t * Real.sin t) t := by
    convert hf.mul (Real.hasDerivAt_cos t) using 1
    ring
  have h₂ : HasDerivAt (fun x => (polar f x).2)
      (d * Real.sin t + f t * Real.cos t) t := hf.mul (Real.hasDerivAt_sin t)
  rw [h₁.deriv, h₂.deriv]
  refine ⟨h, ?_⟩
  ring

/-- Exercise 6(b): at a zero of the radius, the velocity is radial. -/
theorem exercise6_origin {f : ℝ → ℝ} {t d : ℝ} (hf : HasDerivAt f d t) (ht : f t = 0) :
    HasDerivAt (polar f) (d * Real.cos t, d * Real.sin t) t := by
  simpa [ht] using exercise6_polar_velocity hf

noncomputable def cycloid (a t : ℝ) : ℝ × ℝ :=
  (a * (t - Real.sin t), a * (1 - Real.cos t))

/-- Exercise 8(b): compute the cycloid's velocity. -/
theorem exercise8_cycloid_velocity (a t : ℝ) :
    HasDerivAt (cycloid a) (a*(1-Real.cos t),a*Real.sin t) t := by
  convert (((hasDerivAt_id t).sub (Real.hasDerivAt_sin t)).const_mul a).prodMk
    (((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).const_mul a) using 1
  simp

theorem exercise8_horizontal_nondecreasing {a : ℝ} (ha : 0 ≤ a) :
    Monotone (fun t => (cycloid a t).1) := by
  have hd (t : ℝ) :
      HasDerivAt (fun x => (cycloid a x).1) (a*(1-Real.cos t)) t :=
    ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t)).const_mul a
  apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
  intro t
  rw [(hd t).deriv]
  exact mul_nonneg ha (sub_nonneg.mpr (Real.cos_le_one t))

/-- Exercise 9: a curve has a velocity collinear with its endpoint chord.
If the velocity vanishes, the determinant vanishes but no tangent is asserted. -/
theorem exercise9_chord {u v : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hdu : DifferentiableOn ℝ u (Ioo a b)) (hdv : DifferentiableOn ℝ v (Ioo a b)) :
    ∃ t ∈ Ioo a b, (v b-v a)*deriv u t = (u b-u a)*deriv v t :=
  exists_ratio_deriv_eq_ratio_slope u hab hu hdu v hv hdv

end Spivak.Calculus.Chapter12.Parametric
