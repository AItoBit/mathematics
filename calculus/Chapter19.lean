import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic

/-! # Spivak, Calculus, Chapter 19: Integration in Elementary Terms

Integration by parts and substitution, partial fractions, selected
exercises, and volume and surface integral models.
-/

section
open Set MeasureTheory intervalIntegral
open scoped Interval

namespace Spivak.Calculus.Chapter19

/-- An indefinite integral is represented by any genuine antiderivative. -/
def IsPrimitive (F f : ℝ → ℝ) : Prop := ∀ x, HasDerivAt F (f x) x

theorem continuous_integrand_has_primitive {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) :
    IsPrimitive (fun x => ∫ t in a..x, f t) f :=
  fun x => integral_hasDerivAt_right (hf.intervalIntegrable a x)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

theorem primitive_difference_constant {F G f : ℝ → ℝ}
    (hF : IsPrimitive F f) (hG : IsPrimitive G f) :
    ∀ x, F x = G x + (F 0 - G 0) := by
  have h (x : ℝ) : HasDerivAt (fun t => F t - G t) 0 x := by
    simpa only [sub_self] using (hF x).sub (hG x)
  intro x
  have he := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) x 0
  linarith only [he]

theorem primitive_add {F G f g : ℝ → ℝ} (hF : IsPrimitive F f) (hG : IsPrimitive G g) :
    IsPrimitive (fun x => F x + G x) (fun x => f x + g x) :=
  fun x => (hF x).add (hG x)

theorem primitive_const_mul {F f : ℝ → ℝ} (hF : IsPrimitive F f) (c : ℝ) :
    IsPrimitive (fun x => c * F x) (fun x => c * f x) :=
  fun x => (hF x).const_mul c

/-- Theorem 1, proved by integrating the product rule. The endpoints can
appear in either order. -/
theorem integration_by_parts {f g f' g' : ℝ → ℝ}
    (hf : IsPrimitive f f') (hg : IsPrimitive g g')
    (hf' : Continuous f') (hg' : Continuous g') (a b : ℝ) :
    (∫ x in a..b, f x * g' x) =
      f b*g b - f a*g a - ∫ x in a..b, f' x*g x := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hd : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have h₁ : IntervalIntegrable (fun x => f' x*g x) volume a b := (hf'.mul hd).intervalIntegrable a b
  have h₂ : IntervalIntegrable (fun x => f x*g' x) volume a b := (hc.mul hg').intervalIntegrable a b
  have h := integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ uIcc a b) => (hf x).mul (hg x)) (h₁.add h₂)
  change (∫ x in a..b, f' x*g x + f x*g' x) = f b*g b - f a*g a at h
  rw [intervalIntegral.integral_add h₁ h₂] at h
  linarith only [h]

/-- Indefinite integration by parts, expressed as a derivative identity. -/
theorem primitive_by_parts {f g f' g' A : ℝ → ℝ}
    (hf : IsPrimitive f f') (hg : IsPrimitive g g')
    (hA : IsPrimitive A (fun x => f' x*g x)) :
    IsPrimitive (fun x => f x*g x - A x) (fun x => f x*g' x) := by
  intro x
  convert ((hf x).mul (hg x)).sub (hA x) using 1
  ring

/-- Theorem 2, proved by applying the FTC to a primitive and its composition.
There is no monotonicity restriction on the inner function. -/
theorem substitution_formula {f g g' : ℝ → ℝ} (hf : Continuous f)
    (hg : IsPrimitive g g') (hg' : Continuous g') (a b : ℝ) :
    (∫ u in g a..g b, f u) = ∫ x in a..b, f (g x) * g' x := by
  let F : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, f t
  have hF : IsPrimitive F f := continuous_integrand_has_primitive hf 0
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hL := integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ uIcc (g a) (g b)) => hF x) (hf.intervalIntegrable _ _)
  have hR := integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ uIcc a b) => (hF (g x)).comp x (hg x))
    (((hf.comp hgc).mul hg').intervalIntegrable a b)
  exact hL.trans hR.symm

/-- The indefinite substitution rule, i.e. the chain rule for primitives. -/
theorem primitive_substitution {F f g g' : ℝ → ℝ}
    (hF : IsPrimitive F f) (hg : IsPrimitive g g') :
    IsPrimitive (fun x => F (g x)) (fun x => f (g x)*g' x) :=
  fun x => (hF (g x)).comp x (hg x)

/-- A worked example from the text: the primitive of exp times sine. -/
theorem primitive_exp_mul_sin :
    IsPrimitive (fun x => Real.exp x * (Real.sin x - Real.cos x)/2)
      (fun x => Real.exp x * Real.sin x) := by
  intro x
  convert ((Real.hasDerivAt_exp x).mul
    ((Real.hasDerivAt_sin x).sub (Real.hasDerivAt_cos x))).div_const 2 using 1
  simp only [Pi.sub_apply]
  ring

theorem integral_exp_mul_sin (a b : ℝ) :
    (∫ x in a..b, Real.exp x * Real.sin x) =
      Real.exp b * (Real.sin b - Real.cos b)/2 -
        Real.exp a * (Real.sin a - Real.cos a)/2 :=
  integral_eq_sub_of_hasDerivAt (fun x _ => primitive_exp_mul_sin x)
    ((Real.continuous_exp.mul Real.continuous_sin).intervalIntegrable a b)

/-- The arctangent primitive for a completed positive quadratic. -/
theorem primitive_completed_quadratic (u s : ℝ) (hs : s ≠ 0) (x : ℝ) :
    HasDerivAt (fun t => Real.arctan ((t-u)/s)/s) (1/((x-u)^2+s^2)) x := by
  have h := ((Real.hasDerivAt_arctan ((x-u)/s)).comp x
    (((hasDerivAt_id x).sub_const u).div_const s)).div_const s
  have hp : 0 < 1 + ((x-u)/s)^2 := by positivity
  have hq : 0 < (x-u)^2+s^2 := by
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hs)
  convert h using 1
  field_simp [hp.ne', hq.ne']
  ring

/-- The derivative identity behind reduction of repeated quadratic factors. -/
theorem quadratic_reduction_derivative (u s x : ℝ) (hs : s ≠ 0) (n : ℕ) :
    let Q := fun t : ℝ => (t-u)^2+s^2
    HasDerivAt (fun t => (t-u)/(Q t)^n)
      ((1-2*(n:ℝ))/(Q x)^n + 2*(n:ℝ)*s^2/(Q x)^(n+1)) x := by
  dsimp only
  let Q := fun t : ℝ => (t-u)^2+s^2
  have hQ : 0 < Q x :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hs)
  have hd : HasDerivAt Q (2*(x-u)) x := by
    simpa [Q] using (((hasDerivAt_id x).sub_const u).pow 2).add_const (s^2)
  have h := ((hasDerivAt_id x).sub_const u).div (hd.pow n) (pow_ne_zero _ hQ.ne')
  convert h using 1
  change (1-2*(n:ℝ))/(Q x)^n + 2*(n:ℝ)*s^2/(Q x)^(n+1) =
    (1 * Q x^n - (x-u) * ((n:ℝ) * Q x^(n-1) * (2*(x-u)))) / (Q x^n)^2
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel, pow_succ (Q x)]
    field_simp [hQ.ne', pow_ne_zero n hQ.ne']
    dsimp [Q]
    ring

/-- Reduction formula for the integral of a reciprocal quadratic power. -/
theorem quadratic_integral_reduction (u s a b : ℝ) (hs : s ≠ 0) {n : ℕ} (hn : 0 < n) :
    let Q := fun t : ℝ => (t-u)^2+s^2
    (∫ t in a..b, 1/(Q t)^(n+1)) =
      ((b-u)/(Q b)^n - (a-u)/(Q a)^n + (2*(n:ℝ)-1)*(∫ t in a..b, 1/(Q t)^n)) /
        (2*(n:ℝ)*s^2) := by
  dsimp only
  let Q := fun t : ℝ => (t-u)^2+s^2
  have hQ (x : ℝ) : Q x ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hs)).ne'
  have hc : Continuous Q := by dsimp [Q]; fun_prop
  have hcont (k : ℕ) : Continuous (fun x => 1/(Q x)^k) :=
    continuous_const.div (hc.pow k) (fun x => pow_ne_zero _ (hQ x))
  have h₁ : IntervalIntegrable (fun t => (1-2*(n:ℝ))*(1/(Q t)^n)) volume a b :=
    (continuous_const.mul (hcont n)).intervalIntegrable a b
  have h₂ : IntervalIntegrable (fun t => (2*(n:ℝ)*s^2)*(1/(Q t)^(n+1))) volume a b :=
    (continuous_const.mul (hcont (n+1))).intervalIntegrable a b
  have hd (x : ℝ) : HasDerivAt (fun t => (t-u)/(Q t)^n)
      ((1-2*(n:ℝ))*(1/(Q x)^n) + (2*(n:ℝ)*s^2)*(1/(Q x)^(n+1))) x := by
    simpa only [mul_one_div] using quadratic_reduction_derivative u s x hs n
  have h := integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ uIcc a b) => hd x) (h₁.add h₂)
  change (∫ t in a..b, (1-2*(n:ℝ))*(1/(Q t)^n) +
    (2*(n:ℝ)*s^2)*(1/(Q t)^(n+1))) = (b-u)/(Q b)^n-(a-u)/(Q a)^n at h
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  have hcoef : 2*(n:ℝ)*s^2 ≠ 0 := by positivity
  apply (eq_div_iff hcoef).mpr
  linarith only [h]

/-- The worked example with linear numerator over an irreducible quadratic. -/
theorem primitive_linear_over_quadratic (x : ℝ) :
    HasDerivAt (fun t => Real.log (t^2+2*t+2)/2 + 2*Real.arctan (t+1))
      ((x+3)/(x^2+2*x+2)) x := by
  have hp : 0 < x^2+2*x+2 := by nlinarith [sq_nonneg (x+1)]
  have hq : HasDerivAt (fun t : ℝ => t^2+2*t+2) (2*x+2) x := by
    convert ((((hasDerivAt_id x).pow 2).add
      ((hasDerivAt_id x).const_mul 2)).add_const 2) using 1
    norm_num
  have hL := ((Real.hasDerivAt_log hp.ne').comp x hq).div_const 2
  have hA := ((Real.hasDerivAt_arctan (x+1)).comp x
    ((hasDerivAt_id x).add_const 1)).const_mul 2
  convert hL.add hA using 1
  have hEq : 1 + (x+1)^2 = x^2+2*x+2 := by ring
  simp only [hEq, mul_one]
  field_simp
  ring

end Spivak.Calculus.Chapter19
end

section
open Polynomial
open scoped BigOperators

namespace Spivak.Calculus.Chapter19.Algebra

/-- A monic irreducible real polynomial is linear or a monic quadratic
with strictly negative discriminant. -/
theorem real_irreducible_shape {p : ℝ[X]} (hp : Irreducible p) (hm : p.Monic) :
    (∃ a : ℝ, p = X - C a) ∨
      (∃ b c : ℝ, b^2 - 4*c < 0 ∧ p = X^2 + C b * X + C c) := by
  have hpos : 0 < p.natDegree := by
    have h := Polynomial.degree_pos_of_irreducible hp
    rw [degree_eq_natDegree hp.ne_zero] at h
    exact_mod_cast h
  have ht : p.natDegree = 1 ∨ p.natDegree = 2 := by
    have h := hp.natDegree_le_two
    omega
  rcases ht with h | h
  · left
    refine ⟨-p.coeff 0, ?_⟩
    have hr := p.as_sum_range_C_mul_X_pow
    rw [h] at hr
    have hc : p.coeff 1 = 1 := by simpa [← h, coeff_natDegree] using hm
    simpa [hc, Finset.sum_range_succ, sub_eq_add_neg, add_comm] using hr
  · right
    let b := p.coeff 1
    let c := p.coeff 0
    have hshape : p = X^2 + C b * X + C c := by
      have hr := p.as_sum_range_C_mul_X_pow
      rw [h] at hr
      have hc : p.coeff 2 = 1 := by simpa [← h, coeff_natDegree] using hm
      simpa [hc, b, c, Finset.sum_range_succ, add_left_comm, add_comm] using hr
    refine ⟨b,c,?_ ,hshape⟩
    by_contra! hh
    let z := (-b + Real.sqrt (b^2 - 4*c))/2
    have hz : p.eval z = 0 := by
      rw [hshape]
      simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
      dsimp [z]
      nlinarith [Real.sq_sqrt hh]
    exact hp.not_isRoot_of_natDegree_ne_one (by omega) hz

/-- A monic real polynomial factors into monic linear and irreducible quadratic
polynomials. The multiset stores multiplicities. -/
theorem real_monic_factorization (q : ℝ[X]) (hq : q.Monic) :
    ∃ s : Multiset ℝ[X], s.prod = q ∧ ∀ p ∈ s, Irreducible p ∧
      ((∃ a : ℝ, p = X - C a) ∨
        (∃ b c : ℝ, b^2 - 4*c < 0 ∧ p = X^2 + C b * X + C c)) := by
  classical
  refine ⟨UniqueFactorizationMonoid.normalizedFactors q, ?_, ?_⟩
  · simpa [hq.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors q
  · intro p hp
    obtain ⟨hi, hm, _⟩ := (Polynomial.mem_normalizedFactors_iff hq.ne_zero).mp hp
    exact ⟨hi, real_irreducible_shape hi hm⟩

/-- The decomposition over pairwise coprime monic factor powers, with one
proper numerator per block. -/
theorem partial_fraction_blocks (p : ℝ[X]) {ι : Type*} (s : Finset ι)
    (g : ι → ℝ[X]) (n : ι → ℕ)
    (hm : ∀ i ∈ s, (g i).Monic) (hc : Set.Pairwise ↑s fun i j => IsCoprime (g i) (g j)) :
    ∃ (q : ℝ[X]) (r : ι → ℝ[X]), (∀ i ∈ s, (r i).degree < ((g i)^(n i)).degree) ∧
      ((algebraMap ℝ[X] (FractionRing ℝ[X]) p) /
        ∏ i ∈ s, algebraMap ℝ[X] (FractionRing ℝ[X]) (g i ^ n i)) =
        algebraMap ℝ[X] (FractionRing ℝ[X]) q +
        ∑ i ∈ s, algebraMap ℝ[X] (FractionRing ℝ[X]) (r i) /
          algebraMap ℝ[X] (FractionRing ℝ[X]) (g i^n i) := by
  exact div_eq_quo_add_sum_rem_div ℝ (FractionRing ℝ[X]) p
    (fun i hi => (hm i hi).pow _) (fun i hi j hj hij => (hc hi hj hij).pow)

/-- Refinement of one proper block into fractions over successive powers.
Every numerator has degree below the degree of the base factor. -/
theorem partial_fraction_single_power {p g : ℝ[X]} (hg : g.Monic) (n : ℕ)
    (hp : p.degree < (g^n).degree) :
    ∃ r : ℕ → ℝ[X], (∀ k < n, (r k).degree < g.degree) ∧
      algebraMap ℝ[X] (FractionRing ℝ[X]) p /
        (algebraMap ℝ[X] (FractionRing ℝ[X]) g)^n =
      ∑ k ∈ Finset.range n, algebraMap ℝ[X] (FractionRing ℝ[X]) (r k) /
        (algebraMap ℝ[X] (FractionRing ℝ[X]) g)^(k+1) := by
  let F := algebraMap ℝ[X] (FractionRing ℝ[X])
  have hg' : F g ≠ 0 := (map_ne_zero_iff F (IsFractionRing.injective _ _)).mpr hg.ne_zero
  induction n generalizing p with
  | zero =>
    have hp0 : p = 0 := by
      by_contra hp'
      simp [degree_eq_natDegree hp'] at hp
    refine ⟨fun _ => 0, by simp, ?_⟩
    simp [hp0]
  | succ n ih =>
    have hdeg : (p /ₘ g).degree < (g^n).degree := by
      by_cases h : g.degree ≤ p.degree
      · apply (WithBot.add_lt_add_iff_left (degree_ne_bot.mpr hg.ne_zero)).mp
        rw [degree_add_divByMonic hg h, ← degree_mul, ← pow_succ']
        exact hp
      · rw [(divByMonic_eq_zero_iff hg).mpr (lt_of_not_ge h), degree_zero]
        exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr (pow_ne_zero _ hg.ne_zero))
    obtain ⟨r, hr, he⟩ := ih hdeg
    let r' := fun k => if k = n then p %ₘ g else r k
    refine ⟨r', ?_, ?_⟩
    · intro k hk
      by_cases h : k = n
      · simpa [r', h] using degree_modByMonic_lt p hg
      · simpa [r', h] using hr k (by omega)
    change F p / (F g)^(n+1) = ∑ k ∈ Finset.range (n+1), F (r' k) / (F g)^(k+1)
    rw [Finset.sum_range_succ]
    have he' : (∑ k ∈ Finset.range n, F (r' k) / (F g)^(k+1)) =
        ∑ k ∈ Finset.range n, F (r k) / (F g)^(k+1) := by
      apply Finset.sum_congr rfl
      intro k hk
      have h := (Finset.mem_range.mp hk).ne
      simp [r', h]
    change F (p /ₘ g) / (F g)^n = ∑ k ∈ Finset.range n, F (r k) / (F g)^(k+1) at he
    rw [he', ← he]
    simp only [r', if_pos rfl]
    have heq : F p = F (p %ₘ g) + F g * F (p /ₘ g) := by
      rw [← map_mul, ← map_add, modByMonic_add_div p hg]
    rw [heq, pow_succ]
    field_simp [hg']
    ring

/-- Distinct monic linear and quadratic factors with their multiplicities. -/
theorem real_monic_factorization_powers (q : ℝ[X]) (hq : q.Monic) :
    ∃ (s : Finset ℝ[X]) (n : ℝ[X] → ℕ), q = ∏ g ∈ s, g^(n g) ∧
      (∀ g ∈ s, g.Monic ∧ 0 < n g ∧
        ((∃ a : ℝ, g = X - C a) ∨
          (∃ b c : ℝ, b^2 - 4*c < 0 ∧ g = X^2 + C b * X + C c))) ∧
      Set.Pairwise (↑s : Set ℝ[X]) IsCoprime := by
  classical
  let f := UniqueFactorizationMonoid.normalizedFactors q
  have hf : f.prod = q := by
    simpa [hq.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors q
  have hmem (g : ℝ[X]) (hg : g ∈ f.toFinset) : Irreducible g ∧ g.Monic :=
    let h := (Polynomial.mem_normalizedFactors_iff hq.ne_zero).mp (Multiset.mem_toFinset.mp hg)
    ⟨h.1,h.2.1⟩
  refine ⟨f.toFinset, fun g => f.count g, hf.symm.trans (Finset.prod_multiset_count f), ?_, ?_⟩
  · intro g hg
    obtain ⟨gi, gm⟩ := hmem g hg
    exact ⟨gm, Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hg), real_irreducible_shape gi gm⟩
  · intro p hp r hr hne
    obtain ⟨pi, pm⟩ := hmem p hp
    obtain ⟨ri, rm⟩ := hmem r hr
    rcases pi.isCoprime_or_dvd r with hc | hd
    · exact hc
    · exact (hne (eq_of_monic_of_associated pm rm (pi.associated_of_dvd ri hd))).elim

/-- Full partial fractions for a product of distinct coprime monic factor powers.
The polynomial part accounts for numerators at least as large as the denominator. -/
theorem partial_fractions_factor_powers (p : ℝ[X]) {ι : Type*} (s : Finset ι)
    (g : ι → ℝ[X]) (n : ι → ℕ) (hm : ∀ i ∈ s, (g i).Monic)
    (hc : Set.Pairwise ↑s fun i j => IsCoprime (g i) (g j)) :
    ∃ (q : ℝ[X]) (r : ι → ℕ → ℝ[X]),
      (∀ i ∈ s, ∀ k < n i, (r i k).degree < (g i).degree) ∧
      (algebraMap ℝ[X] (FractionRing ℝ[X]) p /
        ∏ i ∈ s, algebraMap ℝ[X] (FractionRing ℝ[X]) (g i ^ n i)) =
        algebraMap ℝ[X] (FractionRing ℝ[X]) q +
        ∑ i ∈ s, ∑ k ∈ Finset.range (n i),
          algebraMap ℝ[X] (FractionRing ℝ[X]) (r i k) /
          (algebraMap ℝ[X] (FractionRing ℝ[X]) (g i))^(k+1) := by
  classical
  obtain ⟨q,u,hd,he⟩ := partial_fraction_blocks p s g n hm hc
  have h (i : ι) (hi : i ∈ s) := partial_fraction_single_power (hm i hi) (n i) (hd i hi)
  choose v hv using h
  let r := fun i => if hi : i ∈ s then v i hi else fun _ => 0
  refine ⟨q,r, ?_, ?_⟩
  · intro i hi k hk
    simpa [r,hi] using (hv i hi).1 k hk
  · rw [he]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simpa [r,hi] using (hv i hi).2

/-- The worked example with the numerator obtained by expanding the stated
partial fractions. This corrects the inconsistent printed numerators. -/
theorem worked_partial_fractions (x : ℝ) (hx : x ≠ 1) :
    (2*x^7 + 8*x^6 + 13*x^5 + 20*x^4 + 17*x^3 + 16*x^2 + 7*x + 7) /
        ((x^2+x+1)^2*(x^2+2*x+2)*(x-1)^2) =
      1/(x-1) + 2/(x-1)^2 + 1/(x^2+x+1)^2 + (x+3)/(x^2+2*x+2) := by
  have h1 : x^2 + x + 1 ≠ 0 := (show 0 < x^2 + x + 1 by nlinarith [sq_nonneg (x+1/2)]).ne'
  have h2 : x^2 + 2*x + 2 ≠ 0 := (show 0 < x^2 + 2*x + 2 by nlinarith [sq_nonneg (x+1)]).ne'
  let l := x-1
  let q := x^2+x+1
  let r := x^2+2*x+2
  change _ / (q^2*r*l^2) = 1/l + 2/l^2 + 1/q^2 + (x+3)/r
  have hl : l ≠ 0 := sub_ne_zero.mpr hx
  have hq : q ≠ 0 := h1
  have hr : r ≠ 0 := h2
  field_simp [hl,hq,hr]
  dsimp [l,q,r]
  ring

end Spivak.Calculus.Chapter19.Algebra
end

section
open Set Real intervalIntegral MeasureTheory

namespace Spivak.Calculus.Chapter19.Exercises

/-- Exercise 1(v): the tangent-squared primitive away from the poles. -/
theorem exercise1v {x : ℝ} (hx : cos x ≠ 0) :
    HasDerivAt (fun t => tan t-t) (tan x^2) x := by
  convert (Real.hasDerivAt_tan hx).sub (hasDerivAt_id x) using 1
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq x]

/-- Exercise 1(vi), for nonzero scale. -/
theorem exercise1vi (a x : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun t => arctan (t/a)/a) (1/(a^2+x^2)) x := by
  convert ((Real.hasDerivAt_arctan (x/a)).comp x ((hasDerivAt_id x).div_const a)).div_const a using 1
  dsimp
  have hp : a^2+x^2 ≠ 0 := (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg x)).ne'
  have hq : 1+(x/a)^2 ≠ 0 := by positivity
  field_simp

/-- Exercise 1(ix), after polynomial division. -/
theorem exercise1ix {x : ℝ} (hx : x+1 ≠ 0) :
    HasDerivAt (fun t => 4*t^2-2*t+6*log (t+1)) ((8*x^2+6*x+4)/(x+1)) x := by
  have hlog := ((hasDerivAt_id x).add_const 1).log hx
  convert ((((hasDerivAt_id x).pow 2).const_mul 4).sub ((hasDerivAt_id x).const_mul 2)).add
    (hlog.const_mul 6) using 1
  simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

/-- Exercise 2(i). -/
theorem exercise2i (x : ℝ) :
    HasDerivAt (fun t => -cos (exp t)) (exp x * sin (exp x)) x := by
  convert ((Real.hasDerivAt_cos (exp x)).comp x (Real.hasDerivAt_exp x)).neg using 1
  ring

/-- Exercise 2(ii). -/
theorem exercise2ii (x : ℝ) :
    HasDerivAt (fun t : ℝ => -exp (-t^2)/2) (x*exp (-x^2)) x := by
  convert (((hasDerivAt_id x).pow 2).neg.exp.neg).div_const 2 using 1
  norm_num
  ring

/-- Exercise 2(iii). -/
theorem exercise2iii {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => (log t)^2/2) (log x/x) x := by
  convert ((Real.hasDerivAt_log hx.ne').pow 2).div_const 2 using 1
  norm_num
  ring

/-- Exercise 2(iv). -/
theorem exercise2iv (x : ℝ) :
    HasDerivAt (fun t => -(exp t+1)⁻¹) (exp x/(exp (2*x)+2*exp x+1)) x := by
  have hn : exp x + 1 ≠ 0 := by positivity
  convert (((Real.hasDerivAt_exp x).add_const 1).inv hn).neg using 1
  rw [show (2:ℝ)*x = x+x by ring, Real.exp_add]
  have he : exp x * exp x + 2 * exp x + 1 = (exp x+1)^2 := by ring
  simp [he, neg_div]

/-- Exercise 2(v). -/
theorem exercise2v (x : ℝ) :
    HasDerivAt (fun t => exp (exp t)) (exp (exp x) * exp x) x :=
  (Real.hasDerivAt_exp x).exp

/-- Exercise 2(vi). -/
theorem exercise2vi {x : ℝ} (hx : x^2 < 1) :
    HasDerivAt (fun t : ℝ => arcsin (t^2)/2) (x/√(1-x^4)) x := by
  have hn : x^2 ≠ -1 := by nlinarith [sq_nonneg x]
  have hd : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
    simpa using (hasDerivAt_id x).pow 2
  have hc := HasDerivAt.comp x (h := fun t : ℝ => t^2)
    (Real.hasDerivAt_arcsin (x := x^2) hn hx.ne) hd
  convert hc.div_const 2 using 1
  change x / √(1-x^4) = (1 / √(1-(x^2)^2) * (2*x)) / 2
  rw [← pow_mul]
  ring

/-- Exercise 2(ix). -/
theorem exercise2ix {x : ℝ} (hx : 0 < cos x) :
    HasDerivAt (fun t => -(log (cos t))^2/2) (log (cos x)*tan x) x := by
  convert ((((Real.hasDerivAt_cos x).log hx.ne').pow 2).neg.div_const 2) using 1
  rw [Real.tan_eq_sin_div_cos]
  norm_num
  ring

/-- Exercise 3(i). -/
theorem exercise3i (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t^2-2*t+2)*exp t) (x^2*exp x) x := by
  convert (((((hasDerivAt_id x).pow 2).sub ((hasDerivAt_id x).const_mul 2)).add_const 2).mul
    (Real.hasDerivAt_exp x)) using 1
  norm_num
  ring

/-- Exercise 3(iv). -/
theorem exercise3iv (x : ℝ) :
    HasDerivAt (fun t : ℝ => (2-t^2)*cos t+2*t*sin t) (x^2*sin x) x := by
  convert (((((hasDerivAt_id x).pow 2).const_sub 2).mul (Real.hasDerivAt_cos x))).add
    ((((hasDerivAt_id x).const_mul 2)).mul (Real.hasDerivAt_sin x)) using 1
  norm_num
  ring

/-- Exercise 6(i): explicit partial fractions wherever the denominator is nonzero. -/
theorem exercise6i_partialFractions {x : ℝ} (h₁ : x ≠ 1) (h₂ : x ≠ -1) :
    (2*x^2+7*x-1)/(x^3+x^2-x-1) = 3/(x+1)^2+2/(x-1) := by
  have hplus : x+1 ≠ 0 := by exact fun h => h₂ (by linarith)
  have hminus : x-1 ≠ 0 := sub_ne_zero.mpr h₁
  rw [show x^3+x^2-x-1 = (x+1)^2*(x-1) by ring]
  field_simp
  ring

/-- Exercise 6(v). -/
theorem exercise6v (x : ℝ) :
    HasDerivAt (fun t : ℝ => log (t^2+1)/2+4*arctan t) ((x+4)/(x^2+1)) x := by
  have hq : 0 < x^2+1 := by positivity
  have hl := ((((hasDerivAt_id x).pow 2).add_const 1).log hq.ne').div_const 2
  convert hl.add ((Real.hasDerivAt_arctan x).const_mul 4) using 1
  norm_num
  rw [add_comm 1 (x^2)]
  field_simp

/-- Exercise 13: the antiderivative is unchanged up to a constant. -/
theorem exercise13 (C x : ℝ) :
    HasDerivAt (fun t => exp t*(sin t-cos t)/2+C) (exp x*sin x) x := by
  convert (((Real.hasDerivAt_exp x).mul ((Real.hasDerivAt_sin x).sub (Real.hasDerivAt_cos x))).div_const 2).add_const C using 1
  simp only [Pi.sub_apply]
  ring

/-- Exercise 15(a). -/
theorem exercise15a {x : ℝ} (h₁ : -1 < x) (h₂ : x < 1) :
    HasDerivAt (fun t : ℝ => t*arcsin t+√(1-t^2)) (arcsin x) x := by
  have hp : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr h₂) (show 0 < 1+x by linarith)]
  have hs : √(1-x^2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  convert ((hasDerivAt_id x).mul (Real.hasDerivAt_arcsin h₁.ne' h₂.ne)).add
    ((((hasDerivAt_id x).pow 2).const_sub 1).sqrt hp.ne') using 1
  norm_num
  field_simp
  ring

/-- Exercise 20, the sine power reduction formula. -/
theorem exercise20_sine_reduction (a b : ℝ) (n : ℕ) :
    (∫ x in a..b, sin x ^ (n + 2)) =
      (sin a ^ (n + 1) * cos a - sin b ^ (n + 1) * cos b) / (n + 2) +
        (n + 1) / (n + 2) * ∫ x in a..b, sin x ^ n :=
  integral_sin_pow n

/-- Exercise 20, the cosine power reduction formula. -/
theorem exercise20_cosine_reduction (a b : ℝ) (n : ℕ) :
    (∫ x in a..b, cos x ^ (n + 2)) =
      (cos b ^ (n + 1) * sin b - cos a ^ (n + 1) * sin a) / (n + 2) +
        (n + 1) / (n + 2) * ∫ x in a..b, cos x ^ n :=
  integral_cos_pow n

/-- Exercise 12(a): the partial-fraction form of an antiderivative of secant. -/
theorem exercise12a {x : ℝ} (hx : cos x ≠ 0) :
    HasDerivAt (fun t => (log (1+sin t)-log (1-sin t))/2) (1/cos x) x := by
  have hpy := Real.sin_sq_add_cos_sq x
  have hc : 0 < cos x ^ 2 := sq_pos_of_ne_zero hx
  have hp : 1 + sin x ≠ 0 := by
    intro h
    have hs : sin x = -1 := by linarith
    rw [hs] at hpy
    nlinarith
  have hm : 1 - sin x ≠ 0 := by
    intro h
    have hs : sin x = 1 := by linarith
    rw [hs] at hpy
    nlinarith
  convert (((Real.hasDerivAt_sin x).const_add 1).log hp).sub
    (((Real.hasDerivAt_sin x).const_sub 1).log hm) |>.div_const 2 using 1
  field_simp
  nlinarith only [hpy]

/-- Exercise 21(a), using integration by parts. -/
theorem exercise21a (a b : ℝ) (n : ℕ) :
    (∫ x in a..b, x^(n+1) * exp x) =
      b^(n+1)*exp b-a^(n+1)*exp a -
        (n+1) * ∫ x in a..b, x^n*exp x := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t^(n+1)) ((n+1:ℝ)*x^n) x := by
    simpa using (hasDerivAt_id x).pow (n+1)
  have hc : Continuous (fun x : ℝ => (n+1:ℝ)*x^n) := by fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hd x) (fun x _ => Real.hasDerivAt_exp x)
    (hc.intervalIntegrable a b) (Real.continuous_exp.intervalIntegrable a b)
  convert h using 2
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  ring

/-- Exercise 6(i): a primitive on each interval avoiding the poles. -/
theorem exercise6i_primitive {x : ℝ} (h₁ : x ≠ 1) (h₂ : x ≠ -1) :
    HasDerivAt (fun t : ℝ => -3/(t+1)+2*log (t-1))
      ((2*x^2+7*x-1)/(x^3+x^2-x-1)) x := by
  have hp : x+1 ≠ 0 := fun h => h₂ (by linarith)
  have hm : x-1 ≠ 0 := sub_ne_zero.mpr h₁
  have hlog := (((hasDerivAt_id x).sub_const 1).log hm).const_mul 2
  have hinv := ((hasDerivAt_const x (-3:ℝ)).div ((hasDerivAt_id x).add_const 1) hp)
  rw [exercise6i_partialFractions h₁ h₂]
  convert hinv.add hlog using 1
  simp [div_eq_mul_inv, mul_comm]

/-- Exercise 21(b), for endpoints in the positive log domain. -/
theorem exercise21b {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (∫ x in a..b, (log x)^(n+1)) =
      b*(log b)^(n+1)-a*(log a)^(n+1) -
        (n+1) * ∫ x in a..b, (log x)^n := by
  have hpos : ∀ x ∈ uIcc a b, 0 < x := fun x hx =>
    (lt_min ha hb).trans_le hx.1
  have hlog : ContinuousOn log (uIcc a b) :=
    Real.continuousOn_log.mono fun x hx => (hpos x hx).ne'
  have hd (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun t => (log t)^(n+1)) ((n+1:ℝ)*(log x)^n*x⁻¹) x := by
    simpa using (Real.hasDerivAt_log (hpos x hx).ne').pow (n+1)
  have hd₀ : ContinuousOn (fun t : ℝ => (n+1:ℝ)*(log t)^n*t⁻¹) (uIcc a b) :=
    (continuousOn_const.mul (hlog.pow n)).mul (continuousOn_id.inv₀ fun x hx =>
      (hpos x hx).ne')
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hasDerivAt_id x) hd continuousOn_const.intervalIntegrable hd₀.intervalIntegrable
  rw [← intervalIntegral.integral_const_mul]
  have he : (∫ x in a..b, x * ((n+1:ℝ)*(log x)^n*x⁻¹)) =
      (∫ x in a..b, (n+1:ℝ)*(log x)^n) := by
    apply intervalIntegral.integral_congr
    intro x hx
    field_simp [(hpos x hx).ne']
  simp only [id_eq, one_mul] at h
  rw [he] at h
  linarith

/-- Exercise 23, by reflection of the integration variable. -/
theorem exercise23 (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x in a..b, f x) = ∫ x in a..b, f (a+b-x) := by
  rw [intervalIntegral.integral_comp_sub_left f (a+b)]
  congr 1 <;> ring

/-- Exercise 24 in its vertical-slice form. -/
theorem exercise24 {r : ℝ} (hr : 0 < r) :
    2*(∫ x in -r..r, √(r^2-x^2)) = π*r^2 := by
  have he : (fun x : ℝ => √(r^2-x^2)) =
      (fun x : ℝ => r * √(1-(x/r)^2)) := by
    funext x
    rw [show r^2-x^2 = r^2*(1-(x/r)^2) by field_simp]
    rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  rw [he, intervalIntegral.integral_const_mul]
  have hi := intervalIntegral.integral_comp_div (f := fun x : ℝ => √(1-x^2))
    (a := -r) (b := r) hr.ne'
  rw [neg_div, div_self hr.ne', integral_sqrt_one_sub_sq] at hi
  rw [hi, smul_eq_mul]
  ring

end Spivak.Calculus.Chapter19.Exercises
end

section
open Set Filter MeasureTheory intervalIntegral
open scoped Topology Interval BigOperators

namespace Spivak.Calculus.Chapter19.Exercises

/-- Exercise 33. Integration by parts gives a frequency-independent bound
on the numerator after extracting one inverse frequency. -/
theorem riemann_lebesgue_sin_of_continuous_derivative {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hc' : ContinuousOn f' (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) :
    Tendsto (fun L : ℝ => ∫ t in a..b, f t * Real.sin (L*t)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (continuous_abs.comp_continuousOn hc')
  let N := fun L : ℝ => -(f b * Real.cos (L*b)) + f a * Real.cos (L*a) +
    (∫ t in a..b, f' t * Real.cos (L*t))
  have hN : ∀ L : ℝ, |N L| ≤ |f b| + |f a| + B*(b-a) := by
    intro L
    have hb : |f b * Real.cos (L*b)| ≤ |f b| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have ha : |f a * Real.cos (L*a)| ≤ |f a| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hi : |∫ t in a..b, f' t * Real.cos (L*t)| ≤ B*(b-a) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := B)
        (f := fun t => f' t * Real.cos (L*t)) (fun t ht => by
          rw [uIoc_of_le hab] at ht
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
            (hB (mem_image_of_mem _ (Ioc_subset_Icc_self ht))))
      simpa [Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hab)] using h
    dsimp [N]
    calc
      _ ≤ |-(f b * Real.cos (L*b)) + f a * Real.cos (L*a)| +
          |∫ t in a..b, f' t * Real.cos (L*t)| := abs_add_le _ _
      _ ≤ _ := add_le_add ((abs_add_le _ _).trans (by simpa only [abs_neg] using add_le_add hb ha)) hi
  have hlim := bdd_le_mul_tendsto_zero' (|f b| + |f a| + B*(b-a))
    (Eventually.of_forall hN) tendsto_inv_atTop_zero
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  let v := fun x : ℝ => -Real.cos (L*x)
  have hv (t : ℝ) : HasDerivAt v (L*Real.sin (L*t)) t := by
    have h := ((Real.hasDerivAt_cos (L*t)).comp t
      ((hasDerivAt_id t).const_mul L)).neg
    convert h using 1
    simp [mul_comm]
  have hcont : Continuous v := by dsimp [v]; fun_prop
  have hcont' : Continuous (fun t : ℝ => L*Real.sin (L*t)) := by fun_prop
  have hparts := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (by simpa only [uIcc_of_le hab] using hc)
    hcont.continuousOn (by simpa [min_eq_left hab, max_eq_right hab] using hd)
    (fun t _ => hv t) (hc'.intervalIntegrable_of_Icc hab) (hcont'.intervalIntegrable a b)
  dsimp [v] at hparts
  have he₁ : (fun t => f t * (L*Real.sin (L*t))) = fun t => L*(f t*Real.sin (L*t)) := by
    funext t
    ring
  have he₂ : (fun t => f' t * -Real.cos (L*t)) = fun t => -(f' t*Real.cos (L*t)) := by
    funext t
    ring
  rw [he₁, he₂, intervalIntegral.integral_const_mul, intervalIntegral.integral_neg] at hparts
  change N L * L⁻¹ = _
  have heq : L * (∫ t in a..b, f t * Real.sin (L*t)) = N L := by
    dsimp [N]
    linarith [hparts]
  rw [← heq]
  field_simp

/-- Exercise 37(a): the improper logarithm integral at zero, and convergence
of the truncated integrals to its value. -/
theorem log_integral_at_zero :
    (∫ x in (0:ℝ)..1, Real.log x) = -1 ∧
      Tendsto (fun a : ℝ => ∫ x in a..1, Real.log x) (𝓝[>] 0) (𝓝 (-1)) := by
  constructor
  · rw [integral_log]
    simp
  · have hlog : Tendsto (fun a : ℝ => a * Real.log a) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have hid : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h := ((hlog.neg.add hid).const_add (-1 : ℝ))
    simp only [neg_zero, add_zero] at h
    apply h.congr
    intro a
    rw [integral_log, Real.log_one]
    ring

/-- Exercise 37(b,e): integrability and evaluation of the logarithmic sine integral. -/
theorem log_sine_integral :
    IntervalIntegrable (fun x : ℝ => Real.log (Real.sin x)) volume 0 Real.pi ∧
    (∫ x in (0:ℝ)..Real.pi, Real.log (Real.sin x)) = -Real.log 2 * Real.pi :=
  ⟨intervalIntegrable_log_sin, integral_log_sin_zero_pi⟩

/-- Exercise 38. Pass to the limit in finite integration by parts. -/
theorem improper_integration_by_parts {u v u' v' : ℝ → ℝ} {a L M : ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hv : ∀ x, HasDerivAt v (v' x) x)
    (hu' : ∀ b, IntervalIntegrable u' volume a b)
    (hv' : ∀ b, IntervalIntegrable v' volume a b)
    (hboundary : Tendsto (fun b => u b * v b) atTop (𝓝 L))
    (hprod : Tendsto (fun b => ∫ x in a..b, u x * v' x) atTop (𝓝 M)) :
    Tendsto (fun b => ∫ x in a..b, u' x * v x) atTop (𝓝 (L - u a * v a - M)) := by
  apply ((hboundary.sub_const _).sub hprod).congr
  intro b
  have h := integral_mul_deriv_eq_deriv_mul (fun x _ => hu x) (fun x _ => hv x) (hu' b) (hv' b)
  linarith only [h]

/-- Exercise 39(a–c): convergence of the Euler integral, its value and
recursion, and agreement with the factorial on positive integer arguments. -/
theorem gamma_integral {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x^(s-1)) (Ioi 0) ∧
    Real.Gamma s = ∫ x in Ioi 0, Real.exp (-x) * x^(s-1) :=
  ⟨Real.GammaIntegral_convergent hs, Real.Gamma_eq_integral hs⟩

theorem gamma_integral_tendsto {s : ℝ} (hs : 0 < s) :
    Tendsto (fun b : ℝ => ∫ x in (0:ℝ)..b, Real.exp (-x) * x^(s-1)) atTop
      (𝓝 (Real.Gamma s)) := by
  rw [Real.Gamma_eq_integral hs]
  exact intervalIntegral_tendsto_integral_Ioi 0 (Real.GammaIntegral_convergent hs) tendsto_id

theorem gamma_recurrence {s : ℝ} (hs : 0 < s) :
    Real.Gamma (s+1) = s * Real.Gamma s := Real.Gamma_add_one hs.ne'

theorem gamma_factorial (n : ℕ) : Real.Gamma ((n:ℝ)+1) = n.factorial :=
  Real.Gamma_nat_eq_factorial n

/-- Exercise 40(c): Wallis' product, in the order of factors used by Spivak. -/
theorem wallis_product :
    Tendsto (fun n : ℕ => ∏ k ∈ Finset.range n,
      ((2:ℝ)*k+2)/(2*k+1) * (((2:ℝ)*k+2)/(2*k+3))) atTop
      (𝓝 (Real.pi/2)) := Real.tendsto_prod_pi_div_two

/-- Exercise 41(d): the value of the Gaussian integral and the limit
which represents the improper integral. -/
theorem half_gaussian_integral :
    (∫ x in Ioi (0:ℝ), Real.exp (-x^2)) = Real.sqrt Real.pi/2 := by
  simpa only [neg_mul, one_mul, div_one] using integral_gaussian_Ioi (1:ℝ)

theorem half_gaussian_integral_tendsto :
    Tendsto (fun b : ℝ => ∫ x in (0:ℝ)..b, Real.exp (-x^2)) atTop
      (𝓝 (Real.sqrt Real.pi/2)) := by
  rw [← half_gaussian_integral]
  exact intervalIntegral_tendsto_integral_Ioi 0
    (by simpa only [neg_mul, one_mul] using
      (integrable_exp_neg_mul_sq (show (0:ℝ)<1 by norm_num)).integrableOn) tendsto_id

/-- Exercise 47: Simpson's weights integrate every cubic polynomial exactly,
with the quadratic case obtained by setting the cubic coefficient to zero. -/
theorem simpson_exact_cubic (a b A B C D : ℝ) :
    (∫ x in a..b, A*x^3+B*x^2+C*x+D) =
      (b-a)/6 * ((A*a^3+B*a^2+C*a+D) +
        4*(A*((a+b)/2)^3+B*((a+b)/2)^2+C*((a+b)/2)+D) +
        (A*b^3+B*b^2+C*b+D)) := by
  have hA : IntervalIntegrable (fun x : ℝ => A*x^3) volume a b :=
    ((continuous_const.mul (continuous_id.pow 3)).intervalIntegrable a b)
  have hB : IntervalIntegrable (fun x : ℝ => B*x^2) volume a b :=
    ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable a b)
  have hC : IntervalIntegrable (fun x : ℝ => C*x) volume a b :=
    ((continuous_const.mul continuous_id).intervalIntegrable a b)
  rw [intervalIntegral.integral_add ((hA.add hB).add hC) intervalIntegral.intervalIntegrable_const,
    intervalIntegral.integral_add (hA.add hB) hC, intervalIntegral.integral_add hA hB]
  have hlinear : (∫ x in a..b, C*x) = C*((b^2-a^2)/2) := by
    rw [intervalIntegral.integral_const_mul C (fun x : ℝ => x), integral_id]
  rw [hlinear]
  simp only [intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

end Spivak.Calculus.Chapter19.Exercises
end

section
open Set MeasureTheory Real intervalIntegral

namespace Spivak.Calculus.Chapter19.Cosmopolitan

/-! ## The cosmopolitan integral

The following definitions model the slice formulas in the appendix.
The integration bounds are oriented. The geometric applications use
ordered bounds and nonnegative radii or heights.
-/

/-- Disk-method integral for revolution about the horizontal axis. -/
noncomputable def diskVolume (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  π * ∫ x in a..b, (f x)^2

/-- Washer-method integral with outer and inner radii. -/
noncomputable def washerVolume (outer inner : ℝ → ℝ) (a b : ℝ) : ℝ :=
  π * ∫ x in a..b, (outer x)^2 - (inner x)^2

/-- Shell-method integral for revolution about the vertical axis. -/
noncomputable def shellVolume (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  2 * π * ∫ x in a..b, x * f x

/-- Surface-of-revolution integral with a specified slope function. -/
noncomputable def surfaceArea (f slope : ℝ → ℝ) (a b : ℝ) : ℝ :=
  2 * π * ∫ x in a..b, f x * √(1 + (slope x)^2)

theorem washerVolume_sub_disks {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable (fun x => (f x)^2) volume a b)
    (hg : IntervalIntegrable (fun x => (g x)^2) volume a b) :
    washerVolume f g a b = diskVolume f a b - diskVolume g a b := by
  unfold washerVolume diskVolume
  rw [intervalIntegral.integral_sub hf hg]
  ring

/-- Exercise 1(a), revolution of the region between `x²` and `x` about the horizontal axis. -/
theorem exercise1a : washerVolume (fun x => x) (fun x => x^2) 0 1 = 2*π/15 := by
  unfold washerVolume
  have he : (fun x : ℝ => x^2 - (x^2)^2) = fun x => x^2 - x^4 := by
    funext x
    ring
  rw [he, intervalIntegral.integral_sub (by exact (continuous_pow 2).intervalIntegrable 0 1)
    (by exact (continuous_pow 4).intervalIntegrable 0 1), integral_pow, integral_pow]
  norm_num
  ring

/-- Exercise 1(b), revolution of the same region about the vertical axis. -/
theorem exercise1b : shellVolume (fun x => x - x^2) 0 1 = π/6 := by
  unfold shellVolume
  have he : (fun x : ℝ => x * (x - x^2)) = fun x => x^2 - x^3 := by
    funext x
    ring
  rw [he, intervalIntegral.integral_sub (by exact (continuous_pow 2).intervalIntegrable 0 1)
    (by exact (continuous_pow 3).intervalIntegrable 0 1), integral_pow, integral_pow]
  norm_num
  ring

private theorem integral_radius_square {r : ℝ} (hr : 0 ≤ r) :
    (∫ x in -r..r, (√(r^2-x^2))^2) = 4*r^3/3 := by
  have hrr : -r ≤ r := by linarith
  calc
    (∫ x in -r..r, (√(r^2-x^2))^2) = ∫ x in -r..r, r^2-x^2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hrr] at hx
      exact Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq' hx.1 hx.2))
    _ = _ := by
      rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_const
        ((continuous_pow 2).intervalIntegrable (-r) r)]
      rw [intervalIntegral.integral_const, integral_pow]
      simp only [smul_eq_mul]
      norm_num
      ring

/-- Exercise 2, sphere volume by disks. -/
theorem exercise2_sphere_volume {r : ℝ} (hr : 0 ≤ r) :
    diskVolume (fun x => √(r^2-x^2)) (-r) r = 4*π*r^3/3 := by
  unfold diskVolume
  rw [integral_radius_square hr]
  ring

/-- Exercise 3, ellipsoid of revolution with semiaxes `a` and `b`. -/
theorem exercise3_ellipsoid_volume {a : ℝ} (ha : 0 < a) (b : ℝ) :
    diskVolume (fun x => b * √(1-(x/a)^2)) (-a) a = 4*π*a*b^2/3 := by
  unfold diskVolume
  have he : (fun x : ℝ => (b * √(1-(x/a)^2))^2) =
      fun x => (b^2/a^2)*(√(a^2-x^2))^2 := by
    funext x
    have hs : 1-(x/a)^2 = (a^2-x^2)/a^2 := by
      field_simp
    rw [hs, Real.sqrt_div' _ (sq_nonneg a), Real.sqrt_sq ha.le]
    field_simp
  rw [he, intervalIntegral.integral_const_mul, integral_radius_square ha.le]
  field_simp

private theorem integral_semicircle_scaled {r : ℝ} (hr : 0 < r) :
    (∫ x in -r..r, √(r^2-x^2)) = r^2*π/2 := by
  let f : ℝ → ℝ := fun x => √(r^2-x^2)
  have he : (fun x : ℝ => f (x*r)) = fun x => r*√(1-x^2) := by
    funext x
    dsimp [f]
    rw [show r^2-(x*r)^2 = r^2*(1-x^2) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have h := intervalIntegral.mul_integral_comp_mul_right (a := -1) (b := 1)
    (f := f) r
  rw [he, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq] at h
  simp only [neg_mul, one_mul] at h
  rw [← h]
  ring

/-- Exercise 4, torus volume by washers perpendicular to the rotation axis. -/
theorem exercise4_torus_volume {a b : ℝ} (hb : 0 < b) (_hba : b < a) :
    washerVolume (fun y => a + √(b^2-y^2)) (fun y => a - √(b^2-y^2)) (-b) b =
      2*π^2*a*b^2 := by
  unfold washerVolume
  have he : (fun y : ℝ => (a+√(b^2-y^2))^2-(a-√(b^2-y^2))^2) =
      fun y => (4*a)*√(b^2-y^2) := by
    funext y
    ring
  rw [he, intervalIntegral.integral_const_mul, integral_semicircle_scaled hb]
  ring

/-- Exercise 8(a), square sections whose side is the chord of the circular base. -/
theorem exercise8a_square_sections {a : ℝ} (ha : 0 ≤ a) :
    (∫ x in -a..a, (2*√(a^2-x^2))^2) = 16*a^3/3 := by
  have he : (fun x : ℝ => (2*√(a^2-x^2))^2) =
      fun x => 4*(√(a^2-x^2))^2 := by
    funext x
    ring
  rw [he, intervalIntegral.integral_const_mul, integral_radius_square ha]
  ring

/-- Exercise 8(b), equilateral triangle sections on the same chords. -/
theorem exercise8b_triangle_sections {a : ℝ} (ha : 0 ≤ a) :
    (∫ x in -a..a, (√3/4)*(2*√(a^2-x^2))^2) = 4*√3*a^3/3 := by
  rw [intervalIntegral.integral_const_mul, exercise8a_square_sections ha]
  ring

/-- Exercise 9, pyramid volume from cross-sections similar to its base. -/
theorem exercise9_pyramid_volume {h : ℝ} (hh : h ≠ 0) (A : ℝ) :
    (∫ x in (0:ℝ)..h, A*(x/h)^2) = A*h/3 := by
  have he : (fun x : ℝ => A*(x/h)^2) = fun x => (A/h^2)*x^2 := by
    funext x
    field_simp
  rw [he, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  field_simp

private theorem spherical_surface_integrand {r x : ℝ} (hr : 0 < r)
    (hx : x ∈ Ioo (-r) r) :
    √(r^2-x^2) * √(1 + ((-x)/√(r^2-x^2))^2) = r := by
  have hp : 0 < r^2-x^2 := sub_pos.mpr (sq_lt_sq' hx.1 hx.2)
  have hs : 0 < √(r^2-x^2) := Real.sqrt_pos.2 hp
  have he : 1 + ((-x)/√(r^2-x^2))^2 = (r/√(r^2-x^2))^2 := by
    field_simp
    nlinarith [Real.sq_sqrt hp.le]
  rw [he, Real.sqrt_sq (div_nonneg hr.le hs.le)]
  field_simp

/-- Exercise 11(b), the spherical band area depends only on its height.
The formula includes the poles since the interval integral ignores endpoint values. -/
theorem exercise11b_spherical_band {r a b : ℝ} (hr : 0 < r)
    (ha : -r ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    surfaceArea (fun x => √(r^2-x^2)) (fun x => (-x)/√(r^2-x^2)) a b =
      2*π*r*(b-a) := by
  unfold surfaceArea
  have he : (∫ x in a..b, √(r^2-x^2) * √(1 + ((-x)/√(r^2-x^2))^2)) =
      ∫ _ in a..b, r := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) r] with x hne hx
    rw [uIoc_of_le hab] at hx
    exact spherical_surface_integrand hr ⟨ha.trans_lt hx.1, lt_of_le_of_ne (hx.2.trans hb) hne⟩
  rw [he, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

/-- Exercise 11(a), surface area of the full sphere. -/
theorem exercise11a_sphere_surface {r : ℝ} (hr : 0 < r) :
    surfaceArea (fun x => √(r^2-x^2)) (fun x => (-x)/√(r^2-x^2)) (-r) r =
      4*π*r^2 := by
  rw [exercise11b_spherical_band hr le_rfl (by linarith) le_rfl]
  ring

/-- Exercise 13(a), the volume of the finite part of Gabriel's trumpet. -/
theorem trumpet_volume_cutoff {b : ℝ} (hb : 1 ≤ b) :
    diskVolume (fun x => 1/x) 1 b = π*(1-b⁻¹) := by
  unfold diskVolume
  have hs : uIcc (1:ℝ) b ⊆ Ioi 0 := by
    rw [uIcc_of_le hb]
    intro x hx
    exact zero_lt_one.trans_le hx.1
  have h :
      (∫ x in (1:ℝ)..b, (1/x)^2) = -b⁻¹ - -(1:ℝ)⁻¹ := by
    apply integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => -x⁻¹)
    · intro x hx
      have hne : x ≠ 0 := (hs hx).ne'
      have hd := ((hasDerivAt_id x).inv hne).neg
      convert hd using 1
      simp [one_div, inv_pow, neg_div]
    · exact (continuousOn_const.div continuousOn_id (fun x hx => (hs hx).ne')).pow 2
        |>.intervalIntegrable
  rw [h]
  simp [sub_eq_add_neg, add_comm]

theorem trumpet_finite_volume :
    Filter.Tendsto (fun b => diskVolume (fun x => 1/x) 1 b) Filter.atTop (nhds π) := by
  have h : Filter.Tendsto (fun b : ℝ => π * (1-b⁻¹)) Filter.atTop (nhds π) := by
    simpa using (tendsto_const_nhds (x := π) (f := (Filter.atTop : Filter ℝ))).mul
      ((tendsto_const_nhds (x := (1:ℝ)) (f := (Filter.atTop : Filter ℝ))).sub tendsto_inv_atTop_zero)
  apply h.congr'
  filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with b hb
  exact (trumpet_volume_cutoff hb).symm

/-- Exercise 13(b), the surface integral grows at least logarithmically. -/
theorem trumpet_surface_lower_bound {b : ℝ} (hb : 1 ≤ b) :
    2*π*Real.log b ≤ surfaceArea (fun x => 1/x) (fun x => -1/x^2) 1 b := by
  unfold surfaceArea
  have hp {x} (hx : x ∈ uIcc (1:ℝ) b) : 0 < x := by
    rw [uIcc_of_le hb] at hx
    exact zero_lt_one.trans_le hx.1
  have h₁ : ContinuousOn (fun x : ℝ => 1/x) (uIcc (1:ℝ) b) :=
    continuousOn_const.div continuousOn_id (fun x hx => (hp hx).ne')
  have h₂ : ContinuousOn (fun x : ℝ => -1/x^2) (uIcc (1:ℝ) b) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun x hx => pow_ne_zero 2 (hp hx).ne')
  have h₃ : ContinuousOn (fun x : ℝ => 1/x * √(1+(-1/x^2)^2)) (uIcc (1:ℝ) b) :=
    h₁.mul ((continuousOn_const.add (h₂.pow 2)).sqrt)
  have hi : (∫ x in (1:ℝ)..b, 1/x) = Real.log b := by
    simpa [one_div] using integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hb)
  rw [← hi]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono_on hb h₁.intervalIntegrable h₃.intervalIntegrable
  intro x hx
  have hpx : 0 < x := hp (by rwa [uIcc_of_le hb])
  have hs : 1 ≤ √(1+(-1/x^2)^2) := by
    have ht : (1:ℝ) ≤ 1+(-1/x^2)^2 := le_add_of_nonneg_right (sq_nonneg _)
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht
  simpa using mul_le_mul_of_nonneg_left hs (show 0 ≤ 1/x by positivity)

theorem trumpet_infinite_surface :
    Filter.Tendsto (fun b => surfaceArea (fun x => 1/x) (fun x => -1/x^2) 1 b)
      Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_mono' Filter.atTop _ (Real.tendsto_log_atTop.const_mul_atTop (by positivity : 0 < 2*π))
  filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with b hb
  exact trumpet_surface_lower_bound hb

end Spivak.Calculus.Chapter19.Cosmopolitan
end
