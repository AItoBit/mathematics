import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chapter 3. Functions

Based on Michael Spivak, *Calculus*, chapter 3, pp. 39–55.
Run with Lean and Mathlib v4.28.0 using `lake env lean /path/to/Chapter03.lean`
from a Mathlib checkout.

The graph model keeps partial domains explicit. For calculations written using
Lean's total real division and square root, the exercise statements record the
ordinary mathematical domains. Exercise 6(b) uses degree at most n - 1.
-/

namespace Spivak.Calculus.Chapter03

open Set Function
open scoped BigOperators

structure RealGraph where
  graph : Set (ℝ × ℝ)
  unique : ∀ {x y z}, (x,y) ∈ graph → (x,z) ∈ graph → y = z

namespace RealGraph

def domain (f : RealGraph) : Set ℝ := {x | ∃ y, (x,y) ∈ f.graph}

theorem existsUnique (f : RealGraph) (x : ℝ) (h : x ∈ f.domain) : ∃! y, (x,y) ∈ f.graph := by
  obtain ⟨y,hy⟩ := h
  exact ⟨y,hy, fun _ hz => f.unique hz hy⟩

def ofRule (D : Set ℝ) (f : ℝ → ℝ) : RealGraph :=
  ⟨{p | p.1 ∈ D ∧ p.2 = f p.1}, fun h k => h.2.trans k.2.symm⟩

theorem domain_ofRule (D : Set ℝ) (f : ℝ → ℝ) : (ofRule D f).domain = D := by
  ext x
  exact ⟨fun ⟨_,h⟩ => h.1, fun h => ⟨f x,h,rfl⟩⟩

theorem eq_of_graph (f g : RealGraph) (h : f.graph = g.graph) : f = g := by
  cases f
  cases g
  cases h
  rfl

def combine (op : ℝ → ℝ → ℝ) (f g : RealGraph) : RealGraph where
  graph := {p | ∃ y z, (p.1,y) ∈ f.graph ∧ (p.1,z) ∈ g.graph ∧ p.2 = op y z}
  unique := by
    rintro x a b ⟨y,z,hy,hz,rfl⟩ ⟨u,v,hu,hv,rfl⟩
    rw [f.unique hy hu,g.unique hz hv]

noncomputable def add := combine (· + ·)
noncomputable def mul := combine (· * ·)

def div (f g : RealGraph) : RealGraph where
  graph := {p | ∃ y z, (p.1,y) ∈ f.graph ∧ (p.1,z) ∈ g.graph ∧ z ≠ 0 ∧ p.2 = y/z}
  unique := by
    rintro x a b ⟨y,z,hy,hz,_,rfl⟩ ⟨u,v,hu,hv,_,rfl⟩
    rw [f.unique hy hu,g.unique hz hv]

def comp (f g : RealGraph) : RealGraph where
  graph := {p | ∃ y, (p.1,y) ∈ g.graph ∧ (y,p.2) ∈ f.graph}
  unique := by
    rintro x a b ⟨y,hy,ha⟩ ⟨z,hz,hb⟩
    exact f.unique ha ((g.unique hy hz).symm ▸ hb)

theorem domain_combine (op : ℝ → ℝ → ℝ) (f g : RealGraph) :
    (combine op f g).domain = f.domain ∩ g.domain := by
  ext x
  exact ⟨fun ⟨_,y,z,hy,hz,_⟩ => ⟨⟨y,hy⟩,⟨z,hz⟩⟩,
    fun ⟨⟨y,hy⟩,⟨z,hz⟩⟩ => ⟨op y z,y,z,hy,hz,rfl⟩⟩

theorem domain_div (f g : RealGraph) :
    (div f g).domain = f.domain ∩ {x | ∃ z, (x,z) ∈ g.graph ∧ z ≠ 0} := by
  ext x
  exact ⟨fun ⟨_,y,z,hy,hz,hn,_⟩ => ⟨⟨y,hy⟩,z,hz,hn⟩,
    fun ⟨⟨y,hy⟩,z,hz,hn⟩ => ⟨y/z,y,z,hy,hz,hn,rfl⟩⟩

theorem domain_comp (f g : RealGraph) :
    (comp f g).domain = {x | ∃ y, (x,y) ∈ g.graph ∧ y ∈ f.domain} := by
  ext x
  exact ⟨fun ⟨z,y,hy,hz⟩ => ⟨y,hy,z,hz⟩, fun ⟨y,hy,z,hz⟩ => ⟨z,y,hy,hz⟩⟩

theorem comp_assoc (f g h : RealGraph) : comp (comp f g) h = comp f (comp g h) := by
  apply eq_of_graph
  ext ⟨x,z⟩
  exact ⟨fun ⟨a,ha,b,hb,hz⟩ => ⟨b,⟨a,ha,hb⟩,hz⟩,
    fun ⟨b,⟨a,ha,hb⟩,hz⟩ => ⟨a,ha,b,hb,hz⟩⟩

theorem combine_assoc (op : ℝ → ℝ → ℝ) (hop : ∀ a b c, op (op a b) c = op a (op b c))
    (f g h : RealGraph) : combine op (combine op f g) h = combine op f (combine op g h) := by
  apply eq_of_graph
  ext ⟨x,z⟩
  constructor
  · rintro ⟨_,c,⟨a,b,ha,hb,rfl⟩,hc,rfl⟩
    exact ⟨a,op b c,ha,⟨b,c,hb,hc,rfl⟩,hop a b c⟩
  · rintro ⟨a,_,ha,⟨b,c,hb,hc,rfl⟩,rfl⟩
    exact ⟨op a b,c,⟨a,b,ha,hb,rfl⟩,hc,(hop a b c).symm⟩

end RealGraph

noncomputable def shiftRecip (x : ℝ) := 1/(1+x)

theorem problem01_i_domain (x : ℝ) :
    (x ≠ -1 ∧ shiftRecip x ≠ -1) ↔ x ≠ -1 ∧ x ≠ -2 := by
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨hx,fun he => h (by rw [he]; norm_num [shiftRecip])⟩
  · rintro ⟨hx,h₂⟩
    refine ⟨hx,fun h => h₂ ?_⟩
    have hd : 1+x ≠ 0 := by intro h; apply hx; linarith
    have hh := (div_eq_iff hd).mp h
    linarith

theorem problem01_i (x : ℝ) (hx : x ≠ -1) (h₂ : x ≠ -2) :
    shiftRecip (shiftRecip x) = (x+1)/(x+2) := by
  have h := ((problem01_i_domain x).2 ⟨hx,h₂⟩).2
  have h₁ : 1+x ≠ 0 := by intro he; apply hx; linarith
  have h₃ : 1+shiftRecip x ≠ 0 := by intro he; apply h; linarith
  have h₄ : 2+x ≠ 0 := by intro he; apply h₂; linarith
  apply (div_eq_iff h₃).2
  unfold shiftRecip
  rw [add_comm x 2]
  field_simp [h₁,h₄]
  ring

theorem problem01_ii (x : ℝ) (hx : x ≠ 0) (hy : x ≠ -1) :
    shiftRecip (1/x) = x/(x+1) := by
  have hd : x+1 ≠ 0 := by intro he; apply hy; linarith
  have hh : 1+1/x ≠ 0 := by
    intro he
    have hp := (div_eq_iff hx).mp (show 1/x = -1 by linarith)
    apply hy
    linarith
  unfold shiftRecip
  field_simp

theorem problem01_iii (c x : ℝ) : shiftRecip (c*x) = 1/(1+c*x) := rfl
theorem problem01_iv (x y : ℝ) : shiftRecip (x+y) = 1/(1+(x+y)) := rfl

theorem problem01_iii_domain (c x : ℝ) : 1+c*x ≠ 0 ↔ c*x ≠ -1 := by
  constructor <;> intro h he <;> apply h <;> linarith

theorem problem01_iv_domain (x y : ℝ) : 1+(x+y) ≠ 0 ↔ x+y ≠ -1 := by
  constructor <;> intro h he <;> apply h <;> linarith

theorem problem01_v (x y : ℝ) (hx : x ≠ -1) (hy : y ≠ -1) :
    shiftRecip x + shiftRecip y = (2+x+y)/((1+x)*(1+y)) := by
  have h₁ : 1+x ≠ 0 := by intro h; apply hx; linarith
  have h₂ : 1+y ≠ 0 := by intro h; apply hy; linarith
  unfold shiftRecip
  field_simp
  ring

private theorem shiftRecip_inj : Injective shiftRecip := by
  intro x y h
  simpa only [shiftRecip,one_div,inv_inj,add_left_cancel_iff] using h

def validFixedComparison (c x : ℝ) : Prop :=
  x ≠ -1 ∧ c*x ≠ -1 ∧ shiftRecip (c*x) = shiftRecip x

theorem problem01_vi (c : ℝ) : ∃ x, validFixedComparison c x :=
  ⟨0,by norm_num [validFixedComparison]⟩

theorem problem01_vii (c : ℝ) :
    (∃ x y, x ≠ y ∧ validFixedComparison c x ∧ validFixedComparison c y) ↔ c = 1 := by
  constructor
  · rintro ⟨x,y,hxy,hx,hy⟩
    have h₁ := shiftRecip_inj hx.2.2
    have h₂ := shiftRecip_inj hy.2.2
    have he : (c-1)*(x-y) = 0 := by nlinarith only [h₁,h₂]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hxy))
  · rintro rfl
    exact ⟨0,1,by norm_num,by norm_num [validFixedComparison],by norm_num [validFixedComparison]⟩

noncomputable def rationalTest (x : ℝ) : ℝ := by
  classical
  exact if Irrational x then 1 else 0

theorem problem02_i (y : ℝ) :
    rationalTest y ≤ y ↔ (¬Irrational y ∧ 0 ≤ y) ∨ (Irrational y ∧ 1 ≤ y) := by
  classical
  by_cases h : Irrational y <;> simp [rationalTest,h]

theorem problem02_ii (y : ℝ) :
    rationalTest y ≤ y^2 ↔ ¬Irrational y ∨ y ≤ -1 ∨ 1 ≤ y := by
  classical
  by_cases h : Irrational y
  · rw [rationalTest,if_pos h]
    simp only [h,not_true_eq_false,false_or]
    constructor
    · intro hy
      by_contra! hb
      have hp := mul_pos (show 0 < 1-y by linarith) (show 0 < 1+y by linarith)
      nlinarith
    · rintro (hy | hy)
      · nlinarith only [mul_nonneg (show 0 ≤ -1-y by linarith) (show 0 ≤ 1-y by linarith)]
      · nlinarith only [mul_nonneg (show 0 ≤ y-1 by linarith) (show 0 ≤ y+1 by linarith)]
  · simp [rationalTest,h,sq_nonneg]

theorem problem02_iii (z : ℝ) : (rationalTest z)^2-rationalTest z = 0 := by
  classical
  by_cases h : Irrational z <;> norm_num [rationalTest,h]

theorem problem02_iv (w : ℝ) : w^2 ≤ w ↔ 0 ≤ w ∧ w ≤ 1 := by
  constructor
  · intro h
    constructor <;> by_contra! h'
    · nlinarith [sq_nonneg w]
    · nlinarith only [h,mul_pos (show 0 < w by linarith) (show 0 < w-1 by linarith)]
  · rintro ⟨h₁,h₂⟩
    nlinarith only [mul_nonneg h₁ (sub_nonneg.mpr h₂)]

theorem problem02_v (x : ℝ) : (x^2)^2 = x^2 ↔ x = -1 ∨ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    have h' : x*x*(x-1)*(x+1) = 0 := by nlinarith only [h]
    simp only [mul_eq_zero,sub_eq_zero] at h'
    rcases h' with ((hz | hz) | ho) | hm
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr ho)
    · exact Or.inl (by linarith)
  · rintro (rfl | rfl | rfl) <;> norm_num

theorem problem03_i (x : ℝ) : 0 ≤ 1-x^2 ↔ x ∈ Icc (-1) 1 := by
  change 0 ≤ 1-x^2 ↔ -1 ≤ x ∧ x ≤ 1
  constructor
  · intro h
    constructor <;> by_contra! hn
    · nlinarith only [h,mul_pos (show 0 < -1-x by linarith) (show 0 < 1-x by linarith)]
    · nlinarith only [h,mul_pos (show 0 < x-1 by linarith) (show 0 < x+1 by linarith)]
  · rintro ⟨h₁,h₂⟩
    nlinarith only [mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ 1+x by linarith)]

theorem problem03_ii (x : ℝ) :
    (0 ≤ 1-x^2 ∧ 0 ≤ 1-√(1-x^2)) ↔ x ∈ Icc (-1) 1 := by
  rw [← problem03_i]
  exact ⟨And.left,fun h => ⟨h,sub_nonneg.mpr (by
    simpa using Real.sqrt_le_sqrt (show 1-x^2 ≤ 1 by linarith [sq_nonneg x]))⟩⟩

theorem problem03_iii (x : ℝ) : (x-1 ≠ 0 ∧ x-2 ≠ 0) ↔ (x ≠ 1 ∧ x ≠ 2) := by
  simp [sub_ne_zero]

theorem problem03_iv (x : ℝ) : (0 ≤ 1-x^2 ∧ 0 ≤ x^2-1) ↔ x = -1 ∨ x = 1 := by
  constructor
  · rintro ⟨h,k⟩
    have he : (x+1)*(x-1) = 0 := by nlinarith
    exact (mul_eq_zero.mp he).imp (fun h => by linarith) sub_eq_zero.mp
  · rintro (rfl | rfl) <;> norm_num

theorem problem03_v (x : ℝ) : ¬(0 ≤ 1-x ∧ 0 ≤ x-2) := by
  rintro ⟨h,k⟩
  linarith

noncomputable def square (x : ℝ) := x^2
noncomputable def twoPower (x : ℝ) := (2 : ℝ)^x
noncomputable abbrev sine := Real.sin

theorem problem04_i (y : ℝ) : (square ∘ twoPower) y = (2 : ℝ)^(2*y) := by
  change ((2:ℝ)^y)^2 = _
  rw [mul_comm (2:ℝ) y, show (2:ℝ) = (↑(2:ℕ):ℝ) by norm_num,
    Real.rpow_mul_natCast (by norm_num)]

theorem problem04_ii (y : ℝ) : (square ∘ sine) y = (Real.sin y)^2 := rfl
theorem problem04_iii (t : ℝ) : (square ∘ twoPower ∘ sine) t + (sine ∘ twoPower) t =
    (2 : ℝ)^(2*Real.sin t) + Real.sin ((2 : ℝ)^t) :=
  congrArg (fun x : ℝ => x + Real.sin ((2 : ℝ)^t)) (problem04_i (sine t))

theorem problem04_iv (t : ℝ) : sine (t^3) = sine (t*square t) := by
  congr 1
  unfold square
  ring

theorem problem05_i : (fun x => (2 : ℝ)^(Real.sin x)) = twoPower ∘ sine := rfl
theorem problem05_ii : (fun x : ℝ => Real.sin ((2 : ℝ)^x)) = sine ∘ twoPower := rfl
theorem problem05_iii : (fun x : ℝ => Real.sin (x^2)) = sine ∘ square := rfl
theorem problem05_iv : (fun x => (Real.sin x)^2) = square ∘ sine := rfl
theorem problem05_v : (fun x : ℝ => (2 : ℝ)^((2 : ℝ)^x)) = twoPower ∘ twoPower := rfl
theorem problem05_vi : (fun x : ℝ => Real.sin ((2 : ℝ)^x+(2 : ℝ)^(x^2))) =
    sine ∘ (twoPower + twoPower ∘ square) := rfl
theorem problem05_vii :
    (fun x => Real.sin (Real.sin (Real.sin ((2 : ℝ)^((2 : ℝ)^((2 : ℝ)^(Real.sin x))))))) =
      sine ∘ sine ∘ sine ∘ twoPower ∘ twoPower ∘ twoPower ∘ sine := rfl
theorem problem05_viii :
    (fun x : ℝ => (2 : ℝ)^((Real.sin x)^2) + Real.sin (x^2) +
      (2 : ℝ)^(Real.sin (x^2+Real.sin x))) =
      (twoPower ∘ square ∘ sine) + (sine ∘ square) + (twoPower ∘ sine ∘ (square + sine)) := rfl

section Polynomials

open Polynomial

theorem problem06_a {n : ℕ} (x : Fin n → ℝ) (hx : Injective x) (i : Fin n) :
    ∃ p : ℝ[X], p.degree = ↑(n-1) ∧ p.eval (x i) = 1 ∧ ∀ j ≠ i, p.eval (x j) = 0 := by
  classical
  refine ⟨Lagrange.basis Finset.univ x i,?_,Lagrange.eval_basis_self hx.injOn (Finset.mem_univ i),?_⟩
  · simpa using Lagrange.degree_basis hx.injOn (Finset.mem_univ i)
  · exact fun j hj => Lagrange.eval_basis_of_ne hj.symm (Finset.mem_univ j)

/-- The leading coefficient can cancel, so arbitrary data only give an upper bound on degree. -/
theorem problem06_b {n : ℕ} (x y : Fin n → ℝ) (hx : Injective x) :
    ∃ p : ℝ[X], p.degree ≤ ↑(n-1) ∧ ∀ i, p.eval (x i) = y i := by
  classical
  refine ⟨Lagrange.interpolate Finset.univ x y,?_,fun i => ?_⟩
  · simpa using Lagrange.degree_interpolate_le (r := y) (s := Finset.univ) hx.injOn
  · exact Lagrange.eval_interpolate_at_node y hx.injOn (Finset.mem_univ i)

theorem problem06_b_exact_degree_counterexample :
    ¬∃ p : ℝ[X], p.degree = 1 ∧ p.eval 0 = 0 ∧ p.eval 1 = 0 := by
  rintro ⟨p,hp,ha,hb⟩
  have hn : p ≠ 0 := by rintro rfl; simp at hp
  have h₀ : (0 : ℝ) ∈ p.roots := (mem_roots hn).mpr ha
  have h₁ : (1 : ℝ) ∈ p.roots := (mem_roots hn).mpr hb
  have hsub : ({0,1} : Finset ℝ) ⊆ p.roots.toFinset := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp_all
  have hc := Finset.card_le_card hsub
  have h₁' := card_roots hn
  rw [hp] at h₁'
  have h₂ : p.roots.card ≤ 1 := by exact_mod_cast h₁'
  have h₃ := Multiset.toFinset_card_le p.roots
  norm_num at hc
  omega

theorem problem07_a (p : ℝ[X]) (a : ℝ) :
    ∃ q : ℝ[X], ∀ x : ℝ, p.eval x = (x-a)*q.eval x+p.eval a := by
  refine ⟨p /ₘ (X-C a),fun x => ?_⟩
  have h := modByMonic_add_div p (monic_X_sub_C a)
  rw [modByMonic_X_sub_C_eq_C_eval] at h
  have hh := congrArg (Polynomial.eval x) h
  simpa [add_comm] using hh.symm

theorem problem07_b (p : ℝ[X]) (a : ℝ) :
    p.eval a = 0 ↔ ∃ q : ℝ[X], ∀ x : ℝ, p.eval x = (x-a)*q.eval x := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := problem07_a p a
    exact ⟨q,fun x => by rw [hq,h,add_zero]⟩
  · rintro ⟨q,hq⟩
    simp [hq a]

theorem problem07_c (p : ℝ[X]) (hp : p ≠ 0) :
    (p.roots.toFinset.card : WithBot ℕ) ≤ p.degree ∧
      ∀ x : ℝ, x ∈ p.roots.toFinset ↔ p.eval x = 0 := by
  refine ⟨le_trans ?_ (card_roots hp),fun x => ?_⟩
  · exact_mod_cast Multiset.toFinset_card_le p.roots
  · simp [hp,IsRoot]

theorem problem07_d_distinct (n : ℕ) :
    ∃ p : ℝ[X], p.degree = ↑n ∧ ∀ x : ℝ, p.eval x = 0 ↔ ∃ i : Fin n, x = (i.val : ℝ) := by
  let v : Fin n → ℝ := fun i => i.val
  let p := Lagrange.nodal Finset.univ v
  refine ⟨p,by simp [p],fun x => ?_⟩
  constructor
  · intro hx
    by_contra! h
    exact Lagrange.eval_nodal_not_at_node (s := Finset.univ) (v := v) (fun i _ => h i) hx
  · rintro ⟨i,rfl⟩
    exact Lagrange.eval_nodal_at_node (s := Finset.univ) (v := v) (Finset.mem_univ i)

private theorem quadratic_monic : ((X : ℝ[X])^2+1).Monic := by
  change ((X : ℝ[X])^2+C (1 : ℝ)).Monic
  exact monic_X_pow_add_C _ (by decide)

private theorem quadratic_degree : ((X : ℝ[X])^2+1).natDegree = 2 := by
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simp

theorem problem07_d_even (m : ℕ) :
    ∃ p : ℝ[X], p.degree = ↑(2*m) ∧ ∀ x : ℝ, p.eval x ≠ 0 := by
  refine ⟨(X^2+1)^m,?_,fun x => ?_⟩
  · have hm := quadratic_monic.pow m
    rw [degree_eq_natDegree hm.ne_zero,quadratic_monic.natDegree_pow,quadratic_degree,mul_comm m 2]
  · simpa only [eval_pow,eval_add,eval_X,eval_one] using
      pow_ne_zero m (by positivity : x^2+1 ≠ 0)

theorem problem07_d_odd (m : ℕ) :
    ∃ p : ℝ[X], p.degree = ↑(2*m+1) ∧ ∀ x : ℝ, p.eval x = 0 ↔ x = 0 := by
  refine ⟨X*(X^2+1)^m,?_,fun x => ?_⟩
  · have hm := quadratic_monic.pow m
    rw [degree_eq_natDegree ((monic_X.mul hm).ne_zero),monic_X.natDegree_mul hm,
      quadratic_monic.natDegree_pow,quadratic_degree]
    simp [mul_comm,add_comm]
  · have hn : (x^2+1)^m ≠ 0 := pow_ne_zero m (by positivity)
    simp [hn]

end Polynomials

noncomputable def fractional (a b c d x : ℝ) := (a*x+b)/(c*x+d)

theorem fractional_second_domain (a b c d x : ℝ) (hx : c*x+d ≠ 0) :
    c*fractional a b c d x+d = (c*(a+d)*x+c*b+d^2)/(c*x+d) := by
  unfold fractional
  field_simp
  ring

/-- The condition for an involution defined on the whole real line. -/
theorem problem08 (a b c d : ℝ) :
    (∀ x, c*x+d ≠ 0 ∧ c*fractional a b c d x+d ≠ 0 ∧
      fractional a b c d (fractional a b c d x) = x) ↔
    c = 0 ∧ d ≠ 0 ∧ ((a = d ∧ b = 0) ∨ a = -d) := by
  constructor
  · intro h
    have hc : c = 0 := by
      by_contra hcn
      apply (h (-d/c)).1
      field_simp
      ring
    subst c
    have hd : d ≠ 0 := by simpa using (h 0).1
    refine ⟨rfl,hd,?_⟩
    have hx (x : ℝ) : (a*a-d*d)*x+b*(a+d) = 0 := by
      have hx := (h x).2.2
      simp only [fractional,zero_mul,zero_add] at hx
      field_simp at hx
      linarith only [hx]
    have h₀ : b*(a+d) = 0 := by simpa using hx 0
    have h₁ : (a-d)*(a+d) = 0 := by nlinarith only [hx 1,h₀]
    rcases mul_eq_zero.mp h₁ with h₁ | h₁
    · by_cases hs : a+d = 0
      · right; linarith
      · exact Or.inl ⟨sub_eq_zero.mp h₁,(mul_eq_zero.mp h₀).resolve_right hs⟩
    · right; linarith
  · rintro ⟨rfl,hd,h⟩ x
    refine ⟨by simpa,by simpa,?_⟩
    simp only [fractional,zero_mul,zero_add]
    rcases h with ⟨rfl,rfl⟩ | rfl <;> field_simp <;> ring

/-- An involution on the nonempty natural domain may also have a pole. -/
theorem problem08_natural_domain (a b c d : ℝ) :
    ((∃ x, c*x+d ≠ 0) ∧ ∀ x, c*x+d ≠ 0 →
      c*fractional a b c d x+d ≠ 0 ∧ fractional a b c d (fractional a b c d x) = x) ↔
      (c = 0 ∧ d ≠ 0 ∧ a = d ∧ b = 0) ∨ (a+d = 0 ∧ a*d-b*c ≠ 0) := by
  constructor
  · rintro ⟨⟨w,hw⟩,h⟩
    by_cases hc : c = 0
    · subst c
      have hd : d ≠ 0 := by simpa using hw
      have hall (x : ℝ) : 0*x+d ≠ 0 := by simpa using hd
      rcases ((problem08 a b 0 d).1 (fun x => ⟨hall x,h x (hall x)⟩)).2.2 with he | he
      · exact Or.inl ⟨rfl,hd,he⟩
      · right
        refine ⟨by linarith,?_⟩
        rw [he,mul_zero,sub_zero]
        exact mul_ne_zero (neg_ne_zero.mpr hd) hd
    · have hdet : a*d-b*c ≠ 0 := by
        intro he
        let u := (1-d)/c
        let v := (2-d)/c
        have hu : c*u+d = 1 := by dsimp [u]; field_simp; ring
        have hv : c*v+d = 2 := by dsimp [v]; field_simp; ring
        have hconst (x : ℝ) (hx : c*x+d ≠ 0) : fractional a b c d x = a/c := by
          apply (div_eq_iff hx).2
          field_simp
          nlinarith only [he]
        have huu := (h u (hu ▸ one_ne_zero)).2
        have hvv := (h v (hv ▸ (by norm_num : (2:ℝ) ≠ 0))).2
        rw [hconst u (hu ▸ one_ne_zero)] at huu
        rw [hconst v (hv ▸ (by norm_num : (2:ℝ) ≠ 0))] at hvv
        rw [← huu, hvv] at hu
        linarith only [hu,hv]
      right
      refine ⟨?_,hdet⟩
      by_contra htrace
      let x := -(c*b+d^2)/(c*(a+d))
      have hlin : c*(a+d)*x+c*b+d^2 = 0 := by
        dsimp [x]
        field_simp
        ring
      have hx : c*x+d ≠ 0 := by
        intro he
        apply hdet
        have he' := congrArg (fun t : ℝ => (a+d)*t) he
        nlinarith only [hlin,he']
      have hd := fractional_second_domain a b c d x hx
      rw [hlin,zero_div] at hd
      exact (h x hx).1 hd
  · rintro (⟨rfl,hd,rfl,rfl⟩ | ⟨ht,hdet⟩)
    · exact ⟨⟨0,by simpa using hd⟩,fun x _ => by simp [fractional,hd]⟩
    · have hne : ∃ x, c*x+d ≠ 0 := by
        by_cases hd : d = 0
        · have hc : c ≠ 0 := by intro he; simp [hd,he] at hdet
          exact ⟨1,by simpa [hd] using hc⟩
        · exact ⟨0,by simpa using hd⟩
      refine ⟨hne,fun x hx => ?_⟩
      have hnum : c*b+d^2 ≠ 0 := by
        intro he
        apply hdet
        have ha : a = -d := by linarith
        rw [ha]
        nlinarith only [he]
      have hs := fractional_second_domain a b c d x hx
      rw [ht,mul_zero,zero_mul,zero_add] at hs
      have hn : c*fractional a b c d x+d ≠ 0 := by
        rw [hs]
        exact div_ne_zero hnum hx
      refine ⟨hn,(div_eq_iff hn).2 ?_⟩
      rw [hs]
      unfold fractional
      have ha : a = -d := by linarith
      rw [ha]
      calc
        _ = ((-d)*(-d*x+b)+b*(c*x+d))/(c*x+d) := by
          symm
          apply (div_eq_iff hx).2
          calc
            _ = (-d)*(((-d*x+b)/(c*x+d))*(c*x+d))+b*(c*x+d) := by
              rw [div_mul_cancel₀ _ hx]
            _ = _ := by ring
        _ = x*((c*b+d^2)/(c*x+d)) := by
          rw [← mul_div_assoc]
          congr 1
          ring

noncomputable def characteristic (A : Set ℝ) (x : ℝ) : ℝ := by
  classical
  exact if x ∈ A then 1 else 0

theorem problem09_a (A B : Set ℝ) :
    characteristic (A ∩ B) = characteristic A * characteristic B ∧
    characteristic (A ∪ B) = characteristic A + characteristic B - characteristic A * characteristic B ∧
    characteristic Aᶜ = 1 - characteristic A := by
  classical
  refine ⟨?_,?_,?_⟩ <;> funext x <;>
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> norm_num [characteristic,hA,hB]

theorem problem09_b (f : ℝ → ℝ) :
    (∀ x, f x = 0 ∨ f x = 1) ↔ ∃ A, f = characteristic A := by
  classical
  constructor
  · intro h
    refine ⟨{x | f x = 1},?_⟩
    funext x
    rcases h x with hx | hx <;> simp [characteristic,hx]
  · rintro ⟨A,rfl⟩ x
    by_cases h : x ∈ A <;> simp [characteristic,h]

theorem problem09_c (f : ℝ → ℝ) : f = f^2 ↔ ∃ A, f = characteristic A := by
  rw [← problem09_b]
  constructor
  · intro h x
    have he : f x = (f x)^2 := congrFun h x
    have hm : f x*(f x-1) = 0 := by nlinarith only [he]
    exact (mul_eq_zero.mp hm).imp id sub_eq_zero.mp
  · intro h
    funext x
    change f x = (f x)^2
    rcases h x with he | he <;> simp [he]

theorem problem10_a (f : ℝ → ℝ) : (∃ g : ℝ → ℝ, f = g^2) ↔ ∀ x, 0 ≤ f x := by
  constructor
  · rintro ⟨g,rfl⟩ x
    exact sq_nonneg (g x)
  · intro h
    exact ⟨fun x => √(f x),funext fun x => (Real.sq_sqrt (h x)).symm⟩

theorem problem10_b (f : ℝ → ℝ) :
    (∃ g : ℝ → ℝ, (∀ x, g x ≠ 0) ∧ f = 1/g) ↔ ∀ x, f x ≠ 0 := by
  constructor
  · rintro ⟨g,hg,rfl⟩ x
    exact one_div_ne_zero (hg x)
  · intro h
    exact ⟨fun x => (f x)⁻¹,fun x => inv_ne_zero (h x),funext fun x => by
      change f x = 1/(f x)⁻¹
      simp⟩

theorem problem10_c (b c : ℝ → ℝ) :
    (∃ f : ℝ → ℝ, ∀ t, (f t)^2+b t*f t+c t = 0) ↔ ∀ t, 0 ≤ (b t)^2-4*c t := by
  constructor
  · rintro ⟨f,h⟩ t
    nlinarith only [h t,sq_nonneg (2*f t+b t)]
  · intro h
    refine ⟨fun t => (-b t+√((b t)^2-4*c t))/2,fun t => ?_⟩
    nlinarith only [Real.sq_sqrt (h t)]

def SolvesLinear (a b f : ℝ → ℝ) : Prop := ∀ t, a t*f t+b t = 0

noncomputable def linearSolution (a b choices : ℝ → ℝ) (t : ℝ) :=
  if a t = 0 then choices t else -(b t)/a t

theorem linearSolution_spec {a b : ℝ → ℝ} (h : ∀ t, a t = 0 → b t = 0) (choices : ℝ → ℝ) :
    SolvesLinear a b (linearSolution a b choices) := by
  intro t
  by_cases ha : a t = 0
  · simp [linearSolution,ha,h t ha]
  · rw [linearSolution,if_neg ha]
    field_simp
    ring

theorem problem10_d (a b : ℝ → ℝ) :
    (∃ f, SolvesLinear a b f) ↔ ∀ t, a t = 0 → b t = 0 := by
  constructor
  · rintro ⟨f,hf⟩ t ht
    simpa [ht] using hf t
  · exact fun h => ⟨linearSolution a b 0,linearSolution_spec h _⟩

/-- At nonzero coefficients the value is forced, and at zero coefficients it is free. -/
theorem problem10_d_all (a b f : ℝ → ℝ) :
    SolvesLinear a b f ↔ (∀ t, a t = 0 → b t = 0) ∧ f = linearSolution a b f := by
  constructor
  · intro h
    refine ⟨(problem10_d a b).mp ⟨f,h⟩,?_⟩
    funext t
    by_cases ha : a t = 0
    · simp [linearSolution,ha]
    · rw [linearSolution,if_neg ha]
      exact (eq_div_iff ha).2 (by linarith only [h t,mul_comm (a t) (f t)])
  · rintro ⟨h,he⟩
    rw [he]
    exact linearSolution_spec h f

theorem problem10_d_unique (a b : ℝ → ℝ) :
    (∃! f, SolvesLinear a b f) ↔ ∀ t, a t ≠ 0 := by
  constructor
  · rintro ⟨f,hf,hu⟩ t ht
    have he := (problem10_d a b).mp ⟨f,hf⟩
    have h₀ := hu (linearSolution a b 0) (linearSolution_spec he _)
    have h₁ := hu (linearSolution a b 1) (linearSolution_spec he _)
    have hh := congrFun (h₀.trans h₁.symm) t
    norm_num [linearSolution,ht] at hh
  · intro h
    have hz : ∀ t, a t = 0 → b t = 0 := fun t ht => (h t ht).elim
    refine ⟨linearSolution a b 0,linearSolution_spec hz _,fun f hf => ?_⟩
    funext t
    have he := congrFun ((problem10_d_all a b f).mp hf).2 t
    simpa [linearSolution,h t] using he

theorem problem10_d_many {a b : ℝ → ℝ} (h : ∀ t, a t = 0 → b t = 0) {t : ℝ} (ht : a t = 0) :
    ∃ F : ℝ → (ℝ → ℝ), Injective F ∧ ∀ c, SolvesLinear a b (F c) := by
  refine ⟨fun c => linearSolution a b (fun _ => c),fun c d hd => ?_,fun _ => linearSolution_spec h _⟩
  simpa [linearSolution,ht] using congrFun hd t

private theorem even_iterate_fixed {α : Type*} (H : α → α) (y : α) (h : H (H y) = y) (n : ℕ) :
    (H^[2*n]) y = y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = (2*n)+2 by omega,iterate_add_apply]
    simpa [iterate_succ_apply,h] using ih

theorem problem11_a {α : Type*} (H : α → α) (y : α) (h : H (H y) = y) : (H^[80]) y = y :=
  even_iterate_fixed H y h 40

theorem problem11_b {α : Type*} (H : α → α) (y : α) (h : H (H y) = y) : (H^[81]) y = H y := by
  rw [show (81 : ℕ) = 80+1 by decide,iterate_succ_apply',problem11_a H y h]

theorem problem11_c {α : Type*} (H : α → α) (y : α) (h : H (H y) = H y) (n : ℕ) :
    (H^[n+1]) y = H y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,h]

noncomputable def idempotentExample (x : ℝ) : ℝ :=
  if x = 1 then 36 else if x = 2 then Real.pi/3 else if x = 13 then 47 else x

theorem problem11_d : ∃ H : ℝ → ℝ, (∀ x, H (H x) = H x) ∧
    H 1 = 36 ∧ H 2 = Real.pi/3 ∧ H 13 = 47 ∧ H 36 = 36 ∧
    H (Real.pi/3) = Real.pi/3 ∧ H 47 = 47 := by
  have h₁ : Real.pi/3 ≠ 1 := by linarith [Real.pi_gt_three]
  have h₂ : Real.pi/3 ≠ 2 := by linarith [Real.pi_lt_four]
  have h₃ : Real.pi/3 ≠ 13 := by linarith [Real.pi_lt_four]
  refine ⟨idempotentExample,fun x => ?_,?_⟩
  · unfold idempotentExample
    by_cases hx : x = 1
    · subst x; norm_num
    by_cases hy : x = 2
    · subst x; norm_num [h₁,h₂,h₃]
    by_cases hz : x = 13
    · subst x; norm_num
    · simp [hx,hy,hz]
  · norm_num [idempotentExample,h₁,h₂,h₃]

theorem problem11_e : ∃ H : ℝ → ℝ, (∀ x, H (H x) = H x) ∧ H 1 = 7 ∧ H 17 = 18 := by
  let H (x : ℝ) := if x = 1 then (7:ℝ) else if x = 17 then 18 else x
  refine ⟨H,fun x => ?_,by norm_num [H]⟩
  by_cases h₁ : x = 1
  · subst x; norm_num [H]
  by_cases h₂ : x = 17
  · subst x; norm_num [H]
  · simp [H,h₁,h₂]

section Parity

variable {f g : ℝ → ℝ}

theorem problem12_a_even (hf : Function.Even f) (hg : Function.Even g) : Function.Even (f+g) := by
  intro x
  change f (-x)+g (-x) = f x+g x
  rw [hf,hg]

theorem problem12_a_odd (hf : Function.Odd f) (hg : Function.Odd g) : Function.Odd (f+g) := by
  intro x
  change f (-x)+g (-x) = -(f x+g x)
  rw [hf,hg]
  ring

theorem problem12_a_mixed :
    ∃ f g : ℝ → ℝ, Function.Even f ∧ Function.Odd g ∧
      ¬Function.Even (f+g) ∧ ¬Function.Odd (f+g) := by
  refine ⟨1,id,fun _ => rfl,fun _ => rfl,fun h => ?_,fun h => ?_⟩
  · have he := h 1
    change 1+(-1:ℝ) = 1+1 at he
    norm_num at he
  · have he := h 0
    change 1+(-0:ℝ) = -(1+0) at he
    norm_num at he

theorem problem12_b_ee (hf : Function.Even f) (hg : Function.Even g) : Function.Even (f*g) := by
  intro x
  change f (-x)*g (-x) = f x*g x
  rw [hf,hg]

theorem problem12_b_oo (hf : Function.Odd f) (hg : Function.Odd g) : Function.Even (f*g) := by
  intro x
  change f (-x)*g (-x) = f x*g x
  rw [hf,hg]
  ring

theorem problem12_b_eo (hf : Function.Even f) (hg : Function.Odd g) : Function.Odd (f*g) := by
  intro x
  change f (-x)*g (-x) = -(f x*g x)
  rw [hf,hg]
  ring

theorem problem12_b_oe (hf : Function.Odd f) (hg : Function.Even g) : Function.Odd (f*g) := by
  rw [mul_comm]
  exact problem12_b_eo hg hf

theorem problem12_c_inner_even (f : ℝ → ℝ) (hg : Function.Even g) : Function.Even (f ∘ g) :=
  fun x => congrArg f (hg x)

theorem problem12_c_eo (hf : Function.Even f) (hg : Function.Odd g) : Function.Even (f ∘ g) := by
  intro x
  change f (g (-x)) = f (g x)
  rw [hg,hf]

theorem problem12_c_oo (hf : Function.Odd f) (hg : Function.Odd g) : Function.Odd (f ∘ g) := by
  intro x
  change f (g (-x)) = -f (g x)
  rw [hg,hf]

theorem problem12_d (hf : Function.Even f) :
    ∃ G : ℝ → (ℝ → ℝ), Injective G ∧ ∀ c x, f x = G c |x| := by
  let G (c x : ℝ) := if x < 0 then c else f x
  refine ⟨G,fun c d h => ?_,fun c x => ?_⟩
  · simpa [G] using congrFun h (-1)
  · rw [show G c |x| = f |x| by simp [G,not_lt.mpr (abs_nonneg x)]]
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,hf]

noncomputable def evenPart (f : ℝ → ℝ) (x : ℝ) := (f x+f (-x))/2
noncomputable def oddPart (f : ℝ → ℝ) (x : ℝ) := (f x-f (-x))/2

theorem problem13_a (f : ℝ → ℝ) :
    Function.Even (evenPart f) ∧ Function.Odd (oddPart f) ∧ f = evenPart f + oddPart f := by
  refine ⟨fun x => ?_,fun x => ?_,?_⟩
  · simp only [evenPart,neg_neg]; ring
  · simp only [oddPart,neg_neg]; ring
  · funext x
    change f x = evenPart f x + oddPart f x
    unfold evenPart oddPart
    ring

theorem problem13_b (f e o : ℝ → ℝ) (he : Function.Even e) (ho : Function.Odd o) (h : f = e+o) :
    e = evenPart f ∧ o = oddPart f := by
  subst f
  constructor <;> funext x
  · simp only [evenPart,Pi.add_apply,he x,ho x]
    ring
  · simp only [oddPart,Pi.add_apply,he x,ho x]
    ring

end Parity

theorem problem14 (f g : ℝ → ℝ) :
    (fun x => max (f x) (g x)) = (fun x => (f x+g x+|f x-g x|)/2) ∧
    (fun x => min (f x) (g x)) = (fun x => (f x+g x-|f x-g x|)/2) := by
  constructor <;> funext x
  · rcases le_total (f x) (g x) with h | h
    · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  · rcases le_total (f x) (g x) with h | h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring

theorem problem15_a (f : ℝ → ℝ) : f = fun x => max (f x) 0 + min (f x) 0 := by
  funext x
  rcases le_total (f x) 0 with h | h
  · simp [max_eq_right h,min_eq_left h]
  · simp [max_eq_left h,min_eq_right h]

theorem problem15_b (f : ℝ → ℝ) :
    ∃ G : ℕ → (ℝ → ℝ) × (ℝ → ℝ), Injective G ∧ ∀ n,
      (∀ x, 0 ≤ (G n).1 x ∧ 0 ≤ (G n).2 x) ∧ f = (G n).1 - (G n).2 := by
  let G (n : ℕ) : (ℝ → ℝ) × (ℝ → ℝ) :=
    (fun x => max (f x) 0+n,fun x => -min (f x) 0+n)
  refine ⟨G,fun n m h => ?_,fun n => ⟨fun x => ?_,?_⟩⟩
  · have he := congrFun (congrArg Prod.fst h) 0
    change max (f 0) 0 + (n : ℝ) = max (f 0) 0 + (m : ℝ) at he
    exact_mod_cast (add_left_cancel he : (n : ℝ) = m)
  · exact ⟨add_nonneg (le_max_right _ _) (by positivity),
      add_nonneg (neg_nonneg.mpr (min_le_right _ _)) (by positivity)⟩
  · funext x
    have he := congrFun (problem15_a f) x
    change f x = (max (f x) 0+n)-(-min (f x) 0+n)
    linarith only [he]

def Additive (f : ℝ → ℝ) : Prop := ∀ x y, f (x+y) = f x+f y

private theorem additive_zero {f : ℝ → ℝ} (h : Additive f) : f 0 = 0 := by
  have he := h 0 0
  rw [zero_add] at he
  linarith

private def asAddHom (f : ℝ → ℝ) (h : Additive f) : ℝ →+ ℝ :=
  ⟨⟨f,additive_zero h⟩,h⟩

theorem problem16_a (f : ℝ → ℝ) (hf : Additive f) (xs : List ℝ) :
    f xs.sum = (xs.map f).sum := by
  induction xs with
  | nil => exact additive_zero hf
  | cons x xs ih => simp only [List.sum_cons,List.map_cons,hf x xs.sum,ih]

theorem problem16_b (f : ℝ → ℝ) (hf : Additive f) (q : ℚ) : f q = f 1 * q := by
  let g := asAddHom f hf
  have he := map_rat_smul g q (1 : ℝ)
  change f (q • (1 : ℝ)) = q • f 1 at he
  simpa [Rat.smul_def,mul_comm] using he

def MultiplicativeRule (f : ℝ → ℝ) : Prop := ∀ x y, f (x*y) = f x*f y

theorem problem17_a (f : ℝ → ℝ) (hm : MultiplicativeRule f) (hn : ∃ x, f x ≠ 0) : f 1 = 1 := by
  obtain ⟨x,hx⟩ := hn
  have he := hm x 1
  rw [mul_one] at he
  exact mul_left_cancel₀ hx (by simpa using he.symm)

theorem problem17_b (f : ℝ → ℝ) (ha : Additive f) (hm : MultiplicativeRule f)
    (hn : ∃ x, f x ≠ 0) (q : ℚ) : f q = q := by
  rw [problem16_b f ha,problem17_a f hm hn,one_mul]

theorem problem17_c (f : ℝ → ℝ) (hm : MultiplicativeRule f)
    (hn : ∃ x, f x ≠ 0) {x : ℝ} (hx : 0 < x) : 0 < f x := by
  have hs : √x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  have hfs : f (√x) ≠ 0 := by
    intro h
    have he := hm (√x) (√x)⁻¹
    rw [mul_inv_cancel₀ hs,problem17_a f hm hn,h,zero_mul] at he
    norm_num at he
  rw [← Real.mul_self_sqrt hx.le,hm]
  exact mul_self_pos.mpr hfs

theorem problem17_d (f : ℝ → ℝ) (ha : Additive f) (hm : MultiplicativeRule f)
    (hn : ∃ x, f x ≠ 0) : StrictMono f := by
  intro x y hxy
  have he := ha x (y-x)
  rw [show x+(y-x) = y by ring] at he
  linarith only [he,problem17_c f hm hn (sub_pos.mpr hxy)]

theorem problem17_e (f : ℝ → ℝ) (ha : Additive f) (hm : MultiplicativeRule f)
    (hn : ∃ x, f x ≠ 0) : f = id := by
  funext x
  change f x = x
  have hmono := problem17_d f ha hm hn
  rcases lt_trichotomy (f x) x with h | h | h
  · obtain ⟨q,hq,hx⟩ := exists_rat_btwn h
    have he := hmono hx
    rw [problem17_b f ha hm hn] at he
    linarith
  · exact h
  · obtain ⟨q,hx,hq⟩ := exists_rat_btwn h
    have he := hmono hx
    rw [problem17_b f ha hm hn] at he
    linarith

private theorem zeroProductIff (f g : ℝ → ℝ) :
    (∀ x y, f x*g y = 0) ↔ f = 0 ∨ g = 0 := by
  constructor
  · intro h
    by_cases hf : f = 0
    · exact Or.inl hf
    · right
      have hx : ∃ x, f x ≠ 0 := by
        by_contra! h
        exact hf (funext h)
      obtain ⟨x,hx⟩ := hx
      funext y
      exact (mul_eq_zero.mp (h x y)).resolve_left hx
  · rintro (rfl | rfl) x y
    · exact zero_mul _
    · exact mul_zero _

theorem problem18 (f g h k : ℝ → ℝ) :
    (∀ x y, f x*g y = h x*k y) ↔
      ((f = 0 ∨ g = 0) ∧ (h = 0 ∨ k = 0)) ∨
        ∃ c : ℝ, c ≠ 0 ∧ (∀ x, h x = c*f x) ∧ (∀ y, k y = c⁻¹*g y) := by
  constructor
  · intro hrel
    by_cases hzero : f = 0 ∨ g = 0
    · refine Or.inl ⟨hzero,(zeroProductIff h k).mp (fun x y => ?_)⟩
      rw [← hrel]
      exact (zeroProductIff f g).mpr hzero x y
    · right
      have hf : ∃ x, f x ≠ 0 := by
        by_contra! h
        exact hzero (Or.inl (funext h))
      have hg : ∃ y, g y ≠ 0 := by
        by_contra! h
        exact hzero (Or.inr (funext h))
      obtain ⟨x,hx⟩ := hf
      obtain ⟨y,hy⟩ := hg
      have hp : h x*k y ≠ 0 := hrel x y ▸ mul_ne_zero hx hy
      let c := h x/f x
      have hc : c ≠ 0 := div_ne_zero (left_ne_zero_of_mul hp) hx
      have hcx : f x*c = h x := by dsimp [c]; field_simp
      have hcy (z : ℝ) : g z = c*k z := by
        apply mul_left_cancel₀ hx
        rw [← mul_assoc,hcx,hrel]
      refine ⟨c,hc,fun z => ?_,fun z => ?_⟩
      · apply mul_right_cancel₀ (right_ne_zero_of_mul hp)
        calc
          h z*k y = f z*g y := (hrel z y).symm
          _ = (c*f z)*k y := by rw [hcy y]; ring
      · rw [hcy z,← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  · rintro (⟨hfg,hhk⟩ | ⟨c,hc,hh,hk⟩) x y
    · rw [(zeroProductIff f g).mpr hfg x y,(zeroProductIff h k).mpr hhk x y]
    · rw [hh,hk]
      symm
      calc
        _ = (c*c⁻¹)*(f x*g y) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hc,one_mul]

theorem problem19_a_i : ¬∃ f g : ℝ → ℝ, ∀ x y, f x+g y = x*y := by
  rintro ⟨f,g,h⟩
  linarith only [h 0 0,h 0 1,h 1 0,h 1 1]

theorem problem19_a_ii : ¬∃ f g : ℝ → ℝ, ∀ x y, f x*g y = x+y := by
  rintro ⟨f,g,h⟩
  have h0 : f 0*g 0 = 0 := by simpa using h 0 0
  have h1 : f 0*g 1 = 1 := by simpa using h 0 1
  have h2 : f 1*g 0 = 1 := by simpa using h 1 0
  rcases mul_eq_zero.mp h0 with he | he
  · simp [he] at h1
  · simp [he] at h2

theorem problem19_b (f g : ℝ → ℝ) :
    (∀ x y, f (x+y) = g (x*y)) ↔ ∃ c : ℝ, (∀ x, f x = c) ∧ ∀ x, g x = c := by
  constructor
  · intro h
    have hf (x : ℝ) : f x = g 0 := by simpa using h x 0
    exact ⟨g 0,hf,fun x => by simpa using (h x 1).symm.trans (hf (x+1))⟩
  · rintro ⟨c,hf,hg⟩ x y
    rw [hf,hg]

theorem problem20_a : ∃ f : ℝ → ℝ, f 0 ≠ f 1 ∧ ∀ x y, |f y-f x| ≤ |y-x| :=
  ⟨id,by norm_num,fun _ _ => le_rfl⟩

theorem problem20_b_abs (f : ℝ → ℝ) (h : ∀ x y, f y-f x ≤ (y-x)^2) (x y : ℝ) :
    |f y-f x| ≤ (y-x)^2 := by
  apply abs_le.mpr
  exact ⟨by linarith only [h y x,show (x-y)^2 = (y-x)^2 by ring],h x y⟩

private theorem partitionQuotient (f : ℝ → ℝ)
    (hf : ∀ x y, f y-f x ≤ (y-x)^2) (x y : ℝ) (n : ℕ) (hn : 0 < n) :
    f y-f x ≤ (y-x)^2/(n : ℝ) := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  let δ : ℝ := (y-x)/n
  have hsum (m : ℕ) : f (x+(m:ℝ)*δ)-f x ≤ (m:ℝ)*δ^2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := hf (x+(m:ℝ)*δ) (x+((m+1:ℕ):ℝ)*δ)
      have he : x+((m+1:ℕ):ℝ)*δ-(x+(m:ℝ)*δ) = δ := by push_cast; ring
      rw [he] at h
      linarith only [ih,h,show (((m+1:ℕ):ℝ)*δ^2) = (m:ℝ)*δ^2+δ^2 by push_cast; ring]
  have hδ : (n:ℝ)*δ = y-x := by
    dsimp [δ]
    field_simp
  have hpower : (n:ℝ)*δ^2 = (y-x)^2/(n:ℝ) := by
    calc
      _ = ((n:ℝ)*δ)*δ := by ring
      _ = _ := by rw [hδ]; dsimp [δ]; ring
  simpa only [hδ,add_sub_cancel,hpower] using hsum n

theorem problem20_b (f : ℝ → ℝ) (hf : ∀ x y, f y-f x ≤ (y-x)^2) :
    ∀ x y, f x = f y := by
  have hle (x y : ℝ) : f y ≤ f x := by
    by_contra! hp
    obtain ⟨n,hn⟩ := exists_nat_gt ((y-x)^2/(f y-f x))
    have hnr : 0 < (n:ℝ) :=
      (div_nonneg (sq_nonneg _) (sub_nonneg.mpr hp.le)).trans_lt hn
    have hn' : 0 < n := by exact_mod_cast hnr
    have h := partitionQuotient f hf x y n hn'
    have hbig := (div_lt_iff₀ (sub_pos.mpr hp)).mp hn
    have hsmall := (le_div_iff₀ hnr).mp h
    linarith only [hbig,hsmall]
  exact fun x y => le_antisymm (hle y x) (hle x y)

theorem problem21_a :
    ¬∀ f g h : ℝ → ℝ, f ∘ (g+h) = (f ∘ g)+(f ∘ h) := by
  intro h
  have he := congrFun (h (fun _ => 1) 0 0) 0
  norm_num at he

theorem problem21_b (f g h : ℝ → ℝ) : (g+h) ∘ f = (g ∘ f)+(h ∘ f) := rfl
theorem problem21_c (f g : ℝ → ℝ) : 1/(f ∘ g) = (1/f) ∘ g := rfl

theorem problem21_d :
    ¬∀ f g : ℝ → ℝ, (∀ x, g x ≠ 0 ∧ f (g x) ≠ 0) → 1/(f ∘ g) = f ∘ (1/g) := by
  intro h
  have he := congrFun (h (fun _ => 2) (fun _ => 1) (fun _ => by norm_num)) 0
  change 1/(2:ℝ) = 2 at he
  norm_num at he

theorem problem22_a {α β γ : Type*} (f : α → β) (h : β → γ) {x y : α}
    (he : f x = f y) : (h ∘ f) x = (h ∘ f) y := congrArg h he

theorem problem22_b {α β γ : Type*} [Nonempty γ] (f : α → β) (g : α → γ)
    (hg : ∀ x y, f x = f y → g x = g y) : ∃ h : β → γ, g = h ∘ f := by
  classical
  let h (z : β) : γ := if hz : ∃ x, f x = z then g (Classical.choose hz) else Classical.choice ‹Nonempty γ›
  refine ⟨h,?_⟩
  funext x
  have hx : ∃ y, f y = f x := ⟨x,rfl⟩
  change g x = h (f x)
  dsimp only [h]
  rw [dif_pos hx]
  exact hg x _ (Classical.choose_spec hx).symm

theorem problem23_a {α β : Type*} {f : α → β} {g : β → α} (h : f ∘ g = id) :
    Injective g := by
  have hl : LeftInverse f g := fun x => congrFun h x
  exact hl.injective

theorem problem23_b {α β : Type*} {f : α → β} {g : β → α} (h : f ∘ g = id) :
    Surjective f := by
  intro y
  exact ⟨g y,congrFun h y⟩

theorem problem24_a {α β : Type*} [Nonempty α] (g : α → β) (hg : Injective g) :
    ∃ f : β → α, f ∘ g = id := by
  obtain ⟨f,hf⟩ := hg.hasLeftInverse
  exact ⟨f,funext hf⟩

theorem problem24_b {α β : Type*} (f : α → β) (hf : Surjective f) :
    ∃ g : β → α, f ∘ g = id := by
  obtain ⟨g,hg⟩ := hf.hasRightInverse
  exact ⟨g,funext hg⟩

theorem problem25 :
    ∃ f : ℝ → ℝ, (∃ g : ℝ → ℝ, g ∘ f = id) ∧ ¬∃ h : ℝ → ℝ, f ∘ h = id := by
  refine ⟨Real.exp,⟨Real.log,funext Real.log_exp⟩,?_⟩
  rintro ⟨h,hh⟩
  obtain ⟨x,hx⟩ := problem23_b hh 0
  exact (Real.exp_pos x).ne' hx

theorem problem26 {α β : Type*} (f : α → β) (g h : β → α)
    (hg : f ∘ g = id) (hh : h ∘ f = id) : g = h := by
  calc
    g = (h ∘ f) ∘ g := by rw [hh]; rfl
    _ = h ∘ (f ∘ g) := rfl
    _ = h := by rw [hg]; rfl

theorem problem27_a (g : ℝ → ℝ) :
    (fun x : ℝ => x+1) ∘ g = g ∘ (fun x : ℝ => x+1) ↔ ∀ x, g (x+1) = g x+1 := by
  constructor
  · intro h x
    exact (congrFun h x).symm
  · intro h
    funext x
    exact (h x).symm

theorem problem27_a_example (c : ℝ) :
    (fun x : ℝ => x+1) ∘ (fun x : ℝ => x+c) = (fun x : ℝ => x+c) ∘ (fun x : ℝ => x+1) := by
  apply (problem27_a _).2
  intro x
  ring

theorem problem27_b (c : ℝ) (g : ℝ → ℝ) : (fun _ : ℝ => c) ∘ g = g ∘ (fun _ : ℝ => c) ↔ g c = c := by
  exact ⟨fun h => (congrFun h 0).symm,fun h => funext fun _ => h.symm⟩

theorem problem27_c (f : ℝ → ℝ) : (∀ g : ℝ → ℝ, f ∘ g = g ∘ f) ↔ f = id := by
  constructor
  · intro h
    funext x
    exact congrFun (h (fun _ => x)) 0
  · rintro rfl g
    rfl

abbrev RealFunctions := ℝ → ℝ

theorem problem28_a (f g h : RealFunctions) :
    (f+(g+h) = (f+g)+h) ∧ (f+0 = f ∧ 0+f = f) ∧
    (f + -f = 0 ∧ -f+f = 0) ∧ f+g = g+f ∧
    (f*(g*h) = (f*g)*h) ∧ (f*1 = f ∧ 1*f = f ∧ (1 : RealFunctions) ≠ 0) ∧
    f*g = g*f ∧ f*(g+h) = f*g+f*h := by
  exact ⟨(add_assoc f g h).symm,⟨add_zero _,zero_add _⟩,
    ⟨add_neg_cancel _,neg_add_cancel _⟩,add_comm _ _,(mul_assoc f g h).symm,
    ⟨mul_one _,one_mul _,one_ne_zero⟩,mul_comm _ _,mul_add _ _ _⟩

theorem problem28_b : ∃ f : RealFunctions, f ≠ 0 ∧ ¬∃ g : RealFunctions, f*g = 1 := by
  refine ⟨id,fun h => ?_,?_⟩
  · have he := congrFun h 1
    change (1:ℝ) = 0 at he
    norm_num at he
  · rintro ⟨g,h⟩
    have he := congrFun h 0
    change 0*g 0 = (1:ℝ) at he
    norm_num at he

/-- P10–P12, with the disjoint cases in P10 stated explicitly. -/
structure PositiveRules (P : Set RealFunctions) : Prop where
  trichotomy : ∀ f, f = 0 ∨ f ∈ P ∨ -f ∈ P
  zero_not_mem : (0 : RealFunctions) ∉ P
  neg_not_mem : ∀ f, f ∈ P → -f ∉ P
  add_mem : ∀ {f g}, f ∈ P → g ∈ P → f+g ∈ P
  mul_mem : ∀ {f g}, f ∈ P → g ∈ P → f*g ∈ P

theorem problem28_c : ¬∃ P : Set RealFunctions, PositiveRules P := by
  classical
  rintro ⟨P,h⟩
  let f := characteristic ({0} : Set ℝ)
  let g := characteristic ({1} : Set ℝ)
  have hf : f ≠ 0 := by
    intro he
    have hh := congrFun he 0
    norm_num [f,characteristic] at hh
  have hg : g ≠ 0 := by
    intro he
    have hh := congrFun he 1
    norm_num [g,characteristic] at hh
  have hmul : f*g = 0 := by
    funext x
    change f x*g x = 0
    by_cases hx : x = 0
    · subst x
      norm_num [f,g,characteristic]
    · simp [f,characteristic,hx]
  have hsq {u : RealFunctions} (hu : u ≠ 0) : u*u ∈ P := by
    rcases h.trichotomy u with he | hp | hp
    · exact (hu he).elim
    · exact h.mul_mem hp hp
    · simpa only [neg_mul_neg] using h.mul_mem hp hp
  have he : (f*f)*(g*g) = 0 := by
    calc
      _ = (f*g)*(f*g) := by ring
      _ = 0 := by simp [hmul]
  exact h.zero_not_mem (he ▸ h.mul_mem (hsq hf) (hsq hg))

def PointwiseStrict (f g : RealFunctions) : Prop := ∀ x, f x < g x

theorem problem28_d_no_trichotomy :
    ¬∀ f g, f = g ∨ PointwiseStrict f g ∨ PointwiseStrict g f := by
  intro h
  rcases h id 0 with he | hs | hs
  · have hp := congrFun he 1
    change (1 : ℝ) = 0 at hp
    norm_num at hp
  · have hp := hs 0
    change (0 : ℝ) < 0 at hp
    exact (lt_irrefl _ hp)
  · have hp := hs 0
    change (0 : ℝ) < 0 at hp
    exact (lt_irrefl _ hp)

theorem problem28_d_trans {f g h : RealFunctions} (hfg : PointwiseStrict f g) (hgh : PointwiseStrict g h) :
    PointwiseStrict f h := fun x => (hfg x).trans (hgh x)

theorem problem28_d_add {f g : RealFunctions} (h : PointwiseStrict f g) (a : RealFunctions) :
    PointwiseStrict (f+a) (g+a) := fun x => add_lt_add_left (h x) (a x)

theorem problem28_d_mul {f g a : RealFunctions} (h : PointwiseStrict f g)
    (ha : PointwiseStrict 0 a) : PointwiseStrict (f*a) (g*a) :=
  fun x => mul_lt_mul_of_pos_right (h x) (ha x)

theorem problem28_e_left :
    ¬∀ f g h : RealFunctions, PointwiseStrict f g → PointwiseStrict (h ∘ f) (h ∘ g) := by
  intro h
  have he := h 0 1 0 (fun _ => zero_lt_one) 0
  exact (lt_irrefl (0 : ℝ)) he

theorem problem28_e_right {f g : RealFunctions} (h : PointwiseStrict f g) (k : RealFunctions) :
    PointwiseStrict (f ∘ k) (g ∘ k) := fun x => h (k x)

namespace RealGraph

def reciprocal (f : RealGraph) : RealGraph := div (ofRule univ (fun _ => 1)) f

/-- Problem 21(b) for partial functions, including equality of domains. -/
theorem problem21_b_partial (f g h : RealGraph) : comp (add g h) f = add (comp g f) (comp h f) := by
  apply eq_of_graph
  ext ⟨x,z⟩
  constructor
  · rintro ⟨u,hu,a,b,ha,hb,rfl⟩
    exact ⟨a,b,⟨u,hu,ha⟩,⟨u,hu,hb⟩,rfl⟩
  · rintro ⟨a,b,⟨u,hu,ha⟩,⟨v,hv,hb⟩,rfl⟩
    have he := f.unique hu hv
    subst v
    exact ⟨u,hu,a,b,ha,hb,rfl⟩

/-- Problem 21(c) for partial functions, with zero denominators excluded on both sides. -/
theorem problem21_c_partial (f g : RealGraph) : reciprocal (comp f g) = comp (reciprocal f) g := by
  apply eq_of_graph
  ext ⟨x,z⟩
  constructor
  · rintro ⟨a,b,⟨_,ha⟩,⟨y,hy,hfb⟩,hb,he⟩
    exact ⟨y,hy,a,b,⟨mem_univ _,ha⟩,hfb,hb,he⟩
  · rintro ⟨y,hy,a,b,⟨_,ha⟩,hfb,hb,he⟩
    exact ⟨a,b,⟨mem_univ _,ha⟩,⟨y,hy,hfb⟩,hb,he⟩

end RealGraph

section ChapterExamples

noncomputable def squareGraph : RealGraph := .ofRule univ square

noncomputable def rationalPlusGraph : RealGraph :=
  .ofRule univ fun x => (x^3+3*x+5)/(x^2+1)

noncomputable def rationalMinusGraph : RealGraph :=
  .ofRule {x | x^2-1 ≠ 0} fun x => (x^3+3*x+5)/(x^2-1)

theorem rationalMinus_domain : rationalMinusGraph.domain = {x | x ≠ 1 ∧ x ≠ -1} := by
  rw [rationalMinusGraph,RealGraph.domain_ofRule]
  ext x
  change x^2-1 ≠ 0 ↔ x ≠ 1 ∧ x ≠ -1
  rw [show x^2-1 = (x-1)*(x+1) by ring,mul_ne_zero_iff,sub_ne_zero]
  constructor <;> rintro ⟨h,k⟩ <;> exact ⟨h,fun he => k (by linarith)⟩

noncomputable def restrictedSquareGraph : RealGraph :=
  .ofRule (Icc (-17) (Real.pi/3)) square

noncomputable def rationalIndicator (x : ℝ) : ℝ := 1-rationalTest x

theorem rationalIndicator_translate (x : ℝ) (q : ℚ) :
    rationalIndicator (x+q) = rationalIndicator x := by
  classical
  simp [rationalIndicator,rationalTest,irrational_add_ratCast_iff]

def thetaDomain (x : ℝ) : Prop :=
  x = 2 ∨ x = 17 ∨ x = Real.pi^2/17 ∨ x = 36/Real.pi ∨
    ∃ a b : ℚ, x = (a : ℝ)+b*√2

noncomputable def thetaValue (x : ℝ) : ℝ :=
  if x = 2 then 5 else if x = 17 then 36/Real.pi else
  if x = Real.pi^2/17 ∨ x = 36/Real.pi then 28 else 16

noncomputable def thetaGraph : RealGraph := .ofRule {x | thetaDomain x} thetaValue

theorem theta_special_values :
    thetaValue 2 = 5 ∧ thetaValue 17 = 36/Real.pi ∧
    thetaValue (Real.pi^2/17) = 28 ∧ thetaValue (36/Real.pi) = 28 := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have hpos := mul_pos (show 0 < 4-Real.pi by linarith [Real.pi_lt_four])
    (show 0 < 4+Real.pi by linarith)
  have hs : Real.pi^2 < 16 := by nlinarith only [hpos]
  have hq : Real.pi^2/17 < 1 := by linarith
  have h₁ : Real.pi^2/17 ≠ 2 := by linarith
  have h₂ : Real.pi^2/17 ≠ 17 := by linarith
  have h₃ : 36/Real.pi ≠ 2 := by
    intro he
    have hh := (div_eq_iff hπ.ne').mp he
    linarith [Real.pi_lt_four]
  have h₄ : 36/Real.pi ≠ 17 := by
    intro he
    have hh := (div_eq_iff hπ.ne').mp he
    linarith [Real.pi_gt_three]
  norm_num [thetaValue,h₁,h₂,h₃,h₄]

noncomputable def cubicFamily (parameter x : ℝ) : ℝ := x^3+parameter

/-- Decimal positions are indexed by powers of ten. The floor convention chooses
the terminating expansion when a number has two expansions. -/
noncomputable def decimalDigit (x : ℝ) (k : ℤ) : ℤ := ⌊|x|/((10 : ℝ)^k)⌋ % 10

noncomputable def countSevens (x : ℝ) : ℝ := by
  classical
  exact if h : ({k : ℤ | decimalDigit x k = 7} : Set ℤ).Finite then
    (h.toFinset.card : ℝ) else -Real.pi

theorem countSevens_infinite (x : ℝ) (h : ({k : ℤ | decimalDigit x k = 7} : Set ℤ).Infinite) :
    countSevens x = -Real.pi := by
  classical
  simp [countSevens,h]

theorem extensionality_example :
    (fun x : ℝ => x^2) = fun x => x^2+3*x+3-3*(x+1) := by
  funext x
  ring

end ChapterExamples

/-- The ordered pair in the appendix, represented by a set of sets. -/
def orderedPair {α : Type*} (a b : α) : Set (Set α) := {{a},{a,b}}

theorem orderedPair_eq_iff {α : Type*} {a b c d : α} :
    orderedPair a b = orderedPair c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have first_mem (a b : α) (s : Set α) (hs : s ∈ orderedPair a b) : a ∈ s := by
      change s ∈ ({ {a}, {a,b} } : Set (Set α)) at hs
      simp only [mem_insert_iff,mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> simp
    have hc : ({c} : Set α) ∈ orderedPair a b := by rw [h]; simp [orderedPair]
    have he : a = c := mem_singleton_iff.mp (first_mem a b _ hc)
    subst c
    have hb : b ∈ ⋃₀ orderedPair a d := by
      rw [← h]
      exact mem_sUnion.mpr ⟨{a,b},by simp [orderedPair],by simp⟩
    have hd : d ∈ ⋃₀ orderedPair a b := by
      rw [h]
      exact mem_sUnion.mpr ⟨{a,d},by simp [orderedPair],by simp⟩
    have hb' : b = a ∨ b = d := by simpa [orderedPair,or_comm] using hb
    have hd' : d = a ∨ d = b := by simpa [orderedPair,or_comm] using hd
    refine ⟨rfl,?_⟩
    rcases hb' with rfl | he
    · exact (hd'.elim id id).symm
    · exact he
  · rintro ⟨rfl,rfl⟩
    rfl

end Spivak.Calculus.Chapter03
