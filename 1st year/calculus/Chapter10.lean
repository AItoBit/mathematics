import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! # Spivak, Calculus, Chapter 10: Differentiation
Theorems use HasDerivAt so that undefined derivatives are never mistaken for zero.
-/
open Set Filter Topology
namespace Spivak.Calculus.Chapter10
noncomputable section

theorem theorem1 (a c : ℝ) : HasDerivAt (fun _ => c) 0 a := hasDerivAt_const a c
theorem theorem2 (a : ℝ) : HasDerivAt (fun x : ℝ => x) 1 a := hasDerivAt_id a
theorem theorem3 {f g : ℝ → ℝ} {a d e : ℝ} (hf : HasDerivAt f d a) (hg : HasDerivAt g e a) :
    HasDerivAt (fun x => f x+g x) (d+e) a := hf.add hg
theorem theorem4 {f g : ℝ → ℝ} {a d e : ℝ} (hf : HasDerivAt f d a) (hg : HasDerivAt g e a) :
    HasDerivAt (fun x => f x*g x) (d*g a+f a*e) a := by
  convert hf.mul hg using 1 <;> ring
theorem theorem5 {f : ℝ → ℝ} {a d : ℝ} (hf : HasDerivAt f d a) (c : ℝ) :
    HasDerivAt (fun x => c*f x) (c*d) a := hf.const_mul c
theorem theorem6 (n : ℕ) (a : ℝ) : HasDerivAt (fun x : ℝ => x^n) (n*a^(n-1)) a := hasDerivAt_pow n a
theorem theorem7 {g : ℝ → ℝ} {a e : ℝ} (hg : HasDerivAt g e a) (h : g a≠0) :
    HasDerivAt (fun x => 1/g x) (-e/(g a)^2) a := by
  simpa [one_div,neg_div] using hg.inv h
theorem theorem8 {f g : ℝ → ℝ} {a d e : ℝ} (hf : HasDerivAt f d a) (hg : HasDerivAt g e a) (h : g a≠0) :
    HasDerivAt (fun x => f x/g x) ((d*g a-f a*e)/(g a)^2) a := hf.div hg h
theorem theorem9 {f g : ℝ → ℝ} {a d e : ℝ} (hf : HasDerivAt f d (g a)) (hg : HasDerivAt g e a) :
    HasDerivAt (fun x => f (g x)) (d*e) a := hf.comp a hg

namespace Exercises

theorem ex1_1 (x : ℝ)  :
    HasDerivAt (fun x : ℝ => (Real.sin (x+(x^2)))) (Real.cos (x+(x^2))*(1+((2:ℝ)*x^1*1))) x := by
  convert ((((hasDerivAt_id x)).add (((hasDerivAt_id x)).pow 2)).sin) using 1 <;> ring

theorem ex1_2 (x : ℝ)  :
    HasDerivAt (fun x : ℝ => ((Real.sin x)+(Real.sin (x^2)))) ((Real.cos x*1)+(Real.cos (x^2)*((2:ℝ)*x^1*1))) x := by
  convert ((((hasDerivAt_id x)).sin).add ((((hasDerivAt_id x)).pow 2).sin)) using 1 <;> ring

theorem ex1_3 (x : ℝ)  :
    HasDerivAt (fun x : ℝ => (Real.sin (Real.cos x))) (Real.cos (Real.cos x)*(-Real.sin x*1)) x := by
  convert ((((hasDerivAt_id x)).cos).sin) using 1 <;> ring

theorem ex1_4 (x : ℝ)  :
    HasDerivAt (fun x : ℝ => (Real.sin (Real.sin x))) (Real.cos (Real.sin x)*(Real.cos x*1)) x := by
  convert ((((hasDerivAt_id x)).sin).sin) using 1 <;> ring

theorem ex1_5 (x : ℝ) (h7027142 : x≠0) :
    HasDerivAt (fun x : ℝ => (Real.sin ((Real.cos x)/x))) (Real.cos ((Real.cos x)/x)*(((-Real.sin x*1)*x-(Real.cos x)*1)/x^2)) x := by
  convert (((((hasDerivAt_id x)).cos).div ((hasDerivAt_id x)) h7027142).sin) using 1 <;> ring

theorem ex1_6 (x : ℝ) (h7027142 : x≠0) :
    HasDerivAt (fun x : ℝ => ((Real.sin (Real.cos x))/x)) (((Real.cos (Real.cos x)*(-Real.sin x*1))*x-(Real.sin (Real.cos x))*1)/x^2) x := by
  convert (((((hasDerivAt_id x)).cos).sin).div ((hasDerivAt_id x)) h7027142) using 1 <;> ring

theorem ex1_7 (x : ℝ)  :
    HasDerivAt (fun x : ℝ => (Real.sin (x+(Real.sin x)))) (Real.cos (x+(Real.sin x))*(1+(Real.cos x*1))) x := by
  convert ((((hasDerivAt_id x)).add (((hasDerivAt_id x)).sin)).sin) using 1 <;> ring

theorem ex1_8 (x : ℝ)  :
    HasDerivAt (fun x : ℝ => (Real.sin (Real.cos (Real.sin x)))) (Real.cos (Real.cos (Real.sin x))*(-Real.sin (Real.sin x)*(Real.cos x*1))) x := by
  convert (((((hasDerivAt_id x)).sin).cos).sin) using 1 <;> ring

theorem ex2_1 (x : ℝ)  :
    HasDerivAt (fun x : ℝ => (Real.sin (((x+1)^2)*(x+2)))) (Real.cos (((x+1)^2)*(x+2))*(((2:ℝ)*(x+1)^1*(1+0))*(x+2)+((x+1)^2)*(1+0))) x := by
  convert ((((((hasDerivAt_id x)).add ((hasDerivAt_const x (1:ℝ)))).pow 2).mul (((hasDerivAt_id x)).add ((hasDerivAt_const x (2:ℝ))))).sin) using 1 <;> ring

theorem ex2_2 (x : ℝ)  :
    HasDerivAt (fun x : ℝ => ((Real.sin ((x^2)+(Real.sin x)))^3)) ((3:ℝ)*(Real.sin ((x^2)+(Real.sin x)))^2*(Real.cos ((x^2)+(Real.sin x))*(((2:ℝ)*x^1*1)+(Real.cos x*1)))) x := by
  convert ((((((hasDerivAt_id x)).pow 2).add (((hasDerivAt_id x)).sin)).sin).pow 3) using 1 <;> ring

theorem ex2_3 (x : ℝ)  :
    HasDerivAt (fun x : ℝ => ((Real.sin ((x+(Real.sin x))^2))^2)) ((2:ℝ)*(Real.sin ((x+(Real.sin x))^2))^1*(Real.cos ((x+(Real.sin x))^2)*((2:ℝ)*(x+(Real.sin x))^1*(1+(Real.cos x*1))))) x := by
  convert ((((((hasDerivAt_id x)).add (((hasDerivAt_id x)).sin)).pow 2).sin).pow 2) using 1 <;> ring

theorem ex2_4 (x : ℝ) (h8035975 : (Real.cos (x^3))≠0) :
    HasDerivAt (fun x : ℝ => (Real.sin ((x^3)/(Real.cos (x^3))))) (Real.cos ((x^3)/(Real.cos (x^3)))*((((3:ℝ)*x^2*1)*(Real.cos (x^3))-(x^3)*(-Real.sin (x^3)*((3:ℝ)*x^2*1)))/(Real.cos (x^3))^2)) x := by
  convert (((((hasDerivAt_id x)).pow 3).div ((((hasDerivAt_id x)).pow 3).cos) h8035975).sin) using 1 <;> ring

theorem ex2_5 (x : ℝ)  :
    HasDerivAt (fun x : ℝ => ((Real.sin (x*(Real.sin x)))+(Real.sin (Real.sin (x^2))))) ((Real.cos (x*(Real.sin x))*(1*(Real.sin x)+x*(Real.cos x*1)))+(Real.cos (Real.sin (x^2))*(Real.cos (x^2)*((2:ℝ)*x^1*1)))) x := by
  convert (((((hasDerivAt_id x)).mul (((hasDerivAt_id x)).sin)).sin).add (((((hasDerivAt_id x)).pow 2).sin).sin)) using 1 <;> ring

theorem ex2_6 (x : ℝ)  :
    HasDerivAt (fun x : ℝ => ((Real.cos x)^961)) ((961:ℝ)*(Real.cos x)^960*(-Real.sin x*1)) x := by
  convert ((((hasDerivAt_id x)).cos).pow 961) using 1 <;> ring

theorem ex2_7 (x : ℝ)  :
    HasDerivAt (fun x : ℝ => ((((Real.sin x)^2)*(Real.sin (x^2)))*((Real.sin (x^2))^2))) ((((2:ℝ)*(Real.sin x)^1*(Real.cos x*1))*(Real.sin (x^2))+((Real.sin x)^2)*(Real.cos (x^2)*((2:ℝ)*x^1*1)))*((Real.sin (x^2))^2)+(((Real.sin x)^2)*(Real.sin (x^2)))*((2:ℝ)*(Real.sin (x^2))^1*(Real.cos (x^2)*((2:ℝ)*x^1*1)))) x := by
  convert ((((((hasDerivAt_id x)).sin).pow 2).mul ((((hasDerivAt_id x)).pow 2).sin)).mul (((((hasDerivAt_id x)).pow 2).sin).pow 2)) using 1 <;> ring

theorem ex2_8 (x : ℝ)  :
    HasDerivAt (fun x : ℝ => ((Real.sin ((Real.sin (Real.sin x))^2))^3)) ((3:ℝ)*(Real.sin ((Real.sin (Real.sin x))^2))^2*(Real.cos ((Real.sin (Real.sin x))^2)*((2:ℝ)*(Real.sin (Real.sin x))^1*(Real.cos (Real.sin x)*(Real.cos x*1))))) x := by
  convert (((((((hasDerivAt_id x)).sin).sin).pow 2).sin).pow 3) using 1 <;> ring

theorem ex2_9 (x : ℝ)  :
    HasDerivAt (fun x : ℝ => ((x+((Real.sin x)^5))^6)) ((6:ℝ)*(x+((Real.sin x)^5))^5*(1+((5:ℝ)*(Real.sin x)^4*(Real.cos x*1)))) x := by
  convert ((((hasDerivAt_id x)).add ((((hasDerivAt_id x)).sin).pow 5)).pow 6) using 1 <;> ring

theorem ex2_10 (x : ℝ)  :
    HasDerivAt (fun x : ℝ => (Real.sin (Real.sin (Real.sin (Real.sin (Real.sin x)))))) (Real.cos (Real.sin (Real.sin (Real.sin (Real.sin x))))*(Real.cos (Real.sin (Real.sin (Real.sin x)))*(Real.cos (Real.sin (Real.sin x))*(Real.cos (Real.sin x)*(Real.cos x*1))))) x := by
  convert (((((((hasDerivAt_id x)).sin).sin).sin).sin).sin) using 1 <;> ring

theorem ex2_11 (x : ℝ)  :
    HasDerivAt (fun x : ℝ => (Real.sin ((((Real.sin (x^7))^7)+1)^7))) (Real.cos ((((Real.sin (x^7))^7)+1)^7)*((7:ℝ)*(((Real.sin (x^7))^7)+1)^6*(((7:ℝ)*(Real.sin (x^7))^6*(Real.cos (x^7)*((7:ℝ)*x^6*1)))+0))) x := by
  convert ((((((((hasDerivAt_id x)).pow 7).sin).pow 7).add ((hasDerivAt_const x (1:ℝ)))).pow 7).sin) using 1 <;> ring

theorem ex2_12 (x : ℝ)  :
    HasDerivAt (fun x : ℝ => (((((((x^2)+x)^3)+x)^4)+x)^5)) ((5:ℝ)*((((((x^2)+x)^3)+x)^4)+x)^4*(((4:ℝ)*((((x^2)+x)^3)+x)^3*(((3:ℝ)*((x^2)+x)^2*(((2:ℝ)*x^1*1)+1))+1))+1)) x := by
  convert (((((((((hasDerivAt_id x)).pow 2).add ((hasDerivAt_id x))).pow 3).add ((hasDerivAt_id x))).pow 4).add ((hasDerivAt_id x))).pow 5) using 1 <;> ring

theorem ex2_13 (x : ℝ)  :
    HasDerivAt (fun x : ℝ => (Real.sin ((x^2)+(Real.sin ((x^2)+(Real.sin (x^2))))))) (Real.cos ((x^2)+(Real.sin ((x^2)+(Real.sin (x^2)))))*(((2:ℝ)*x^1*1)+(Real.cos ((x^2)+(Real.sin (x^2)))*(((2:ℝ)*x^1*1)+(Real.cos (x^2)*((2:ℝ)*x^1*1)))))) x := by
  convert (((((hasDerivAt_id x)).pow 2).add (((((hasDerivAt_id x)).pow 2).add ((((hasDerivAt_id x)).pow 2).sin)).sin)).sin) using 1 <;> ring

theorem ex2_14 (x : ℝ)  :
    HasDerivAt (fun x : ℝ => (Real.sin (6*(Real.cos (6*(Real.sin (6*(Real.cos (6*x))))))))) (Real.cos (6*(Real.cos (6*(Real.sin (6*(Real.cos (6*x)))))))*(0*(Real.cos (6*(Real.sin (6*(Real.cos (6*x))))))+6*(-Real.sin (6*(Real.sin (6*(Real.cos (6*x)))))*(0*(Real.sin (6*(Real.cos (6*x))))+6*(Real.cos (6*(Real.cos (6*x)))*(0*(Real.cos (6*x))+6*(-Real.sin (6*x)*(0*x+6*1)))))))) x := by
  convert ((((hasDerivAt_const x (6:ℝ))).mul ((((hasDerivAt_const x (6:ℝ))).mul ((((hasDerivAt_const x (6:ℝ))).mul ((((hasDerivAt_const x (6:ℝ))).mul ((hasDerivAt_id x))).cos)).sin)).cos)).sin) using 1 <;> ring

theorem ex2_15 (x : ℝ) (h5208211 : (1+(Real.sin x))≠0) :
    HasDerivAt (fun x : ℝ => (((Real.sin (x^2))*((Real.sin x)^2))/(1+(Real.sin x)))) ((((Real.cos (x^2)*((2:ℝ)*x^1*1))*((Real.sin x)^2)+(Real.sin (x^2))*((2:ℝ)*(Real.sin x)^1*(Real.cos x*1)))*(1+(Real.sin x))-((Real.sin (x^2))*((Real.sin x)^2))*(0+(Real.cos x*1)))/(1+(Real.sin x))^2) x := by
  convert ((((((hasDerivAt_id x)).pow 2).sin).mul ((((hasDerivAt_id x)).sin).pow 2)).div (((hasDerivAt_const x (1:ℝ))).add (((hasDerivAt_id x)).sin)) h5208211) using 1 <;> ring

theorem ex2_16 (x : ℝ) (h8556429 : (x+(Real.sin x))≠0) (h1911564 : (x-(2/(x+(Real.sin x))))≠0) :
    HasDerivAt (fun x : ℝ => (1/(x-(2/(x+(Real.sin x)))))) ((0*(x-(2/(x+(Real.sin x))))-1*(1-((0*(x+(Real.sin x))-2*(1+(Real.cos x*1)))/(x+(Real.sin x))^2)))/(x-(2/(x+(Real.sin x))))^2) x := by
  convert (((hasDerivAt_const x (1:ℝ))).div (((hasDerivAt_id x)).sub (((hasDerivAt_const x (2:ℝ))).div (((hasDerivAt_id x)).add (((hasDerivAt_id x)).sin)) h8556429)) h1911564) using 1 <;> ring

theorem ex2_17 (x : ℝ) (h5922997 : (Real.sin x)≠0) (h2960880 : (Real.sin ((x^3)/(Real.sin x)))≠0) :
    HasDerivAt (fun x : ℝ => (Real.sin ((x^3)/(Real.sin ((x^3)/(Real.sin x)))))) (Real.cos ((x^3)/(Real.sin ((x^3)/(Real.sin x))))*((((3:ℝ)*x^2*1)*(Real.sin ((x^3)/(Real.sin x)))-(x^3)*(Real.cos ((x^3)/(Real.sin x))*((((3:ℝ)*x^2*1)*(Real.sin x)-(x^3)*(Real.cos x*1))/(Real.sin x)^2)))/(Real.sin ((x^3)/(Real.sin x)))^2)) x := by
  convert (((((hasDerivAt_id x)).pow 3).div (((((hasDerivAt_id x)).pow 3).div (((hasDerivAt_id x)).sin) h5922997).sin) h2960880).sin) using 1 <;> ring

theorem ex2_18 (x : ℝ) (h5681462 : (x-(Real.sin x))≠0) (h3375157 : (x-(Real.sin (x/(x-(Real.sin x)))))≠0) :
    HasDerivAt (fun x : ℝ => (Real.sin (x/(x-(Real.sin (x/(x-(Real.sin x)))))))) (Real.cos (x/(x-(Real.sin (x/(x-(Real.sin x))))))*((1*(x-(Real.sin (x/(x-(Real.sin x)))))-x*(1-(Real.cos (x/(x-(Real.sin x)))*((1*(x-(Real.sin x))-x*(1-(Real.cos x*1)))/(x-(Real.sin x))^2))))/(x-(Real.sin (x/(x-(Real.sin x)))))^2)) x := by
  convert ((((hasDerivAt_id x)).div (((hasDerivAt_id x)).sub ((((hasDerivAt_id x)).div (((hasDerivAt_id x)).sub (((hasDerivAt_id x)).sin)) h5681462).sin)) h3375157).sin) using 1 <;> ring
-- 3: trigonometric reciprocals and quotients.
theorem ex3_tan (x : ℝ) (h : Real.cos x≠0) :
    HasDerivAt Real.tan (1/(Real.cos x)^2) x := Real.hasDerivAt_tan h

theorem ex3_cot (x : ℝ) (h : Real.sin x≠0) :
    HasDerivAt (fun t => Real.cos t/Real.sin t) (-1/(Real.sin x)^2) x := by
  convert (Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) h using 1
  rw [← Real.sin_sq_add_cos_sq x]
  ring

theorem ex3_sec (x : ℝ) (h : Real.cos x≠0) :
    HasDerivAt (fun t => 1/Real.cos t) (Real.sin x/(Real.cos x)^2) x := by
  simpa using theorem7 (Real.hasDerivAt_cos x) h

theorem ex3_csc (x : ℝ) (h : Real.sin x≠0) :
    HasDerivAt (fun t => 1/Real.sin t) (-Real.cos x/(Real.sin x)^2) x :=
  theorem7 (Real.hasDerivAt_sin x) h

-- 4 and 5: evaluation at a function's value is not differentiation of composition.
theorem ex4_1 (x : ℝ) (h : 1+x≠0) (h' : 1+1/(1+x)≠0) :
    deriv (fun t : ℝ => 1/(1+t)) (1/(1+x)) = -1/(1+1/(1+x))^2 := by
  have H := theorem7 ((hasDerivAt_id (1/(1+x))).const_add 1) h'
  simpa [add_comm] using H.deriv

theorem ex4_2 (x : ℝ) : deriv Real.sin (Real.sin x)=Real.cos (Real.sin x) :=
  (Real.hasDerivAt_sin _).deriv

theorem ex4_3 (x : ℝ) : deriv (fun t : ℝ => t^2) (x^2)=2*x^2 := by
  simpa using (theorem6 2 (x^2)).deriv

theorem ex4_4 : deriv (fun _ : ℝ => (17:ℝ)) 17=0 := (theorem1 17 17).deriv

theorem ex5_1 (x : ℝ) (hx : x≠0) :
    1/(deriv (fun t : ℝ => 1/t) x)= -x^2 := by
  have H : HasDerivAt (fun t : ℝ => 1/t) (-1/x^2) x := theorem7 (hasDerivAt_id x) hx
  rw [H.deriv]
  field_simp

theorem ex5_2 (x : ℝ) : (deriv (fun t : ℝ => t^2) x)^2=4*x^2 := by
  rw [(theorem6 2 x).deriv]; norm_num; ring

theorem ex5_3 (x : ℝ) : (fun _ : ℝ => (17:ℝ)) (deriv (fun _ : ℝ => (17:ℝ)) x)=17 := rfl

theorem ex5_4 (x : ℝ) : 17*deriv (fun t : ℝ => 17*t) x=289 := by
  have H : HasDerivAt (fun t : ℝ => 17*t) 17 x := by simpa using ((hasDerivAt_id x).const_mul 17)
  rw [H.deriv]; norm_num

-- 6: differentiation of functions defined in terms of another function.
theorem ex6_1 {g : ℝ → ℝ} {a x d : ℝ} (h : HasDerivAt g d (x+g a)) :
    HasDerivAt (fun t => g (t+g a)) d x := by
  simpa using h.comp x ((hasDerivAt_id x).add_const (g a))

theorem ex6_2 {g : ℝ → ℝ} {a x d : ℝ} (h : HasDerivAt g d (x*g a)) :
    HasDerivAt (fun t => g (t*g a)) (d*g a) x := by
  simpa using h.comp x ((hasDerivAt_id x).mul_const (g a))

theorem ex6_3 {g : ℝ → ℝ} {x d e : ℝ} (h : HasDerivAt g d x)
    (h' : HasDerivAt g e (x+g x)) :
    HasDerivAt (fun t => g (t+g t)) (e*(1+d)) x :=
  h'.comp x ((hasDerivAt_id x).add h)

theorem ex6_4 {g : ℝ → ℝ} {a x d : ℝ} (h : HasDerivAt g d x) :
    HasDerivAt (fun t => g t*(t-a)) (d*(x-a)+g x) x := by
  simpa using theorem4 h ((hasDerivAt_id x).sub_const a)

theorem ex6_5 (g : ℝ → ℝ) (a x : ℝ) :
    HasDerivAt (fun t => g a*(t-a)) (g a) x := by
  simpa using ((hasDerivAt_id x).sub_const a).const_mul (g a)

theorem ex6_6 {g : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt g d ((x-3)^2)) :
    HasDerivAt (fun t => g ((t-3)^2)) (d*(2*(x-3))) x := by
  convert h.comp x (((hasDerivAt_id x).sub_const 3).pow 2) using 1 <;> simp [id] <;> ring

-- 7 and 8: related rates.
theorem area_rate {r : ℝ → ℝ} {t v : ℝ} (h : HasDerivAt r v t) :
    HasDerivAt (fun s => Real.pi*(r s)^2) (2*Real.pi*r t*v) t := by
  convert (h.pow 2).const_mul Real.pi using 1 <;> ring

theorem volume_rate {r : ℝ → ℝ} {t v : ℝ} (h : HasDerivAt r v t) :
    HasDerivAt (fun s => (4/3)*Real.pi*(r s)^3) (4*Real.pi*(r t)^2*v) t := by
  convert (h.pow 3).const_mul ((4/3)*Real.pi) using 1 <;> ring

theorem ex7a {r : ℝ → ℝ} {t : ℝ} (h : HasDerivAt r 4 t) (hr : r t=6) :
    HasDerivAt (fun s => Real.pi*(r s)^2) (48*Real.pi) t := by
  convert area_rate h using 1; rw [hr]; ring

theorem ex7b {r : ℝ → ℝ} {t : ℝ} (h : HasDerivAt r 4 t) (hr : r t=6) :
    HasDerivAt (fun s => (4/3)*Real.pi*(r s)^3) (576*Real.pi) t := by
  convert volume_rate h using 1; rw [hr]; ring

theorem ex7c {r : ℝ → ℝ} {t v : ℝ} (h : HasDerivAt r v t) (hr : r t=3)
    (ha : HasDerivAt (fun s => Real.pi*(r s)^2) 5 t) :
    HasDerivAt (fun s => (4/3)*Real.pi*(r s)^3) 30 t := by
  have E := (area_rate h).unique ha
  rw [hr] at E
  convert volume_rate h using 1
  rw [hr]; nlinarith

theorem ex8 {r R : ℝ → ℝ} {t v V : ℝ}
    (hr : HasDerivAt r v t) (hR : HasDerivAt R V t)
    (hgap : ∀ s, Real.pi*(R s)^2-Real.pi*(r s)^2=9*Real.pi)
    (hval : r t=4) (hlarge : HasDerivAt (fun s => Real.pi*(R s)^2) (10*Real.pi) t) :
    HasDerivAt (fun s => 2*Real.pi*r s) (5*Real.pi/2) t := by
  have H := hlarge.sub (area_rate hr)
  have E : (fun s => Real.pi*(R s)^2-Real.pi*(r s)^2)=fun _ => 9*Real.pi := funext hgap
  change HasDerivAt (fun s => Real.pi*(R s)^2-Real.pi*(r s)^2) _ t at H
  rw [E] at H
  have Q := H.unique (hasDerivAt_const t (9*Real.pi))
  rw [hval] at Q
  convert hr.const_mul (2*Real.pi) using 1
  nlinarith

-- 11: domination by an error with vanishing derivative.
theorem ex11 {g : ℝ → ℝ} (hg0 : g 0=0) (hg : HasDerivAt g 0 0) :
    HasDerivAt (fun x => g x*Real.sin (1/x)) 0 0 := by
  rw [hasDerivAt_iff_isLittleO] at hg ⊢
  rw [Asymptotics.isLittleO_iff] at hg ⊢
  intro c hc
  filter_upwards [hg hc] with x hx
  simp [hg0, Real.norm_eq_abs] at hx
  simp [hg0, Real.norm_eq_abs,abs_mul]
  exact le_trans (by simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (1/x)) (abs_nonneg (g x))) hx

theorem ex12 {g : ℝ → ℝ} {x d : ℝ} (hg : HasDerivAt g d x) (h : g x≠0) :
    HasDerivAt (fun t => 1/g t) (-d/(g x)^2) x := theorem7 hg h

-- 13 and 14: tangent contact in the conics.
theorem ex13a {x : ℝ} (h : |x|<1) :
    HasDerivAt (fun t : ℝ => Real.sqrt (1-t^2)) (-x/Real.sqrt (1-x^2)) x := by
  have hp : 0<1-x^2 := by nlinarith [abs_lt.mp h]
  convert (Real.hasDerivAt_sqrt hp.ne').comp x ((hasDerivAt_const x (1:ℝ)).sub (theorem6 2 x)) using 1
  norm_num; field_simp [Real.sqrt_ne_zero'.mpr hp]

theorem ex13b {a b x y : ℝ} (ha : a^2+b^2=1) (hx : x^2+y^2=1)
    (ht : a*x+b*y=1) : x=a ∧ y=b := by
  have H : (x-a)^2+(y-b)^2=0 := by nlinarith
  constructor <;> nlinarith [sq_nonneg (x-a),sq_nonneg (y-b)]

theorem ex14_ellipse {A B a b x y : ℝ} (hA : A≠0) (hB : B≠0)
    (ha : (a/A)^2+(b/B)^2=1) (hx : (x/A)^2+(y/B)^2=1)
    (ht : a/A*(x/A)+b/B*(y/B)=1) : x=a ∧ y=b := by
  have H := ex13b ha hx ht
  constructor
  · exact (div_left_inj' hA).mp H.1
  · exact (div_left_inj' hB).mp H.2

theorem ex14_hyperbola {a b x y : ℝ} (ha : a^2-b^2=1) (hx : x^2-y^2=1)
    (ht : a*x-b*y=1) : x=a ∧ y=b := by
  have H : (a*y-b*x)^2=0 := by
    calc
      _ = (a*x-b*y)^2-(a^2-b^2)*(x^2-y^2) := by ring
      _ = 0 := by rw [ha,hx,ht]; norm_num
  have Q : a*y-b*x=0 := by nlinarith
  have X : x=a := by nlinarith [congrArg (fun t => a*t) ht,congrArg (fun t => b*t) Q,congrArg (fun t => x*t) ha]
  have Y : y=b := by nlinarith [congrArg (fun t => b*t) ht,congrArg (fun t => a*t) Q,congrArg (fun t => y*t) ha]
  exact ⟨X,Y⟩

-- 15 and 16: converse failures and differentiability off ties.
theorem ex15_sum : ∃ f g : ℝ → ℝ, DifferentiableAt ℝ (fun x => f x+g x) 0 ∧
    ¬ DifferentiableAt ℝ f 0 ∧ ¬ DifferentiableAt ℝ g 0 := by
  refine ⟨abs,fun x => -|x|,?_,not_differentiableAt_abs_zero,?_⟩
  · have E : (fun x : ℝ => |x| + -|x|)=fun _ => 0 := by funext x; ring
    rw [E]; exact differentiableAt_const _
  · intro h
    exact not_differentiableAt_abs_zero (by simpa using h.neg)

theorem ex15_product {f g : ℝ → ℝ} {a : ℝ}
    (hf : DifferentiableAt ℝ f a) (h : f a≠0)
    (hp : DifferentiableAt ℝ (fun x => f x*g x) a) : DifferentiableAt ℝ g a := by
  have H := hp.div hf h
  apply H.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.eventually_ne h] with x hx
  change g x = f x*g x/f x
  field_simp

theorem ex16a {f : ℝ → ℝ} {a : ℝ} (hf : DifferentiableAt ℝ f a) (h : f a≠0) :
    DifferentiableAt ℝ (fun x => |f x|) a := (differentiableAt_abs h).comp a hf

theorem ex16b : DifferentiableAt ℝ (fun x : ℝ => x) 0 ∧
    ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 :=
  ⟨differentiableAt_id,not_differentiableAt_abs_zero⟩

theorem ex16c {f g : ℝ → ℝ} {a : ℝ} (hf : DifferentiableAt ℝ f a)
    (hg : DifferentiableAt ℝ g a) (h : f a≠g a) :
    DifferentiableAt ℝ (fun x => max (f x) (g x)) a ∧
    DifferentiableAt ℝ (fun x => min (f x) (g x)) a := by
  rcases lt_or_gt_of_ne h with hlt|hlt
  · have E := hf.continuousAt.eventually_lt hg.continuousAt hlt
    exact ⟨hg.congr_of_eventuallyEq (E.mono fun x hx => max_eq_right hx.le),
      hf.congr_of_eventuallyEq (E.mono fun x hx => min_eq_left hx.le)⟩
  · have E := hg.continuousAt.eventually_lt hf.continuousAt hlt
    exact ⟨hf.congr_of_eventuallyEq (E.mono fun x hx => max_eq_left hx.le),
      hg.congr_of_eventuallyEq (E.mono fun x hx => min_eq_right hx.le)⟩

theorem ex16d : ¬ DifferentiableAt ℝ (fun x : ℝ => max x (-x)) 0 := by
  simpa [abs_eq_max_neg] using not_differentiableAt_abs_zero

-- 18 and 19: higher derivatives.
theorem ex18 {f g : ℝ → ℝ} {a : ℝ} (n : ℕ)
    (hf : ContDiffAt ℝ n f a) (hg : ContDiffAt ℝ n g a) :
    iteratedDeriv n (fun x => f x*g x) a =
      ∑ k ∈ Finset.range (n+1), (n.choose k:ℝ)*iteratedDeriv k f a*iteratedDeriv (n-k) g a :=
  iteratedDeriv_fun_mul hf hg

theorem ex19 {f g : ℝ → ℝ} {a : ℝ} (n : ℕ)
    (hf : ContDiffAt ℝ n f (g a)) (hg : ContDiffAt ℝ n g a) :
    ContDiffAt ℝ n (fun x => f (g x)) a := hf.comp a hg

-- 20: elementary antiderivatives.
theorem ex20a (n : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (fun t => ∑ i ∈ Finset.range (n+1), a i/(i+1:ℝ)*t^(i+1))
      (∑ i ∈ Finset.range (n+1), a i*x^i) x := by
  apply HasDerivAt.fun_sum
  intro i hi
  convert (theorem6 (i+1) x).const_mul (a i/(i+1:ℝ)) using 1
  push_cast
  field_simp

-- 22: algebraic characterization of a double root.
open Polynomial in
theorem ex22a (p : ℝ[X]) (a : ℝ) :
    (X-C a)^2 ∣ p ↔ p.eval a=0 ∧ p.derivative.eval a=0 := by
  constructor
  · rintro ⟨q,rfl⟩
    simp [pow_two, derivative_mul]
  · rintro ⟨E,D⟩
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr E
    rw [hq,derivative_mul] at D
    have Q : q.eval a=0 := by simpa using D
    obtain ⟨u,hu⟩ := dvd_iff_isRoot.mpr Q
    exact ⟨u,by rw [hq,hu]; ring⟩

theorem ex22b {a b c : ℝ} (ha : a≠0) :
    (∃ x : ℝ, a*x^2+b*x+c=0 ∧ 2*a*x+b=0) ↔ b^2-4*a*c=0 := by
  constructor
  · rintro ⟨x,hx,hd⟩
    calc
      _ = (2*a*x+b)^2-4*a*(a*x^2+b*x+c) := by ring
      _ = 0 := by rw [hx,hd]; ring
  · intro h
    refine ⟨-b/(2*a),?_,?_⟩ <;> field_simp [ha] <;> nlinarith

theorem ex23 {f : ℝ → ℝ} {a d : ℝ} (h : HasDerivAt f d a) :
    HasDerivAt (fun x => f x-d*(x-a)-f a) 0 a := by
  convert (h.sub (((hasDerivAt_id a).sub_const a).const_mul d)).sub_const (f a) using 1
  ring

-- 25: Rolle's theorem, without needing simple roots.
open Polynomial in
theorem ex25 {p : ℝ[X]} {a b : ℝ} (hab : a<b) (ha : p.eval a=0) (hb : p.eval b=0) :
    ∃ x ∈ Ioo a b, p.derivative.eval x=0 := by
  obtain ⟨x,hx,H⟩ := exists_deriv_eq_zero hab p.continuous.continuousOn (ha.trans hb.symm)
  exact ⟨x,hx,by simpa [Polynomial.deriv] using H⟩

theorem ex26 {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun x => x*g x) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have H : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn : x≠0 := hx
  simp [smul_eq_mul,hn]

theorem ex27 {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) (h0 : f 0=0) :
    ∃ g : ℝ → ℝ, ContinuousAt g 0 ∧ ∀ x, f x=x*g x := by
  let g := fun x : ℝ => if x=0 then d else f x/x
  refine ⟨g,?_,?_⟩
  · have H := hf.tendsto_slope_zero
    rw [continuousAt_iff_punctured_nhds]
    have E : g =ᶠ[𝓝[≠] 0] (fun x => x⁻¹ • (f (0+x)-f 0)) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hn : x≠0 := hx
      simp [g,hn,h0,smul_eq_mul,div_eq_mul_inv,mul_comm]
    simpa [g] using H.congr' E.symm
  · intro x
    by_cases hx : x=0
    · simp [hx,h0]
    · simp [g,hx]; field_simp

theorem ex29 : ¬ ∃ f g : ℝ → ℝ, DifferentiableAt ℝ f 0 ∧ DifferentiableAt ℝ g 0 ∧
    f 0=0 ∧ g 0=0 ∧ ∀ x, x=f x*g x := by
  rintro ⟨f,g,hf,hg,h0,g0,H⟩
  have K := theorem4 hf.hasDerivAt hg.hasDerivAt
  rw [h0,g0,mul_zero,zero_mul,add_zero] at K
  have E : (fun x => f x*g x) = fun x => x := funext (fun x => (H x).symm)
  rw [E] at K
  have Q := K.unique (hasDerivAt_id (0:ℝ))
  norm_num at Q

-- 10: the textbook's oscillatory example and composition evaluations.
def oscillatory (x : ℝ) := x^2*Real.sin (1/x)

theorem oscillatory_zero : HasDerivAt oscillatory 0 0 := by
  apply ex11
  · norm_num
  · simpa using theorem6 2 0

theorem oscillatory_nonzero {x : ℝ} (hx : x≠0) :
    HasDerivAt oscillatory (2*x*Real.sin (1/x)-Real.cos (1/x)) x := by
  have H := (theorem6 2 x).mul ((theorem7 (hasDerivAt_id x) hx).sin)
  convert H using 1
  simp [id]
  field_simp
  ring

theorem ex10_i {h : ℝ → ℝ} (hh : HasDerivAt h ((Real.sin (Real.sin 1))^2) 0)
    (h0 : h 0=3) :
    HasDerivAt (fun x => oscillatory (h x))
      ((6*Real.sin (1/3)-Real.cos (1/3))*(Real.sin (Real.sin 1))^2) 0 := by
  apply theorem9 _ hh
  rw [h0]
  convert oscillatory_nonzero (x:=3) (by norm_num) using 1 <;> norm_num

theorem ex10_ii {k : ℝ → ℝ} (hk : HasDerivAt k (oscillatory 1) 0) :
    HasDerivAt (fun x => k (oscillatory x)) 0 0 := by
  have H := theorem9 (g:=oscillatory) (f:=k) (a:=0) (d:=oscillatory 1) (e:=0)
    (by simpa [oscillatory] using hk) oscillatory_zero
  simpa using H

theorem ex10_iii {h : ℝ → ℝ} (x : ℝ)
    (hh : HasDerivAt h ((Real.sin (Real.sin (x^4+1)))^2) (x^4)) :
    HasDerivAt (fun t => h (t^2)) (2*x^2*(Real.sin (Real.sin (x^4+1)))^2) (x^2) := by
  have H := theorem9 (g:=fun t : ℝ => t^2) (f:=h) (a:=x^2)
    (by convert hh using 1 <;> ring) (theorem6 2 (x^2))
  convert H using 1 <;> norm_num <;> ring

-- 17: Schwarzian composition identity in terms of the first three jets.
def Schwarzian (f : ℝ → ℝ) (x : ℝ) :=
  deriv (deriv (deriv f)) x / deriv f x -
  (3/2)*(deriv (deriv f) x / deriv f x)^2

def SchwarzianJet (a b c : ℝ) := c/a-(3/2)*(b/a)^2

theorem schwarzian_jet_chain (a b c p q r : ℝ) (ha : a≠0) (hp : p≠0) :
    SchwarzianJet (a*p) (b*p^2+a*q) (c*p^3+3*b*p*q+a*r) =
      SchwarzianJet a b c * p^2 + SchwarzianJet p q r := by
  unfold SchwarzianJet
  field_simp
  ring

theorem ex17a {f g : ℝ → ℝ} (x : ℝ)
    (hf : Differentiable ℝ f) (hf2 : Differentiable ℝ (deriv f))
    (hf3 : Differentiable ℝ (deriv (deriv f)))
    (hg : Differentiable ℝ g) (hg2 : Differentiable ℝ (deriv g))
    (hg3 : Differentiable ℝ (deriv (deriv g)))
    (hfn : deriv f (g x)≠0) (hgn : deriv g x≠0) :
    Schwarzian (fun t => f (g t)) x =
      Schwarzian f (g x)*(deriv g x)^2+Schwarzian g x := by
  have E1 : deriv (fun t => f (g t)) = fun t => deriv f (g t)*deriv g t := by
    funext t; exact (theorem9 (hf (g t)).hasDerivAt (hg t).hasDerivAt).deriv
  have E2 : deriv (deriv (fun t => f (g t))) =
      fun t => deriv (deriv f) (g t)*(deriv g t)^2 + deriv f (g t)*deriv (deriv g) t := by
    rw [E1]; funext t
    have H := (theorem9 (hf2 (g t)).hasDerivAt (hg t).hasDerivAt).mul (hg2 t).hasDerivAt
    have H' := H.deriv
    change deriv (fun t => deriv f (g t)*deriv g t) t = _ at H'
    rw [H']; ring
  have E3 : deriv (deriv (deriv (fun t => f (g t)))) =
      fun t => deriv (deriv (deriv f)) (g t)*(deriv g t)^3 +
        3*deriv (deriv f) (g t)*deriv g t*deriv (deriv g) t +
        deriv f (g t)*deriv (deriv (deriv g)) t := by
    rw [E2]; funext t
    have H := ((theorem9 (hf3 (g t)).hasDerivAt (hg t).hasDerivAt).mul
      ((hg2 t).hasDerivAt.pow 2)).add
      ((theorem9 (hf2 (g t)).hasDerivAt (hg t).hasDerivAt).mul (hg3 t).hasDerivAt)
    have H' := H.deriv
    change deriv (fun t => deriv (deriv f) (g t)*(deriv g t)^2 + deriv f (g t)*deriv (deriv g) t) t = _ at H'
    rw [H']; simp [Pi.pow_apply]; ring
  unfold Schwarzian
  rw [E3,E2,E1]
  exact schwarzian_jet_chain _ _ _ _ _ _ hfn hgn

theorem ex17b_jet (a b c d x : ℝ) (h : c*x+d≠0) (had : a*d-b*c≠0) :
    SchwarzianJet ((a*d-b*c)/(c*x+d)^2)
      (-2*c*(a*d-b*c)/(c*x+d)^3)
      (6*c^2*(a*d-b*c)/(c*x+d)^4)=0 := by
  unfold SchwarzianJet
  field_simp
  ring

-- 20(b): negative powers with exponent at least two.
theorem ex20b (m : ℕ) (b : ℕ → ℝ) {x : ℝ} (hx : x≠0) :
    HasDerivAt (fun t => ∑ i ∈ Finset.range m, -b (i+2)/(i+1:ℝ)*t^(-(i+1:ℤ)))
      (∑ i ∈ Finset.range m, b (i+2)*x^(-(i+2:ℤ))) x := by
  apply HasDerivAt.fun_sum
  intro i hi
  have hpow := hasDerivAt_zpow (-(i+1:ℤ)) (x:=x) (Or.inl hx)
  convert hpow.const_mul (-b (i+2)/(i+1:ℝ)) using 1
  push_cast
  rw [show -((i:ℤ)+1)-1= -((i:ℤ)+2) by ring]
  field_simp

-- 28: falling products give the derivative of any integral power.
theorem ex28 (m : ℤ) (k : ℕ) {x : ℝ} (hx : x≠0) :
    iteratedDeriv k (fun t : ℝ => t^m) x =
      (∏ i ∈ Finset.range k, ((m:ℝ)-i))*x^(m-k) := by
  have hs : IsOpen ({0}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
  have hmem : x∈({0}ᶜ : Set ℝ) := hx
  have hd : ContDiffAt ℝ k (fun t : ℝ => t^m) x := by
    have H : ContDiffAt ℝ k (fun t : ℝ => t) x := contDiffAt_id
    cases m with
    | ofNat n => simpa using H.pow n
    | negSucc n =>
      simp only [zpow_negSucc]
      exact (H.pow (n+1)).inv (pow_ne_zero _ hx)
  rw [← iteratedDerivWithin_eq_iteratedDeriv hs.uniqueDiffOn hd hmem]
  exact iteratedDerivWithin_zpow m k hs hmem

-- 33: Leibniz notation is an instance of the chain rule.
theorem ex33_iii (x : ℝ) :
    HasDerivAt (fun t => Real.cos (Real.sin t))
      (-Real.sin (Real.sin x)*Real.cos x) x := (Real.hasDerivAt_sin x).cos


open Polynomial in
theorem polynomial_primitive (q : ℝ[X]) : ∃ p : ℝ[X], p.derivative=q := by
  let p := ∑ i ∈ q.support, monomial (i+1) (q.coeff i/(i+1:ℝ))
  refine ⟨p,?_⟩
  unfold p
  rw [derivative_sum]
  have E : ∀ i ∈ q.support, derivative (monomial (i+1) (q.coeff i/(i+1:ℝ))) = monomial i (q.coeff i) := by
    intro i hi
    rw [derivative_monomial_succ]
    congr 1
    field_simp
  rw [Finset.sum_congr rfl E, ← q.as_sum_support]

-- 21(d), including (a), (b), (c) by choosing the number of distinct roots.
open Polynomial in
theorem ex21 (k l : ℕ) :
    ∃ p : ℝ[X], p.natDegree=k+2*l+1 ∧
      ∀ x : ℝ, p.derivative.eval x=0 ↔ ∃ j : ℕ, j<k ∧ x=j := by
  let q : ℝ[X] := (∏ j ∈ Finset.range k, (X-C (j:ℝ))) * (X^2+1)^l
  have qdeg : q.natDegree=k+2*l := by
    unfold q
    have H : (∏ j ∈ Finset.range k, (X-C (j:ℝ))).natDegree=k := by
      rw [natDegree_prod_of_monic]
      · calc
          _ = ∑ j ∈ Finset.range k, (1:ℕ) := by
            apply Finset.sum_congr rfl
            intro j hj
            exact natDegree_X_sub_C (j:ℝ)
          _ = k := by simp
      · intro i hi; exact monic_X_sub_C _
    have hP : (X^2+1 : ℝ[X]).natDegree=2 := by compute_degree <;> norm_num
    have hP0 : (X^2+1 : ℝ[X])≠0 := by
      intro h; rw [h,natDegree_zero] at hP; omega
    rw [natDegree_mul (Finset.prod_ne_zero_iff.mpr (fun _ _ => X_sub_C_ne_zero _)) (pow_ne_zero _ hP0),
      H,natDegree_pow,hP]
    omega
  have hq0 : q≠0 := by
    unfold q
    apply mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun _ _ => X_sub_C_ne_zero _))
    apply pow_ne_zero
    intro H
    have E := congrArg (fun p : ℝ[X] => p.eval 0) H
    norm_num at E
  obtain ⟨p,hp⟩ := polynomial_primitive q
  have hpos : 0<p.natDegree := by
    by_contra! h
    have E := derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero h) (p:=p)
    exact hq0 (hp.symm.trans E)
  refine ⟨p,?_,?_⟩
  · have D := degree_derivative_eq p hpos
    rw [hp,degree_eq_natDegree hq0,qdeg] at D
    have H : k+2*l=p.natDegree-1 := by exact_mod_cast D
    omega
  · intro x
    rw [hp]
    simp only [q,eval_mul,eval_pow,eval_add,eval_X,eval_one,eval_prod,eval_sub,eval_C]
    rw [mul_eq_zero]
    have hne : (x^2+1)^l≠0 := pow_ne_zero _ (by positivity)
    simp [hne,Finset.prod_eq_zero_iff,sub_eq_zero,Finset.mem_range]

-- 24: Hermite interpolation (degree at most 2n-1; exact degree is not guaranteed).
open Polynomial in
def hermiteFactor {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ[X] :=
  ∏ j ∈ Finset.univ.erase i, (X-C (x j))^2

open Polynomial in
theorem hermiteFactor_nonzero {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (i : Fin n) :
    (hermiteFactor x i).eval (x i)≠0 := by
  classical
  rw [hermiteFactor,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  simp only [eval_pow,eval_sub,eval_X,eval_C]
  exact pow_ne_zero _ (sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp hj).1 (hx e).symm))

open Polynomial in
def hermiteBasis {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (a b : ℝ) : ℝ[X] :=
  let P := hermiteFactor x i
  let A := a/P.eval (x i)
  let B := (b-P.derivative.eval (x i)*A)/P.eval (x i)
  P*(C A+C B*(X-C (x i)))

open Polynomial in
theorem hermiteBasis_at {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (i : Fin n) (a b : ℝ) :
    (hermiteBasis x i a b).eval (x i)=a ∧
    (hermiteBasis x i a b).derivative.eval (x i)=b := by
  have H := hermiteFactor_nonzero hx i
  constructor
  · simp [hermiteBasis]
    field_simp
  · simp [hermiteBasis,derivative_mul]
    field_simp
    ring

open Polynomial in
theorem hermiteBasis_off {n : ℕ} (x : Fin n → ℝ) {i j : Fin n} (h : j≠i) (a b : ℝ) :
    (hermiteBasis x i a b).eval (x j)=0 ∧
    (hermiteBasis x i a b).derivative.eval (x j)=0 := by
  classical
  apply (ex22a _ _).mp
  have hd : (X-C (x j))^2 ∣ hermiteFactor x i := by
    unfold hermiteFactor
    exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
  exact dvd_mul_of_dvd_left hd _

open Polynomial in
theorem ex24 {n : ℕ} (x a b : Fin n → ℝ) (hx : Function.Injective x) :
    ∃ p : ℝ[X], (∀ i, p.eval (x i)=a i) ∧ (∀ i, p.derivative.eval (x i)=b i) := by
  classical
  refine ⟨∑ i : Fin n, hermiteBasis x i (a i) (b i),?_,?_⟩
  · intro i
    rw [eval_finset_sum,Finset.sum_eq_single i]
    · exact (hermiteBasis_at hx i _ _).1
    · intro j hj hji
      exact (hermiteBasis_off x (Ne.symm hji) _ _).1
    · simp
  · intro i
    rw [derivative_sum,eval_finset_sum,Finset.sum_eq_single i]
    · exact (hermiteBasis_at hx i _ _).2
    · intro j hj hji
      exact (hermiteBasis_off x (Ne.symm hji) _ _).2
    · simp


-- Degree bound for the Hermite interpolant.
open Polynomial in
theorem hermiteBasis_degree {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (a b : ℝ) :
    (hermiteBasis x i a b).natDegree≤2*n-1 := by
  have hn : 0<n := by have := i.isLt; omega
  have H : (hermiteFactor x i).natDegree≤2*(n-1) := by
    unfold hermiteFactor
    apply (natDegree_prod_le _ _).trans
    simp [natDegree_pow,natDegree_X_sub_C,Finset.card_erase_of_mem]
    omega
  unfold hermiteBasis
  dsimp
  apply (natDegree_mul_le).trans
  have U := natDegree_add_le (C (a / (hermiteFactor x i).eval (x i)))
    (C ((b-(hermiteFactor x i).derivative.eval (x i)*(a/(hermiteFactor x i).eval (x i)))/
      (hermiteFactor x i).eval (x i))*(X-C (x i)))
  have V : (C ((b-(hermiteFactor x i).derivative.eval (x i)*(a/(hermiteFactor x i).eval (x i)))/
      (hermiteFactor x i).eval (x i))*(X-C (x i))).natDegree≤1 := by
    exact (natDegree_C_mul_le _ _).trans (by simp)
  simp only [natDegree_C,zero_le,max_eq_right] at U
  omega

open Polynomial in
theorem ex24_degree {n : ℕ} (x a b : Fin n → ℝ) (hx : Function.Injective x) :
    ∃ p : ℝ[X], p.natDegree≤2*n-1 ∧
      (∀ i, p.eval (x i)=a i) ∧ (∀ i, p.derivative.eval (x i)=b i) := by
  classical
  refine ⟨∑ i : Fin n, hermiteBasis x i (a i) (b i),?_,?_,?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ (fun i _ => hermiteBasis_degree x i _ _)
  · intro i
    rw [eval_finset_sum,Finset.sum_eq_single i]
    · exact (hermiteBasis_at hx i _ _).1
    · intro j hj hji
      exact (hermiteBasis_off x (Ne.symm hji) _ _).1
    · simp
  · intro i
    rw [derivative_sum,eval_finset_sum,Finset.sum_eq_single i]
    · exact (hermiteBasis_at hx i _ _).2
    · intro j hj hji
      exact (hermiteBasis_off x (Ne.symm hji) _ _).2
    · simp

-- 30(a): translated reciprocal powers.
theorem ex30a (a : ℝ) (n k : ℕ) {x : ℝ} (hx : x≠a) :
    iteratedDeriv k (fun t : ℝ => (t-a)^(-(n:ℤ))) x =
      (∏ i ∈ Finset.range k, (-(n:ℝ)-i))*(x-a)^(-(n:ℤ)-k) := by
  have E := congrFun (iteratedDeriv_comp_sub_const (n:=k) (f:=fun t : ℝ => t^(-(n:ℤ))) (s:=a)) x
  rw [E,ex28 (-(n:ℤ)) k (sub_ne_zero.mpr hx)]
  simp

-- 25(a): consecutive roots force the remaining factor to retain its sign.
open Polynomial in
theorem ex25a (g : ℝ[X]) {a b : ℝ} (hab : a<b)
    (ha : g.eval a≠0) (hb : g.eval b≠0)
    (h : ∀ x∈Ioo a b, g.eval x≠0) : 0<g.eval a*g.eval b := by
  by_contra! H
  rcases lt_or_gt_of_ne ha with hneg|hpos
  · have hbpos : 0<g.eval b := by
      by_contra! hn
      exact (not_lt_of_ge H) (mul_pos_of_neg_of_neg hneg (lt_of_le_of_ne hn hb))
    have he : 0∈Icc (g.eval a) (g.eval b) := ⟨hneg.le,hbpos.le⟩
    obtain ⟨x,hx,hx0⟩ := intermediate_value_Icc hab.le g.continuous.continuousOn he
    have hxa : a<x := lt_of_le_of_ne hx.1 (fun e => ha (by simpa [e] using hx0))
    have hxb : x<b := lt_of_le_of_ne hx.2 (fun e => hb (by simpa [e] using hx0))
    exact h x ⟨hxa,hxb⟩ hx0
  · have hbneg : g.eval b<0 := by
      by_contra! hn
      exact (not_lt_of_ge H) (mul_pos hpos (lt_of_le_of_ne hn hb.symm))
    have he : 0∈Icc (g.eval b) (g.eval a) := ⟨hbneg.le,hpos.le⟩
    obtain ⟨x,hx,hx0⟩ := intermediate_value_Icc' hab.le g.continuous.continuousOn he
    have hxa : a<x := lt_of_le_of_ne hx.1 (fun e => ha (by simpa [e] using hx0))
    have hxb : x<b := lt_of_le_of_ne hx.2 (fun e => hb (by simpa [e] using hx0))
    exact h x ⟨hxa,hxb⟩ hx0


-- 31 and 32: the polynomial coefficients of the oscillatory jets.
open Polynomial in
def osc (m : ℕ) (p q : ℝ[X]) (x : ℝ) : ℝ :=
  if x=0 then 0 else x^m*(p.eval x*Real.sin (1/x)+q.eval x*Real.cos (1/x))

open Polynomial in
def oscNextP (m : ℕ) (p q : ℝ[X]) : ℝ[X] :=
  C (m:ℝ)*X*p+X^2*p.derivative+q

open Polynomial in
def oscNextQ (m : ℕ) (p q : ℝ[X]) : ℝ[X] :=
  C (m:ℝ)*X*q+X^2*q.derivative-p

open Polynomial in
theorem oscNext_values (m : ℕ) (p q : ℝ[X]) :
    (oscNextP m p q).eval 0=q.eval 0 ∧
    (oscNextQ m p q).eval 0= -p.eval 0 := by
  simp [oscNextP,oscNextQ]

open Polynomial in
theorem osc_continuous_zero (m : ℕ) (hm : 0<m) (p q : ℝ[X]) :
    ContinuousAt (osc m p q) 0 := by
  have C : Continuous (fun x : ℝ => |x^m| *(|p.eval x|+|q.eval x|)) := by fun_prop
  have T : Tendsto (fun x : ℝ => |x^m| *(|p.eval x|+|q.eval x|)) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow hm.ne'] using C.continuousAt (x:=0) |>.tendsto
  have H : Tendsto (osc m p q) (𝓝 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) T
    by_cases hx : x=0
    · simp [osc,hx,hm.ne']
    · rw [osc,if_neg hx,Real.norm_eq_abs,abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        |p.eval x*Real.sin (1/x)+q.eval x*Real.cos (1/x)| ≤
            |p.eval x*Real.sin (1/x)|+|q.eval x*Real.cos (1/x)| := abs_add_le _ _
        _ ≤ |p.eval x|+|q.eval x| := by
          rw [abs_mul,abs_mul]
          exact add_le_add (by simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (1/x)) (abs_nonneg (p.eval x)))
            (by simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (1/x)) (abs_nonneg (q.eval x)))
  simpa [osc,ContinuousAt] using H

open Polynomial in
theorem osc_derivative_zero {m : ℕ} (hm : 2≤m) (p q : ℝ[X]) :
    HasDerivAt (osc m p q) 0 0 := by
  have H := (osc_continuous_zero (m-1) (by omega) p q)
  have E : (fun x : ℝ => x*osc (m-1) p q x)=osc m p q := by
    funext x
    by_cases hx : x=0
    · simp [osc,hx]
    · simp only [osc,if_neg hx]
      have Epow : x^m=x^(m-1)*x := by rw [← pow_succ]; congr; omega
      rw [Epow]; ring
  have D := ex26 H
  rw [E] at D
  simpa [osc] using D

open Polynomial in
theorem osc_derivative_nonzero {m : ℕ} (hm : 2≤m) (p q : ℝ[X]) {x : ℝ} (hx : x≠0) :
    HasDerivAt (osc m p q) (osc (m-2) (oscNextP m p q) (oscNextQ m p q) x) x := by
  have H := (theorem6 m x).mul (((p.hasDerivAt x).mul ((theorem7 (hasDerivAt_id x) hx).sin)).add
    ((q.hasDerivAt x).mul ((theorem7 (hasDerivAt_id x) hx).cos)))
  have D : HasDerivAt (fun t : ℝ => t^m*(p.eval t*Real.sin (1/t)+q.eval t*Real.cos (1/t)))
    (osc (m-2) (oscNextP m p q) (oscNextQ m p q) x) x := by
    convert H using 1
    simp [osc,hx,oscNextP,oscNextQ,id]
    have E1 : x^m=x^(m-2)*x^2 := by rw [← pow_add]; congr; omega
    have E2 : x^(m-1)=x^(m-2)*x := by rw [← pow_succ]; congr; omega
    rw [E1,E2]
    field_simp
    ring
  apply D.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hx] with t ht
  simp [osc,show t≠0 from ht]

open Polynomial in
theorem osc_derivative {m : ℕ} (hm : 2≤m) (p q : ℝ[X]) (x : ℝ) :
    HasDerivAt (osc m p q) (osc (m-2) (oscNextP m p q) (oscNextQ m p q) x) x := by
  by_cases hx : x=0
  · subst x
    simpa [osc] using osc_derivative_zero hm p q
  · exact osc_derivative_nonzero hm p q hx

open Polynomial in
def oscCoeffs (m : ℕ) : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1,0)
  | k+1 => (oscNextP (m-2*k) (oscCoeffs m k).1 (oscCoeffs m k).2,
            oscNextQ (m-2*k) (oscCoeffs m k).1 (oscCoeffs m k).2)

open Polynomial in
theorem osc_coeffs_norm (m k : ℕ) :
    ((oscCoeffs m k).1.eval 0)^2+((oscCoeffs m k).2.eval 0)^2=1 := by
  induction k with
  | zero => simp [oscCoeffs]
  | succ k ih =>
    simp only [oscCoeffs,oscNextP,oscNextQ,eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_pow]
    norm_num
    nlinarith

open Polynomial in
theorem osc_iterated (m k : ℕ) (hk : 2*k≤m) :
    iteratedDeriv k (osc m 1 0) = osc (m-2*k) (oscCoeffs m k).1 (oscCoeffs m k).2 := by
  induction k with
  | zero => simp [oscCoeffs]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih (by omega)]
    funext x
    rw [(osc_derivative (by omega : 2≤m-2*k) _ _ x).deriv]
    simp only [oscCoeffs]
    rw [show m-2*(k+1)=m-2*k-2 by omega]

open Polynomial in
theorem osc_iterated_exists (m k : ℕ) (hk : 2*(k+1)≤m) :
    HasDerivAt (iteratedDeriv k (osc m 1 0)) 0 0 := by
  rw [osc_iterated m k (by omega)]
  exact osc_derivative_zero (by omega) _ _

open Polynomial in
theorem ex32_continuity (n : ℕ) :
    ContinuousAt (iteratedDeriv n (osc (2*n+1) 1 0)) 0 := by
  rw [osc_iterated _ _ (by omega),show 2*n+1-2*n=1 by omega]
  exact osc_continuous_zero 1 (by norm_num) _ _


-- Explicit approaching sequences with trigonometric values (1,0) and (0,1).
def sinSequence (n : ℕ) : ℝ := 1/(Real.pi/2+(n:ℝ)*(2*Real.pi))
def cosSequence (n : ℕ) : ℝ := 1/((n+1:ℕ)*(2*Real.pi))

theorem sinSequence_pos (n : ℕ) : 0<sinSequence n := by unfold sinSequence; positivity
theorem cosSequence_pos (n : ℕ) : 0<cosSequence n := by unfold cosSequence; positivity

theorem sinSequence_limit : Tendsto sinSequence atTop (𝓝 0) := by
  unfold sinSequence
  have T : Tendsto (fun n : ℕ => Real.pi/2+(n:ℝ)*(2*Real.pi)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (by positivity))
  simpa [one_div] using T.inv_tendsto_atTop

theorem cosSequence_limit : Tendsto cosSequence atTop (𝓝 0) := by
  unfold cosSequence
  have T : Tendsto (fun n : ℕ => ((n:ℝ)+1)*(2*Real.pi)) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop (R:=ℝ))).atTop_mul_const (by positivity)
  convert T.inv_tendsto_atTop using 1
  funext n
  simp [one_div]

theorem sinSequence_values (n : ℕ) :
    Real.sin (1/sinSequence n)=1 ∧ Real.cos (1/sinSequence n)=0 := by
  simp only [sinSequence,one_div,inv_inv]
  rw [Real.sin_add_nat_mul_two_pi,Real.cos_add_nat_mul_two_pi,Real.sin_pi_div_two,Real.cos_pi_div_two]
  exact ⟨rfl,rfl⟩

theorem cosSequence_values (n : ℕ) :
    Real.sin (1/cosSequence n)=0 ∧ Real.cos (1/cosSequence n)=1 := by
  simp only [cosSequence,one_div,inv_inv]
  change Real.sin ((↑(n+1):ℝ)*(2*Real.pi))=0 ∧ Real.cos ((↑(n+1):ℝ)*(2*Real.pi))=1
  constructor
  · convert Real.sin_add_nat_mul_two_pi 0 (n+1) using 1 <;> simp
  · convert Real.cos_add_nat_mul_two_pi 0 (n+1) using 1 <;> simp

open Polynomial in
theorem osc_not_continuous (p q : ℝ[X]) (h : (p.eval 0)^2+(q.eval 0)^2=1) :
    ¬ ContinuousAt (osc 0 p q) 0 := by
  intro H
  have P : Tendsto (fun n => osc 0 p q (sinSequence n)) atTop (𝓝 0) := by
    simpa [osc,Function.comp_def] using H.tendsto.comp sinSequence_limit
  have Q : Tendsto (fun n => osc 0 p q (cosSequence n)) atTop (𝓝 0) := by
    simpa [osc,Function.comp_def] using H.tendsto.comp cosSequence_limit
  have E : (fun n => osc 0 p q (sinSequence n))=(fun n => p.eval (sinSequence n)) := by
    funext n
    obtain ⟨h1,h2⟩ := sinSequence_values n
    simp only [one_div] at h1 h2
    simp [osc,(sinSequence_pos n).ne',h1,h2]
  have F : (fun n => osc 0 p q (cosSequence n))=(fun n => q.eval (cosSequence n)) := by
    funext n
    obtain ⟨h1,h2⟩ := cosSequence_values n
    simp only [one_div] at h1 h2
    simp [osc,(cosSequence_pos n).ne',h1,h2]
  rw [E] at P; rw [F] at Q
  have hp := tendsto_nhds_unique P (p.continuous.continuousAt.tendsto.comp sinSequence_limit)
  have hq := tendsto_nhds_unique Q (q.continuous.continuousAt.tendsto.comp cosSequence_limit)
  rw [← hp,← hq] at h
  norm_num at h

open Polynomial in
theorem ex31 (n : ℕ) :
    ¬ ContinuousAt (iteratedDeriv n (osc (2*n) 1 0)) 0 := by
  rw [osc_iterated _ _ (by omega),Nat.sub_self]
  exact osc_not_continuous _ _ (osc_coeffs_norm _ _)

open Polynomial in
theorem ex32_not_differentiable (n : ℕ) :
    ¬ DifferentiableAt ℝ (iteratedDeriv n (osc (2*n+1) 1 0)) 0 := by
  rw [osc_iterated _ _ (by omega),show 2*n+1-2*n=1 by omega]
  let p := (oscCoeffs (2*n+1) n).1
  let q := (oscCoeffs (2*n+1) n).2
  change ¬ DifferentiableAt ℝ (osc 1 p q) 0
  intro D
  have H := D.hasDerivAt.tendsto_slope_zero
  have E : (fun x : ℝ => x⁻¹ • (osc 1 p q (0+x)-osc 1 p q 0)) =ᶠ[𝓝[≠] 0] osc 0 p q := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hn : x≠0 := hx
    simp [osc,hn,smul_eq_mul,← mul_assoc]
  have L := H.congr' E
  -- The function is odd to leading order only when the sine coefficient is present;
  -- both positive and negative trigonometric phases must have the same limiting slope.
  have P : Tendsto (fun n => osc 0 p q (sinSequence n)) atTop (𝓝 (deriv (osc 1 p q) 0)) := by
    apply L.comp
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨sinSequence_limit,Eventually.of_forall fun n => (sinSequence_pos n).ne'⟩
  have Q : Tendsto (fun n => osc 0 p q (cosSequence n)) atTop (𝓝 (deriv (osc 1 p q) 0)) := by
    apply L.comp
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨cosSequence_limit,Eventually.of_forall fun n => (cosSequence_pos n).ne'⟩
  have N : Tendsto (fun n => osc 0 p q (-sinSequence n)) atTop (𝓝 (deriv (osc 1 p q) 0)) := by
    apply L.comp
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using sinSequence_limit.neg,Eventually.of_forall fun n => neg_ne_zero.mpr (sinSequence_pos n).ne'⟩
  have E1 : (fun n => osc 0 p q (sinSequence n))=fun n => p.eval (sinSequence n) := by
    funext n
    obtain ⟨h1,h2⟩ := sinSequence_values n
    simp only [one_div] at h1 h2
    simp [osc,(sinSequence_pos n).ne',h1,h2]
  have E2 : (fun n => osc 0 p q (cosSequence n))=fun n => q.eval (cosSequence n) := by
    funext n
    obtain ⟨h1,h2⟩ := cosSequence_values n
    simp only [one_div] at h1 h2
    simp [osc,(cosSequence_pos n).ne',h1,h2]
  have E3 : (fun n => osc 0 p q (-sinSequence n))=fun n => -p.eval (-sinSequence n) := by
    funext n
    obtain ⟨h1,h2⟩ := sinSequence_values n
    simp only [one_div] at h1 h2
    simp [osc,(sinSequence_pos n).ne',h1,h2,div_neg]
  rw [E1] at P; rw [E2] at Q; rw [E3] at N
  have hp := tendsto_nhds_unique P (p.continuous.continuousAt.tendsto.comp sinSequence_limit)
  have hq := tendsto_nhds_unique Q (q.continuous.continuousAt.tendsto.comp cosSequence_limit)
  have hneg : Tendsto (fun n => -p.eval (-sinSequence n)) atTop (𝓝 (-p.eval 0)) :=
    (p.continuous.continuousAt.tendsto.comp (by simpa using sinSequence_limit.neg)).neg
  have hn := tendsto_nhds_unique N hneg
  have Hnorm : (p.eval 0)^2+(q.eval 0)^2=1 := osc_coeffs_norm _ _
  have hp0 : p.eval 0=0 := by linarith
  have hq0 : q.eval 0=0 := by linarith
  rw [hp0,hq0] at Hnorm
  norm_num at Hnorm


-- 9: the printed negative square root of 3x is not real on x<0.
-- Its real domain and x<=0 force the origin, incompatible with distance 3.
theorem ex9_printed_inconsistent (x y : ℝ) (hx : x≤0) (hroot : 0≤3*x)
    (hy : y= -Real.sqrt (3*x)) : x^2+y^2≠9 := by
  have H : x=0 := by linarith
  subst x
  simp at hy
  simp [hy]

-- The corresponding reciprocal-power expression for Exercise 30(b).
theorem ex30b_partial_fraction {x : ℝ} (hx : x≠1) (hy : x≠ -1) :
    1/(x^2-1) = (1/2)*(1/(x-1)-1/(x+1)) := by
  have h : x^2-1≠0 := by
    intro h
    have H : (x-1)*(x+1)=0 := by nlinarith
    rcases mul_eq_zero.mp H with H|H
    · exact hx (by linarith)
    · exact hy (by linarith)
  field_simp [sub_ne_zero.mpr hx,show x+1≠0 by intro h; exact hy (by linarith)]
  <;> ring

theorem ex30b_jets (k : ℕ) {x : ℝ} (hx : x≠1) (hy : x≠ -1) :
    iteratedDeriv k (fun t : ℝ => (1/2)*((t-1)^(-1:ℤ)-(t-(-1))^(-1:ℤ))) x =
      (1/2)*((∏ i ∈ Finset.range k, ((-1:ℝ)-i))*(x-1)^(-1-(k:ℤ)) -
      (∏ i ∈ Finset.range k, ((-1:ℝ)-i))*(x+1)^(-1-(k:ℤ))) := by
  rw [iteratedDeriv_const_mul_field]
  have H : ContDiffAt ℝ k (fun t : ℝ => (t-1)^(-1:ℤ)) x := by
    simp only [zpow_neg_one]
    exact ((contDiffAt_id (x:=x)).sub contDiffAt_const).inv (sub_ne_zero.mpr hx)
  have J : ContDiffAt ℝ k (fun t : ℝ => (t-(-1))^(-1:ℤ)) x := by
    simp only [zpow_neg_one]
    exact ((contDiffAt_id (x:=x)).sub contDiffAt_const).inv (sub_ne_zero.mpr hy)
  rw [iteratedDeriv_fun_sub H J]
  have A := ex30a 1 1 k hx
  have B := ex30a (-1) 1 k hy
  norm_num at A B
  simp only [zpow_neg_one,sub_neg_eq_add]
  rw [A,B]


theorem ex30b (k : ℕ) {x : ℝ} (hx : x≠1) (hy : x≠ -1) :
    iteratedDeriv k (fun t : ℝ => 1/(t^2-1)) x =
      (1/2)*((∏ i ∈ Finset.range k, ((-1:ℝ)-i))*(x-1)^(-1-(k:ℤ)) -
      (∏ i ∈ Finset.range k, ((-1:ℝ)-i))*(x+1)^(-1-(k:ℤ))) := by
  have E : (fun t : ℝ => 1/(t^2-1)) =ᶠ[𝓝 x]
      (fun t : ℝ => (1/2)*((t-1)^(-1:ℤ)-(t-(-1))^(-1:ℤ))) := by
    filter_upwards [(isOpen_ne.mem_nhds hx), (isOpen_ne.mem_nhds hy)] with t ht hs
    simpa [zpow_neg_one,one_div] using ex30b_partial_fraction (x:=t) ht hs
  rw [E.iteratedDeriv_eq k]
  exact ex30b_jets k hx hy

-- 20(c): the coefficient of x^m after clearing denominators cannot be one.
open Polynomial in
theorem ex20c_cleared (p : ℝ[X]) (m : ℕ) (b : ℕ → ℝ) :
    X^(m+1)*p.derivative + (∑ i ∈ Finset.range m, monomial (m-1-i) (b i)) ≠ (X^m : ℝ[X]) := by
  intro H
  have E := congrArg (fun q : ℝ[X] => q.coeff m) H
  simp only [coeff_add,coeff_X_pow_mul',coeff_X_pow,finset_sum_coeff] at E
  have Hsum : ∑ i ∈ Finset.range m, (monomial (m-1-i) (b i) : ℝ[X]).coeff m=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [coeff_monomial]
    simp [show m-1-i≠m by omega]
  -- The first summand has no coefficient at index m.
  simp [show ¬m+1≤m by omega,Hsum] at E


-- A finite Laurent polynomial cannot have the reciprocal as its derivative.
open Polynomial in
theorem ex20c (p : ℝ[X]) (m : ℕ) (b : ℕ → ℝ) :
    ¬ ∀ x : ℝ, x≠0 →
      HasDerivAt (fun t => p.eval t+∑ i ∈ Finset.range m, b i*t^(-(i+1:ℤ))) (1/x) x := by
  intro H
  let c : ℕ → ℝ := fun i => -((i:ℝ)+1)*b i
  let Q : ℝ[X] := X^(m+1)*p.derivative+∑ i ∈ Finset.range m, monomial (m-1-i) (c i)
  have EQ : Q=X^m := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℝ)).mono
    intro x hx
    have hp : 0<x := hx
    have hx0 := hp.ne'
    have D : HasDerivAt (fun t => ∑ i ∈ Finset.range m, b i*t^(-(i+1:ℤ)))
        (∑ i ∈ Finset.range m, c i*x^(-(i+2:ℤ))) x := by
      apply HasDerivAt.fun_sum
      intro i hi
      convert (hasDerivAt_zpow (-(i+1:ℤ)) x (Or.inl hx0)).const_mul (b i) using 1
      simp only [c,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one]
      rw [show -((i:ℤ)+1)-1= -((i:ℤ)+2) by ring]
      ring
    have U := ((p.hasDerivAt x).add D).unique (H x hx0)
    change Q.eval x=(X^m : ℝ[X]).eval x
    simp only [Q,eval_add,eval_mul,eval_pow,eval_X,eval_finset_sum,eval_monomial]
    have E : (∑ i ∈ Finset.range m, c i*x^(m-1-i)) =
        x^(m+1)*(∑ i ∈ Finset.range m, c i*x^(-(i+2:ℤ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have P : x^(m-1-i)=x^(m+1)*x^(-(i+2:ℤ)) := by
        rw [← zpow_natCast x (m+1),← zpow_add₀ hx0, ← zpow_natCast x (m-1-i)]
        congr 1
        omega
      rw [P]
      ring
    rw [E,← mul_add,U]
    field_simp
    ring
  exact ex20c_cleared p m c EQ


def mobius (a b c d x : ℝ) := (a*x+b)/(c*x+d)

theorem mobius_first (a b c d x : ℝ) (h : c*x+d≠0) :
    HasDerivAt (mobius a b c d) ((a*d-b*c)/(c*x+d)^2) x := by
  have P : HasDerivAt (fun t : ℝ => a*t+b) a x := by simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have Q : HasDerivAt (fun t : ℝ => c*t+d) c x := by simpa using ((hasDerivAt_id x).const_mul c).add_const d
  convert P.div Q h using 1
  ring

theorem mobius_second_formula (a b c d x : ℝ) (h : c*x+d≠0) :
    HasDerivAt (fun t => (a*d-b*c)/(c*t+d)^2) (-2*c*(a*d-b*c)/(c*x+d)^3) x := by
  have Q : HasDerivAt (fun t : ℝ => c*t+d) c x := by simpa using ((hasDerivAt_id x).const_mul c).add_const d
  convert (hasDerivAt_const x (a*d-b*c)).div (Q.pow 2) (pow_ne_zero _ h) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem mobius_third_formula (a b c d x : ℝ) (h : c*x+d≠0) :
    HasDerivAt (fun t => -2*c*(a*d-b*c)/(c*t+d)^3) (6*c^2*(a*d-b*c)/(c*x+d)^4) x := by
  have Q : HasDerivAt (fun t : ℝ => c*t+d) c x := by simpa using ((hasDerivAt_id x).const_mul c).add_const d
  convert (hasDerivAt_const x (-2*c*(a*d-b*c))).div (Q.pow 3) (pow_ne_zero _ h) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem ex17b (a b c d x : ℝ) (h : c*x+d≠0) (had : a*d-b*c≠0) :
    Schwarzian (mobius a b c d) x=0 := by
  have C : Continuous (fun t : ℝ => c*t+d) := by fun_prop
  have E1 : ∀ y, c*y+d≠0 → deriv (mobius a b c d) y=(a*d-b*c)/(c*y+d)^2 :=
    fun y hy => (mobius_first a b c d y hy).deriv
  have E2 : ∀ y, c*y+d≠0 → deriv (deriv (mobius a b c d)) y= -2*c*(a*d-b*c)/(c*y+d)^3 := by
    intro y hy
    have H : deriv (mobius a b c d) =ᶠ[𝓝 y] (fun t => (a*d-b*c)/(c*t+d)^2) := by
      filter_upwards [C.continuousAt.eventually_ne hy] with z hz
      exact E1 z hz
    rw [H.deriv_eq]
    exact (mobius_second_formula a b c d y hy).deriv
  have E3 : deriv (deriv (deriv (mobius a b c d))) x=6*c^2*(a*d-b*c)/(c*x+d)^4 := by
    have H : deriv (deriv (mobius a b c d)) =ᶠ[𝓝 x] (fun t => -2*c*(a*d-b*c)/(c*t+d)^3) := by
      filter_upwards [C.continuousAt.eventually_ne h] with z hz
      exact E2 z hz
    rw [H.deriv_eq]
    exact (mobius_third_formula a b c d x h).deriv
  unfold Schwarzian
  rw [E1 x h,E2 x h,E3]
  exact ex17b_jet a b c d x h had


end Exercises
#print axioms theorem9
#print axioms Exercises.ex22a
end
end Spivak.Calculus.Chapter10
