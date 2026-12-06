module
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Munkres, Analysis on Manifolds, Chapter 6

Selected results on tensors, alternating forms, exterior differentiation, and pullback.
-/

@[expose] public section

open Set Function Filter
open scoped Topology ContDiff BigOperators TensorProduct RealInnerProductSpace

namespace Munkres.Chapter06

section Algebra

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] {k l : ℕ}

abbrev Tensor (V : Type*) [AddCommGroup V] [Module ℝ V] (k : ℕ) :=
  MultilinearMap ℝ (fun _ : Fin k => V) ℝ

abbrev Alt (V : Type*) [AddCommGroup V] [Module ℝ V] (k : ℕ) :=
  V [⋀^Fin k]→ₗ[ℝ] ℝ

/-- The vector-space structure of Theorem 26.1. -/
theorem tensor_add_apply (a b : Tensor V k) (v : Fin k → V) :
    (a + b) v = a v + b v := rfl

/-- Lemma 26.2, values on tuples of basis vectors determine a tensor. -/
theorem tensor_ext_basis {ι : Type*} (b : Module.Basis ι ℝ V) {a c : Tensor V k}
    (h : ∀ p : Fin k → ι, a (b ∘ p) = c (b ∘ p)) : a = c :=
  Module.Basis.ext_multilinear (fun _ => b) h

/-- Tensor product over the two blocks of slots in §26. -/
noncomputable def tensorProduct (a : Tensor V k) (b : Tensor V l) :
    MultilinearMap ℝ (fun _ : Fin k ⊕ Fin l => V) ℝ :=
  (LinearMap.mul' ℝ ℝ).compMultilinearMap (a.domCoprod b)

/-- Evaluation of a tensor product splits the tuple into its two blocks. -/
theorem tensor_product_apply (a : Tensor V k) (b : Tensor V l)
    (v : Fin k ⊕ Fin l → V) :
    tensorProduct a b v = a (v ∘ Sum.inl) * b (v ∘ Sum.inr) := by
  simp [tensorProduct, Function.comp_def]

/-- Alternating tensors vanish when two arguments coincide. -/
theorem alternating_repeated (a : Alt V k) (v : Fin k → V)
    {i j : Fin k} (hij : i ≠ j) (hv : v i = v j) : a v = 0 :=
  a.map_eq_zero_of_eq v hv hij

/-- The permutation rule for alternating tensors from §27. -/
theorem alternating_perm (a : Alt V k) (v : Fin k → V) (σ : Equiv.Perm (Fin k)) :
    a (v ∘ σ) = Equiv.Perm.sign σ • a v :=
  a.map_perm v σ

/-- Lemma 27.4, values on tuples of distinct basis vectors suffice. -/
theorem alternating_ext_basis {ι : Type*} (b : Module.Basis ι ℝ V) {a c : Alt V k}
    (h : ∀ p : Fin k → ι, Injective p → a (b ∘ p) = c (b ∘ p)) : a = c :=
  b.ext_alternating h

/-- The alternating pullback of §27 is ordinary precomposition in each slot. -/
theorem alternating_pullback (a : Alt W k) (L : V →ₗ[ℝ] W) (v : Fin k → V) :
    a.compLinearMap L v = a (L ∘ v) := rfl

/-- The normalized shuffle wedge of §28. -/
noncomputable def wedge (a : Alt V k) (b : Alt V l) : Alt V (k + l) :=
  ((LinearMap.mul' ℝ ℝ).compAlternatingMap (a.domCoprod b)).domDomCongr finSumFinEquiv

theorem wedge_add_left (a a' : Alt V k) (b : Alt V l) :
    wedge (a + a') b = wedge a b + wedge a' b := by
  unfold wedge
  simp only [← AlternatingMap.domCoprod'_apply, TensorProduct.add_tmul, map_add,
    LinearMap.compAlternatingMap_add, AlternatingMap.domDomCongr_add]

theorem wedge_add_right (a : Alt V k) (b b' : Alt V l) :
    wedge a (b + b') = wedge a b + wedge a b' := by
  unfold wedge
  simp only [← AlternatingMap.domCoprod'_apply, TensorProduct.tmul_add, map_add,
    LinearMap.compAlternatingMap_add, AlternatingMap.domDomCongr_add]

theorem wedge_smul_left (c : ℝ) (a : Alt V k) (b : Alt V l) :
    wedge (c • a) b = c • wedge a b := by
  unfold wedge
  simp only [← AlternatingMap.domCoprod'_apply, ← TensorProduct.smul_tmul', map_smul,
    LinearMap.compAlternatingMap_smul, AlternatingMap.domDomCongr_smul]

theorem wedge_smul_right (c : ℝ) (a : Alt V k) (b : Alt V l) :
    wedge a (c • b) = c • wedge a b := by
  unfold wedge
  simp only [← AlternatingMap.domCoprod'_apply, TensorProduct.tmul_smul, map_smul,
    LinearMap.compAlternatingMap_smul, AlternatingMap.domDomCongr_smul]

/-- Pullback commutes with the shuffle wedge (Theorem 28.1(6)). -/
theorem wedge_pullback (a : Alt W k) (b : Alt W l) (L : V →ₗ[ℝ] W) :
    (wedge a b).compLinearMap L = wedge (a.compLinearMap L) (b.compLinearMap L) := by
  ext v
  simp only [wedge, AlternatingMap.compLinearMap_apply, AlternatingMap.domDomCongr_apply,
    LinearMap.compAlternatingMap_apply, AlternatingMap.domCoprod_apply, _root_.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  induction σ using Quotient.inductionOn'
  simp only [AlternatingMap.domCoprod.summand, Quotient.liftOn'_mk'',
    MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
    _root_.smul_apply, AlternatingMap.coe_multilinearMap,
    AlternatingMap.compLinearMap_apply, Function.comp_def]

end Algebra

section Calculus

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}

abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  E → E [⋀^Fin k]→L[ℝ] ℝ

/-- The tangent-map chain rule in Lemma 29.1, expressed on subsets. -/
theorem tangent_chain_rule {f : E → F} {g : F → G} {s : Set E} {t : Set F}
    {a : E} {Df : E →L[ℝ] F} {Dg : F →L[ℝ] G}
    (hf : HasFDerivWithinAt f Df s a) (hg : HasFDerivWithinAt g Dg t (f a))
    (hm : MapsTo f s t) :
    HasFDerivWithinAt (g ∘ f) (Dg.comp Df) s a :=
  hg.comp a hf hm

/-- The linear-combination part of Lemma 29.3. -/
theorem smooth_linear_combination {r : ℕ∞ω} {s : Set E} {w η : Form E k}
    (hw : ContDiffOn ℝ r w s) (hη : ContDiffOn ℝ r η s) (a b : ℝ) :
    ContDiffOn ℝ r (fun x => a • w x + b • η x) s :=
  (hw.const_smul a).add (hη.const_smul b)

/-- The exterior derivative of a 0-form is its ordinary differential. -/
theorem exterior_derivative_zero_form (f : E → ℝ) (x : E) :
    extDeriv (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f y)) x =
      ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (fderiv ℝ f x) :=
  extDeriv_constOfIsEmpty f x

/-- Additivity of the exterior derivative at a point of differentiability. -/
theorem exterior_derivative_add {w η : Form E k} {x : E}
    (hw : DifferentiableAt ℝ w x) (hη : DifferentiableAt ℝ η x) :
    extDeriv (w + η) x = extDeriv w x + extDeriv η x :=
  extDeriv_add hw hη

/-- Homogeneity of the exterior derivative. -/
theorem exterior_derivative_smul (c : ℝ) (w : Form E k) (x : E) :
    extDeriv (c • w) x = c • extDeriv w x :=
  extDeriv_smul c w

/-- The alternating sum formula with the omitted slot indexed from zero. -/
theorem exterior_derivative_apply {w : Form E k} {x : E} (h : DifferentiableAt ℝ w x)
    (v : Fin (k + 1) → E) :
    extDeriv w x v = ∑ i, (-1 : ℤ) ^ i.val • fderiv ℝ (fun y => w y (i.removeNth v)) x (v i) :=
  extDeriv_apply h v

/-- The nilpotence part of Theorem 30.4. -/
theorem exterior_derivative_squared {w : Form E k} (h : ContDiff ℝ 2 w) :
    extDeriv (extDeriv w) = 0 :=
  extDeriv_extDeriv h (by simp)

/-- The pullback of a form using the derivative of the map. -/
noncomputable def pullback (f : E → F) (w : Form F k) : Form E k :=
  fun x => (w (f x)).compContinuousLinearMap (fderiv ℝ f x)

/-- Additivity of pullback in Theorem 32.1. -/
theorem pullback_add (f : E → F) (w η : Form F k) :
    pullback f (w + η) = pullback f w + pullback f η := by
  funext x
  ext v
  rfl

/-- Pullback reverses composition, at a point of differentiability. -/
theorem pullback_comp {f : E → F} {g : F → G} {x : E} (w : Form G k)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    pullback (g ∘ f) w x = pullback f (pullback g w) x := by
  ext v
  simp only [pullback, fderiv_comp x hg hf, Function.comp_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

/-- Theorem 32.2(a), pulling back a coordinate covector gives the
differential of the corresponding component function. -/
theorem pullback_coordinate {m : ℕ} {f : E → Fin m → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (i : Fin m) :
    pullback f (fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ (Fin m → ℝ) ℝ
      (0 : Fin 1) (ContinuousLinearMap.proj i)) x =
      extDeriv (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f y i)) x := by
  rw [exterior_derivative_zero_form, fderiv_apply hf i]
  ext v
  rfl

/-- Theorem 32.3, exterior differentiation commutes with pullback. -/
theorem exterior_derivative_pullback {f : E → F} {w : Form F k} {x : E}
    (hw : DifferentiableAt ℝ w (f x)) (hf : ContDiffAt ℝ 2 f x) :
    extDeriv (pullback f w) x = pullback f (extDeriv w) x :=
  extDeriv_pullback hw hf (by simp)

/-- Theorem 32.3 on open domains, with the derivative taken in those domains. -/
theorem exterior_derivative_pullback_open {f : E → F} {w : Form F k}
    {s : Set E} {t : Set F} {x : E} (hs : IsOpen s) (hx : x ∈ s)
    (hm : MapsTo f s t) (hw : DifferentiableWithinAt ℝ w t (f x))
    (hf : ContDiffWithinAt ℝ 2 f s x) :
    extDerivWithin (fun y => (w (f y)).compContinuousLinearMap (fderivWithin ℝ f s y)) s x =
      (extDerivWithin w t (f x)).compContinuousLinearMap (fderivWithin ℝ f s x) :=
  extDerivWithin_pullback hw hf (by simp) hs.uniqueDiffOn
    (subset_closure (by simpa only [hs.interior_eq] using hx)) hx hm

end Calculus

/-- The gradient correspondence of Theorem 31.1 for 0-forms. -/
theorem differential_eq_inner_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x v : E) :
    extDeriv (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f y)) x
      (fun _ => v) = inner ℝ (gradient f x) v := by
  rw [exterior_derivative_zero_form, inner_gradient_left]
  rfl

end Munkres.Chapter06
