import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Homotopy.Product

/-! Selected results from Munkres, *Topology*, Chapter 9. -/

open Set Topology CategoryTheory
open unitInterval
open scoped RealInnerProductSpace ContinuousMap

namespace MunkresTopology.Chapter09

variable {X Y Z E A : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace E] [TopologicalSpace A]

-- §51. Homotopy of paths

theorem path_homotopy_equivalence (x y : X) : Equivalence (@Path.Homotopic X _ x y) :=
  Path.Homotopic.equivalence

theorem path_homotopy_respects_composition {x y z : X}
    {p p' : Path x y} {q q' : Path y z} (hp : p.Homotopic p') (hq : q.Homotopic q') :
    (p.trans q).Homotopic (p'.trans q') :=
  hp.hcomp hq

theorem path_associativity {w x y z : X} (p : Path w x) (q : Path x y) (r : Path y z) :
    ((p.trans q).trans r).Homotopic (p.trans (q.trans r)) :=
  Path.Homotopic.trans_assoc p q r

theorem path_unit_inverse {x y : X} (p : Path x y) :
    ((Path.refl x).trans p).Homotopic p ∧ (p.trans (Path.refl y)).Homotopic p ∧
      (p.trans p.symm).Homotopic (Path.refl x) ∧ (p.symm.trans p).Homotopic (Path.refl y) :=
  ⟨Path.Homotopic.refl_trans p, Path.Homotopic.trans_refl p,
    Path.Homotopic.trans_symm p, Path.Homotopic.symm_trans p⟩

-- §52. Fundamental groups and induced homomorphisms

noncomputable def change_basepoint {x y : X} (p : Path x y) :
    FundamentalGroup X x ≃* FundamentalGroup X y :=
  FundamentalGroup.fundamentalGroupMulEquivOfPath p

theorem fundamental_group_independent_of_basepoint [PathConnectedSpace X] (x y : X) :
    Nonempty (FundamentalGroup X x ≃* FundamentalGroup X y) :=
  ⟨FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y⟩

theorem simply_connected_iff_null_loops :
    SimplyConnectedSpace X ↔ PathConnectedSpace X ∧
      ∀ (x : X) (p : Path x x), p.Homotopic (Path.refl x) :=
  simply_connected_iff_loops_nullhomotopic

theorem induced_identity (x : X) (a : FundamentalGroup X x) :
    FundamentalGroup.map (ContinuousMap.id X) x a = a := by
  change End.of ((FundamentalGroupoid.map (ContinuousMap.id X)).map a.asHom) = a
  apply End.ext
  change a.toPath.map (ContinuousMap.id X) = a.toPath
  induction a.toPath using Path.Homotopic.Quotient.ind with
  | mk p =>
    rw [← Path.Homotopic.Quotient.mk_map]
    congr 1

theorem induced_composition (f : C(X, Y)) (g : C(Y, Z)) (x : X) (a : FundamentalGroup X x) :
    FundamentalGroup.map (g.comp f) x a =
      FundamentalGroup.map g (f x) (FundamentalGroup.map f x a) := by
  apply End.ext
  exact Path.Homotopic.Quotient.map_comp

-- §§53–54. Coverings and lifting

theorem covering_is_open_and_continuous {p : E → X} (hp : IsCoveringMap p) :
    IsOpenMap p ∧ Continuous p :=
  ⟨hp.isOpenMap, hp.continuous⟩

theorem covering_fiber_discrete {p : E → X} (hp : IsCoveringMap p) (x : X) :
    DiscreteTopology (p ⁻¹' {x}) :=
  (hp x).discreteTopology_fiber

theorem covering_restriction {p : E → X} (hp : IsCoveringMap p) (S : Set X) :
    IsCoveringMap (S.restrictPreimage p) :=
  hp.restrictPreimage S

theorem unique_path_lift {p : E → X} (hp : IsCoveringMap p)
    (γ : C(I, X)) (e : E) (h : γ 0 = p e) :
    ∃! Γ : C(I, E), p ∘ Γ = γ ∧ Γ 0 = e :=
  ⟨hp.liftPath γ e h, ⟨hp.liftPath_lifts γ e h, hp.liftPath_zero γ e h⟩,
    fun _ hΓ ↦ (hp.eq_liftPath_iff' h).mpr hΓ⟩

theorem unique_homotopy_lift {p : E → X} (hp : IsCoveringMap p)
    (H : C(I × A, X)) (f : C(A, E)) (h : ∀ a, H (0, a) = p (f a)) :
    ∃! G : C(I × A, E), p ∘ G = H ∧ ∀ a, G (0, a) = f a :=
  ⟨hp.liftHomotopy H f h, ⟨hp.liftHomotopy_lifts H f h, hp.liftHomotopy_zero H f h⟩,
    fun G hG ↦ (hp.eq_liftHomotopy_iff' h G).mpr hG⟩

theorem homotopic_lifts_same_endpoint {p : E → X} (hp : IsCoveringMap p)
    {a b : C(I, X)} (h : a.HomotopyRel b {0, 1}) (e : E)
    (ha : a 0 = p e) (hb : b 0 = p e) :
    hp.liftPath a e ha 1 = hp.liftPath b e hb 1 :=
  hp.liftPath_apply_one_eq_of_homotopicRel ⟨h⟩ e ha hb

theorem covering_injective_on_loops {p : E → X} (hp : IsCoveringMap p) (e : E) :
    Function.Injective (FundamentalGroup.map ⟨p, hp.continuous⟩ e) := by
  intro a b h
  apply End.ext
  exact hp.injective_path_homotopic_map e e (congrArg End.asHom h)

theorem covering_endpoint_bijection {p : E → X} (hp : IsCoveringMap p) {x y : X}
    (γ : Path.Homotopic.Quotient x y) : Function.Bijective (hp.monodromy γ) :=
  hp.monodromy_bijective γ

theorem covering_endpoint_surjective {p : E → X} (hp : IsCoveringMap p) [PathConnectedSpace E]
    {x y : X} (e : p ⁻¹' {x}) :
    Function.Surjective (fun γ : Path.Homotopic.Quotient x y ↦ hp.monodromy γ e) := by
  intro z
  let Γ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e.val z.val)
  let γ := (Γ.map ⟨p, hp.continuous⟩).cast e.property.symm z.property.symm
  refine ⟨γ, hp.monodromy_eq_of_map_eq Γ ?_⟩
  exact ((Path.Homotopic.Quotient.cast_cast (Γ.map ⟨p, hp.continuous⟩)
    e.property.symm z.property.symm e.property z.property).trans
      (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm

-- Circle and winding number

theorem circle_exponential_cover : IsCoveringMap Circle.exp :=
  Circle.isCoveringMap_exp

noncomputable def circle_fundamental_group (x : Circle) :
    FundamentalGroup Circle x ≃* Multiplicative ℤ :=
  (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv
    ⟨Complex.arg (x : ℂ), Circle.exp_arg x⟩).trans
    (MulOpposite.opMulEquiv.symm.trans
      (AddSubgroup.zmultiplesEquivInt (by positivity : 2 * Real.pi ≠ 0)).toMultiplicative)

theorem winding_number_lift_formula {p : ℝ} [Fact (0 < p)]
    {x : AddCircle p} (γ : Path x x) (f : C(I, ℝ)) (hf : (↑) ∘ f = γ) :
    (AddCircle.windingNumber (FundamentalGroup.fromPath (.mk γ)) : ℝ) =
      (f 1 - f 0) / p :=
  AddCircle.windingNumber_eq_div γ f hf

theorem winding_number_integer_loop {p : ℝ} [Fact (0 < p)] (x : ℝ) (n : ℤ) :
    AddCircle.windingNumber (FundamentalGroup.fromPath (.mk (AddCircle.zsmulLoop p x n))) = n :=
  AddCircle.windingNumber_zsmulLoop x n

-- Retractions and homotopy type

theorem retract_induced_injective (i : C(X, Y)) (r : C(Y, X))
    (h : r.comp i = ContinuousMap.id X) (x : X) :
    Function.Injective (FundamentalGroup.map i x) := by
  have hi : Function.Injective (FundamentalGroup.map (r.comp i) x) := by
    rw [h]
    intro a b hab
    exact (induced_identity x a).symm.trans (hab.trans (induced_identity x b))
  intro a b hab
  apply hi
  rw [induced_composition, induced_composition, hab]

theorem circle_not_retract_of_simply_connected [SimplyConnectedSpace Y]
    (i : C(Circle, Y)) (r : C(Y, Circle)) :
    r.comp i ≠ ContinuousMap.id Circle := by
  intro h
  let e := circle_fundamental_group (1 : Circle)
  have hi := retract_induced_injective i r h (1 : Circle)
  have he : e.symm (Multiplicative.ofAdd (0 : ℤ)) =
      e.symm (Multiplicative.ofAdd (1 : ℤ)) :=
    hi (Subsingleton.elim _ _)
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (by simpa using congrArg (fun z ↦ (e z).toAdd) he)

/-- The closed unit disk in the complex plane. -/
noncomputable abbrev Disk := Metric.closedBall (0 : ℂ) 1

noncomputable def circle_inclusion : C(Circle, Disk) where
  toFun x := ⟨x, Metric.mem_closedBall.mpr (by simp)⟩
  continuous_toFun := continuous_subtypeVal.subtype_mk _

theorem disk_no_retraction (r : C(Disk, Circle)) :
    r.comp circle_inclusion ≠ ContinuousMap.id Circle := by
  let _ : ContractibleSpace Disk := Metric.contractibleSpace_closedBall (by norm_num)
  exact circle_not_retract_of_simply_connected circle_inclusion r

theorem brouwer_disk (f : C(Disk, Disk)) : ∃ x : Disk, f x = x := by
  by_contra! h
  let v (x : Disk) : ℂ := (x : ℂ) - (f x : ℂ)
  let a (x : Disk) : ℝ := ‖v x‖ ^ 2
  let b (x : Disk) : ℝ := ⟪(x : ℂ), v x⟫
  let c (x : Disk) : ℝ := 1 - ‖(x : ℂ)‖ ^ 2
  have ha (x) : 0 < a x := by
    have hv : v x ≠ 0 := fun hv ↦ h x (Subtype.ext (sub_eq_zero.mp hv).symm)
    exact pow_pos (norm_pos_iff.mpr hv) 2
  have hx (x : Disk) : ‖(x : ℂ)‖ ≤ 1 := by
    have hh := Metric.mem_closedBall.mp x.property
    rwa [dist_zero_right] at hh
  have hc (x) : 0 ≤ c x := by
    dsimp [c]
    nlinarith [norm_nonneg (x : ℂ), hx x]
  let d (x : Disk) : ℝ := (b x) ^ 2 + a x * c x
  have hd (x) : 0 ≤ d x := add_nonneg (sq_nonneg _) (mul_nonneg (ha x).le (hc x))
  let s (x : Disk) : ℝ := (Real.sqrt (d x) - b x) / a x
  have hquad (x) : a x * (s x) ^ 2 + 2 * b x * s x = c x := by
    have h₁ : a x * s x + b x = Real.sqrt (d x) := by
      dsimp only [s]
      field_simp [(ha x).ne']
      ring
    have h₂ : (a x * s x + b x) ^ 2 = d x := by rw [h₁, Real.sq_sqrt (hd x)]
    have h₃ : a x * (a x * (s x) ^ 2 + 2 * b x * s x - c x) = 0 := by
      dsimp only [d] at h₂
      linear_combination h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left (ha x).ne')
  let R (x : Disk) : ℂ := (x : ℂ) + s x • v x
  have hR (x : Disk) : ‖R x‖ = 1 := by
    have hn : ‖R x‖ ^ 2 = 1 := by
      dsimp only [R]
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      dsimp only [a, b, c] at hquad
      nlinarith [hquad x]
    nlinarith [norm_nonneg (R x)]
  have hvcont : Continuous v := by dsimp [v]; fun_prop
  have hac : Continuous a := hvcont.norm.pow 2
  have hbc : Continuous b := continuous_subtypeVal.inner hvcont
  have hcc : Continuous c := continuous_const.sub (continuous_subtypeVal.norm.pow 2)
  have hdc : Continuous d := (hbc.pow 2).add (hac.mul hcc)
  have hsc : Continuous s := (hdc.sqrt.sub hbc).div hac (fun x ↦ (ha x).ne')
  let r : C(Disk, Circle) :=
    ⟨fun x ↦ ⟨R x, mem_sphere_zero_iff_norm.mpr (hR x)⟩,
      (continuous_subtypeVal.add (hsc.smul hvcont)).subtype_mk _⟩
  apply disk_no_retraction r
  ext x
  change R (circle_inclusion x) = (x : ℂ)
  let y := circle_inclusion x
  have hy : ‖(y : ℂ)‖ = 1 := x.norm_coe
  have hcy : c y = 0 := by simp [c, hy]
  have hby : 0 ≤ b y := by
    dsimp only [b, v]
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hy]
    have hinner := real_inner_le_norm (y : ℂ) (f y : ℂ)
    rw [hy, one_mul] at hinner
    nlinarith [hx (f y)]
  have hsy : s y = 0 := by
    simp [s, d, hcy, Real.sqrt_sq hby]
  change R y = (y : ℂ)
  simp [R, hsy]

theorem fundamental_theorem_of_algebra {p : Polynomial ℂ}
    (hp : 0 < p.degree) : ∃ z : ℂ, Polynomial.IsRoot p z :=
  Complex.exists_root hp

theorem homotopy_equiv_simply_connected (e : X ≃ₕ Y) :
    SimplyConnectedSpace X ↔ SimplyConnectedSpace Y :=
  e.simplyConnectedSpace_iff

noncomputable def homotopy_equiv_fundamental_group (e : X ≃ₕ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) := by
  let F := (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).functor
  refine MulEquiv.ofBijective (FundamentalGroup.map e.toFun x) ⟨?_, ?_⟩
  · intro a b hab
    apply End.ext
    exact F.map_injective (congrArg End.asHom hab)
  · intro a
    obtain ⟨b, hb⟩ := F.map_surjective a.asHom
    exact ⟨End.of b, End.ext hb⟩

-- §60. Products and the torus

noncomputable def product_fundamental_group (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃* FundamentalGroup X x × FundamentalGroup Y y where
  toFun a := (FundamentalGroup.map ContinuousMap.fst (x, y) a,
    FundamentalGroup.map ContinuousMap.snd (x, y) a)
  invFun a := FundamentalGroup.fromPath (Path.Homotopic.prod a.1.toPath a.2.toPath)
  left_inv a := by
    apply End.ext
    exact Path.Homotopic.prod_projLeft_projRight a.toPath
  right_inv a := by
    apply Prod.ext
    · apply End.ext
      exact Path.Homotopic.projLeft_prod a.1.toPath a.2.toPath
    · apply End.ext
      exact Path.Homotopic.projRight_prod a.1.toPath a.2.toPath
  map_mul' a b := Prod.ext (map_mul _ _ _) (map_mul _ _ _)

noncomputable def torus_fundamental_group (x y : Circle) :
    FundamentalGroup (Circle × Circle) (x, y) ≃* Multiplicative ℤ × Multiplicative ℤ :=
  (product_fundamental_group x y).trans
    (MulEquiv.prodCongr (circle_fundamental_group x) (circle_fundamental_group y))

end MunkresTopology.Chapter09
