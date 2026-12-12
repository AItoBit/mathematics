import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Abel

/-! # Hatcher, Algebraic Topology, Chapter 2: Homology -/

namespace Hatcher.Chapter02

/-- Section 2.1, Exercise 15. The middle group of an exact five-term sequence
is zero exactly when the first map is surjective and the last map is injective. -/
theorem exact_five_middle_zero {A B C D E : Type*}
    [AddGroup A] [AddGroup B] [AddGroup C] [AddGroup D] [AddGroup E]
    (f : A →+ B) (g : B →+ C) (h : C →+ D) (k : D →+ E)
    (hfg : ∀ b, g b = 0 ↔ ∃ a, f a = b)
    (hgh : ∀ c, h c = 0 ↔ ∃ b, g b = c) (hhk : ∀ d, k d = 0 ↔ ∃ c, h c = d) :
    Subsingleton C ↔ Function.Surjective f ∧ Function.Injective k := by
  constructor
  · intro hc
    refine ⟨fun b ↦ (hfg b).mp (Subsingleton.elim _ _), ?_⟩
    intro d₁ d₂ hd
    have hz : k (d₁ - d₂) = 0 := by rw [map_sub, hd, sub_self]
    obtain ⟨c, hc'⟩ := (hhk (d₁ - d₂)).mp hz
    have he : c = 0 := Subsingleton.elim _ _
    rw [he, map_zero] at hc'
    exact sub_eq_zero.mp hc'.symm
  · rintro ⟨hf, hk⟩
    have hg (b : B) : g b = 0 := (hfg b).mpr (hf b)
    refine ⟨fun c₁ c₂ ↦ ?_⟩
    have all_zero (c : C) : c = 0 := by
      have hz : k (h c) = 0 := (hhk (h c)).mpr ⟨c, rfl⟩
      have hzero : h c = 0 := hk (hz.trans k.map_zero.symm)
      obtain ⟨b, rfl⟩ := (hgh c).mp hzero
      exact hg b
    exact (all_zero c₁).trans (all_zero c₂).symm

/-- Section 2.1, Exercise 4. With edge coordinates in the order 01, 02, 12,
the triangular parachute has boundary vector (1,-1,1). This boundary map
is injective, so there are no nonzero two-cycles. -/
theorem parachute_boundary_injective :
    Function.Injective (fun n : ℤ ↦ (n, -n, n)) :=
  fun _ _ h ↦ congrArg Prod.fst h

/-- Section 2.1, Exercise 4. Two one-chains represent the same homology class
exactly when the two displayed integer invariants agree. -/
theorem parachute_one_class {p q : ℤ × ℤ × ℤ} :
    (∃ n : ℤ, p - q = (n, -n, n)) ↔
      (p.1 + p.2.1, p.2.2 - p.1) = (q.1 + q.2.1, q.2.2 - q.1) := by
  rcases p with ⟨a, b, c⟩
  rcases q with ⟨d, e, f⟩
  change (∃ n : ℤ, (a - d, b - e, c - f) = (n, -n, n)) ↔
    (a + b, c - a) = (d + e, f - d)
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨n, h₁, h₂, h₃⟩
    omega
  · rintro ⟨h₁, h₂⟩
    exact ⟨a - d, rfl, by omega, by omega⟩

/-- Every pair of invariants has a representative, giving two independent
integer coordinates for the first homology in Exercise 4. -/
theorem parachute_invariants_surjective :
    Function.Surjective (fun p : ℤ × ℤ × ℤ ↦ (p.1 + p.2.1, p.2.2 - p.1)) := by
  rintro ⟨a, b⟩
  exact ⟨(0, a, b), by simp⟩

/-- The equivalence relation on parachute one-chains induced by the
two-dimensional boundary subgroup. -/
def parachuteBoundaries : Setoid (ℤ × ℤ × ℤ) where
  r p q := ∃ n : ℤ, p - q = (n, -n, n)
  iseqv := by
    constructor
    · intro p
      exact parachute_one_class.mpr rfl
    · intro p q h
      exact parachute_one_class.mpr (parachute_one_class.mp h).symm
    · intro p q r h k
      exact parachute_one_class.mpr ((parachute_one_class.mp h).trans
        (parachute_one_class.mp k))

/-- The quotient for the first simplicial homology of the triangular
parachute has two free integer coordinates. -/
def parachuteOneCoordinates : Quotient parachuteBoundaries ≃ ℤ × ℤ where
  toFun := Quotient.lift (fun p ↦ (p.1 + p.2.1, p.2.2 - p.1))
    (fun _ _ h ↦ parachute_one_class.mp h)
  invFun := fun p ↦ Quotient.mk _ (0, p.1, p.2)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ p =>
      apply Quotient.sound
      apply parachute_one_class.mpr
      simp
  right_inv := by
    rintro ⟨a, b⟩
    change (0 + a, b - 0) = (a, b)
    simp


open CategoryTheory
open AlgebraicTopology

/-- Section 2.1, Exercise 12. Chain homotopy is an equivalence relation. -/
theorem chain_homotopy_equivalence {V : Type*} [Category V] [Preadditive V]
    {ι : Type*} {c : ComplexShape ι} (K L : HomologicalComplex V c) :
    Equivalence (fun f g : K ⟶ L ↦ Nonempty (Homotopy f g)) :=
  ⟨fun f ↦ ⟨Homotopy.refl f⟩, fun ⟨h⟩ ↦ ⟨h.symm⟩, fun ⟨h⟩ ⟨k⟩ ↦ ⟨h.trans k⟩⟩

/-- Section 2.1. Chain homotopic maps induce the same map in homology. -/
theorem chain_homotopy_induces_equal {V : Type*} [Category V] [Preadditive V]
    {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex V c} {f g : K ⟶ L}
    (h : Homotopy f g) (i : ι) [K.HasHomology i] [L.HasHomology i] :
    HomologicalComplex.homologyMap f i = HomologicalComplex.homologyMap g i := by
  classical
  exact h.homologyMap_eq i

/-- Section 2.1, Exercise 11. The inclusion of a retract induces a split
monomorphism on singular homology, hence an injection for abelian groups. -/
theorem singular_retract_split {V : Type*} [Category V] [Preadditive V]
    [Limits.HasCoproducts.{0} V] [CategoryWithHomology V] (R : V) (n : ℕ)
    {A X : TopCat.{0}} (i : A ⟶ X) (r : X ⟶ A) (hr : i ≫ r = 𝟙 A) :
    let H := (singularHomologyFunctor V n).obj R
    H.map i ≫ H.map r = 𝟙 (H.obj A) := by
  dsimp only
  rw [← Functor.map_comp, hr]
  exact ((singularHomologyFunctor V n).obj R).map_id A

end Hatcher.Chapter02
