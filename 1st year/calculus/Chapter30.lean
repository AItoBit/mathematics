import Mathlib.Data.Real.CompleteField
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Complex.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Spivak, Calculus, Chapter 30: Uniqueness of the Real Numbers

The canonical isomorphism sends a real number to the supremum of the
corresponding rational cut in any complete ordered field. Mathlib's induced
ordered ring isomorphism implements this construction. Exercises cover
isomorphism invariants, composition and uniqueness, and complex conjugation.
-/

section

open Set
open scoped Pointwise

namespace Spivak.Calculus.Chapter30

/-- Completeness as stated in the book: every nonempty upper-bounded set has a least upper bound. -/
def LeastUpperBoundProperty (F : Type*) [LE F] : Prop :=
  ∀ A : Set F, A.Nonempty → BddAbove A → ∃ x, IsLUB A x

/-- Package the least-upper-bound property as Mathlib's conditional completeness.
On sets unbounded above the supremum is set to zero, a choice immaterial to P13. -/
noncomputable def conditionalOrderOfLeastUpperBounds
    (F : Type*) [LinearOrder F] [Field F] [IsStrictOrderedRing F]
    (h : LeastUpperBoundProperty F) :
    ConditionallyCompleteLinearOrder F := by
  classical
  let supSet (A : Set F) : F :=
    if hA : A.Nonempty ∧ BddAbove A then (h A hA.1 hA.2).choose else 0
  letI : SupSet F := ⟨supSet⟩
  have hSup (A : Set F) (hb : BddAbove A) (hn : A.Nonempty) : IsLUB A (sSup A) := by
    change IsLUB A (supSet A)
    dsimp only [supSet]
    rw [dif_pos ⟨hn, hb⟩]
    exact (h A hn hb).choose_spec
  letI : InfSet F := ⟨fun A => -supSet (-A)⟩
  have hInf (A : Set F) (hb : BddBelow A) (hn : A.Nonempty) : IsGLB A (sInf A) := by
    change IsGLB A (-supSet (-A))
    rw [← isLUB_neg', neg_neg]
    exact hSup (-A) hb.neg hn.neg
  exact
    { (inferInstance : LinearOrder F), (inferInstance : Lattice F) with
      le_csSup := fun A a hb ha => (hSup A hb ⟨a, ha⟩).1 ha
      csSup_le := fun A a hn ha => (hSup A ⟨a, ha⟩ hn).2 ha
      csInf_le := fun A a hb ha => (hInf A hb ⟨a, ha⟩).1 ha
      le_csInf := fun A a hn ha => (hInf A ⟨a, ha⟩ hn).2 ha
      csSup_of_not_bddAbove := by
        intro A hA
        change supSet A = supSet ∅
        simp [supSet, hA]
      csInf_of_not_bddBelow := by
        intro A hA
        have hNeg : ¬ BddAbove (-A) := fun hh => by
          apply hA
          simpa using hh.neg
        change -supSet (-A) = -supSet (-∅)
        simp [supSet, hNeg] }

/-- The chapter's theorem starting with the least-upper-bound property itself. -/
theorem isomorphic_to_real_of_leastUpperBounds (F : Type*) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (h : LeastUpperBoundProperty F) :
    Nonempty (ℝ ≃+*o F) := by
  letI : ConditionallyCompleteLinearOrder F := conditionalOrderOfLeastUpperBounds F h
  letI : ConditionallyCompleteLinearOrderedField F := {}
  exact ⟨LinearOrderedField.inducedOrderRingIso ℝ F⟩

end Spivak.Calculus.Chapter30

end

section

open Set

namespace Spivak.Calculus.Chapter30

variable (F : Type*) [ConditionallyCompleteLinearOrderedField F]

/-- The image in the target field of the rational numbers below a real number. -/
def lowerRationals (x : ℝ) : Set F :=
  (fun q : ℚ => (q : F)) '' {q : ℚ | (q : ℝ) < x}

theorem mem_lowerRationals (x : ℝ) (q : ℚ) :
    (q : F) ∈ lowerRationals F x ↔ (q : ℝ) < x :=
  LinearOrderedField.coe_mem_cutMap_iff

theorem lowerRationals_nonempty (x : ℝ) : (lowerRationals F x).Nonempty :=
  LinearOrderedField.cutMap_nonempty F x

theorem lowerRationals_bddAbove (x : ℝ) : BddAbove (lowerRationals F x) :=
  LinearOrderedField.cutMap_bddAbove F x

/-- The chapter's map sends a real number to the supremum of its rational cut in the target. -/
noncomputable def realToField (x : ℝ) : F := sSup (lowerRationals F x)

theorem realToField_isLUB (x : ℝ) : IsLUB (lowerRationals F x) (realToField F x) :=
  isLUB_csSup (lowerRationals_nonempty F x) (lowerRationals_bddAbove F x)

/-- Dedekind completeness makes the natural numbers unbounded. -/
theorem naturalCasts_unbounded : ¬ BddAbove (range (fun n : ℕ => (n : F))) := by
  rintro ⟨b, hb⟩
  obtain ⟨n, hn⟩ := exists_nat_gt b
  exact hn.not_ge (hb ⟨n, rfl⟩)

theorem exists_rational_between {a b : F} (h : a < b) :
    ∃ q : ℚ, a < (q : F) ∧ (q : F) < b :=
  exists_rat_btwn h

/-- The supremum prescription agrees with the target field's rational embedding. -/
@[simp] theorem realToField_rat (q : ℚ) : realToField F (q : ℝ) = (q : F) :=
  LinearOrderedField.inducedMap_rat ℝ F q

theorem realToField_int (n : ℤ) : realToField F (n : ℝ) = (n : F) := by
  simpa using realToField_rat F (n : ℚ)

theorem realToField_fraction (m : ℤ) (n : ℕ) :
    realToField F ((m : ℝ) / (n : ℝ)) = (m : F) / (n : F) := by
  simpa using realToField_rat F ((m : ℚ) / (n : ℚ))

theorem rat_lt_realToField_iff (q : ℚ) (x : ℝ) :
    (q : F) < realToField F x ↔ (q : ℝ) < x :=
  LinearOrderedField.coe_lt_inducedMap_iff

/-- The ordered field isomorphism has the chapter's supremum map as its forward function. -/
noncomputable def realFieldIso : ℝ ≃+*o F :=
  LinearOrderedField.inducedOrderRingIso ℝ F

theorem realFieldIso_apply (x : ℝ) : realFieldIso F x = realToField F x := rfl

theorem realToField_strictMono : StrictMono (realToField F) :=
  (realFieldIso F).toOrderIso.strictMono

theorem realToField_injective : Function.Injective (realToField F) :=
  (realFieldIso F).injective

theorem realToField_surjective : Function.Surjective (realToField F) :=
  (realFieldIso F).surjective

/-- The inverse is the supremum, in the reals, of the rationals below the given target element. -/
theorem realFieldIso_symm_apply (a : F) :
    (realFieldIso F).symm a =
      sSup ((fun q : ℚ => (q : ℝ)) '' {q : ℚ | (q : F) < a}) := rfl

theorem realToField_add (x y : ℝ) :
    realToField F (x + y) = realToField F x + realToField F y :=
  (realFieldIso F).map_add x y

theorem realToField_mul (x y : ℝ) :
    realToField F (x * y) = realToField F x * realToField F y :=
  (realFieldIso F).map_mul x y

/-- The theorem of Chapter 30, with existence expressed as an ordered field isomorphism. -/
theorem completeOrderedField_isomorphic_to_real : Nonempty (ℝ ≃+*o F) :=
  ⟨realFieldIso F⟩

/-- Exercise 4: every ordered field isomorphism from the reals is the canonical one. -/
theorem realFieldIso_unique (f : ℝ ≃+*o F) : f = realFieldIso F :=
  Subsingleton.elim _ _

/-- The uniqueness persists if the isomorphism is given without an order-preservation proof. -/
theorem realFieldRingIso_unique (f : ℝ ≃+* F) :
    f = (realFieldIso F).toRingEquiv := by
  have hm := ringHom_monotone (fun r hr => ⟨√r, Real.sq_sqrt hr⟩) f.toRingHom
  let g : ℝ ≃+*o F :=
    { f with map_le_map_iff' := (hm.strictMono_of_injective f.injective).le_iff_le }
  exact congrArg OrderRingIso.toRingEquiv (realFieldIso_unique F g)

end Spivak.Calculus.Chapter30

end

section

namespace Spivak.Calculus.Chapter30

open Polynomial

/-- The chapter defines a field isomorphism as a bijection respecting addition
and multiplication. -/
structure IsSpivakFieldIso {F G : Type*} [Field F] [Field G] (f : F → G) : Prop where
  bijective : Function.Bijective f
  map_add : ∀ x y, f (x + y) = f x + f y
  map_mul : ∀ x y, f (x * y) = f x * f y

noncomputable def IsSpivakFieldIso.toRingEquiv {F G : Type*} [Field F] [Field G]
    {f : F → G} (h : IsSpivakFieldIso f) : F ≃+* G where
  toEquiv := Equiv.ofBijective f h.bijective
  map_add' := h.map_add
  map_mul' := h.map_mul

theorem ringEquiv_isSpivakFieldIso {F G : Type*} [Field F] [Field G] (f : F ≃+* G) :
    IsSpivakFieldIso (f : F → G) :=
  ⟨f.bijective, f.map_add, f.map_mul⟩

section Exercises

variable {F G H : Type*} [Field F] [Field G] [Field H]

/-- Exercise 1(a): the two distinguished elements are preserved. -/
theorem fieldIso_preserves_zero_one {f : F → G} (h : IsSpivakFieldIso f) :
    f 0 = 0 ∧ f 1 = 1 :=
  ⟨map_zero h.toRingEquiv, map_one h.toRingEquiv⟩

/-- Exercise 1(b): additive opposites and multiplicative inverses are preserved.
Lean's totalized inverse also gives equality at zero. -/
theorem fieldIso_preserves_neg_inv {f : F → G} (h : IsSpivakFieldIso f) (x : F) :
    f (-x) = -f x ∧ f x⁻¹ = (f x)⁻¹ :=
  ⟨map_neg h.toRingEquiv x, map_inv₀ h.toRingEquiv x⟩

/-- Exercise 2(a): solvability of `x² + 1 = 0` passes to the isomorphic field. -/
theorem fieldIso_transfers_square_add_one_root (f : F ≃+* G)
    (h : ∃ x : F, x ^ 2 + 1 = 0) : ∃ y : G, y ^ 2 + 1 = 0 := by
  obtain ⟨x, hx⟩ := h
  exact ⟨f x, by simpa only [map_add, map_pow, map_one, map_zero] using congrArg f hx⟩

/-- Exercise 2(b): existence of roots of all positive-degree monic polynomials
passes to the isomorphic field. -/
theorem fieldIso_transfers_monic_roots (f : F ≃+* G)
    (h : ∀ p : F[X], p.Monic → 0 < p.natDegree → ∃ x, p.IsRoot x) :
    ∀ p : G[X], p.Monic → 0 < p.natDegree → ∃ y, p.IsRoot y := by
  intro p hp hd
  let q := p.map f.symm.toRingHom
  have hq : q.Monic := hp.map f.symm.toRingHom
  have hqd : 0 < q.natDegree := by
    dsimp [q]
    rw [Polynomial.natDegree_map_eq_of_injective f.symm.injective]
    exact hd
  obtain ⟨x, hx⟩ := h q hq hqd
  have hmap : q.map f.toRingHom = p := by
    ext n
    simp [q]
  exact ⟨f x, hmap ▸ hx.map (f := f.toRingHom)⟩

/-- Exercise 2(c): a sum of `n` ones vanishes in one field iff it vanishes
in the other. -/
theorem fieldIso_natCast_eq_zero_iff (f : F ≃+* G) (n : ℕ) :
    (n : F) = 0 ↔ (n : G) = 0 := by
  rw [← map_natCast f n, ← map_zero f, f.injective.eq_iff]

/-- Exercise 2(d): a strictly increasing field isomorphism carries
the least-upper-bound property from one ordered field to the other. -/
theorem fieldIso_transfers_completeness [LinearOrder F] [LinearOrder G] (f : F ≃+* G)
    (hf : StrictMono f) (h : LeastUpperBoundProperty F) : LeastUpperBoundProperty G := by
  intro A hA hB
  let B := f ⁻¹' A
  have hB₁ : B.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    exact ⟨f.symm a, by simpa [B] using ha⟩
  have hB₂ : BddAbove B := by
    obtain ⟨y, hy⟩ := hB
    refine ⟨f.symm y, ?_⟩
    intro x hx
    exact hf.le_iff_le.mp (by simpa using hy hx)
  obtain ⟨s, hs⟩ := h B hB₁ hB₂
  refine ⟨f s, ?_, ?_⟩
  · intro y hy
    have hsy : f.symm y ≤ s := hs.1 (by simpa [B] using hy)
    simpa using hf.monotone hsy
  · intro y hy
    have hby : f.symm y ∈ upperBounds B := by
      intro x hx
      exact hf.le_iff_le.mp (by simpa using hy hx)
    simpa using hf.monotone (hs.2 hby)

/-- Exercise 3: composition of isomorphisms is an isomorphism. -/
theorem fieldIso_comp {f : F → G} {g : G → H}
    (hf : IsSpivakFieldIso f) (hg : IsSpivakFieldIso g) :
    IsSpivakFieldIso (g ∘ f) := by
  refine ⟨hg.bijective.comp hf.bijective, ?_, ?_⟩
  · intro x y
    change g (f (x + y)) = g (f x) + g (f y)
    rw [hf.map_add, hg.map_add]
  · intro x y
    change g (f (x * y)) = g (f x) * g (f y)
    rw [hf.map_mul, hg.map_mul]

end Exercises

open scoped ComplexConjugate

/-- Exercise 5: conjugation is a complex field automorphism. -/
def complexConjugationIso : ℂ ≃+* ℂ := starRingAut

theorem complexConjugationIso_ne_refl : complexConjugationIso ≠ RingEquiv.refl ℂ := by
  intro h
  have hI : conj Complex.I = Complex.I := congrArg (fun e : ℂ ≃+* ℂ => e Complex.I) h
  have him := congrArg Complex.im hI
  simp [Complex.conj_I] at him
  exact (neg_lt_self (zero_lt_one : (0 : ℝ) < 1)).ne him

end Spivak.Calculus.Chapter30

end
