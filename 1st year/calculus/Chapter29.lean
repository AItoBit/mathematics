import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.UniformSpace.Real
import Mathlib.Topology.Instances.Rat
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Spivak, Calculus, Chapter 29: Construction of the Real Numbers

Dedekind cuts of rationals, their union as a least upper bound, and the
chapter's cut arithmetic formulas. Field laws are transported along the
equivalence with Mathlib's Cauchy reals. The exercises explore rational
Cauchy sequences and canonical decimal expansions.
-/

section

namespace Spivak.Calculus.Chapter29

/-- A nonempty proper lower set of rationals with no greatest member. -/
structure RationalCut where
  carrier : Set ℚ
  lower : ∀ {q r : ℚ}, q ∈ carrier → r < q → r ∈ carrier
  nonempty : carrier.Nonempty
  proper : ∃ q : ℚ, q ∉ carrier
  rounded : ∀ {q : ℚ}, q ∈ carrier → ∃ r ∈ carrier, q < r

namespace RationalCut

instance : Membership ℚ RationalCut := ⟨fun a q => q ∈ a.carrier⟩

@[ext] theorem ext {a b : RationalCut} (h : ∀ q : ℚ, q ∈ a ↔ q ∈ b) : a = b := by
  have he : a.carrier = b.carrier := Set.ext h
  cases a
  cases b
  cases he
  rfl

theorem lt_of_mem_of_not_mem {a : RationalCut} {q r : ℚ}
    (hq : q ∈ a) (hr : r ∉ a) : q < r := by
  rcases lt_trichotomy q r with h | h | h
  · exact h
  · exact (hr (h ▸ hq)).elim
  · exact (hr (a.lower hq h)).elim

/-- The cut represented by a real endpoint, used to compare with Mathlib's Cauchy reals. -/
def ofReal (x : ℝ) : RationalCut where
  carrier := {q | (q : ℝ) < x}
  lower := by
    intro q r hq hr
    change (q : ℝ) < x at hq
    change (r : ℝ) < x
    exact (Rat.cast_lt.mpr hr).trans hq
  nonempty := exists_rat_lt x
  proper := by
    obtain ⟨q, hq⟩ := exists_rat_gt x
    exact ⟨q, not_lt_of_ge hq.le⟩
  rounded := by
    intro q hq
    change (q : ℝ) < x at hq
    obtain ⟨r, hr, hrx⟩ := exists_rat_btwn hq
    exact ⟨r, hrx, Rat.cast_lt.mp hr⟩

@[simp] theorem mem_ofReal (q : ℚ) (x : ℝ) : q ∈ ofReal x ↔ (q : ℝ) < x := Iff.rfl

/-- The real endpoint of a rational cut. -/
noncomputable def toReal (a : RationalCut) : ℝ := sSup ((↑) '' a.carrier)

theorem mem_iff_lt_toReal (a : RationalCut) (q : ℚ) : q ∈ a ↔ (q : ℝ) < a.toReal := by
  obtain ⟨r, hr⟩ := a.proper
  have hb : BddAbove ((↑) '' a.carrier : Set ℝ) := by
    refine ⟨(r : ℝ), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact Rat.cast_le.mpr (lt_of_mem_of_not_mem hs hr).le
  constructor
  · intro hq
    obtain ⟨s, hs, hqs⟩ := a.rounded hq
    exact (Rat.cast_lt.mpr hqs).trans_le (le_csSup hb ⟨s, hs, rfl⟩)
  · intro hq
    by_contra hn
    apply (not_le_of_gt hq)
    apply csSup_le (a.nonempty.image _)
    rintro _ ⟨s, hs, rfl⟩
    exact Rat.cast_le.mpr (lt_of_mem_of_not_mem hs hn).le

theorem ofReal_toReal (a : RationalCut) : ofReal a.toReal = a :=
  ext fun q => (mem_iff_lt_toReal a q).symm

theorem ofReal_injective : Function.Injective ofReal := by
  intro x y h
  rcases lt_trichotomy x y with hxy | he | hyx
  · obtain ⟨q, hqx, hqy⟩ := exists_rat_btwn hxy
    have hq : q ∈ ofReal x := h.symm ▸ (show q ∈ ofReal y from hqy)
    exact (not_lt_of_ge hqx.le hq).elim
  · exact he
  · obtain ⟨q, hqy, hqx⟩ := exists_rat_btwn hyx
    have hq : q ∈ ofReal y := h ▸ (show q ∈ ofReal x from hqx)
    exact (not_lt_of_ge hqy.le hq).elim

@[simp] theorem toReal_ofReal (x : ℝ) : (ofReal x).toReal = x :=
  ofReal_injective (ofReal_toReal _)

/-- Mathematical equivalence with the existing Cauchy reals. -/
noncomputable def realEquiv : RationalCut ≃ ℝ where
  toFun := toReal
  invFun := ofReal
  left_inv := ofReal_toReal
  right_inv := toReal_ofReal

noncomputable instance : LinearOrder RationalCut :=
  LinearOrder.lift' realEquiv realEquiv.injective

noncomputable instance : Field RationalCut := realEquiv.field

@[simp] theorem toReal_zero : (0 : RationalCut).toReal = 0 := toReal_ofReal 0
@[simp] theorem toReal_one : (1 : RationalCut).toReal = 1 := toReal_ofReal 1
@[simp] theorem toReal_add (a b : RationalCut) : (a + b).toReal = a.toReal + b.toReal :=
  toReal_ofReal _
@[simp] theorem toReal_neg (a : RationalCut) : (-a).toReal = -a.toReal := toReal_ofReal _
@[simp] theorem toReal_mul (a b : RationalCut) : (a * b).toReal = a.toReal * b.toReal :=
  toReal_ofReal _
@[simp] theorem toReal_inv (a : RationalCut) : a⁻¹.toReal = a.toReal⁻¹ := toReal_ofReal _

@[simp] theorem toReal_le_toReal {a b : RationalCut} : a.toReal ≤ b.toReal ↔ a ≤ b := Iff.rfl
@[simp] theorem toReal_lt_toReal {a b : RationalCut} : a.toReal < b.toReal ↔ a < b := Iff.rfl

noncomputable def toRealRingEquiv : RationalCut ≃+* ℝ where
  __ := realEquiv
  map_add' := toReal_add
  map_mul' := toReal_mul

instance : IsStrictOrderedRing RationalCut :=
  Function.Injective.isStrictOrderedRing toReal toReal_zero toReal_one
    toReal_add toReal_mul toReal_le_toReal toReal_lt_toReal

theorem le_iff_subset {a b : RationalCut} : a ≤ b ↔ a.carrier ⊆ b.carrier := by
  constructor
  · intro h q hq
    exact (mem_iff_lt_toReal _ _).mpr ((mem_iff_lt_toReal _ _).mp hq |>.trans_le h)
  · intro h
    change a.toReal ≤ b.toReal
    by_contra hn
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (lt_of_not_ge hn)
    exact not_lt_of_ge hq₁.le ((mem_iff_lt_toReal _ _).mp (h ((mem_iff_lt_toReal _ _).mpr hq₂)))

theorem lt_iff_ssubset {a b : RationalCut} : a < b ↔ a.carrier ⊂ b.carrier := by
  rw [lt_iff_le_not_ge, ssubset_iff_subset_not_subset, le_iff_subset, le_iff_subset]

/-- The least upper bound of a nonempty bounded family is the union of its cuts. -/
def unionCut (A : Set RationalCut) (hA : A.Nonempty) (hb : BddAbove A) : RationalCut where
  carrier := {q | ∃ a ∈ A, q ∈ a}
  lower := by
    rintro q r ⟨a, ha, hq⟩ hr
    exact ⟨a, ha, a.lower hq hr⟩
  nonempty := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨q, hq⟩ := a.nonempty
    exact ⟨q, a, ha, hq⟩
  proper := by
    obtain ⟨b, hb⟩ := hb
    obtain ⟨q, hq⟩ := b.proper
    refine ⟨q, ?_⟩
    rintro ⟨a, ha, hqa⟩
    exact hq (le_iff_subset.mp (hb ha) hqa)
  rounded := by
    rintro q ⟨a, ha, hq⟩
    obtain ⟨r, hr, hqr⟩ := a.rounded hq
    exact ⟨r, ⟨a, ha, hr⟩, hqr⟩

theorem unionCut_isLUB (A : Set RationalCut) (hA : A.Nonempty) (hb : BddAbove A) :
    IsLUB A (unionCut A hA hb) := by
  constructor
  · intro a ha
    exact le_iff_subset.mpr fun q hq => ⟨a, ha, hq⟩
  · intro b hb'
    apply le_iff_subset.mpr
    rintro q ⟨a, ha, hq⟩
    exact le_iff_subset.mp (hb' ha) hq

theorem exists_isLUB (A : Set RationalCut) (hA : A.Nonempty) (hb : BddAbove A) :
    ∃ a, IsLUB A a := ⟨unionCut A hA hb, unionCut_isLUB A hA hb⟩

/-- The rational embedding sends a rational to its strict rational lower set. -/
def ofRat (q : ℚ) : RationalCut := ofReal q

@[simp] theorem mem_ofRat (q r : ℚ) : r ∈ ofRat q ↔ r < q := by
  rw [ofRat, mem_ofReal, Rat.cast_lt]

@[simp] theorem mem_zero (q : ℚ) : q ∈ (0 : RationalCut) ↔ q < 0 := by
  rw [mem_iff_lt_toReal, toReal_zero, Rat.cast_lt_zero]

@[simp] theorem mem_one (q : ℚ) : q ∈ (1 : RationalCut) ↔ q < 1 := by
  rw [mem_iff_lt_toReal, toReal_one, ← Rat.cast_one (α := ℝ), Rat.cast_lt]

/-- The cut sum is the set of sums of one rational from each cut. -/
theorem mem_add (a b : RationalCut) (q : ℚ) :
    q ∈ a + b ↔ ∃ x ∈ a, ∃ y ∈ b, q = x + y := by
  simp only [mem_iff_lt_toReal, toReal_add]
  constructor
  · intro h
    obtain ⟨x, hx₁, hx₂⟩ := exists_rat_btwn (show (q : ℝ) - b.toReal < a.toReal by linarith)
    refine ⟨x, hx₂, q - x, ?_, by ring⟩
    push_cast
    linarith
  · rintro ⟨x, hx, y, hy, rfl⟩
    simpa only [Rat.cast_add] using add_lt_add hx hy

/-- A rational lies strictly above the endpoint iff it is outside the cut and
is not the least member of the complement. -/
theorem toReal_lt_iff_exists_not_mem_lt (a : RationalCut) (q : ℚ) :
    a.toReal < q ↔ ∃ r : ℚ, r ∉ a ∧ r < q := by
  constructor
  · intro h
    obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn h
    exact ⟨r, fun hr => not_lt_of_ge hr₁.le ((mem_iff_lt_toReal _ _).mp hr), Rat.cast_lt.mp hr₂⟩
  · rintro ⟨r, hr, hrq⟩
    exact (le_of_not_gt (fun hh => hr ((mem_iff_lt_toReal _ _).mpr hh))).trans_lt (Rat.cast_lt.mpr hrq)

theorem toReal_lt_iff_not_mem_not_isLeast (a : RationalCut) (q : ℚ) :
    a.toReal < q ↔ q ∉ a ∧ ¬ IsLeast a.carrierᶜ q := by
  rw [toReal_lt_iff_exists_not_mem_lt]
  constructor
  · rintro ⟨r, hr, hrq⟩
    have hq : q ∉ a := fun h => hr (a.lower h hrq)
    exact ⟨hq, fun h => (not_le_of_gt hrq) (h.2 hr)⟩
  · rintro ⟨hq, hn⟩
    by_contra! h
    exact hn ⟨hq, fun _ hr => h _ hr⟩

/-- Negation reflects the complement and removes its possible endpoint. -/
theorem mem_neg (a : RationalCut) (q : ℚ) :
    q ∈ -a ↔ -q ∉ a ∧ ¬ IsLeast a.carrierᶜ (-q) := by
  rw [mem_iff_lt_toReal, toReal_neg, ← toReal_lt_iff_not_mem_not_isLeast, Rat.cast_neg]
  constructor <;> intro h <;> linarith

/-- A rational interval of any positive length can straddle the cut strictly. -/
theorem exists_gap (a : RationalCut) {z : ℚ} (hz : 0 < z) :
    ∃ x ∈ a, ∃ y : ℚ, y ∉ a ∧ ¬ IsLeast a.carrierᶜ y ∧ y - x = z := by
  have hz' : (0 : ℝ) < z := Rat.cast_pos.mpr hz
  obtain ⟨x, hx, hxa⟩ := exists_rat_btwn (sub_lt_self a.toReal hz')
  have hy : a.toReal < ((x + z : ℚ) : ℝ) := by
    push_cast
    linarith
  obtain ⟨hy₁, hy₂⟩ := (toReal_lt_iff_not_mem_not_isLeast a (x + z)).mp hy
  exact ⟨x, (mem_iff_lt_toReal _ _).mpr hxa, x + z, hy₁, hy₂, add_sub_cancel_left x z⟩

theorem positivity_trichotomy (a : RationalCut) : a = 0 ∨ 0 < a ∨ 0 < -a := by
  rcases lt_trichotomy a 0 with h | h | h
  · exact Or.inr (Or.inr (neg_pos.mpr h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem add_preserves_strict_order {a b : RationalCut} (h : a < b) (c : RationalCut) :
    a + c < b + c := add_lt_add_left h c

end RationalCut

end Spivak.Calculus.Chapter29

end

section

namespace Spivak.Calculus.Chapter29

/-- The chapter's positive-product cut formula agrees with multiplication of endpoints. -/
theorem positiveProduct_set_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    {q : ℚ | q ≤ 0 ∨ ∃ x y : ℚ,
      0 < x ∧ 0 < y ∧ (x : ℝ) < a ∧ (y : ℝ) < b ∧ q = x * y} =
    {q : ℚ | (q : ℝ) < a * b} := by
  ext q
  change (q ≤ 0 ∨ ∃ x y : ℚ, 0 < x ∧ 0 < y ∧
    (x : ℝ) < a ∧ (y : ℝ) < b ∧ q = x * y) ↔ (q : ℝ) < a * b
  constructor
  · rintro (hq | ⟨x, y, hx, hy, hxa, hyb, rfl⟩)
    · have hq' : (q : ℝ) ≤ 0 := by exact_mod_cast hq
      exact hq'.trans_lt (mul_pos ha hb)
    · rw [Rat.cast_mul]
      exact (mul_lt_mul_of_pos_right hxa (by exact_mod_cast hy)).trans
        (mul_lt_mul_of_pos_left hyb ha)
  · intro hq
    by_cases hq₀ : q ≤ 0
    · exact Or.inl hq₀
    have hpos : 0 < q := lt_of_not_ge hq₀
    have hpos' : 0 < (q : ℝ) := by exact_mod_cast hpos
    obtain ⟨x, hx, hxa⟩ := exists_rat_btwn ((div_lt_iff₀ hb).2 hq)
    have hx' : 0 < (x : ℝ) := (div_pos hpos' hb).trans hx
    have hx₀ : 0 < x := by exact_mod_cast hx'
    have hyb : ((q : ℝ) / (x : ℝ)) < b :=
      (div_lt_iff₀ hx').2 (by simpa only [mul_comm b] using (div_lt_iff₀ hb).1 hx)
    exact Or.inr ⟨x, q / x, hx₀, div_pos hpos hx₀, hxa,
      by simpa only [Rat.cast_div] using hyb, (mul_div_cancel₀ q hx₀.ne').symm⟩

/-- A rational is strictly above the endpoint exactly when it belongs to
the complement and is not its least member. -/
theorem complement_not_least_iff {a : ℝ} {q : ℚ} :
    (¬ (q : ℝ) < a ∧ ¬ IsLeast {r : ℚ | ¬ (r : ℝ) < a} q) ↔ a < (q : ℝ) := by
  constructor
  · rintro ⟨hq, hn⟩
    refine lt_of_le_of_ne (le_of_not_gt hq) ?_
    intro heq
    apply hn
    refine ⟨hq, ?_⟩
    intro r hr
    have hra : a ≤ (r : ℝ) := le_of_not_gt hr
    rw [heq] at hra
    exact_mod_cast hra
  · intro hq
    refine ⟨not_lt_of_ge hq.le, ?_⟩
    obtain ⟨r, h0, h1⟩ := exists_rat_btwn hq
    intro hl
    have hr : r ∈ {r : ℚ | ¬ (r : ℝ) < a} := not_lt_of_ge h0.le
    have hc : (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hl.2 hr
    exact h1.not_ge hc

/-- For positive endpoints, the chapter's complement description of reciprocal cuts
agrees with the reciprocal of the endpoint. -/
theorem positiveInverse_set_eq {a : ℝ} (ha : 0 < a) :
    {q : ℚ | q ≤ 0 ∨ (0 < q ∧ ¬ (↑(q⁻¹) : ℝ) < a ∧
      ¬ IsLeast {r : ℚ | ¬ (r : ℝ) < a} q⁻¹)} =
    {q : ℚ | (q : ℝ) < a⁻¹} := by
  ext q
  change (q ≤ 0 ∨ (0 < q ∧ ¬ (↑(q⁻¹) : ℝ) < a ∧
    ¬ IsLeast {r : ℚ | ¬ (r : ℝ) < a} q⁻¹)) ↔ (q : ℝ) < a⁻¹
  rw [complement_not_least_iff, Rat.cast_inv]
  by_cases hq : 0 < q
  · have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    simpa [hq, hq.not_ge] using (lt_inv_comm₀ ha hq')
  · have hq' : (q : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_gt hq)
    simp [le_of_not_gt hq, hq'.trans_lt (inv_pos.mpr ha)]

end Spivak.Calculus.Chapter29

end

section

namespace Spivak.Calculus.Chapter29

/-- A prescribed rational factor greater than one crosses any positive cut,
strictly on either side of its endpoint. -/
theorem multiplicative_boundary_crossing {a : ℝ} (ha : 0 < a) {z : ℚ} (hz : 1 < z) :
    ∃ x y : ℚ, 0 < x ∧ (x : ℝ) < a ∧ a < (y : ℝ) ∧ y / x = z := by
  have hz' : 1 < (z : ℝ) := by exact_mod_cast hz
  have hz₀ : 0 < (z : ℝ) := zero_lt_one.trans hz'
  have h : a / (z : ℝ) < a := (div_lt_iff₀ hz₀).2 (lt_mul_of_one_lt_right ha hz')
  obtain ⟨x, hl, hr⟩ := exists_rat_btwn h
  have hx' := (div_pos ha hz₀).trans hl
  have hx : 0 < x := by exact_mod_cast hx'
  refine ⟨x, z * x, hx, hr, ?_, ?_⟩
  · rw [Rat.cast_mul, mul_comm]
    exact (div_lt_iff₀ hz₀).1 hl
  · exact mul_div_cancel_right₀ z hx.ne'

end Spivak.Calculus.Chapter29

end

section

namespace Spivak.Calculus.Chapter29

/-- The motivating cut on page 579 has the endpoint `√2`. -/
theorem sqrtTwo_cut_formula (q : ℚ) : q < 0 ∨ q ^ 2 < 2 ↔ (q : ℝ) < Real.sqrt 2 := by
  by_cases hq : q < 0
  · have hq' : (q : ℝ) < 0 := by exact_mod_cast hq
    simp [hq, hq'.trans_le (Real.sqrt_nonneg 2)]
  · have hq' : 0 ≤ (q : ℝ) := by exact_mod_cast (le_of_not_gt hq)
    have hsq : q ^ 2 < 2 ↔ (q : ℝ) ^ 2 < (2 : ℝ) := by exact_mod_cast Iff.rfl
    rw [or_iff_right hq, hsq]
    nth_rw 1 [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact sq_lt_sq₀ hq' (Real.sqrt_nonneg 2)

end Spivak.Calculus.Chapter29

end

section

namespace Spivak.Calculus.Chapter29.RationalCut

/-- The positive product uses the chapter's rational-product formula. -/
theorem mem_mul_of_pos {a b : RationalCut} (ha : 0 < a) (hb : 0 < b) (q : ℚ) :
    q ∈ a * b ↔ q ≤ 0 ∨ ∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x ∈ a ∧ y ∈ b ∧ q = x * y := by
  have ha' : 0 < a.toReal := by simpa only [toReal_zero] using (toReal_lt_toReal.mpr ha)
  have hb' : 0 < b.toReal := by simpa only [toReal_zero] using (toReal_lt_toReal.mpr hb)
  simp only [mem_iff_lt_toReal, toReal_mul]
  exact (Set.ext_iff.mp (positiveProduct_set_eq ha' hb') q).symm

/-- The positive inverse uses the complement, omitting its possible least member. -/
theorem mem_inv_of_pos {a : RationalCut} (ha : 0 < a) (q : ℚ) :
    q ∈ a⁻¹ ↔ q ≤ 0 ∨ (0 < q ∧ q⁻¹ ∉ a ∧ ¬ IsLeast a.carrierᶜ q⁻¹) := by
  have ha' : 0 < a.toReal := by simpa only [toReal_zero] using (toReal_lt_toReal.mpr ha)
  have hs : a.carrierᶜ = {r : ℚ | ¬ (r : ℝ) < a.toReal} :=
    Set.ext fun r => not_congr (mem_iff_lt_toReal a r)
  rw [hs, mem_iff_lt_toReal, toReal_inv]
  simp only [mem_iff_lt_toReal]
  exact (Set.ext_iff.mp (positiveInverse_set_eq ha') q).symm

/-- The same-sign product is the product of the absolute values. -/
theorem mul_eq_abs_mul_abs_of_same_sign {a b : RationalCut}
    (h : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)) : a * b = |a| * |b| := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, neg_mul_neg]

/-- The opposite-sign product is the negative of the product of the absolute values. -/
theorem mul_eq_neg_abs_mul_abs_of_opposite_sign {a b : RationalCut}
    (h : (0 ≤ a ∧ b ≤ 0) ∨ (a ≤ 0 ∧ 0 ≤ b)) : a * b = -(|a| * |b|) := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [abs_of_nonneg ha, abs_of_nonpos hb, mul_neg, neg_neg]
  · rw [abs_of_nonpos ha, abs_of_nonneg hb, neg_mul, neg_neg]

theorem inv_eq_neg_inv_abs_of_neg {a : RationalCut} (ha : a < 0) : a⁻¹ = -(|a|⁻¹) := by
  rw [abs_of_nonpos ha.le, inv_neg, neg_neg]

/-- A rational factor greater than one can cross a positive cut strictly. -/
theorem exists_ratio_gap {a : RationalCut} (ha : 0 < a) {z : ℚ} (hz : 1 < z) :
    ∃ x ∈ a, ∃ y : ℚ, 0 < x ∧ y ∉ a ∧ ¬ IsLeast a.carrierᶜ y ∧ y / x = z := by
  have ha' : 0 < a.toReal := by simpa only [toReal_zero] using (toReal_lt_toReal.mpr ha)
  obtain ⟨x, y, hx₀, hx, hy, hr⟩ := multiplicative_boundary_crossing ha' hz
  obtain ⟨hy₁, hy₂⟩ := (toReal_lt_iff_not_mem_not_isLeast a y).mp hy
  exact ⟨x, (mem_iff_lt_toReal _ _).mpr hx, y, hx₀, hy₁, hy₂, hr⟩

/-- The example irrational cut comprises negative rationals and rationals with square below two. -/
noncomputable def sqrtTwoCut : RationalCut := ofReal (Real.sqrt 2)

theorem mem_sqrtTwoCut (q : ℚ) : q ∈ sqrtTwoCut ↔ q < 0 ∨ q ^ 2 < 2 :=
  (sqrtTwo_cut_formula q).symm

end Spivak.Calculus.Chapter29.RationalCut

end

section

open Filter
open scoped Topology

namespace Spivak.Calculus.Chapter29

/-- A rational sequence satisfying the Cauchy criterion for absolute value. -/
abbrev RationalCauchySequence := CauSeq ℚ (abs : ℚ → ℚ)

/-- The quotient by differences tending to zero, as in Exercise 1. -/
abbrev CauchyReals := CauSeq.Completion.Cauchy (abs : ℚ → ℚ)

/-- The class of a rational Cauchy sequence. -/
def cauchyClass (a : RationalCauchySequence) : CauchyReals :=
  CauSeq.Completion.mk a

/-- Exercise 1(a): the chapter's equivalence is precisely the epsilon condition. -/
theorem cauchy_equiv_iff {a b : RationalCauchySequence} :
    a ≈ b ↔ ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |a n - b n| < ε :=
  Iff.rfl

theorem cauchy_equiv_iff_tendsto {a b : RationalCauchySequence} :
    a ≈ b ↔ Tendsto (fun n => a n - b n) atTop (𝓝 (0 : ℚ)) := by
  rw [cauchy_equiv_iff, Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hδε⟩ := exists_rat_btwn hε
    obtain ⟨N, hN⟩ := h δ (by exact_mod_cast hδ)
    refine ⟨N, fun n hn => ?_⟩
    rw [Rat.dist_eq, Rat.cast_zero, sub_zero]
    have hbound : (↑(|a n - b n|) : ℝ) < (δ : ℝ) := Rat.cast_lt.mpr (hN n hn)
    simpa only [Rat.cast_abs] using hbound.trans hδε
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε : ℝ) (by exact_mod_cast hε)
    refine ⟨N, fun n hn => ?_⟩
    have hbound := hN n hn
    rw [Rat.dist_eq, Rat.cast_zero, sub_zero] at hbound
    exact_mod_cast hbound

theorem cauchy_equivalence :
    Equivalence (fun a b : RationalCauchySequence => a ≈ b) :=
  (inferInstance : Setoid RationalCauchySequence).iseqv

/-- Exercise 1(b): two equivalence classes are disjoint or identical. -/
theorem cauchy_equivalence_class_disjoint_or_equal (a b : RationalCauchySequence) :
    Disjoint {s : RationalCauchySequence | s ≈ a} {s | s ≈ b} ∨
      {s : RationalCauchySequence | s ≈ a} = {s | s ≈ b} := by
  by_cases hab : a ≈ b
  · right
    ext s
    exact ⟨fun hs => Setoid.trans hs hab, fun hs => Setoid.trans hs (Setoid.symm hab)⟩
  · left
    rw [Set.disjoint_left]
    exact fun _ hs ht => hab (Setoid.trans (Setoid.symm hs) ht)

theorem cauchyClass_eq_iff (a b : RationalCauchySequence) :
    cauchyClass a = cauchyClass b ↔ a ≈ b :=
  CauSeq.Completion.mk_eq

/-- Exercise 1(c): the Cauchy sequence operations are defined pointwise. -/
theorem cauchy_pointwise (a b : RationalCauchySequence) (n : ℕ) :
    (a + b) n = a n + b n ∧ (a * b) n = a n * b n :=
  ⟨rfl, rfl⟩

theorem cauchy_operations_respect_equivalence {a a' b b' : RationalCauchySequence}
    (ha : a ≈ a') (hb : b ≈ b') : a + b ≈ a' + b' ∧ a * b ≈ a' * b' :=
  ⟨CauSeq.add_equiv_add ha hb, CauSeq.mul_equiv_mul ha hb⟩

theorem cauchyClass_operations (a b : RationalCauchySequence) :
    cauchyClass (a + b) = cauchyClass a + cauchyClass b ∧
      cauchyClass (a * b) = cauchyClass a * cauchyClass b :=
  ⟨rfl, rfl⟩

/-- Exercise 1(d): the quotient carries the field operations induced by the sequences. -/
noncomputable def cauchyRealsField : Field CauchyReals := inferInstance

theorem cauchyClass_inverse (a : RationalCauchySequence)
    (ha : cauchyClass a ≠ 0) :
    ∃ b : RationalCauchySequence, (∀ n, b n = (a n)⁻¹) ∧
      cauchyClass b = (cauchyClass a)⁻¹ ∧ cauchyClass a * cauchyClass b = 1 := by
  have h : ¬ CauSeq.LimZero a := fun hz => ha (CauSeq.Completion.mk_eq_zero.mpr hz)
  refine ⟨CauSeq.inv a h, CauSeq.inv_apply h, ?_, ?_⟩
  · exact (CauSeq.Completion.inv_mk h).symm
  · change cauchyClass a * CauSeq.Completion.mk (CauSeq.inv a h) = 1
    rw [(CauSeq.Completion.inv_mk h).symm]
    exact mul_inv_cancel₀ ha

/-- Mathlib's real numbers present the same quotient with a single-field wrapper. -/
def cauchyRealsToReal : CauchyReals ≃+* ℝ := Real.ringEquivCauchy.symm

/-- Exercise 1(e): positivity means that the representative is eventually bounded
below by a positive rational. -/
def cauchyRealsPositive (x : CauchyReals) : Prop := 0 < cauchyRealsToReal x

theorem cauchyClass_positive_iff (a : RationalCauchySequence) :
    cauchyRealsPositive (cauchyClass a) ↔
      ∃ ε : ℚ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N, ε ≤ a n :=
  Real.mk_pos

theorem cauchyReals_positive_trichotomy (x : CauchyReals) :
    (x = 0 ∨ cauchyRealsPositive x ∨ cauchyRealsPositive (-x)) ∧
      (x = 0 → ¬ cauchyRealsPositive x ∧ ¬ cauchyRealsPositive (-x)) ∧
      (cauchyRealsPositive x → ¬ cauchyRealsPositive (-x)) := by
  simp only [cauchyRealsPositive, map_neg, neg_pos]
  refine ⟨?_, ?_, fun hx hn => (lt_asymm hx hn)⟩
  · rcases lt_trichotomy (cauchyRealsToReal x) 0 with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl (cauchyRealsToReal.injective (h.trans (map_zero _).symm))
    · exact Or.inr (Or.inl h)
  · intro h
    simp [h]

theorem cauchyReals_positive_closed {x y : CauchyReals}
    (hx : cauchyRealsPositive x) (hy : cauchyRealsPositive y) :
    cauchyRealsPositive (x + y) ∧ cauchyRealsPositive (x * y) := by
  unfold cauchyRealsPositive at *
  rw [map_add, map_mul]
  exact ⟨add_pos hx hy, mul_pos hx hy⟩

/-- Exercise 1(f): a Cauchy sequence of quotient elements converges to a quotient
element. The metric is transported along the canonical identification with `ℝ`. -/
theorem cauchyReals_cauchy_converges (u : ℕ → CauchyReals)
    (hu : CauchySeq (fun n => cauchyRealsToReal (u n))) :
    ∃ x : CauchyReals, Tendsto (fun n => cauchyRealsToReal (u n)) atTop
      (𝓝 (cauchyRealsToReal x)) := by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hu
  exact ⟨cauchyRealsToReal.symm x, by simpa using hx⟩

end Spivak.Calculus.Chapter29

end

section

open Filter
open scoped Topology

namespace Spivak.Calculus.Chapter29

/-- Exercise 2: digits start at index zero, corresponding to the first place after the point. -/
structure DecimalExpansion where
  whole : ℤ
  digit : ℕ → Fin 10
  not_eventually_nine : ∀ N, ∃ n ≥ N, (digit n : ℕ) < 9

/-- The strict order compares the integer parts, then the first differing digit. -/
def DecimalLT (a b : DecimalExpansion) : Prop :=
  a.whole < b.whole ∨ (a.whole = b.whole ∧
    ∃ n, a.digit n < b.digit n ∧ ∀ k < n, a.digit k = b.digit k)

/-- Retain exactly the first `n` digits after the decimal point. -/
def decimalTruncation (a : DecimalExpansion) (n : ℕ) : ℚ :=
  a.whole + ∑ k ∈ Finset.range n, (a.digit k : ℕ) * (1 / 10 : ℚ) ^ (k + 1)

/-- The positive weight of the digit at index `n`. -/
private noncomputable def decimalWeight (n : ℕ) : ℝ := (1 / 10 : ℝ) ^ (n + 1)

private theorem decimalWeight_pos (n : ℕ) : 0 < decimalWeight n := by
  unfold decimalWeight
  positivity

private theorem summable_decimalWeight : Summable decimalWeight := by
  unfold decimalWeight
  simp only [pow_succ, mul_comm]
  exact
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 10)
      (by norm_num : (1 / 10 : ℝ) < 1)).mul_left (1 / 10 : ℝ)

private theorem decimalDigit_le_nine (a : DecimalExpansion) (n : ℕ) :
    ((a.digit n : ℕ) : ℝ) ≤ 9 := by
  exact_mod_cast Nat.le_of_lt_succ (a.digit n).isLt

private theorem summable_decimalDigits (a : DecimalExpansion) (start : ℕ) :
    Summable (fun k => ((a.digit (k + start) : ℕ) : ℝ) * decimalWeight (k + start)) := by
  apply ((summable_nat_add_iff start).2 (summable_decimalWeight.mul_left 9)).of_nonneg_of_le
  · intro k
    exact mul_nonneg (Nat.cast_nonneg _) (decimalWeight_pos _).le
  · intro k
    exact mul_le_mul_of_nonneg_right (decimalDigit_le_nine a _) (decimalWeight_pos _).le

/-- Evaluation of the canonical digit stream by its absolutely convergent series. -/
noncomputable def decimalValue (a : DecimalExpansion) : ℝ :=
  a.whole + ∑' n, ((a.digit n : ℕ) : ℝ) * decimalWeight n

private theorem decimalValue_eq_truncation_add_tail (a : DecimalExpansion) (n : ℕ) :
    decimalValue a =
      (decimalTruncation a n : ℝ) +
        ∑' k, ((a.digit (k + n) : ℕ) : ℝ) * decimalWeight (k + n) := by
  have hs := summable_decimalDigits a 0
  simp only [Nat.add_zero] at hs
  rw [decimalValue, ← hs.sum_add_tsum_nat_add n]
  push_cast [decimalTruncation]
  simp only [decimalWeight]
  ring

private theorem decimalMaximalTail (n : ℕ) :
    (∑' k, (9 : ℝ) * decimalWeight (k + n)) = (1 / 10 : ℝ) ^ n := by
  have he : (fun k => (9 : ℝ) * decimalWeight (k + n)) =
      fun k => (9 * (1 / 10 : ℝ) ^ n * (1 / 10)) * (1 / 10 : ℝ) ^ k := by
    funext k
    rw [decimalWeight, pow_succ, pow_add]
    ring
  rw [he, tsum_mul_left, tsum_geometric_of_lt_one] <;> norm_num
  ring

/-- A canonical decimal lies in the half-open interval determined by each truncation. -/
theorem decimalValue_truncation_bounds (a : DecimalExpansion) (n : ℕ) :
    (decimalTruncation a n : ℝ) ≤ decimalValue a ∧
      decimalValue a < (decimalTruncation a n : ℝ) + (1 / 10 : ℝ) ^ n := by
  rw [decimalValue_eq_truncation_add_tail a n]
  constructor
  · apply le_add_of_nonneg_right
    exact tsum_nonneg fun k => mul_nonneg (Nat.cast_nonneg _) (decimalWeight_pos _).le
  · rw [← decimalMaximalTail n, add_lt_add_iff_left]
    obtain ⟨j, hj, hlt⟩ := a.not_eventually_nine n
    let k := j - n
    have hk : k + n = j := Nat.sub_add_cancel hj
    apply Summable.tsum_lt_tsum (i := k) _ _ (summable_decimalDigits a n)
      ((summable_nat_add_iff n).2 (summable_decimalWeight.mul_left 9))
    · intro m
      exact mul_le_mul_of_nonneg_right (decimalDigit_le_nine a _) (decimalWeight_pos _).le
    · rw [hk]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hlt) (decimalWeight_pos _)

/-- Truncation at the first place at which one decimal has a smaller digit. -/
private theorem decimalTruncation_le_of_first_digit (a b : DecimalExpansion)
    (hw : a.whole = b.whole) {n : ℕ} (h : a.digit n < b.digit n)
    (hs : ∀ k < n, a.digit k = b.digit k) :
    (decimalTruncation a (n + 1) : ℝ) + (1 / 10 : ℝ) ^ (n + 1) ≤
      (decimalTruncation b (n + 1) : ℝ) := by
  have he : (∑ k ∈ Finset.range n, ((a.digit k : ℕ) : ℝ) * (1 / 10 : ℝ) ^ (k + 1)) =
      ∑ k ∈ Finset.range n, ((b.digit k : ℕ) : ℝ) * (1 / 10 : ℝ) ^ (k + 1) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hs k (Finset.mem_range.mp hk)]
  have hcast : ((a.digit n : ℕ) : ℝ) + 1 ≤ ((b.digit n : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt h
  have hmul := mul_le_mul_of_nonneg_right hcast (decimalWeight_pos n).le
  unfold decimalWeight at hmul
  push_cast [decimalTruncation, Finset.sum_range_succ, hw]
  rw [he]
  linarith [hmul]

/-- The lexicographic order agrees with strict comparison of the evaluated values. -/
theorem decimalLT_value_lt {a b : DecimalExpansion} (h : DecimalLT a b) :
    decimalValue a < decimalValue b := by
  rcases h with h | ⟨hw, n, hn, hs⟩
  · have ha := (decimalValue_truncation_bounds a 0).2
    have hb := (decimalValue_truncation_bounds b 0).1
    have hi : (a.whole : ℝ) + 1 ≤ (b.whole : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.mpr h
    simp [decimalTruncation] at ha hb
    linarith
  · exact (decimalValue_truncation_bounds a (n + 1)).2.trans_le
      ((decimalTruncation_le_of_first_digit a b hw hn hs).trans
        (decimalValue_truncation_bounds b (n + 1)).1)

theorem decimalLT_trichotomy (a b : DecimalExpansion) :
    DecimalLT a b ∨ a = b ∨ DecimalLT b a := by
  classical
  rcases lt_trichotomy a.whole b.whole with h | h | h
  · exact Or.inl (Or.inl h)
  · by_cases he : ∀ n, a.digit n = b.digit n
    · have hd : a.digit = b.digit := funext he
      rcases a with ⟨aw, ad, ap⟩
      rcases b with ⟨bw, bd, bp⟩
      cases h
      cases hd
      exact Or.inr (Or.inl rfl)
    · push_neg at he
      let n := Nat.find he
      have hne := Nat.find_spec he
      have hprev (k) (hk : k < n) : a.digit k = b.digit k := not_not.mp (Nat.find_min he hk)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (Or.inr ⟨h, n, hlt, hprev⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h.symm, n, hgt, fun k hk => (hprev k hk).symm⟩))
  · exact Or.inr (Or.inr (Or.inl h))

theorem decimalLT_iff_value_lt (a b : DecimalExpansion) :
    DecimalLT a b ↔ decimalValue a < decimalValue b := by
  refine ⟨decimalLT_value_lt, fun h => ?_⟩
  rcases decimalLT_trichotomy a b with h' | rfl | h'
  · exact h'
  · exact (lt_irrefl _ h).elim
  · exact (not_lt_of_gt (decimalLT_value_lt h') h).elim

theorem decimalValue_injective : Function.Injective decimalValue := by
  intro a b h
  rcases decimalLT_trichotomy a b with h' | h' | h'
  · exact (ne_of_lt (decimalLT_value_lt h') h).elim
  · exact h'
  · exact (ne_of_gt (decimalLT_value_lt h') h).elim

/-- The rational truncations converge to the value of the decimal. -/
theorem tendsto_decimalTruncation (a : DecimalExpansion) :
    Tendsto (fun n => (decimalTruncation a n : ℝ)) atTop (𝓝 (decimalValue a)) := by
  have h := summable_decimalDigits a 0
  simp only [Nat.add_zero] at h
  simpa [decimalTruncation, decimalValue, decimalWeight] using h.hasSum.tendsto_sum_nat.const_add
    (a.whole : ℝ)

private noncomputable def decimalScaledFloor (x : ℝ) (n : ℕ) : ℤ :=
  ⌊x * (10 : ℝ) ^ n⌋

private noncomputable def decimalDigitDiff (x : ℝ) (n : ℕ) : ℤ :=
  decimalScaledFloor x (n + 1) - 10 * decimalScaledFloor x n

private theorem decimalScaledFloor_bounds (x : ℝ) (n : ℕ) :
    (decimalScaledFloor x n : ℝ) ≤ x * (10 : ℝ) ^ n ∧
      x * (10 : ℝ) ^ n < (decimalScaledFloor x n : ℝ) + 1 :=
  ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

private theorem decimalDigitDiff_bounds (x : ℝ) (n : ℕ) :
    0 ≤ decimalDigitDiff x n ∧ decimalDigitDiff x n < 10 := by
  rw [decimalDigitDiff]
  constructor
  · apply sub_nonneg.mpr
    apply Int.le_floor.mpr
    push_cast
    rw [pow_succ]
    have h := (decimalScaledFloor_bounds x n).1
    rw [← mul_assoc]
    nlinarith
  · have hf : decimalScaledFloor x (n + 1) < 10 * (decimalScaledFloor x n + 1) := by
      apply Int.floor_lt.mpr
      push_cast
      rw [pow_succ]
      have h := (decimalScaledFloor_bounds x n).2
      rw [← mul_assoc]
      nlinarith
    omega

private noncomputable def decimalGreedyDigit (x : ℝ) (n : ℕ) : Fin 10 :=
  ⟨(decimalDigitDiff x n).toNat, by
    have h := decimalDigitDiff_bounds x n
    omega⟩

private theorem decimalGreedyDigit_spec (x : ℝ) (n : ℕ) :
    ((decimalGreedyDigit x n : ℕ) : ℤ) = decimalDigitDiff x n := by
  exact Int.toNat_of_nonneg (decimalDigitDiff_bounds x n).1

private theorem decimalGreedy_not_eventually_nine (x : ℝ) (N : ℕ) :
    ∃ n ≥ N, (decimalGreedyDigit x n : ℕ) < 9 := by
  by_contra! h
  have hNine (k : ℕ) : decimalDigitDiff x (N + k) = 9 := by
    rw [← decimalGreedyDigit_spec]
    have hi := h (N + k) (by omega)
    have hj := (decimalGreedyDigit x (N + k)).isLt
    omega
  have hRec (k : ℕ) : decimalScaledFloor x (N + k) + 1 =
      (decimalScaledFloor x N + 1) * (10 : ℤ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hz := hNine k
      unfold decimalDigitDiff at hz
      rw [← Nat.add_assoc, pow_succ, ← mul_assoc, ← ih]
      omega
  let δ := (decimalScaledFloor x N : ℝ) + 1 - x * (10 : ℝ) ^ N
  have hd : 0 < δ := sub_pos.mpr (decimalScaledFloor_bounds x N).2
  have hbound (k : ℕ) : δ ≤ (1 / 10 : ℝ) ^ k := by
    have hr : (decimalScaledFloor x (N + k) : ℝ) + 1 =
        ((decimalScaledFloor x N : ℝ) + 1) * (10 : ℝ) ^ k := by
      exact_mod_cast hRec k
    have hlow := (decimalScaledFloor_bounds x (N + k)).1
    rw [pow_add] at hlow
    have hp : (1 / 10 : ℝ) ^ k * (10 : ℝ) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (10 : ℝ) ^ k)
    rw [hp]
    dsimp [δ]
    rw [sub_mul]
    linarith
  have hzero : Tendsto (fun k : ℕ => (1 / 10 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact hd.not_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds hzero hbound)

/-- Greedy decimal expansion, taking the integer part by floor even for negative inputs. -/
noncomputable def decimalExpansionOfReal (x : ℝ) : DecimalExpansion :=
  ⟨decimalScaledFloor x 0, decimalGreedyDigit x, decimalGreedy_not_eventually_nine x⟩

private theorem decimalGreedy_truncation (x : ℝ) (n : ℕ) :
    (decimalTruncation (decimalExpansionOfReal x) n : ℝ) =
      (decimalScaledFloor x n : ℝ) * (1 / 10 : ℝ) ^ n := by
  induction n with
  | zero => simp [decimalTruncation, decimalExpansionOfReal]
  | succ n ih =>
    have hr : ((decimalGreedyDigit x n : ℕ) : ℝ) =
        (decimalScaledFloor x (n + 1) : ℝ) - 10 * (decimalScaledFloor x n : ℝ) := by
      exact_mod_cast decimalGreedyDigit_spec x n
    have hu : (decimalTruncation (decimalExpansionOfReal x) (n + 1) : ℝ) =
        (decimalTruncation (decimalExpansionOfReal x) n : ℝ) +
          ((decimalGreedyDigit x n : ℕ) : ℝ) * (1 / 10 : ℝ) ^ (n + 1) := by
      simp [decimalTruncation, Finset.sum_range_succ, decimalExpansionOfReal, add_assoc]
    rw [hu, ih, hr, pow_succ]
    ring

theorem decimalValue_expansionOfReal (x : ℝ) : decimalValue (decimalExpansionOfReal x) = x := by
  have hl := tendsto_decimalTruncation (decimalExpansionOfReal x)
  have hp (n : ℕ) : (1 / 10 : ℝ) ^ n * (10 : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  have hb (n : ℕ) :
      (decimalTruncation (decimalExpansionOfReal x) n : ℝ) ≤ x ∧
      x ≤ (decimalTruncation (decimalExpansionOfReal x) n : ℝ) + (1 / 10 : ℝ) ^ n := by
    rw [decimalGreedy_truncation]
    have h₁ := mul_le_mul_of_nonneg_right (decimalScaledFloor_bounds x n).1
      (show 0 ≤ (1 / 10 : ℝ) ^ n by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (decimalScaledFloor_bounds x n).2.le
      (show 0 ≤ (1 / 10 : ℝ) ^ n by positivity)
    rw [mul_assoc, mul_comm ((10 : ℝ) ^ n), hp, mul_one] at h₁ h₂
    rw [add_mul, one_mul] at h₂
    exact ⟨h₁, h₂⟩
  have hzero : Tendsto (fun n : ℕ => (1 / 10 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hu : Tendsto (fun n => (decimalTruncation (decimalExpansionOfReal x) n : ℝ) +
      (1 / 10 : ℝ) ^ n) atTop (𝓝 (decimalValue (decimalExpansionOfReal x))) := by
    simpa only [add_zero] using hl.add hzero
  exact le_antisymm (le_of_tendsto_of_tendsto' hl tendsto_const_nhds (fun n => (hb n).1))
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hu (fun n => (hb n).2))

/-- Exercise 2(a): every nonempty family with a lexicographic upper bound has a least one. -/
theorem decimal_lex_hasLeastUpperBound (S : Set DecimalExpansion) (hne : S.Nonempty)
    (hb : ∃ u, ∀ a ∈ S, ¬ DecimalLT u a) :
    ∃ u, (∀ a ∈ S, ¬ DecimalLT u a) ∧
      (∀ v, (∀ a ∈ S, ¬ DecimalLT v a) → ¬ DecimalLT v u) := by
  let T := decimalValue '' S
  have hn : T.Nonempty := hne.image decimalValue
  have hBd : BddAbove T := by
    obtain ⟨u, hu⟩ := hb
    exact ⟨decimalValue u, by
      rintro y ⟨a, ha, rfl⟩
      simpa only [decimalLT_iff_value_lt, not_lt] using hu a ha⟩
  let u := decimalExpansionOfReal (sSup T)
  have he : decimalValue u = sSup T := decimalValue_expansionOfReal _
  refine ⟨u, ?_, ?_⟩
  · intro a ha
    rw [decimalLT_iff_value_lt, he, not_lt]
    exact le_csSup hBd ⟨a, ha, rfl⟩
  · intro v hv
    rw [decimalLT_iff_value_lt, he, not_lt]
    apply csSup_le hn
    rintro y ⟨a, ha, rfl⟩
    simpa only [decimalLT_iff_value_lt, not_lt] using hv a ha

/-- Replace the tail with zeros to obtain a finite digit expansion. -/
def decimalFiniteExpansion (a : DecimalExpansion) (n : ℕ) : DecimalExpansion where
  whole := a.whole
  digit k := if k < n then a.digit k else 0
  not_eventually_nine N := ⟨max n N, le_max_right _ _, by
    simp [not_lt_of_ge (le_max_left n N)]⟩

theorem decimalValue_finiteExpansion (a : DecimalExpansion) (n : ℕ) :
    decimalValue (decimalFiniteExpansion a n) = (decimalTruncation a n : ℝ) := by
  rw [decimalValue_eq_truncation_add_tail _ n]
  have htail (k : ℕ) :
      (↑↑((decimalFiniteExpansion a n).digit (k + n)) : ℝ) * decimalWeight (k + n) = 0 := by
    simp [decimalFiniteExpansion, show ¬ k + n < n by omega]
  simp only [htail, tsum_zero, add_zero]
  congr 1
  unfold decimalTruncation decimalFiniteExpansion
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  simp [Finset.mem_range.mp hk]

/-- The chapter's sum uses the supremum of the sums of corresponding truncations. -/
noncomputable def decimalSupAdd (a b : DecimalExpansion) : DecimalExpansion :=
  decimalExpansionOfReal (sSup (Set.range fun n =>
    ((decimalTruncation a n + decimalTruncation b n : ℚ) : ℝ)))

theorem decimalValue_supAdd (a b : DecimalExpansion) :
    decimalValue (decimalSupAdd a b) = decimalValue a + decimalValue b := by
  rw [decimalSupAdd, decimalValue_expansionOfReal]
  refine IsLUB.csSup_eq ?_ (Set.range_nonempty _)
  constructor
  · rintro z ⟨n, rfl⟩
    push_cast
    exact add_le_add (decimalValue_truncation_bounds a n).1
      (decimalValue_truncation_bounds b n).1
  · intro y hy
    have ht := (tendsto_decimalTruncation a).add (tendsto_decimalTruncation b)
    apply le_of_tendsto_of_tendsto' ht tendsto_const_nhds
    intro n
    have h := hy (show ((decimalTruncation a n + decimalTruncation b n : ℚ) : ℝ) ∈
      Set.range (fun n => ((decimalTruncation a n + decimalTruncation b n : ℚ) : ℝ)) from
      ⟨n, rfl⟩)
    exact_mod_cast h

theorem decimalSupAdd_is_lex_lub (a b : DecimalExpansion) :
    (∀ n, ¬ DecimalLT (decimalSupAdd a b)
      (decimalExpansionOfReal ((decimalTruncation a n + decimalTruncation b n : ℚ) : ℝ))) ∧
    (∀ u, (∀ n, ¬ DecimalLT u
      (decimalExpansionOfReal ((decimalTruncation a n + decimalTruncation b n : ℚ) : ℝ))) →
      ¬ DecimalLT u (decimalSupAdd a b)) := by
  constructor
  · intro n
    rw [decimalLT_iff_value_lt, decimalValue_expansionOfReal, decimalValue_supAdd, not_lt]
    push_cast
    exact add_le_add (decimalValue_truncation_bounds a n).1
      (decimalValue_truncation_bounds b n).1
  · intro u hu
    rw [decimalLT_iff_value_lt, decimalValue_supAdd, not_lt]
    apply le_of_tendsto_of_tendsto'
      ((tendsto_decimalTruncation a).add (tendsto_decimalTruncation b)) tendsto_const_nhds
    intro n
    have h := hu n
    rw [decimalLT_iff_value_lt, decimalValue_expansionOfReal, not_lt] at h
    push_cast at h
    exact h

/-- The products of the rational truncations converge for either sign. -/
theorem tendsto_decimalTruncation_mul (a b : DecimalExpansion) :
    Tendsto (fun n => ((decimalTruncation a n * decimalTruncation b n : ℚ) : ℝ))
      atTop (𝓝 (decimalValue a * decimalValue b)) := by
  simpa only [Rat.cast_mul] using (tendsto_decimalTruncation a).mul (tendsto_decimalTruncation b)

/-- For a signed product, a truncation product can exceed the intended limit. -/
theorem decimalTruncation_mul_can_exceed_product :
    ∃ a b : DecimalExpansion,
      decimalValue a * decimalValue b <
        ((decimalTruncation a 1 * decimalTruncation b 1 : ℚ) : ℝ) := by
  let a := decimalExpansionOfReal (-1)
  let b := decimalExpansionOfReal (1 / 20)
  refine ⟨a, b, ?_⟩
  change decimalValue (decimalExpansionOfReal (-1)) *
    decimalValue (decimalExpansionOfReal (1 / 20)) <
    ((decimalTruncation (decimalExpansionOfReal (-1)) 1 *
      decimalTruncation (decimalExpansionOfReal (1 / 20)) 1 : ℚ) : ℝ)
  rw [decimalValue_expansionOfReal, decimalValue_expansionOfReal, Rat.cast_mul,
    decimalGreedy_truncation, decimalGreedy_truncation]
  have ha : decimalScaledFloor (-1) 1 = -10 := by
    apply Int.floor_eq_iff.mpr
    norm_num
  have hb : decimalScaledFloor (1 / 20) 1 = 0 := by
    apply Int.floor_eq_iff.mpr
    norm_num
  rw [ha, hb]
  norm_num

end Spivak.Calculus.Chapter29

end

section

namespace Spivak.Calculus.Chapter29

/-- Canonical decimals give exactly one expansion for each real endpoint. -/
noncomputable def decimalRealEquiv : DecimalExpansion ≃ ℝ where
  toFun := decimalValue
  invFun := decimalExpansionOfReal
  left_inv _ := decimalValue_injective (decimalValue_expansionOfReal _)
  right_inv := decimalValue_expansionOfReal

noncomputable instance : Field DecimalExpansion := decimalRealEquiv.field

noncomputable instance : LinearOrder DecimalExpansion :=
  LinearOrder.lift' decimalRealEquiv decimalRealEquiv.injective

instance : IsStrictOrderedRing DecimalExpansion :=
  Function.Injective.isStrictOrderedRing decimalValue
    (decimalValue_expansionOfReal 0) (decimalValue_expansionOfReal 1)
    (fun a b => decimalValue_expansionOfReal (decimalValue a + decimalValue b))
    (fun a b => decimalValue_expansionOfReal (decimalValue a * decimalValue b))
    (fun {_ _} => Iff.rfl) (fun {_ _} => Iff.rfl)

theorem decimal_lt_iff_lex (a b : DecimalExpansion) : a < b ↔ DecimalLT a b :=
  (decimalLT_iff_value_lt a b).symm

theorem decimal_add_eq_supAdd (a b : DecimalExpansion) : a + b = decimalSupAdd a b :=
  decimalValue_injective ((decimalValue_expansionOfReal _).trans (decimalValue_supAdd a b).symm)

open Filter
open scoped Topology

theorem tendsto_decimalTruncation_mul_value (a b : DecimalExpansion) :
    Tendsto (fun n => ((decimalTruncation a n * decimalTruncation b n : ℚ) : ℝ))
      atTop (𝓝 (decimalValue (a * b))) := by
  have h : decimalValue (a * b) = decimalValue a * decimalValue b :=
    decimalValue_expansionOfReal _
  rw [h]
  exact tendsto_decimalTruncation_mul a b

end Spivak.Calculus.Chapter29

end
