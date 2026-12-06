import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Trefethen and Bau, Part VI: Iterative Methods -/

open Module InnerProductSpace Submodule Finset
open scoped BigOperators

namespace TrefethenBau.IterativeMethods

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lectures 32–33. The first `n` powers, starting with the identity. -/
def krylov (A : End ℝ E) (b : E) (n : ℕ) : Submodule ℝ E :=
  span ℝ {v | ∃ i < n, v = (A ^ i) b}

theorem power_mem_krylov (A : End ℝ E) (b : E) {i n : ℕ} (h : i < n) :
    (A ^ i) b ∈ krylov A b n :=
  subset_span ⟨i, h, rfl⟩

theorem krylov_monotone (A : End ℝ E) (b : E) : Monotone (krylov A b) := by
  intro n m h
  exact span_mono (fun _ ⟨i, hi, hv⟩ => ⟨i, hi.trans_le h, hv⟩)

theorem krylov_map_succ (A : End ℝ E) (b : E) (n : ℕ) :
    (krylov A b n).map A ≤ krylov A b (n + 1) := by
  rw [Submodule.map_le_iff_le_comap]
  apply span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  change A ((A ^ i) b) ∈ krylov A b (n + 1)
  rw [← End.mul_apply, ← pow_succ']
  exact power_mem_krylov A b (Nat.succ_lt_succ hi)

section Projection

variable (K : Submodule ℝ E) [K.HasOrthogonalProjection]

/-- One Arnoldi residual after projecting the image onto the current subspace. -/
noncomputable def arnoldiResidual (A : End ℝ E) (q : E) : E :=
  A q - K.starProjection (A q)

theorem arnoldiResidual_orthogonal (A : End ℝ E) (q : E) :
    arnoldiResidual K A q ∈ Kᗮ :=
  sub_starProjection_mem_orthogonal (A q)

theorem arnoldiResidual_eq_zero_iff (A : End ℝ E) (q : E) :
    arnoldiResidual K A q = 0 ↔ A q ∈ K := by
  rw [arnoldiResidual, sub_eq_zero, eq_comm, starProjection_eq_self_iff]

/-- Lecture 34. A Ritz eigenpair of the compression has an orthogonal residual. -/
theorem ritz_residual_orthogonal (A : End ℝ E) {q : E} {lam : ℝ}
    (h : K.starProjection (A q) = lam • q) :
    A q - lam • q ∈ Kᗮ := by
  rw [← h]
  exact arnoldiResidual_orthogonal K A q

/-- The norm of a Ritz residual is the last coefficient times the
Arnoldi coupling, when the next Arnoldi vector has unit norm. -/
theorem ritz_residual_norm {qNext r : E} {β c : ℝ}
    (hq : ‖qNext‖ = 1) (hr : r = (β * c) • qNext) :
    ‖r‖ = |β| * |c| := by
  simp [hr, norm_smul, Real.norm_eq_abs, hq]

/-- Applying the compressed operator and returning to ambient coordinates. -/
noncomputable def compressed (A : End ℝ E) : End ℝ E :=
  K.starProjection.toLinearMap.comp A

/-- Lecture 36. A symmetric operator remains symmetric on the projected subspace. -/
theorem compressed_symmetric_on (A : End ℝ E) (hA : A.IsSymmetric)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    inner ℝ (compressed K A x) y = inner ℝ x (compressed K A y) := by
  have hl := starProjection_inner_eq_zero (K := K) (A x) y hy
  have hr := starProjection_inner_eq_zero (K := K) (A y) x hx
  rw [inner_sub_left, sub_eq_zero] at hl hr
  change inner ℝ (K.starProjection (A x)) y = inner ℝ x (K.starProjection (A y))
  calc
    _ = inner ℝ (A x) y := hl.symm
    _ = inner ℝ x (A y) := hA x y
    _ = inner ℝ x (K.starProjection (A y)) := by
      exact (real_inner_comm (A y) x).trans (hr.trans (real_inner_comm x _))

/-- Lecture 37. Compression preserves each initial Krylov power that remains in the subspace. -/
theorem compressed_pow_eq (A : End ℝ E) (b : E) (n : ℕ)
    (h : ∀ j ≤ n, (A ^ j) b ∈ K) :
    ((compressed K A) ^ n) b = (A ^ n) b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', End.mul_apply, ih (fun j hj => h j (hj.trans (Nat.le_succ n)))]
    change K.starProjection (A ((A ^ n) b)) = (A ^ (n + 1)) b
    rw [pow_succ', End.mul_apply]
    exact starProjection_eq_self_iff.mpr (by simpa only [pow_succ', End.mul_apply] using h (n + 1) le_rfl)

theorem krylov_compression_moment (A : End ℝ E) (b : E) {m n : ℕ} (hm : m < n)
    [ (krylov A b n).HasOrthogonalProjection ] :
    inner ℝ b (((compressed (krylov A b n) A) ^ m) b) = inner ℝ b ((A ^ m) b) := by
  rw [compressed_pow_eq _ _ _ _ (fun j hj => power_mem_krylov A b (hj.trans_lt hm))]

end Projection

/-- The Arnoldi factorization yields a rank-one residual for a Ritz vector. -/
theorem ritz_residual_of_arnoldi {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : End ℝ E) (Q : V →ₗ[ℝ] E) (H : End ℝ V) (f : E) (last : V →ₗ[ℝ] ℝ)
    (hArnoldi : ∀ z, A (Q z) = Q (H z) + last z • f)
    {z : V} {lam : ℝ} (hz : H z = lam • z) :
    A (Q z) - lam • Q z = last z • f := by
  rw [hArnoldi, hz, map_smul, add_sub_cancel_left]

section GMRES

/-- Lecture 35. If the residual is orthogonal to the image of the search
subspace, the candidate minimizes residual norm among its affine corrections. -/
theorem gmres_residual_minimal (A : End ℝ E) (K : Submodule ℝ E) (b x : E)
    (h : b - A x ∈ (K.map A)ᗮ) {d : E} (hd : d ∈ K) :
    ‖b - A x‖ ≤ ‖b - A (x + d)‖ := by
  have ho : inner ℝ (b - A x) (-A d) = 0 := by
    rw [inner_neg_right, (mem_orthogonal' _ _).mp h _ ⟨d, hd, rfl⟩, neg_zero]
  have he : b - A (x + d) = (b - A x) + (-A d) := by rw [map_add]; abel
  rw [he]
  have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  nlinarith [norm_nonneg (b - A x), norm_nonneg ((b - A x) + -A d)]

/-- For nested search spaces, enlarging the search space cannot increase the
optimal residual norm. -/
theorem gmres_monotone_of_minimizers (A : End ℝ E) (b : E) {K L : Submodule ℝ E}
    (hKL : K ≤ L) {xK xL : E} (hxK : xK ∈ K)
    (hL : ∀ z ∈ L, ‖b - A xL‖ ≤ ‖b - A z‖) :
    ‖b - A xL‖ ≤ ‖b - A xK‖ :=
  hL xK (hKL hxK)

theorem gmres_exists_projection (A : End ℝ E) (K : Submodule ℝ E)
    [(K.map A).HasOrthogonalProjection] (b : E) :
    ∃ x ∈ K, b - A x ∈ (K.map A)ᗮ ∧ ∀ y ∈ K, ‖b - A x‖ ≤ ‖b - A y‖ := by
  obtain ⟨x, hx, he⟩ := (K.map A).starProjection_apply_mem b
  have hr : b - A x ∈ (K.map A)ᗮ := by
    rw [he]
    exact sub_starProjection_mem_orthogonal b
  refine ⟨x, hx, hr, fun y hy => ?_⟩
  have hxy : x + (y - x) = y := by abel
  simpa only [hxy] using gmres_residual_minimal A K b x hr (K.sub_mem hy hx)

end GMRES

section ConjugateGradients

/-- Lecture 38. The quadratic energy measured with the design operator. -/
noncomputable def energySq (A : End ℝ E) (x : E) : ℝ :=
  inner ℝ (A x) x

/-- Galerkin orthogonality gives a Pythagorean identity in the energy form. -/
theorem energySq_add_of_conjugate (A : End ℝ E) (hA : A.IsSymmetric) (e d : E)
    (h : inner ℝ (A e) d = 0) :
    energySq A (e + d) = energySq A e + energySq A d := by
  have hd : inner ℝ (A d) e = 0 := by
    rw [hA d e, real_inner_comm (A e) d, h]
  simp [energySq, map_add, inner_add_left, inner_add_right, h, hd]

/-- The Galerkin candidate minimizes energy error over its affine search space. -/
theorem cg_energy_minimal (A : End ℝ E) (hA : A.IsSymmetric)
    (hpos : ∀ d, 0 ≤ energySq A d) (K : Submodule ℝ E) {b solution x : E}
    (hsol : A solution = b) (h : b - A x ∈ Kᗮ) {d : E} (hd : d ∈ K) :
    energySq A (solution - x) ≤ energySq A (solution - (x + d)) := by
  have he : inner ℝ (A (solution - x)) (-d) = 0 := by
    rw [map_sub, hsol, inner_neg_right, (mem_orthogonal' _ _).mp h _ hd, neg_zero]
  rw [show solution - (x + d) = (solution - x) + (-d) by abel,
    energySq_add_of_conjugate A hA _ _ he]
  linarith [hpos (-d)]

/-- Strict positivity makes a Galerkin candidate strictly better than any
distinct point in the affine search space. -/
theorem cg_energy_strict_of_pos (A : End ℝ E) (hA : A.IsSymmetric)
    (hpos : ∀ d ≠ 0, 0 < energySq A d) (K : Submodule ℝ E) {b solution x : E}
    (hsol : A solution = b) (h : b - A x ∈ Kᗮ) {d : E} (hd : d ∈ K) (hn : d ≠ 0) :
    energySq A (solution - x) < energySq A (solution - (x + d)) := by
  have he : inner ℝ (A (solution - x)) (-d) = 0 := by
    rw [map_sub, hsol, inner_neg_right, (mem_orthogonal' _ _).mp h _ hd, neg_zero]
  rw [show solution - (x + d) = (solution - x) + (-d) by abel,
    energySq_add_of_conjugate A hA _ _ he]
  exact lt_add_of_pos_right _ (hpos _ (neg_ne_zero.mpr hn))

end ConjugateGradients

section Biorthogonalization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lecture 39. A vector synthesized from a biorthogonal pair has the prescribed
coefficients when tested against the dual family. -/
theorem biorthogonal_coordinates (v w : ι → E)
    (h : ∀ i j, inner ℝ (w i) (v j) = if i = j then 1 else 0) (c : ι → ℝ) (i : ι) :
    inner ℝ (w i) (∑ j, c j • v j) = c i := by
  simp [inner_sum, real_inner_smul_right, h]

theorem biorthogonal_residual (v w : ι → E)
    (h : ∀ i j, inner ℝ (w i) (v j) = if i = j then 1 else 0) (x : E) (i : ι) :
    inner ℝ (w i) (x - ∑ j, inner ℝ (w j) x • v j) = 0 := by
  rw [inner_sub_right, biorthogonal_coordinates v w h, sub_self]

end Biorthogonalization

/-- Lecture 40. An injective left preconditioner preserves the solution set. -/
theorem left_preconditioning_iff (A P : End ℝ E) (hP : Function.Injective P) (x b : E) :
    (P ∘ₗ A) x = P b ↔ A x = b := by
  exact ⟨fun h => hP h, fun h => congrArg P h⟩

/-- Right preconditioning changes variables through the inverse preconditioner. -/
theorem right_preconditioning_iff (A : End ℝ E) (P : E ≃ₗ[ℝ] E) (x b : E) :
    (A ∘ₗ P.toLinearMap) (P.symm x) = b ↔ A x = b := by
  simp

/-- Symmetric preconditioning by congruence preserves symmetry and nonnegative energy. -/
theorem symmetric_preconditioning {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (A : End ℝ E) (C : F →ₗ[ℝ] E) (hA : A.IsSymmetric)
    (hpos : ∀ x, 0 ≤ energySq A x) :
    (C.adjoint ∘ₗ A ∘ₗ C).IsSymmetric ∧
      ∀ x, 0 ≤ energySq (C.adjoint ∘ₗ A ∘ₗ C) x := by
  constructor
  · intro x y
    change inner ℝ (C.adjoint (A (C x))) y = inner ℝ x (C.adjoint (A (C y)))
    rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
    exact hA (C x) (C y)
  · intro x
    change 0 ≤ inner ℝ (C.adjoint (A (C x))) x
    rw [LinearMap.adjoint_inner_left]
    exact hpos (C x)

end TrefethenBau.IterativeMethods
