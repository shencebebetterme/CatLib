/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.FusionRing.PerronFrobenius.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section
open Matrix

namespace PerronFrobenius

variable {V : Type*}

section Spectral

variable [Fintype V] [DecidableEq V]

open scoped Matrix.Norms.L2Operator

/-- A real symmetric matrix all of whose eigenvalues have absolute value at most `ρ` has `ℓ²`
operator norm at most `ρ`. -/
theorem l2_opNorm_le_of_abs_eigenvalues_le (B : Matrix V V ℝ) (hH : B.IsHermitian) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (h : ∀ i, |hH.eigenvalues i| ≤ ρ) : ‖B‖ ≤ ρ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hρ fun x => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hρ (norm_nonneg _))).mp ?_
  rw [mul_pow, ← hH.eigenvectorBasis.sum_sq_norm_inner_right,
    ← hH.eigenvectorBasis.sum_sq_norm_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hT : Bᵀ = B := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hH
  have key : inner ℝ (hH.eigenvectorBasis i) (toEuclideanCLM (n := V) (𝕜 := ℝ) B x)
      = hH.eigenvalues i * inner ℝ (hH.eigenvectorBasis i) x := by
    rw [Matrix.inner_toEuclideanCLM, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT,
      hH.mulVec_eigenvectorBasis i, smul_dotProduct, smul_eq_mul]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  rw [key, norm_mul, mul_pow, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h i) 2) (sq_nonneg _)

/-- The `ℓ²` operator norm of a real matrix is at least the absolute value of any real
eigenvalue. -/
theorem abs_le_l2_opNorm (B : Matrix V V ℝ) (x : V → ℝ) (hx : x ≠ 0) (mu : ℝ)
    (h : B *ᵥ x = mu • x) : |mu| ≤ ‖B‖ := by
  have hx0 : (WithLp.toLp 2 x : EuclideanSpace ℝ V) ≠ 0 := by
    intro h0
    apply hx
    ext i
    simpa using congrArg (fun w : EuclideanSpace ℝ V => w i) h0
  have h1 := (toEuclideanCLM (n := V) (𝕜 := ℝ) B).le_opNorm (WithLp.toLp 2 x)
  rw [Matrix.toEuclideanCLM_toLp, h, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
    Matrix.l2_opNorm_toEuclideanCLM] at h1
  exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hx0)

end Spectral


variable [Fintype V] [Nonempty V] {A : Matrix V V ℝ} {d : V → ℝ} {δ : ℝ}

/-- The eigenvalue of a strictly positive eigenvector of a matrix with entries `≥ 0` is not
negative. -/
theorem eigenvalue_nonneg_of_pos_eigenvector (hA : ∀ i j, 0 ≤ A i j) (hd : ∀ i, 0 < d i)
    (h : A *ᵥ d = δ • d) : 0 ≤ δ := by
  rw [eq_perronRoot_of_pos_eigenvector hA hd h]
  exact perronRoot_nonneg hA

/-- The eigenvalue of a strictly positive eigenvector bounds the absolute value of every real
eigenvalue. -/
theorem abs_eigenvalue_le_of_pos_eigenvector (hA : ∀ i j, 0 ≤ A i j) (hd : ∀ i, 0 < d i)
    (h : A *ᵥ d = δ • d) {μ : ℝ} {w : V → ℝ} (hw : w ≠ 0) (hμ : A *ᵥ w = μ • w) : |μ| ≤ δ := by
  rw [eq_perronRoot_of_pos_eigenvector hA hd h]
  exact abs_le_perronRoot hA hw hμ

open scoped Matrix.Norms.L2Operator in
/-- For a symmetric matrix with entries `≥ 0` the eigenvalue of a strictly positive eigenvector
is the `ℓ²` operator norm. -/
theorem l2_opNorm_eq_of_pos_eigenvector [DecidableEq V] (hA : ∀ i j, 0 ≤ A i j)
    (hs : A.IsSymm) (hd : ∀ i, 0 < d i) (h : A *ᵥ d = δ • d) : ‖A‖ = δ := by
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hs
  refine le_antisymm
    (l2_opNorm_le_of_abs_eigenvalues_le A hH
      (eigenvalue_nonneg_of_pos_eigenvector hA hd h) fun i => ?_)
    ((le_abs_self δ).trans (abs_le_l2_opNorm A d ?_ δ h))
  · exact abs_eigenvalue_le_of_pos_eigenvector hA hd h
      (fun h0 => hH.eigenvectorBasis.orthonormal.ne_zero i (by ext k; exact congrFun h0 k))
      (hH.mulVec_eigenvectorBasis i)
  · obtain ⟨i⟩ := ‹Nonempty V›
    exact fun h0 => (hd i).ne' (congrFun h0 i)

omit [Nonempty V] in
/-- For a matrix with entries `≥ 0` whose graph is connected, an eigenvector with entries `≥ 0`
that is zero at one index is zero everywhere. -/
theorem eigenvector_apply_eq_zero_of_connected (hA : ∀ i j, 0 ≤ A i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun a b => 0 < A a b) i j) {μ : ℝ} {w : V → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h : A *ᵥ w = μ • w) {i : V} (hi : w i = 0) (j : V) : w j = 0 := by
  induction hconn i j with
  | refl => exact hi
  | @tail a b _ hab ih =>
    have h1 : ∑ c, A a c * w c = 0 := by
      show (A *ᵥ w) a = 0
      rw [h, Pi.smul_apply, ih, smul_zero]
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_nonneg (hA a c) (hw c)).1 h1 b
      (Finset.mem_univ b)
    exact (mul_eq_zero.1 h2).resolve_left hab.ne'

/-- A matrix with entries `≥ 0` whose graph is connected has a strictly positive eigenvector. -/
theorem exists_pos_eigenvector_of_connected (hA : ∀ i j, 0 ≤ A i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun a b => 0 < A a b) i j) :
    ∃ (δ : ℝ) (d : V → ℝ), (∀ i, 0 < d i) ∧ A *ᵥ d = δ • d := by
  obtain ⟨x, hx, hxeq⟩ := exists_eigenvector_mem_stdSimplex hA
  refine ⟨_, x, fun i => lt_of_le_of_ne (hx.1 i) fun h0 => ?_, hxeq⟩
  obtain ⟨j, hj⟩ := exists_pos_of_mem_stdSimplex hx
  exact hj.ne' (eigenvector_apply_eq_zero_of_connected hA hconn hx.1 hxeq h0.symm j)

/-- Two strictly positive eigenvectors of a matrix with entries `≥ 0` and connected graph have
the same eigenvalue and differ by a positive factor. -/
theorem pos_eigenvector_unique_of_connected (hA : ∀ i j, 0 ≤ A i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun a b => 0 < A a b) i j) (hd : ∀ i, 0 < d i)
    (h : A *ᵥ d = δ • d) {δ' : ℝ} {d' : V → ℝ} (hd' : ∀ i, 0 < d' i) (h' : A *ᵥ d' = δ' • d') :
    δ' = δ ∧ ∃ c : ℝ, 0 < c ∧ d' = c • d := by
  have hδ : δ' = δ := (eq_perronRoot_of_pos_eigenvector hA hd' h').trans
    (eq_perronRoot_of_pos_eigenvector hA hd h).symm
  subst hδ
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_min_image Finset.univ (fun i => d' i / d i)
    Finset.univ_nonempty
  refine ⟨rfl, d' i₁ / d i₁, div_pos (hd' i₁) (hd i₁), funext fun j => sub_eq_zero.1 ?_⟩
  refine eigenvector_apply_eq_zero_of_connected hA hconn (μ := δ')
    (w := d' - (d' i₁ / d i₁) • d) (fun i => ?_) ?_ (i := i₁) ?_ j
  · have h1 := (le_div_iff₀ (hd i)).1 (hi₁ i (Finset.mem_univ i))
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, h, h', smul_sub, smul_comm]
  · simp [div_mul_cancel₀ _ (hd i₁).ne']

end PerronFrobenius
