/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.LinearAlgebra.PerronFrobenius
public import CatLib.FusionRing.Dimension.FPDimAnti
public import CatLib.FusionRing.Dimension.RegularElements

/-! # The regular vector and Frobenius–Perron character of a transitive based algebra -/

@[expose] public section
noncomputable section
open scoped Classical TensorProduct
open Finset Matrix
namespace CatLib.PositiveBasis
variable {ι A : Type*} [Ring A] [Fintype ι] (B : PositiveBasis ι A)

private abbrev realBasis := B.basis.baseChange ℝ
private abbrev regularSum := ∑ i, B.realBasis i

omit [Fintype ι] in
private theorem coord_real_product (i j k : ι) :
    B.realBasis.repr (B.realBasis i * B.realBasis j) k = (B.coeff i j k : ℝ) := by
  simp [realBasis, coeff, Algebra.TensorProduct.tmul_mul_tmul]

private theorem matrix_left_regularSum_pos (h : B.IsTransitive) (i j : ι) :
    0 < Algebra.leftMulMatrix B.realBasis B.regularSum i j := by
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  change 0 < B.realBasis.coord i ((∑ k, B.realBasis k) * B.realBasis j)
  simp only [sum_mul, map_sum, Module.Basis.coord_apply, coord_real_product]
  obtain ⟨l, hl⟩ := (h j i).2
  exact sum_pos' (fun t _ => by exact_mod_cast B.mul_nonneg t j i)
    ⟨l, mem_univ _, by exact_mod_cast lt_of_le_of_ne (B.mul_nonneg l j i) (Ne.symm hl)⟩

private theorem matrix_right_regularSum_pos (h : B.IsTransitive) (i j : ι) :
    0 < (LinearMap.mulRight ℝ B.regularSum).toMatrix B.realBasis B.realBasis i j := by
  rw [LinearMap.toMatrix_apply]
  change 0 < B.realBasis.coord i (B.realBasis j * (∑ k, B.realBasis k))
  simp only [mul_sum, map_sum, Module.Basis.coord_apply, coord_real_product]
  obtain ⟨l, hl⟩ := (h j i).1
  exact sum_pos' (fun t _ => by exact_mod_cast B.mul_nonneg j t i)
    ⟨l, mem_univ _, by exact_mod_cast lt_of_le_of_ne (B.mul_nonneg j l i) (Ne.symm hl)⟩

/-- Pull the positive Perron eigenline of a matrix back into the algebra through its basis. -/
private theorem dominant_line [Nonempty ι] (F : (ℝ ⊗[ℤ] A) →ₗ[ℝ] (ℝ ⊗[ℤ] A))
    (h : ∀ i j, 0 < F.toMatrix B.realBasis B.realBasis i j) :
    ∃ (t : ℝ) (D : ℝ ⊗[ℤ] A), (∀ i, 0 < B.realBasis.repr D i) ∧ F D = t • D ∧
      ∀ Y, F Y = t • Y → ∃ c : ℝ, Y = c • D := by
  let M := F.toMatrix B.realBasis B.realBasis
  obtain ⟨t, v, _, hv, he⟩ := PositiveMatrix.exists_positive_eigenvector M h
  let D := B.realBasis.equivFun.symm v
  have coords : B.realBasis.equivFun D = v := B.realBasis.equivFun.apply_symm_apply v
  have action (x : ℝ ⊗[ℤ] A) : M *ᵥ B.realBasis.equivFun x = B.realBasis.equivFun (F x) :=
    F.toMatrix_mulVec_repr B.realBasis B.realBasis x
  refine ⟨t, D, fun i => by change 0 < B.realBasis.equivFun D i; rw [coords]; exact hv i, B.realBasis.equivFun.injective ?_, fun Y hy => ?_⟩
  · rw [← action, map_smul, coords, he]
  · have hey : M *ᵥ B.realBasis.equivFun Y = t • B.realBasis.equivFun Y := by rw [action, hy, map_smul]
    obtain ⟨c, hc⟩ := PositiveMatrix.eigenvector_proportional M h hv he hey
    refine ⟨c, B.realBasis.equivFun.injective ?_⟩
    rw [map_smul, coords]
    exact funext hc

/-- Transitivity makes the right regular sum positive. Its distinguished eigenline
is preserved by every left multiplication, defining a unital algebra character. -/
theorem exists_regular_left_character (hu : B.IsUnital) (h : B.IsTransitive) :
    ∃ (D : ℝ ⊗[ℤ] A) (χ : (ℝ ⊗[ℤ] A) →ₐ[ℝ] ℝ), (∀ i, 0 < (B.basis.baseChange ℝ).repr D i) ∧
      (∀ x, x * D = χ x • D) ∧ ∀ i, 0 < χ ((B.basis.baseChange ℝ) i) := by
  obtain ⟨u, _⟩ := hu
  let : Nonempty ι := ⟨u⟩
  obtain ⟨t, D, hd, ed, unique⟩ := B.dominant_line (LinearMap.mulRight ℝ B.regularSum)
    (B.matrix_right_regularSum_pos h)
  change D * B.regularSum = t • D at ed
  have line (a : ℝ ⊗[ℤ] A) : ∃ c : ℝ, a * D = c • D := by
    apply unique
    change (a * D) * B.regularSum = _
    rw [mul_assoc, ed, mul_smul_comm]
  choose c hc using line
  have scalar {p q : ℝ} (eq : p • D = q • D) : p = q := by
    have hh := congrArg (B.realBasis.coord u) eq
    simp only [map_smul, smul_eq_mul] at hh
    exact mul_right_cancel₀ (hd u).ne' hh
  let χ : (ℝ ⊗[ℤ] A) →ₐ[ℝ] ℝ := {
    toFun := c
    map_zero' := scalar (by rw [← hc, zero_mul, zero_smul])
    map_one' := scalar (by rw [← hc, one_mul, one_smul])
    map_add' a b := scalar (by rw [← hc, add_mul, hc a, hc b, add_smul])
    map_mul' a b := scalar (by rw [← hc, mul_assoc, hc b, mul_smul_comm, hc a, smul_smul, mul_comm])
    commutes' r := scalar (by rw [← hc, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; rfl) }
  refine ⟨D, χ, hd, hc, fun i => ?_⟩
  have row := congrFun (Algebra.leftMulMatrix_mulVec_repr B.realBasis (B.realBasis i) D) u
  rw [hc, map_smul] at row
  change (∑ j, Algebra.leftMulMatrix B.realBasis (B.realBasis i) u j * B.realBasis.repr D j) =
      c (B.realBasis i) * B.realBasis.repr D u at row
  simp only [Algebra.leftMulMatrix_eq_repr_mul, coord_real_product] at row
  obtain ⟨l, hl⟩ := (h i u).1
  have pos : 0 < ∑ j, (B.coeff i j u : ℝ) * B.realBasis.repr D j :=
    sum_pos' (fun j _ => _root_.mul_nonneg (by exact_mod_cast B.mul_nonneg i j u) (hd j).le)
      ⟨l, mem_univ _, mul_pos (by exact_mod_cast lt_of_le_of_ne (B.mul_nonneg i l u) (Ne.symm hl)) (hd l)⟩
  exact pos_of_mul_pos_left (row ▸ pos) (hd u).le


/-- For a basis vector, a positive eigenvector of left multiplication computes the
spectral radius used in the definition of its Frobenius–Perron dimension. -/
private theorem fpDim_basis_of_positive [Nonempty ι] (i : ι) (D : ℝ ⊗[ℤ] A) (r : ℝ)
    (pos : ∀ j, 0 < B.realBasis.repr D j) (eq : B.realBasis i * D = r • D) : B.fpDim (B.basis i) = r := by
  let M := Algebra.leftMulMatrix B.realBasis (B.realBasis i)
  have he : M *ᵥ B.realBasis.equivFun D = r • B.realBasis.equivFun D := by
    rw [show M *ᵥ B.realBasis.equivFun D = B.realBasis.equivFun (B.realBasis i * D) from
      Algebra.leftMulMatrix_mulVec_repr _ _ _, eq, map_smul]
  have hm a b : 0 ≤ M a b := by
    rw [show M a b = _ from Algebra.leftMulMatrix_eq_repr_mul _ _ _ _, B.coord_real_product]
    exact_mod_cast B.mul_nonneg i b a
  have mat : (Algebra.leftMulMatrix B.basis (B.basis i)).map (Int.castRingHom ℂ) = M.map Complex.ofReal := by
    ext a b
    simp only [M, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, coord_real_product, coeff]
    simp
  simpa only [fpDim, Module.Basis.constr_basis, mat] using spectralRadius_eq_of_positive_vector M hm pos he

/-- The positive common eigenline for left multiplication by the algebra also
carries the same character for right multiplication. -/
theorem exists_regular_character (hu : B.IsUnital) (h : B.IsTransitive) :
    ∃ (D : ℝ ⊗[ℤ] A) (χ : (ℝ ⊗[ℤ] A) →ₐ[ℝ] ℝ),
      (∀ i, 0 < (B.basis.baseChange ℝ).repr D i) ∧ (0 < χ D) ∧
      (∀ i, 0 < χ ((B.basis.baseChange ℝ) i)) ∧
      (∀ a, a * D = χ a • D) ∧ (∀ a, D * a = χ a • D) ∧
      (∀ i, χ ((B.basis.baseChange ℝ) i) = B.fpDim (B.basis i)) ∧
      ∀ Y, (∑ i, (B.basis.baseChange ℝ) i) * Y = χ (∑ i, (B.basis.baseChange ℝ) i) • Y →
        ∃ c : ℝ, Y = c • D := by
  obtain ⟨u, hu⟩ := hu
  let : Nonempty ι := ⟨u⟩
  obtain ⟨D, χ, pos, left, hc⟩ := B.exists_regular_left_character ⟨u, hu⟩ h
  have chi : 0 < χ D := by
    rw [← B.realBasis.sum_repr D, map_sum]
    simp only [map_smul, smul_eq_mul]
    exact sum_pos (fun i _ => mul_pos (pos i) (hc i)) univ_nonempty
  let S := B.regularSum
  let M := Algebra.leftMulMatrix B.realBasis S
  have eig : M *ᵥ B.realBasis.equivFun D = χ S • B.realBasis.equivFun D := by
    rw [show M *ᵥ B.realBasis.equivFun D = B.realBasis.equivFun (S * D) from
      Algebra.leftMulMatrix_mulVec_repr _ _ _, left, map_smul]
  have unique (Y : ℝ ⊗[ℤ] A) (hy : S * Y = χ S • Y) : ∃ c : ℝ, Y = c • D := by
    have ey : M *ᵥ B.realBasis.equivFun Y = χ S • B.realBasis.equivFun Y := by
      rw [show M *ᵥ B.realBasis.equivFun Y = B.realBasis.equivFun (S * Y) from
        Algebra.leftMulMatrix_mulVec_repr _ _ _, hy, map_smul]
    obtain ⟨c, eq⟩ := PositiveMatrix.eigenvector_proportional M (B.matrix_left_regularSum_pos h) pos eig ey
    exact ⟨c, B.realBasis.equivFun.injective (by rw [map_smul]; exact funext eq)⟩
  refine ⟨D, χ, pos, chi, hc, left, fun a => ?_, fun i => (B.fpDim_basis_of_positive i D _ pos (left _)).symm, unique⟩
  obtain ⟨c, eq⟩ := unique (D * a) (by rw [← mul_assoc, left, smul_mul_assoc])
  have sc := congrArg χ eq
  simp only [map_mul, map_smul, smul_eq_mul] at sc
  have ce : c = χ a := mul_right_cancel₀ chi.ne' (sc.symm.trans (mul_comm _ _))
  rwa [← ce]

/-- Extending an algebra character along the inclusion of the integral form agrees
with Frobenius–Perron dimension everywhere once they agree on the basis. -/
private theorem char_tmul (χ : (ℝ ⊗[ℤ] A) →ₐ[ℝ] ℝ)
    (hc : ∀ i, χ (B.realBasis i) = B.fpDim (B.basis i)) (a : A) :
    χ ((1 : ℝ) ⊗ₜ[ℤ] a) = B.fpDim a := by
  let inc : A →ₐ[ℤ] ℝ ⊗[ℤ] A := Algebra.TensorProduct.includeRight
  let f := χ.toRingHom.comp inc.toRingHom
  have eq : f.toAddMonoidHom.toIntLinearMap = B.fpDim := B.basis.ext (fun i => by
    change χ ((1 : ℝ) ⊗ₜ[ℤ] B.basis i) = _
    simpa [realBasis] using hc i)
  exact DFunLike.congr_fun eq a

/-- EGNO 3.3.6(1). The linear Frobenius–Perron dimension preserves multiplication and the unit. -/
def fpDimRingHom (hu : B.IsUnital) (h : B.IsTransitive) : A →+* ℝ where
  toFun := B.fpDim
  map_zero' := B.fpDim.map_zero
  map_add' := B.fpDim.map_add
  map_one' := by
    obtain ⟨_, χ, _, _, _, _, _, hc, _⟩ := B.exists_regular_character hu h
    rw [← B.char_tmul χ hc, ← Algebra.TensorProduct.one_def]
    exact map_one χ
  map_mul' a b := by
    obtain ⟨_, χ, _, _, _, _, _, hc, _⟩ := B.exists_regular_character hu h
    rw [← B.char_tmul χ hc, ← B.char_tmul χ hc a, ← B.char_tmul χ hc b, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Strict positivity on the distinguished basis of a transitive unital positive ring. -/
theorem fpDim_basis_pos (hu : B.IsUnital) (h : B.IsTransitive) (i : ι) : 0 < B.fpDim (B.basis i) := by
  obtain ⟨_, χ, _, _, hp, _, _, hc, _⟩ := B.exists_regular_character hu h
  exact hc i ▸ hp i

/-- EGNO 3.3.6(3). A complex character taking nonnegative real values on the basis
is the complexification of the Frobenius–Perron character. -/
theorem eq_fpDim_of_nonnegative (hu : B.IsUnital) (h : B.IsTransitive) (ψ : A →+* ℂ)
    (hp : ∀ i, ∃ t : ℝ, 0 ≤ t ∧ ψ (B.basis i) = (t : ℂ)) (a : A) : ψ a = (B.fpDim a : ℂ) := by
  obtain ⟨D, χ, pos, _, _, left, _, hc, _⟩ := B.exists_regular_character hu h
  obtain ⟨u, hu⟩ := hu
  let F : (ℝ ⊗[ℤ] A) →ₐ[ℝ] ℂ :=
    Algebra.TensorProduct.lift (Algebra.ofId ℝ ℂ) ψ.toIntAlgHom (fun _ _ => Commute.all _ _)
  have fb (z : ℝ) (b : A) : F (z ⊗ₜ[ℤ] b) = (z : ℂ) * ψ b := rfl
  choose d hd hdψ using hp
  have one : d u = 1 := by
    apply Complex.ofReal_injective
    rw [← hdψ, hu, map_one, Complex.ofReal_one]
  have fd : F D ≠ 0 := by
    have repr : F D = ((∑ i, B.realBasis.repr D i * d i : ℝ) : ℂ) := by
      conv_lhs => rw [← B.realBasis.sum_repr D, map_sum]
      simp only [map_smul, realBasis, Module.Basis.baseChange_apply, fb, Complex.ofReal_one, one_mul, hdψ,
        Complex.real_smul, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [repr, ne_eq, Complex.ofReal_eq_zero]
    exact (sum_pos' (fun i _ => _root_.mul_nonneg (pos i).le (hd i))
      ⟨u, mem_univ _, by rw [one, mul_one]; exact pos u⟩).ne'
  have eq := congrArg F (left ((1 : ℝ) ⊗ₜ[ℤ] a))
  simp only [map_mul, fb, Complex.ofReal_one, one_mul, map_smul, Complex.real_smul, B.char_tmul χ hc] at eq
  exact mul_right_cancel₀ fd eq

private theorem left_real_matrix (a : A) :
    Algebra.leftMulMatrix B.realBasis ((1 : ℝ) ⊗ₜ[ℤ] a) =
      (Algebra.leftMulMatrix B.basis a).map (Int.castRingHom ℝ) := by
  ext i j
  simp [realBasis, Algebra.leftMulMatrix_eq_repr_mul, Algebra.TensorProduct.tmul_mul_tmul]

/-- EGNO 3.3.6(4). On the positive cone, the additive dimension equals the
spectral radius of the regular matrix of the whole element. -/
theorem fpDim_eq_spectralRadius_of_nonneg (hu : B.IsUnital) (h : B.IsTransitive)
    {a : A} (ha : ∀ i, 0 ≤ B.basis.repr a i) :
    B.fpDim a = (spectralRadius ℂ ((Algebra.leftMulMatrix B.basis a).map (Int.castRingHom ℂ))).toReal := by
  obtain ⟨D, χ, pos, _, _, left, _, hc, _⟩ := B.exists_regular_character hu h
  obtain ⟨u, _⟩ := hu
  let : Nonempty ι := ⟨u⟩
  let M := (Algebra.leftMulMatrix B.basis a).map (Int.castRingHom ℝ)
  have nn (i j : ι) : 0 ≤ M i j := by
    change 0 ≤ (((Algebra.leftMulMatrix B.basis a) i j : ℤ) : ℝ)
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    norm_cast
    change 0 ≤ B.basis.coord i (a * B.basis j)
    rw [← B.basis.sum_repr a, Finset.sum_mul]
    simp only [smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
    exact sum_nonneg fun t _ => _root_.mul_nonneg (ha t) (B.mul_nonneg t j i)
  have he : M *ᵥ B.realBasis.equivFun D = B.fpDim a • B.realBasis.equivFun D := by
    rw [show M = _ from (B.left_real_matrix a).symm]
    change _ *ᵥ B.realBasis.repr D = _
    rw [Algebra.leftMulMatrix_mulVec_repr, left, B.char_tmul χ hc, map_smul]
    rfl
  have eq : M.map Complex.ofReal = (Algebra.leftMulMatrix B.basis a).map (Int.castRingHom ℂ) := by ext; simp [M]
  exact (eq ▸ spectralRadius_eq_of_positive_vector M nn pos he).symm

/-- A strictly positive real matrix has the same Perron eigenline over the complex
scalars: the real and imaginary parts are both real eigenvectors. -/
private theorem complex_proportional [Nonempty ι] (M : Matrix ι ι ℝ) (hp : ∀ i j, 0 < M i j)
    {d : ι → ℝ} {t : ℝ} (hd : ∀ i, 0 < d i) (he : M *ᵥ d = t • d)
    (z : ι → ℂ) (hz : M.map Complex.ofReal *ᵥ z = (t : ℂ) • z) :
    ∃ c : ℂ, ∀ i, z i = c * (d i : ℂ) := by
  have real : M *ᵥ (fun i => (z i).re) = t • (fun i => (z i).re) := by
    funext i
    have hh := congrArg Complex.re (congrFun hz i)
    simpa [mulVec, dotProduct, Complex.mul_re] using hh
  have imag : M *ᵥ (fun i => (z i).im) = t • (fun i => (z i).im) := by
    funext i
    have hh := congrArg Complex.im (congrFun hz i)
    simpa [mulVec, dotProduct, Complex.mul_im] using hh
  obtain ⟨a, ha⟩ := PositiveMatrix.eigenvector_proportional M hp hd he real
  obtain ⟨b, hb⟩ := PositiveMatrix.eigenvector_proportional M hp hd he imag
  exact ⟨⟨a, b⟩, fun i => Complex.ext (by simp [ha]) (by simp [hb])⟩

/-- EGNO 3.3.6(2). The two-sided regular vector has positive coordinates. The entire
complex eigenspace for left multiplication with character FPdim is its complex span. -/
theorem exists_unique_complex_regular (hu : B.IsUnital) (h : B.IsTransitive) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ B.IsRegularElement v ∧
      ∀ z : ι → ℂ, (∀ (a : A) (i : ι), ∑ j, (B.basis.repr (a * B.basis j) i : ℂ) * z j =
        (B.fpDim a : ℂ) * z i) → ∃ c : ℂ, ∀ i, z i = c * (v i : ℂ) := by
  obtain ⟨D, χ, pos, _, _, left, right, hc, _⟩ := B.exists_regular_character hu h
  obtain ⟨u, _⟩ := hu
  let : Nonempty ι := ⟨u⟩
  let v := B.realBasis.equivFun D
  have vpos (i) : 0 < v i := pos i
  have vn : v ≠ 0 := fun h => (vpos u).ne' (congrFun h u)
  have reg : B.IsRegularElement v := by
    refine ⟨vn, fun a i => ⟨?_, ?_⟩⟩
    · have eq := congrFun (Algebra.leftMulMatrix_mulVec_repr B.realBasis ((1 : ℝ) ⊗ₜ[ℤ] a) D) i
      rw [B.left_real_matrix, left, B.char_tmul χ hc, map_smul] at eq
      simpa only [v, Module.Basis.equivFun_apply, mulVec, dotProduct, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
        Int.coe_castRingHom, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] using eq
    · let F := LinearMap.mulRight ℝ ((1 : ℝ) ⊗ₜ[ℤ] a)
      have eq := congrFun (F.toMatrix_mulVec_repr B.realBasis B.realBasis D) i
      have entries j : F.toMatrix B.realBasis B.realBasis i j = (B.basis.repr (B.basis j * a) i : ℝ) := by
        rw [LinearMap.toMatrix_apply]
        change B.realBasis.repr (B.realBasis j * ((1 : ℝ) ⊗ₜ[ℤ] a)) i = _
        simp [realBasis, Algebra.TensorProduct.tmul_mul_tmul]
      change (∑ j, F.toMatrix B.realBasis B.realBasis i j * v j) = B.realBasis.repr (D * _) i at eq
      simpa only [v, Module.Basis.equivFun_apply, entries, right, B.char_tmul χ hc, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] using eq
  refine ⟨v, vpos, reg, fun z hz => ?_⟩
  let a := ∑ i, B.basis i
  let M := (Algebra.leftMulMatrix B.basis a).map (Int.castRingHom ℝ)
  have sm : ((1 : ℝ) ⊗ₜ[ℤ] a) = B.regularSum := by simp [a, regularSum, realBasis, TensorProduct.tmul_sum]
  have hp (i j) : 0 < M i j := by
    rw [show M = _ from (B.left_real_matrix a).symm, sm]
    exact B.matrix_left_regularSum_pos h i j
  have he : M *ᵥ v = B.fpDim a • v := funext fun i => by
    simpa only [M, mulVec, dotProduct, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
      Int.coe_castRingHom, Pi.smul_apply, smul_eq_mul] using (reg.2 a i).1
  apply complex_proportional M hp vpos he z
  funext i
  simpa [M, mulVec, dotProduct, Algebra.leftMulMatrix_eq_repr_mul] using hz a i
end CatLib.PositiveBasis
