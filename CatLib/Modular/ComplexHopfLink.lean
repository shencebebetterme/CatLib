/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 16:46:26 +08:00
-/
module

public import CatLib.Modular.OrientedHopfLink
public import CatLib.Modular.RibbonModularRelation

/-! # Oriented Hopf links before imposing modularity

Over ℂ dual labels conjugate character values. Thus the cubic relations
of BK 3.1.7 already hold when the Hopf-link matrix is singular. Only the
unitarity assertion uses modularity.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Matrix
open scoped ComplexConjugate Classical

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
  [Fintype (SimpleClass C)] (r : RibbonStructure C)

local notation "L" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "B" => hopfLinkMatrix ℂ r
local notation "t" => twistScalar ℂ r
local notation "T" => diagonal (fun i : L => (t i)⁻¹)
local notation "U" => diagonal (twistScalar ℂ r)
local notation "E" => dualLabelMatrix (C := C) ℂ
local notation "g" => ribbonGaussSum r

/-- Conjugation on the complex matrix is precisely the orientation change. -/
theorem hopfLinkMatrix_eq_conj (i j : L) : B i j = conj (S i j) :=
  sMatrix_dual_left r i j

/-- Reversing both colors leaves the link unchanged. -/
theorem dualLabelMatrix_hopfLink_complex : E * B = S ∧ B * E = S := by
  constructor
  · ext i j
    have e (a : L) : i = fusionDualClass ℂ a ↔ fusionDualClass ℂ i = a := by
      constructor
      · rintro rfl
        exact fusionDualClass_involutive ℂ a
      · rintro rfl
        exact (fusionDualClass_involutive ℂ i).symm
    simp [Matrix.mul_apply, dualLabelMatrix, e, ite_mul, hopfLinkMatrix_eq_conj,
      sMatrix_dual_left]
  · ext i j
    simp [Matrix.mul_apply, dualLabelMatrix, mul_ite, hopfLinkMatrix_eq_conj,
      sMatrix_dual_right]

/-- The character calculation of the inverse-twist relation, conjugated
entry by entry. No cancellation of the S-matrix occurs here. -/
theorem hopfLink_twist_hopfLink : B * U * B = g • (T * B * T) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul,
    smul_eq_mul, hopfLinkMatrix_eq_conj]
  have e := congrArg conj (sMatrix_inverseTwist_sMatrix r i j)
  simp only [map_sum, map_mul, map_inv₀, Complex.conj_conj] at e
  simp_rw [← Complex.inv_eq_conj (ribbonTwist_norm_one r _), inv_inv] at e
  exact e

/-- Positive cubic relation for a complex ribbon fusion category,
including the case of vanishing Gauss sum. -/
theorem hopfLink_twist_cube_complex : (B * U) ^ 3 = g • B ^ 2 := by
  have tu : T * U = 1 := (ribbonTranslationGLOver ℂ r).val_inv
  have ut : U * T = 1 := (ribbonTranslationGLOver ℂ r).inv_val
  calc
    _ = B * U * (B * U * B) * U := by simp [pow_succ, mul_assoc]
    _ = _ := by
      rw [hopfLink_twist_hopfLink, mul_smul_comm, smul_mul_assoc,
        mul_assoc (B * U), mul_assoc (T * B), tu, mul_one, ← mul_assoc,
        mul_assoc B U T, ut, mul_one, pow_two]

/-- Negative cubic relation in the same possibly degenerate category.
Here the negative Gauss sum is the complex conjugate of the positive one. -/
theorem hopfLink_inverseTwist_cube_complex :
    (B * T) ^ 3 = conj g • (B ^ 2 * E) := by
  have tu : T * U = 1 := (ribbonTranslationGLOver ℂ r).val_inv
  have ut : U * T = 1 := (ribbonTranslationGLOver ℂ r).inv_val
  have e : B * T * B = conj g • (U * S * U) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul]
    have h := Equiv.sum_comp ((fusionDualClass_involutive (C := C) ℂ).toPerm _)
      (fun a : L => S i a * (t a)⁻¹ * S a j)
    refine Eq.trans ?_ (h.trans (sMatrix_inverseTwist_sMatrix r i j))
    apply Finset.sum_congr rfl
    intro a _
    change B i a * (t a)⁻¹ * B a j =
      S i (fusionDualClass ℂ a) * (t (fusionDualClass ℂ a))⁻¹ * S (fusionDualClass ℂ a) j
    rw [ribbonTwist_dual, sMatrix_dual_right, hopfLinkMatrix_eq_conj]
    rfl
  calc
    _ = B * T * (B * T * B) * T := by simp [pow_succ, mul_assoc]
    _ = _ := by
      rw [e, mul_smul_comm, smul_mul_assoc, mul_assoc (B * T), mul_assoc (U * S), ut,
        mul_one, ← mul_assoc, mul_assoc B T U, tu, mul_one, sq, mul_assoc B B,
        (dualLabelMatrix_hopfLink_complex r).2]

/-- The unnormalized oriented Hopf-link matrix has squared row norm
equal to the global dimension. -/
theorem hopfLink_adjoint_mul (hm : r.IsModular ℂ) :
    Bᴴ * B = (∑ i : L, ribbonSimpleDimensionOver ℂ r i ^ 2) • (1 : Matrix L L ℂ) := by
  have h : Bᴴ = S := by
    ext i j
    rw [conjTranspose_apply, Complex.star_def, hopfLinkMatrix_eq_conj, Complex.conj_conj,
      r.sMatrix_comm ℂ j i]
  rw [h, sMatrix_mul_hopfLink ℂ r hm]

/-- The normalization by a real square root of the global dimension
gives a unitary matrix in BK's orientation. -/
theorem normalized_hopfLink_adjoint_mul (hm : r.IsModular ℂ) {z : ℝ}
    (hz : (z : ℂ) ^ 2 = ∑ i : L, ribbonSimpleDimensionOver ℂ r i ^ 2) :
    ((z : ℂ)⁻¹ • B)ᴴ * ((z : ℂ)⁻¹ • B) = 1 := by
  have nz : (z : ℂ) ^ 2 ≠ 0 := hz.symm ▸ ribbonGlobalDimension_ne_zero_over ℂ r hm
  rw [conjTranspose_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
    smul_mul_assoc, mul_smul_comm, hopfLink_adjoint_mul r hm, smul_smul, ← sq,
    smul_smul, ← hz, inv_pow, inv_mul_cancel₀ nz, one_smul]

/-- The negative Kirby color in the complex case requires no modularity. -/
theorem negative_encircling_complex (i : L) :
    weightedEncircling ℂ r (fun j => (t j)⁻¹ * ribbonSimpleDimension r j) i.rep =
      (conj g * t i) • 𝟙 i.rep := by
  rw [weightedEncircling_simple]
  simp only [← mul_assoc, sMatrix_inverse_twist_dimension_sum r i]
  change (_ / ribbonSimpleDimension r i) • _ = _
  rw [mul_div_cancel_right₀ _ (ribbonSimpleDimension_ne_zero r i)]

/-- The positive twist matrix is unitary without a modularity assumption. -/
theorem twist_adjoint_mul : Uᴴ * U = 1 := by
  have h : Uᴴ = T := by
    ext i j
    simp only [conjTranspose_apply, Complex.star_def, diagonal_apply]
    by_cases e : i = j
    · subst i
      simp [Complex.inv_eq_conj (ribbonTwist_norm_one r j)]
    · simp [e, Ne.symm e]
  rw [h]
  exact (ribbonTranslationGLOver ℂ r).val_inv

end CatLib.FusionCenter
