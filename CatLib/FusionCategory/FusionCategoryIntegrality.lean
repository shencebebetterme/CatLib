/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module
public import CatLib.TensorCategory.FPdimValues

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.FusionGradings
public import CatLib.FusionCategory.Grothendieck.GrothendieckEquiv
public import CatLib.FusionRing.Grading.WeakIntegralGrading

/-! # FP dimension and the square-class grading of a fusion category -/

@[expose] public section
noncomputable section

namespace CatLib

open CategoryTheory MonoidalCategory
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [ft : Fintype (SimpleClass C)]

/-- The regular representation in the basis of simples is the defining matrix
representation of the fusion algebra, including on virtual objects. -/
theorem fusionClassBasis_leftMulMatrix (x : fusionMatrixAlgebra (C := C) k) :
    Algebra.leftMulMatrix (fusionClassBasis k) x = x.val := by
  let b := fusionClassBasis (C := C) k
  have h : (Algebra.leftMulMatrix b).toLinearMap = (fusionMatrixAlgebra k).val.toLinearMap := by
    apply b.ext
    intro i
    ext r s
    change Algebra.leftMulMatrix (fusionClassBasis k) (fusionClassBasis k i) r s =
      ((fusionClassBasis k i).val) r s
    rw [Algebra.leftMulMatrix_eq_repr_mul, fusionClassBasis_mul_coeff, fusionClassBasis_val]
    rfl
  exact LinearMap.congr_fun h x

/-- In a split fusion category, the dimension on object classes is the
positive character of the integral based ring. -/
theorem fusionFPDim_eq_basedRing (X : C) :
    fusionFPDim k X = (fusionBasedRingData k).fpDim (fusionObjectClass k X) := by
  let := AdmitsFusion.ofExisting k C
  let B := fusionBasedRingData (C := C) k
  have u := (fusionBasedRingData_isFusion (C := C) k).2
  let χ := (B.fpDimRingHom u (B.isTransitive_of_unital u)).comp
    (grothendieckFusionEquiv (C := C) k).toRingHom
  have eval (Y : C) : χ (GrothendieckRing.of Y) = B.fpDim (fusionObjectClass k Y) := by
    change B.fpDim (grothendieckFusionEquiv k (GrothendieckRing.of Y)) = _
    rw [grothendieckFusionEquiv_of]
  rw [← show χ (GrothendieckRing.of X) = _ from eval X]
  apply TensorCategory.FrobeniusPerron.FPdim_eq_of_ringHom_nonneg k
  intro Y hY
  rw [← GrothendieckRing.of_iso (SimpleClass.repOfIso Y), eval, fusionObjectClass_rep]
  exact (B.fpDim_basis_pos u (B.isTransitive_of_unital u) _).le

/-- The class-ring definition can be computed as the spectral radius of
the complex fusion matrix. No choice of ordering affects the answer. -/
theorem fusionFPDim_eq_spectralRadius (X : C) :
    fusionFPDim k X = (spectralRadius ℂ ((fusionMatrix k X).map (Nat.castRingHom ℂ))).toReal := by
  let B := fusionBasedRingData (C := C) k
  have u := (fusionBasedRingData_isFusion (C := C) k).2
  rw [fusionFPDim_eq_basedRing]
  have nn (i : SimpleClass C) : 0 ≤ B.basis.repr (fusionObjectClass k X) i := by
    change 0 ≤ (fusionClassBasis k).repr (fusionObjectClass k X) i
    simp only [fusionObjectClass, map_sum, map_smul, Module.Basis.repr_self, Finset.sum_apply',
      Finsupp.smul_apply, Finsupp.single_apply, smul_ite, zsmul_one, Int.cast_id, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Int.natCast_nonneg]
  rw [B.fpDim_eq_spectralRadius_of_nonneg u (B.isTransitive_of_unital u) nn]
  change (spectralRadius ℂ ((Algebra.leftMulMatrix (fusionClassBasis k) _).map _)).toReal = _
  rw [fusionClassBasis_leftMulMatrix, fusionObjectClass_val]
  congr 2

/-- The category and its based ring have the same global FP dimension. -/
theorem fusionGlobalFPDim_eq_basedRing :
    fusionGlobalFPDim (C := C) k = (fusionBasedRingData (C := C) k).globalFPDim := by
  rw [fusionGlobalFPDim_eq_sum, PositiveBasis.globalFPDim]
  apply Finset.sum_congr rfl
  intro i _
  rw [fusionFPDim_eq_basedRing, fusionObjectClass_rep]
  rfl

omit [Fintype (SimpleClass C)] in
/-- With identity covers, the tensor matrices are the fusion matrices. -/
theorem FusionCategory.simpleCovers_fpDim (X : C) :
    (FusionCategory.simpleCovers (C := C) k).fpDim k X = fusionFPDim k X := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  rw [fusionFPDim_eq_spectralRadius]
  rfl

omit [Fintype (SimpleClass C)] in
/-- For a fusion category the general projective-cover FP dimension agrees with
the fusion-matrix dimension. With identity covers, the matrices coincide. -/
theorem finiteTensorFPDim_eq_fusionFPDim (X : C) :
    FiniteTensorCategory.fpDim k X = FusionCategory.fpDim k X := by
  change finiteTensorFPDim k X = fusionFPDim k X
  unfold finiteTensorFPDim
  rw [SimpleProjectiveCovers.fpDim_congr k _ (FusionCategory.simpleCovers (C := C) k) (Iso.refl X)]
  exact FusionCategory.simpleCovers_fpDim k X

omit [Fintype (SimpleClass C)] in
/-- Remark 6.1.8. In a fusion category the projective-weighted dimension is
the sum of the squares of the simple FP dimensions. -/
theorem finiteTensorGlobalFPDim_eq_fusionGlobalFPDim :
    FiniteTensorCategory.globalFPDim k C = FusionCategory.globalFPDim k C := by
  change finiteTensorGlobalFPDim (C := C) k = fusionGlobalFPDim (C := C) k
  unfold finiteTensorGlobalFPDim
  rw [SimpleProjectiveCovers.categoryFPDim_eq k _ (FusionCategory.simpleCovers (C := C) k)]
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  rw [fusionGlobalFPDim_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_two, ← FusionCategory.simpleCovers_fpDim]
  rfl

/-- EGNO 9.6.9. The square of a simple dimension is a positive integer.
Its rational square class is exactly its degree in a faithful group grading. -/
theorem IsWeaklyIntegralFusion.exists_squareClassGrading (hw : IsWeaklyIntegralFusion (C := C) k) :
    ∃ (H : Subgroup RationalSquareClasses) (d : FusionGrading k C H), d.IsFaithful ∧
      ∀ i : SimpleClass C, ∃ n : ℕ, ∃ hn : 0 < n,
        fusionFPDim k i.rep ^ 2 = (n : ℝ) ∧ RationalSquareClasses.ofNat n hn = (d.degree i).val := by
  let B := fusionBasedRingData (C := C) k
  obtain ⟨N, hN⟩ := hw
  obtain ⟨D⟩ := B.exists_dimension_grading (fusionBasedRingData_isFusion k).2
    ⟨N, (fusionGlobalFPDim_eq_basedRing k).symm.trans hN⟩
  refine ⟨D.group, D.grading, D.faithful, fun i => ?_⟩
  let g := D.grading.degree i
  obtain ⟨m, hm, eq⟩ := D.multiple i
  have hn := Nat.mul_pos (Nat.mul_pos hm hm) (D.positive g)
  refine ⟨m * m * D.radicand g, hn, ?_, ?_⟩
  · rw [fusionFPDim_eq_basedRing, fusionObjectClass_rep]
    change B.fpDim (B.basis i) ^ 2 = _
    rw [eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    ring
  · rw [RationalSquareClasses.ofNat_mul _ _ (Nat.mul_pos hm hm) (D.positive g),
      RationalSquareClasses.ofNat_mul _ _ hm hm, ← sq, RationalSquareClasses.sq_eq_one,
      one_mul, D.rationalClass]

omit ft in
/-- EGNO 9.6.9(i), in its square-root formulation for any simple object. -/
theorem IsWeaklyIntegralFusion.simple_fpDim_sqrt (hw : IsWeaklyIntegralFusion (C := C) k)
    (X : C) [Simple X] : ∃ n : ℕ, 0 < n ∧ fusionFPDim k X = Real.sqrt n := by
  let : Fintype (SimpleClass C) := @Fintype.ofFinite _ (FiniteAbelianCategory.finite_simples (k := k))
  obtain ⟨_, _, _, h⟩ := hw.exists_squareClassGrading k
  obtain ⟨n, hn, eq, _⟩ := h (SimpleClass.of X)
  have dim : fusionFPDim k (SimpleClass.of X).rep = fusionFPDim k X := by
    rw [fusionFPDim_eq_basedRing, fusionFPDim_eq_basedRing k X, fusionObjectClass_iso k (SimpleClass.repOfIso X)]
  rw [dim] at eq
  refine ⟨n, hn, ?_⟩
  have nn : 0 ≤ fusionFPDim k X := TensorCategory.FrobeniusPerron.FPdim_nonneg X
  rw [← eq, Real.sqrt_sq nn]

omit ft in
/-- EGNO 9.6.10. Odd integral global dimension forces integer dimensions for all objects. -/
theorem isIntegralFusion_of_odd_globalFPDim {n : ℤ} (odd : Odd n)
    (hn : fusionGlobalFPDim (C := C) k = (n : ℝ)) : IsIntegralFusion (C := C) k := by
  let : Fintype (SimpleClass C) := @Fintype.ofFinite _ (FiniteAbelianCategory.finite_simples (k := k))
  let B := fusionBasedRingData (C := C) k
  have h := B.isIntegral_of_odd_globalFPDim (fusionBasedRingData_isFusion k).2 odd
    ((fusionGlobalFPDim_eq_basedRing k).symm.trans hn)
  intro X
  rw [fusionFPDim_eq_basedRing k X]
  exact h (fusionObjectClass k X)

end CatLib
