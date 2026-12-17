/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.FinalQuartic
public import CatLib.Classification.RankFour.SphericalDescent
public import CatLib.FusionCategory.Dimension.CasimirSpectrum
public import CatLib.FusionCategory.Sphericalization.DimensionField
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # The signed dimension field of the last ordinary census candidate -/

@[expose] public section
noncomputable section

namespace Papers.Rank4

open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization Polynomial IntermediateField
open scoped Matrix IntermediateField

private theorem casimir_root {t : FusionTable 4} (laws : t.Laws 0 id) (p : Parameters)
    (table : ∀ i j k, p.tensor i j k = (t i j k : ℤ)) :
    aeval (t.globalFPDim : ℂ) (p.casimir.charpoly.map (algebraMap ℤ ℚ)) = 0 := by
  obtain ⟨d,hd⟩ := laws.exists_dimensionCharacter
  let M := p.casimir.map (Int.castRingHom ℝ)
  have matrix : M = t.realCasimir := by
    ext i j
    simp only [M, Matrix.map_apply, Int.coe_castRingHom, Parameters.casimir,
      FusionTable.realCasimir, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, table, Int.cast_sum, Int.cast_mul, Int.cast_natCast, FusionTable.characterMatrix]
  have nz : d ≠ 0 := fun h => (hd.positive 0).ne' (congrFun h 0)
  have ev : Module.End.HasEigenvector M.mulVecLin t.globalFPDim d :=
    ⟨Module.End.mem_eigenspace_iff.mpr (matrix ▸ laws.realCasimir_mulVec hd),nz⟩
  have root := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp
    (Module.End.hasEigenvalue_of_hasEigenvector ev)
  rw [Matrix.charpoly_mulVecLin] at root
  change (p.casimir.map (Int.castRingHom ℝ)).charpoly.eval t.globalFPDim = 0 at root
  rw [p.casimir.charpoly_map] at root
  have realRoot : aeval t.globalFPDim (p.casimir.charpoly.map (algebraMap ℤ ℚ)) = 0 := by
    have cast : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := Subsingleton.elim _ _
    simpa [aeval_def,eval₂_eq_eval_map,Polynomial.map_map,cast] using root
  let inc := IsScalarTower.toAlgHom ℚ ℝ ℂ
  change aeval (inc t.globalFPDim) _ = 0
  rw [aeval_algHom_apply,realRoot,map_zero]

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- For the sole ordinary survivor, the four positive lift dimensions generate
the quartic field of the FP dimension, as required in Theorem 12.3. -/
theorem finalOrdinary_signedDimensionField (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (survives : Parameters.read (ordinaryTensor e) = finalOrdinary) :
    signedDimensionField sd = ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯ ∧
      Module.finrank ℚ (signedDimensionField sd) = 4 := by
  let t := categoryTable ℂ e
  have fixed (i) : fusionDualClass ℂ (e i) = e i := by
    let := simple_rightDual ℂ (e i).rep
    exact ((SimpleClass.of_rep _).symm.trans (SimpleClass.of_eq_iff.mpr (sd (e i)))).symm
  have laws : t.Laws 0 id := by
    simpa [← hu,fixed,Function.id_def,t] using categoryTable_laws ℂ e
  have ht (i j k : Fin 4) : finalOrdinary.tensor i j k = (t i j k : ℤ) := by
    rw [← survives,read_ordinaryTensor sd e hu]
    rfl
  have root := casimir_root laws finalOrdinary ht
  dsimp only [t] at root
  rw [categoryTable_globalFPDim] at root
  have mon := finalOrdinary.casimir.charpoly_monic.map (algebraMap ℤ ℚ)
  have integral : IsIntegral ℚ (fusionGlobalFPDim (C := C) ℂ : ℂ) := ⟨_,mon,root⟩
  have dim : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯ = 4 := by
    rw [adjoin.finrank integral,← minpoly.eq_of_irreducible_of_monic finalOrdinary_irreducible root mon,
      natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)), Matrix.charpoly_natDegree_eq_dim]
    rfl
  have eq := signedDimensionField_eq_perron sd (dim.trans ((Fintype.card_fin 4).symm.trans (Fintype.card_congr e)))
  exact ⟨eq,eq ▸ dim⟩

end Papers.Rank4
