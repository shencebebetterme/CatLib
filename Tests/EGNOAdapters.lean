/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:29:53 +08:00
-/
import CatLib.TensorCategory.Module.GeneratorCriteria
import CatLib.TensorCategory.Module.BimoduleAbelian
import CatLib.FusionCategory.Dimension.Dominant
import CatLib.FusionCategory.Dimension.MoritaConsequences
import CatLib.FusionCategory.MugerIntersection
import CatLib.FusionCategory.Sphericalization.PositivePivot
import CatLib.Modular.CategoricalVerlinde

/-! # Direct clients of the EGNO comparison theorems -/

open CategoryTheory MonoidalCategory CatLib CatLib.FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
universe v w

section
variable {k C D : Type*} [Field k] [IsAlgClosed k] [Category.{v} C] [Category* D]
    [FusionCategory k C] [FusionCategory k D]

example (F : C ⥤ D) [F.Additive] [F.Monoidal] [F.Linear k] (h : IsDominant F) :
    fusionGlobalFPDim (C := D) k ≤ fusionGlobalFPDim (C := C) k :=
  globalFPDim_le_of_dominant k F h

example (h : AreCategoricallyMoritaEquivalent.{w,v} k C D)
    (hw : IsWeaklyIntegralFusion (C := C) k) :
    IsWeaklyIntegralFusion (C := D) k :=
  h.weaklyIntegral hw
end

section
variable {k C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category* C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)

example (h : S ⊓ S.centralizer = ClosedSimpleClasses.trivial k) (nd : IsMugerNondegenerate C) :
    IsMugerNondegenerate S.centralizer.Category :=
  (S.nondegenerate_centralizer_iff (S.nondegenerate_iff_inf_centralizer.mpr h)).mpr nd
end

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C]

example (h : IsWeaklyIntegralFusion (C := C) ℂ) :
    ∃! p : PivotalStructure C, p.IsSpherical ∧
      ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ) :=
  h.existsUnique_positivePivot

variable [BraidedCategory C] [Fintype (SimpleClass C)] (r : RibbonStructure C)

example (hm : r.IsModular ℂ) (i j m : SimpleClass C) :
    (∑ a : SimpleClass C, ribbonSimpleDimension r a ^ 2) *
        (fusionMultiplicity ℂ i.rep j.rep m.rep : ℂ) =
      ∑ a, r.sMatrix ℂ i a * r.sMatrix ℂ j a * r.sMatrix ℂ (fusionDualClass ℂ m) a /
        ribbonSimpleDimension r a :=
  categorical_verlinde r hm i j m
end

#print axioms finiteAbelian_of_exactModuleAction
#print axioms ModuleInternalHom.reconstructionOfGenerator
#print axioms tensorByBimodule.functorCategoryAbelian
#print axioms globalFPDim_le_of_dominant
#print axioms AreCategoricallyMoritaEquivalent.symm
#print axioms AreCategoricallyMoritaEquivalent.trans
#print axioms AreCategoricallyMoritaEquivalent.weaklyIntegral
#print axioms AreCategoricallyMoritaEquivalent.solvable
#print axioms AreCategoricallyMoritaEquivalent.weaklyGroupTheoretical
#print axioms ClosedSimpleClasses.nondegenerate_iff_inf_centralizer
#print axioms ClosedSimpleClasses.doubleCentralizer_of_contains_center
#print axioms ClosedSimpleClasses.nondegenerate_centralizer_iff
#print axioms squaredNorm_conjugate_positive
#print axioms intrinsicDimension_sub_one_totallyNonnegative
#print axioms squaredNorm_le_fpDim_sq
#print axioms intrinsicDimension_ratio
#print axioms IsPseudoUnitary.existsUnique_positivePivot
#print axioms IsWeaklyIntegralFusion.existsUnique_positivePivot
#print axioms hopfLinkRatio_isIntegral
#print axioms sMatrix_cyclotomic
#print axioms sMatrix_square
#print axioms normalized_sMatrix_orthogonality
#print axioms categorical_verlinde
#print axioms sMatrix_mul_fusionMatrix
#print axioms ribbonCodegree_isIntegral
#print axioms modularDimension_div_simple
