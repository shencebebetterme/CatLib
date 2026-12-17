/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:52:23 +08:00
-/
import CatLib.TensorCategory.RegularImageConsequences

/-! EGNO 6.2.2, 6.2.4 and 6.2.5. -/

noncomputable section
open CatLib CategoryTheory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] (F : C ⥤ D) [F.Additive]

example :
    Nonempty (QuasiTensorStructure k F) → IsDominant F →
    1 ≤ FiniteTensorCategory.globalFPDim k C / FiniteTensorCategory.globalFPDim k D ∧
      IsIntegral ℤ (FiniteTensorCategory.globalFPDim k C / FiniteTensorCategory.globalFPDim k D) := by
  rintro ⟨q⟩ dom
  exact ⟨q.one_le_dimensionRatio k dom, q.dimensionRatio_isIntegral k dom⟩

example (G : D ⥤ C) :
    Nonempty (QuasiTensorStructure k F) → IsDominant F → Nonempty (F ⊣ G) → ∀ Y : D,
      FiniteTensorCategory.fpDim k (G.obj Y) =
        (FiniteTensorCategory.globalFPDim k C / FiniteTensorCategory.globalFPDim k D) *
          FiniteTensorCategory.fpDim k Y := by
  rintro ⟨q⟩ dom ⟨adj⟩ Y
  exact q.rightAdjointDimension k dom adj Y

example (P : SimpleProjectiveCovers C) (Q : SimpleProjectiveCovers D) :
    Nonempty (QuasiTensorStructure k F) → IsDominant F → P.IsIntegral k → Q.IsIntegral k := by
  rintro ⟨q⟩ dom h
  exact q.integral_of_dominant k dom P Q h

#print axioms CatLib.QuasiTensorStructure.dimensionRatio_eq_sum
#print axioms CatLib.QuasiTensorStructure.one_le_dimensionRatio
#print axioms CatLib.QuasiTensorStructure.dimensionRatio_isIntegral
#print axioms CatLib.QuasiTensorStructure.rightAdjointDimension
#print axioms CatLib.QuasiTensorStructure.dimensionRatio_nat
#print axioms CatLib.QuasiTensorStructure.integral_of_dominant
#print axioms CatLib.QuasiTensorStructure.map_integralRegularObject
