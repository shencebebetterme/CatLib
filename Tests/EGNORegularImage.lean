/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:45:51 +08:00
-/
import CatLib.TensorCategory.RegularImage

/-! Regression checks for EGNO 6.1.16 and 6.2.1 in the generality of the book.
Only the objectwise tensor and unit comparisons of a quasi-tensor functor
are used. The finite tensor categories need not be semisimple. -/

noncomputable section
open CatLib CategoryTheory
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] (F : C ⥤ D) [F.Additive]

example : Nonempty (QuasiTensorStructure k F) → IsDominant F → F.PreservesProjectiveObjects := by
  rintro ⟨q⟩ h
  exact q.preservesProjectives_of_dominant k h

example :
    letI : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
    letI := Fintype.ofFinite (SimpleClass C)
    let P := SimpleProjectiveCovers.choose k C
    Nonempty (QuasiTensorStructure k F) → IsDominant F → ∀ j : SimpleClass D,
      ∑ i : SimpleClass C, (P.fpDim k i.rep * Module.finrank k (F.obj (P.obj i) ⟶ j.rep)) =
        (FiniteTensorCategory.globalFPDim k C / FiniteTensorCategory.globalFPDim k D) *
          FiniteTensorCategory.fpDim k j.rep := by
  dsimp only
  rintro ⟨q⟩ h j
  exact q.regularObjectImage k h j

#print axioms CatLib.QuasiTensorStructure.regularWeight_tensor
#print axioms CatLib.QuasiTensorStructure.exists_regularWeight_scalar
#print axioms CatLib.QuasiTensorStructure.projective_image_cover
#print axioms CatLib.QuasiTensorStructure.preservesProjectives_of_dominant
#print axioms CatLib.QuasiTensorStructure.regularWeight_eq
#print axioms CatLib.QuasiTensorStructure.regularObjectImage
