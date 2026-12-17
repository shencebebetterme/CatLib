/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:10:50 +08:00
-/
import CatLib.FusionCategory.SuperWitt.Decomposition
import CatLib.FusionCategory.SuperWitt.Reverse

/-! Client checks for the Koszul symmetry, relative products and relative centers. -/

open CategoryTheory MonoidalCategory CatLib CatLib.SuperWitt
universe u
variable (k : Type u) [Field k] [CharZero k]

example : (β_ (SVec.oddLine k) (SVec.oddLine k)).hom = -𝟙 _ :=
  SVec.oddLine_crossing k

example : IsSlightlyDegenerate k (SVec k) := ⟨(sVec k).base⟩

variable [IsAlgClosed k] (X Z : Model k)

example : classOf X + classOf X.reverse = 0 :=
  X.centerProduct.add.trans (center_zero X.toOver)

example [Fintype (SimpleClass Z.C)] (a : Subcategory X Z) :
    classOf a.complement = classOf Z - classOf X := by
  rw [← a.add, add_comm, add_sub_cancel_right]

example : fusionGlobalFPDim (C := SVec k) k = 2 := SVec.globalFPDim k

#print axioms SVec.oddLine_crossing
#print axioms FiniteGroupRepresentations.globalFPDim
#print axioms SVec.globalFPDim
#print axioms Over.center_fpDim
#print axioms Subcategory.product
#print axioms Product.exteriorBraided
#print axioms Product.fpDim
#print axioms Product.intersection_eq_center
#print axioms Product.generate
#print axioms Model.centerProduct
#print axioms reverse_class
#print axioms sVec_zero
#print axioms existsUnique_descend
