/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:27:43 +08:00
-/
import CatLib.FusionCategory.SuperWitt.MinimalExtension

/-! The ordinary-to-super homomorphism on products, equivalences and centers. -/

noncomputable section
open CategoryTheory CatLib CatLib.SuperWitt
attribute [local instance] DeligneTensorProduct.fusionProductCategory
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (X Y Z : Witt.Model k)

example : baseChange k (Witt.classOf X) = classOf X.tensorSVec := baseChange_classOf X

example (p : Witt.Product X Y Z) :
    classOf X.tensorSVec + classOf Y.tensorSVec = classOf Z.tensorSVec := by
  rw [← baseChange_classOf, ← baseChange_classOf, ← baseChange_classOf, ← map_add, p.add]

example (e : LinearBraidedEquivalence k X.C Y.C) :
    LinearBraidedEquivalence k X.tensorSVec.C Y.tensorSVec.C := baseChangeCongr (X := X) (Y := Y) e

example (A : Type (u+1)) [Category.{u} A] [FusionCategory k A] :
    LinearBraidedEquivalence k (Witt.center k A).tensorSVec.C (scalarOver k A).center.C :=
  baseChangeCenterEquivalence k A

example (B : Model k) (j : LinearBraidedEmbedding k B.C X.C)
    (h : 2 * fusionGlobalFPDim (C := B.C) k = fusionGlobalFPDim (C := X.C) k) :
    baseChange k (Witt.classOf X) = classOf B :=
  baseChange_of_minimalExtension j ((isMinimalExtension_iff (B := B) (U := X) j).mpr h)

#print axioms Witt.Model.tensorSVec
#print axioms Witt.Model.tensorSVec_fpDim
#print axioms exists_baseChange_product
#print axioms baseChange_decomposition
#print axioms baseChange_add
#print axioms baseChangeCenterEquivalence
#print axioms baseChange_center
#print axioms baseChange
#print axioms baseChange_classOf
#print axioms isMinimalExtension_iff
#print axioms extension_decomposition
#print axioms baseChange_of_minimalExtension
#print axioms baseChange_eq_complement
#print axioms baseChange_eq_zero_of_fpDim_four
