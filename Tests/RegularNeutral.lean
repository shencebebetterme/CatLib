/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:58:05 +08:00
-/
import CatLib.FusionCategory.Grading.PicardRestriction

/-! # The regular component and its corrected tensor comparison -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib
universe u
variable {k G : Type u} [Field k] [Group G]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {P : PicardMultiplication k G B} {a : P.Reassociation}
    (h : P.CompatibleReassociation a) (j : (P.homogeneousGrading a).Correction)

-- The construction works over any field and for any group.
example : ((P.homogeneousGrading a).rescaled j.val).NeutralTensor B := h.neutralTensor j

example (X Y : B) :
    P.products.obj ((h.neutralTensor j).base.obj X) ((h.neutralTensor j).base.obj Y) ≅
      (h.neutralTensor j).base.obj (X ⊗ Y) := (h.neutralTensor j).μ X Y

#print axioms TensorReassociation.Comparison.comp
#print axioms TensorReassociation.Comparison.inverse
#print axioms TensorReassociation.Comparison.pentagon
#print axioms BalancedBifunctor.OuterActions.RightCompatible.comparison
#print axioms RelativeDeligneTensorProduct.atUnit_isEquivalence
#print axioms BimoduleTensorProduct.neutralTensor
#print axioms PicardMultiplication.CompatibleReassociation.reindex
#print axioms PicardMultiplication.CompatibleReassociation.neutralTensor
