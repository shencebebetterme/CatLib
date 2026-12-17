/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:44:51 +08:00
-/
import CatLib.FusionCategory.Witt.Product

/-! # Concrete products and categorical representatives for arbitrary Witt classes -/

noncomputable section
open CategoryTheory CatLib CatLib.Witt CatLib.DeligneTensorProduct
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
attribute [local instance] productBraiding fusionProductCategory
variable (X Y : Model k)

example : (ofFusion k X.C Y.C).tensor.obj.Braided := inferInstance
example : Product X Y (X.tensor Y) := X.tensorProduct Y
example : classOf (X.tensor Y) = classOf X + classOf Y := tensor_class X Y
example : classOf (X.tensor X.reverse) = 0 := by simp
example (x : WittGroup k) : ∃ Y : Model k, IsCompletelyAnisotropic k Y.C ∧ classOf Y = x :=
  exists_anisotropic x

#print axioms DeligneTensorProduct.factors_centralize
#print axioms DeligneTensorProduct.leftFullyFaithful
#print axioms DeligneTensorProduct.right_essImage_iff
#print axioms DeligneTensorProduct.fusionProduct_nondegenerate
#print axioms Witt.vec_zero
#print axioms Witt.tensor_class
#print axioms Witt.classOf_surjective
#print axioms Witt.exists_anisotropic
