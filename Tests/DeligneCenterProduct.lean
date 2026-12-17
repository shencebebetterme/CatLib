/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:19:29 +08:00
-/
import CatLib.FusionCategory.Deligne.CenterProduct

/-! Neither input fusion category needs a braiding. -/

noncomputable section
open CategoryTheory CatLib CatLib.DeligneTensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
  (C D : Type (u+1)) [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]

example : Witt.Product (Witt.center k C) (Witt.center k D)
    (Witt.center k (FusionProduct k C D)) := Witt.centerTensorProduct k C D

example (X : Center C) (Y : Center D) :
    Centralizes ((centerLeft k C D).obj X) ((centerRight k C D).obj Y) :=
  centerFactors_centralize k C D X Y

example (W : Center (FusionProduct k C D)) :
    (centerRight k C D).essImage W ↔ ∀ X, Centralizes ((centerLeft k C D).obj X) W :=
  (Witt.centerTensorProduct k C D).centralizer W

#print axioms AdditiveEnvelope.centerEmbedding
#print axioms LinearTensorProduct.centerExterior
#print axioms centerFactors_centralize
#print axioms FusionImage.centralizer_of_globalFPDim
#print axioms Witt.centerTensorProduct
