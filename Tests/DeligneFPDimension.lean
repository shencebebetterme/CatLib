/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:07:32 +08:00
-/
import CatLib.FusionCategory.DeligneProduct

open CategoryTheory CatLib
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {C D P : Type (u+1)}
  [Category.{u} C] [Category.{u} D] [Category.{u} P]
  [FusionCategory k C] [FusionCategory k D] [FusionCategory k P]
  (T : DeligneTensorProduct.{u,u+1} k C D P) [T.tensor.obj.Monoidal]

example (X : C) (Y : D) :
    fusionFPDim k (T.tensor.obj.obj (X,Y)) = fusionFPDim k X * fusionFPDim k Y :=
  RightExactBilinearFunctor.fpDim_obj k T.tensor X Y

example : fusionGlobalFPDim (C := P) k = fusionGlobalFPDim (C := C) k * fusionGlobalFPDim (C := D) k :=
  T.globalFPDim

#print axioms CatLib.RightExactBilinearFunctor.fpDim_obj
#print axioms CatLib.DeligneTensorProduct.globalFPDim

open CatLib.DeligneTensorProduct CategoryTheory.MonoidalCategory
noncomputable section
attribute [local instance] fusionProductCategory

example (X X' : C) (Y Y' : D) :
    (ofFusion k C D).tensor.obj.obj (X,Y) ⊗ (ofFusion k C D).tensor.obj.obj (X',Y') ≅
      (ofFusion k C D).tensor.obj.obj (X ⊗ X', Y ⊗ Y') :=
  Functor.Monoidal.μIso _ _ _

example : fusionGlobalFPDim (C := FusionProduct k C D) k =
    fusionGlobalFPDim (C := C) k * fusionGlobalFPDim (C := D) k :=
  fusionProduct_globalFPDim k C D

#print axioms CatLib.DeligneTensorProduct.ofFusion
#print axioms CatLib.DeligneTensorProduct.fusionProduct_objFPDim
#print axioms CatLib.DeligneTensorProduct.fusionProduct_globalFPDim
