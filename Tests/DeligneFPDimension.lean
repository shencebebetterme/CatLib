import CatLib.FusionCategory.Dimension.Deligne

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
