/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:33:02 +08:00
-/
import CatLib.TwoCategory.Modules.Relative.EndOuterMonoidal

noncomputable section

open CatLib CategoryTheory MonoidalCategory
open CatLib.FiniteBimoduleCategory
attribute [local instance] DualModuleCategory.abelian RelativeCenter.imageLeftDual
  RelativeCenter.imageRightDual

universe v
variable {k : Type*} [Field k] {C D E : Type v} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M : FiniteBimoduleCategory.{v,v} k C D} {N : FiniteBimoduleCategory.{v,v} k D E}
    {P : FiniteBimoduleCategory.{v,v} k C E}
    (T : BimoduleTensorProduct.{v,v} k C D E M.carrier N.carrier P.carrier)

example : (endTensor T).Monoidal := inferInstance
example : rightExactBilinear k M.endCat N.endCat P.endCat (endTensor T) := endTensor_bilinear T

example (F : M.endCat) (G : N.endCat) (m : M.carrier) (n : N.carrier) :
    Nonempty ((P.eval (T.tensor.obj.toFunctor.obj (m,n))).obj ((endTensor T).obj (F,G)) ≅
      T.tensor.obj.toFunctor.obj ((M.eval m).obj F, (N.eval n).obj G)) :=
  ⟨endTensorApp T F G m n⟩

#print axioms CatLib.FiniteBimoduleCategory.endTensorComparison
#print axioms CatLib.FiniteBimoduleCategory.endTensorMap_app
#print axioms CatLib.FiniteBimoduleCategory.endTensor_bilinear
#print axioms CatLib.FiniteBimoduleCategory.instMonoidalProdEndCatEndTensor

attribute [local instance] endLeftAction endRightAction

example : (endRexBalanced T).obj.toFunctor = endTensor T := rfl
example (F : M.endCat) (G : N.endCat) (Z : Center D) :
    Nonempty ((endTensor T).obj (F ⊗ (M.centerRight.obj Z).1,G) ≅
      (endTensor T).obj (F, (N.centerLeft.obj Z).1 ⊗ G)) :=
  ⟨(endBalanced T).balance F Z G⟩

#print axioms CatLib.FiniteBimoduleCategory.endTensor_tensor_app
#print axioms CatLib.FiniteBimoduleCategory.middleExchange_app
#print axioms CatLib.FiniteBimoduleCategory.endBalance_app
#print axioms CatLib.FiniteBimoduleCategory.endRexBalanced

example : BalancedBifunctor.TensorCompatible M.centerRight N.centerLeft (endBalanced T) :=
  endBalanced_compatible T
#print axioms CatLib.FiniteBimoduleCategory.endBalanced_compatible

example : NatTrans.IsMonoidal (outerComparison T).hom := inferInstance
example (X : Center C) (Y : Center E) :
    Nonempty ((endTensor T).obj ((M.centerLeft.obj X).1, (N.centerRight.obj Y).1) ≅
      (P.centerPair.obj (X,Y)).1) := ⟨outerIso T X Y⟩

#print axioms CatLib.FiniteBimoduleCategory.outerComparison
#print axioms CatLib.FiniteBimoduleCategory.outerComparison_monoidal
#print axioms CatLib.FiniteBimoduleCategory.outerComparison_crossing
