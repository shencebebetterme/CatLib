/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:39:10 +08:00
-/
import CatLib.TwoCategory.Modules.Relative.EndUniqueness
import CatLib.FusionCategory.Morita.RelativeEndExact

open CatLib CategoryTheory MonoidalCategory
open CatLib.FiniteBimoduleCategory

attribute [local instance] DualModuleCategory.abelian RelativeCenter.imageLeftDual
  RelativeCenter.imageRightDual finiteEnd endLeftAction endRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
noncomputable section
universe v

variable {k : Type*} [Field k] [IsAlgClosed k] {C D E : Type v}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M : FiniteBimoduleCategory.{v,v} k C D} {N : FiniteBimoduleCategory.{v,v} k D E}
    {P : FiniteBimoduleCategory.{v,v} k C E}
    (T : BimoduleTensorProduct.{v,v} k C D E M.carrier N.carrier P.carrier)
    (hd : IsIndecomposableMultitensorCategory D)

example : (endTensorProduct T hd).tensor.obj.toFunctor.Monoidal := inferInstance

example : BalancedBifunctor.TensorCompatible M.centerRight N.centerLeft
    (endTensorProduct T hd).tensor.obj := endTensorProduct_compatible T hd

example : NatTrans.IsMonoidal
    (outerComparison T).hom := inferInstance

#print axioms endTensorProduct_monoidal
#print axioms endTensorProduct_compatible
#print axioms endTensorProduct_unique
#print axioms endTensorProduct_target_exact
#check endTensorProduct_unique
