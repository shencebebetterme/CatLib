/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:48:48 +08:00
-/
import CatLib.TensorCategory.DeligneFusion

open CatLib CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

universe v l
variable {k : Type l} [Field k]
    {C D : Type*} [Category.{v} C] [Category.{v} D]
    [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    {P : Type (max (v+1) l)} [Category.{v} P] [Abelian P] [Linear k P]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C D P)
    [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalCategory D] [MonoidalPreadditive D]

variable [LocallyFinite k P] [IsAlgClosed k]

example [RingCategory k C] [RingCategory k D] :
    letI := T.productMonoidal
    letI := T.productMonoidalPreadditive
    RingCategory k P ∧ Nonempty T.tensor.obj.Monoidal :=
  ⟨T.productRing (split_of_isAlgClosed C k), ⟨T.productExteriorMonoidal⟩⟩

variable [RigidCategory C] [RigidCategory D]

example [IsTensorCategory k C] [IsTensorCategory k D] :
    letI := T.productMonoidal
    letI := T.productMonoidalPreadditive
    letI := T.productRigid (split_of_isAlgClosed C k)
    IsTensorCategory k P :=
  T.productTensor (split_of_isAlgClosed C k)

example [IsFusionCategory k C] [IsFusionCategory k D] :
    letI := T.productMonoidal
    letI := T.productMonoidalPreadditive
    letI := T.productRigid (split_of_isAlgClosed C k)
    IsFusionCategory k P :=
  T.productFusion (split_of_isAlgClosed C k)

#print axioms DeligneTensorProduct.liftPair
#print axioms DeligneTensorProduct.liftPair_bilinear
#print axioms DeligneTensorProduct.liftPairIso
#print axioms DeligneTensorProduct.multiplicationIso
#print axioms DeligneTensorProduct.productLeftUnitor
#print axioms DeligneTensorProduct.productRightUnitor
#print axioms DeligneTensorProduct.productAssociator
#print axioms DeligneTensorProduct.productPentagon
#print axioms DeligneTensorProduct.productTriangle
#print axioms DeligneTensorProduct.productMonoidal
#print axioms DeligneTensorProduct.productExteriorMonoidal
#print axioms DeligneTensorProduct.productMultiring
#print axioms DeligneTensorProduct.productRing
#print axioms DeligneTensorProduct.exists_exterior_presentation
#print axioms MultiringCategory.leftDual_of_presentation
#print axioms MultiringCategory.rightDual_of_presentation
#print axioms DeligneTensorProduct.productRigid
#print axioms DeligneTensorProduct.productMultitensor
#print axioms DeligneTensorProduct.productTensor
#print axioms DeligneTensorProduct.productMultifusion
#print axioms DeligneTensorProduct.productFusion
