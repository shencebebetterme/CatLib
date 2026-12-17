/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:33:39 +08:00
-/
import CatLib.TensorCategory.Reconstruction.HopfAlgebra

open CategoryTheory Limits CatLib CatLib.FiberEnd

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{w} k) [F.Monoidal]
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C] [RightRigidCategory C]

example (h : IsFiberFunctor k F) :
    (hopfOfFiberFunctor k F h).toBialgebra = ofFiberFunctor k F h := rfl

example (h : IsFiberFunctor k F) :
    letI := hopfOfFiberFunctor k F h
    HopfAlgebra.antipode k (A := End F) = antipode k F := rfl

#check mul_antipode_lTensor_comul
#check mul_antipode_rTensor_comul
#check hopfAlgebra
#check hopfOfFiberFunctor
#print axioms coevaluation_mul_antipode
#print axioms mul_antipode_evaluation
#print axioms coevaluation_comul
#print axioms comul_evaluation
#print axioms mul_antipode_lTensor_comul
#print axioms mul_antipode_rTensor_comul
#print axioms hopfAlgebra
#print axioms hopfOfFiberFunctor
