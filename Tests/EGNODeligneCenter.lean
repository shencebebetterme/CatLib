/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:42:14 +08:00
-/
import CatLib.TensorCategory.Center.DeligneEquivalence

open CatLib CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

universe v l
variable {k : Type l} [Field k] [IsAlgClosed k]
    {C D P : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} P]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] [FiniteTensorCategory k P]
    {E : Type (max (v+1) l)} [Category.{v} E] [FiniteTensorCategory k E]
    (R : DeligneTensorProduct.{v,max (v+1) l} k C D E) [R.tensor.obj.Monoidal]
    (S : DeligneTensorProduct.{v,max (v+1) l} k (Center C) (Center D) P) [S.tensor.obj.Monoidal]

example : (R.centerComparison S).IsEquivalence :=
  R.centerComparison_isEquivalence S

example : (R.centerComparison S).Monoidal := inferInstance

example : (R.centerComparison S).Linear k := inferInstance

example : S.tensor.obj ⋙ R.centerComparison S ≅ R.centerExterior :=
  R.centerComparisonIso S

#print axioms DeligneTensorProduct.exteriorSimpleEquiv
#print axioms DeligneTensorProduct.exteriorProjectiveCoverIso
#print axioms RightExactBilinearFunctor.finiteFPDim_obj
#print axioms DeligneTensorProduct.finiteGlobalFPDim
#print axioms TensorSlices.exists_preimage
#print axioms DeligneTensorProduct.centerRestriction_isEquivalence
#print axioms DeligneTensorProduct.extendCenter
#print axioms DeligneTensorProduct.centerExterior_crossing
#print axioms DeligneTensorProduct.centerExterior_tensorator
#print axioms DeligneTensorProduct.centerComparison_isTensorFunctor
#print axioms DeligneTensorProduct.centerComparisonBraided
#print axioms DeligneTensorProduct.centerComparisonIso_isMonoidal
#print axioms DeligneTensorProduct.crossing_equations
#print axioms DeligneTensorProduct.exists_central_coordinates
#print axioms DeligneTensorProduct.centerExterior_mapTensor_bijective
#print axioms DeligneTensorProduct.exists_mono_to_exterior
#print axioms DeligneTensorProduct.full_of_exterior
#print axioms DeligneTensorProduct.centerComparisonFullyFaithful
#print axioms DeligneTensorProduct.centerComparison_isEquivalence
