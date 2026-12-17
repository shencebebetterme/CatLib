/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:26:36 +08:00
-/
module

import CatLib.TensorCategory.Tannaka.SuperTensor

open CategoryTheory CatLib CatLib.MatrixCoefficient CatLib.Tannaka

universe u

example {k : Type u} [Field k] [NeZero (2 : k)] {C : Type*} [Category* C]
    [Abelian C] [MonoidalCategory C] [Linear k C] [BraidedCategory C]
    [RightRigidCategory C] [EssentiallySmall.{u} C]
    {F : C ⥤ ModuleCat.{u} k} [F.Monoidal] {z : TensorAut F}
    (h : IsSuperFiberFunctor F z) :
    letI := h.finite
    letI := h.linear
    letI := h.preservesFiniteLimits
    letI := F.additive_of_preserves_binary_products
    letI := MatrixCoefficient.hasCoend F
    (superComparison h).IsEquivalence :=
  h.reconstruct_affine

#print axioms ParityCharacter.comul_parity
#print axioms ParityCharacter.superMul_assoc
#print axioms ParityCharacter.comul_superMul
#print axioms ParityCharacter.superAntipode_left
#print axioms ParityCharacter.superAntipode_right
#print axioms ParityCharacter.parityPoint
#print axioms AffineSupergroup.ParityPoint.action_even
#print axioms AffineSupergroup.ParityPoint.map_even
#print axioms AffineSupergroup.ParityPoint.withParity_equivalence
#print axioms ParityCharacter.combine_eq
#print axioms tensorCharacter
#print axioms parityCharacter
#print axioms entry_degree
#print axioms superEntry_exchange
#print axioms superEntry_comm
#print axioms parityCharacter_supercommutative
#print axioms supergroup
#print axioms comparison_parity
#print axioms coact_super_tensor
#print axioms superComparison_isEquivalence
#print axioms IsSuperFiberFunctor.reconstruct_affine
