/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:45:19 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Infinitesimal automorphisms and the two deformation quotients -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open ModuleObjects ModuleObjects.Balanced ModuleObjects.Density TensorNerve
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped TensorProduct
open scoped DualNumber CatLib.ModuleObjects.Dual
open Cosimplicial
variable (k : Type*) [CommRing k]
  {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [Linear k C] [Linear k D] [MonoidalCategory C] [MonoidalCategory D]
  [MonoidalPreadditive C] [MonoidalPreadditive D] [MonoidalLinear k C] [MonoidalLinear k D]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)]
  (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal] [PreservesFiniteColimits F]

example (n : ℕ) :
    Tangent.DeformationSpace (dualGroup k F) (unitsCoordinates F k) n ≃ₗ[k]
      Tangent.H (powerAlgebra F k) (n+1) := powerLinear k F n

example (n : ℕ) (z : Tangent.Z (powerAlgebra F k) n) :
    Aut.toEnd (exponential k F n z).val =
      1 + powerEquiv k k[ε] F n (ε ⊗ₜ[k] z.val) := exponential_toEnd k F z

example : Tangent.H (powerAlgebra F k) 1 ≃
    PowerFibre k F (one_commutative F k) (m := 0) (by decide) := degreeOne k F

example : Tangent.H (powerAlgebra (𝟭 C) k) 2 ≃
    PowerFibre k (𝟭 C) (two_commutative k C) (m := 1) (by decide) := identityTwo k C

#print axioms Cosimplicial.Tangent.tensorDual
#print axioms Cosimplicial.Tangent.specialize
#print axioms Cosimplicial.Tangent.specialize_natural
#print axioms Cosimplicial.Tangent.Deformation
#print axioms Cosimplicial.Tangent.expEquiv
#print axioms Cosimplicial.Tangent.BasedAt
#print axioms Cosimplicial.Tangent.basedAt_exp
#print axioms Cosimplicial.Tangent.DeformationSpace
#print axioms Cosimplicial.Tangent.deformationLinear
#print axioms Cosimplicial.Tangent.deformation_add
#print axioms Cosimplicial.Tangent.deformation_smul
#print axioms Cosimplicial.Tangent.specializeClasses
#print axioms Cosimplicial.Tangent.specializeClasses_apply
#print axioms Cosimplicial.Tangent.orbitFibre
#print axioms Cosimplicial.Tangent.comparison_iff
#print axioms Cosimplicial.Tangent.comparisonEquiv
#print axioms ModuleObjects.Density.dualAlgebra
#print axioms ModuleObjects.Density.dualGroup
#print axioms ModuleObjects.Density.dualGroup_exp
#print axioms ModuleObjects.Density.reducePower
#print axioms ModuleObjects.Density.reducePower_exp
#print axioms ModuleObjects.Density.exponential
#print axioms ModuleObjects.Density.exponential_toEnd
#print axioms ModuleObjects.Density.powerLinear
#print axioms ModuleObjects.Density.powerLinear_exp
#print axioms ModuleObjects.Density.PowerFibre
#print axioms ModuleObjects.Density.powerOrbits
#print axioms ModuleObjects.Density.powerComparison_iff
#print axioms ModuleObjects.Density.powerFibreEquiv
#print axioms ModuleObjects.Density.degreeOne
#print axioms ModuleObjects.Density.identityTwo
