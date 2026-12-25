/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:45:19 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Balanced tensor products and induced right exact monoidal functors -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open ModuleObjects ModuleObjects.Balanced ModuleObjects.Density TensorNerve
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped TensorProduct
variable (k K : Type*) [CommRing k] [CommRing K] [Algebra k K]
  [Module.Finite k K] [Module.Projective k K]
  {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [Linear k C] [Linear k D] [MonoidalCategory C] [MonoidalCategory D]
  [MonoidalPreadditive C] [MonoidalPreadditive D] [MonoidalLinear k C] [MonoidalLinear k D]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)]
  (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal] [PreservesFiniteColimits F]

example : Abelian (ModuleObjects k K C) := inferInstance
example : MonoidalCategory (ModuleObjects k K C) := inferInstance
example (X : ModuleObjects k K C) : PreservesFiniteColimits (tensorLeft X) := inferInstance
example (X : ModuleObjects k K C) : PreservesFiniteColimits (tensorRight X) := inferInstance
example : (ModuleObjects.lift k K F).Monoidal := inferInstance
example : PreservesFiniteColimits (ModuleObjects.lift k K F) := inferInstance
example : (freeComparison k K F).hom.IsMonoidal := inferInstance

#print axioms ModuleObjects.Balanced.q
#print axioms ModuleObjects.Balanced.balance
#print axioms ModuleObjects.Balanced.q_desc
#print axioms ModuleObjects.Balanced.map_q_epi
#print axioms ModuleObjects.Balanced.q_descMap
#print axioms ModuleObjects.Balanced.tensor
#print axioms ModuleObjects.Balanced.q_action
#print axioms ModuleObjects.Balanced.q_map
#print axioms ModuleObjects.Balanced.hom_ext
#print axioms ModuleObjects.Balanced.l_epi
#print axioms ModuleObjects.Balanced.r_epi
#print axioms ModuleObjects.Balanced.l_desc
#print axioms ModuleObjects.Balanced.r_desc
#print axioms ModuleObjects.Balanced.associativity
#print axioms ModuleObjects.Balanced.l_assoc
#print axioms ModuleObjects.DualFamily.mapIso
#print axioms ModuleObjects.DualFamily.ι_mapIso
#print axioms ModuleObjects.Balanced.freeLeft
#print axioms ModuleObjects.Balanced.freeRight
#print axioms ModuleObjects.Balanced.unit
#print axioms ModuleObjects.Balanced.leftUnit
#print axioms ModuleObjects.Balanced.rightUnit
#print axioms ModuleObjects.Balanced.assoc_natural
#print axioms ModuleObjects.Balanced.ll_epi
#print axioms ModuleObjects.Balanced.pentagon_law
#print axioms ModuleObjects.Balanced.triangle_law
#print axioms ModuleObjects.Balanced.monoidal
#print axioms ModuleObjects.Balanced.q_associator
#print axioms ModuleObjects.Balanced.q_smul
#print axioms ModuleObjects.Balanced.preadditive
#print axioms ModuleObjects.Balanced.linear
#print axioms ModuleObjects.Balanced.forgetLax
#print axioms ModuleObjects.Balanced.extension
#print axioms ModuleObjects.Balanced.adj
#print axioms ModuleObjects.Balanced.free_ext
#print axioms ModuleObjects.Balanced.delta_iso
#print axioms ModuleObjects.Balanced.extensionMonoidal
#print axioms ModuleObjects.Balanced.extension_μ
#print axioms ModuleObjects.Balanced.monoidalAdj
#print axioms ModuleObjects.Balanced.freeIso
#print axioms ModuleObjects.Balanced.freeComparison
#print axioms ModuleObjects.Balanced.comparison
#print axioms ModuleObjects.Balanced.liftTensor
#print axioms ModuleObjects.Balanced.q_liftTensor
#print axioms ModuleObjects.Balanced.lift_left
#print axioms ModuleObjects.Balanced.lift_right
#print axioms ModuleObjects.Balanced.lift_assoc
#print axioms ModuleObjects.Balanced.liftMonoidal
#print axioms ModuleObjects.Balanced.lift_μ
#print axioms ModuleObjects.Balanced.lift_ε
#print axioms ModuleObjects.Balanced.freeIso_tensor
#print axioms ModuleObjects.Balanced.comparisonMonoidal
#print axioms ModuleObjects.createsColimits
#print axioms ModuleObjects.preservesFiniteColimits
#print axioms ModuleObjects.createsLimits
#print axioms ModuleObjects.preservesFiniteLimits
#print axioms ModuleObjects.abelian
#print axioms ModuleObjects.liftRightExact
#print axioms ModuleObjects.liftLeftExact
#print axioms ModuleObjects.quotient_preserves
#print axioms ModuleObjects.Balanced.left_preserves
#print axioms ModuleObjects.Balanced.right_preserves
#print axioms ModuleObjects.Balanced.preservesLeft
#print axioms ModuleObjects.Balanced.preservesRight
#print axioms ModuleObjects.Balanced.tensorLeft_rightExact
#print axioms ModuleObjects.Balanced.tensorRight_rightExact
