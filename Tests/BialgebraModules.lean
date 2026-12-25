/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:14:30 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Diagonal actions and restriction in an arbitrary linear monoidal category -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open ModuleObjects.Diagonal
variable {k G H C : Type*} [CommRing k] [Ring G] [Ring H] [Bialgebra k G] [Bialgebra k H]
  [Category* C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (f : G →ₐc[k] H)

example : (pull C f).Monoidal := inferInstance

example (X : ModuleObjects k H C) [HasFiniteColimits C]
    [PreservesFiniteColimits (tensorLeft X.obj)] :
    PreservesFiniteColimits (tensorLeft X) := inferInstance

example (n : ℕ) : Function.Injective (inclusion C f (Fin (n+1))) := inclusion_injective f

#print axioms ModuleObjects.Diagonal.external
#print axioms ModuleObjects.Diagonal.external_tmul
#print axioms ModuleObjects.Diagonal.interchange
#print axioms ModuleObjects.Diagonal.external_comm
#print axioms ModuleObjects.Diagonal.external_left
#print axioms ModuleObjects.Diagonal.external_right
#print axioms ModuleObjects.Diagonal.external_assoc
#print axioms ModuleObjects.Diagonal.tensor
#print axioms ModuleObjects.Diagonal.tensor_ρ
#print axioms ModuleObjects.Diagonal.assoc_action
#print axioms ModuleObjects.Diagonal.monoidal
#print axioms ModuleObjects.Diagonal.forgetMonoidal
#print axioms ModuleObjects.Diagonal.linear
#print axioms ModuleObjects.Diagonal.hom_tensor
#print axioms ModuleObjects.Diagonal.leftColimits
#print axioms ModuleObjects.Diagonal.rightColimits
#print axioms ModuleObjects.Diagonal.leftLimits
#print axioms ModuleObjects.Diagonal.rightLimits
#print axioms ModuleObjects.Diagonal.pull
#print axioms ModuleObjects.Diagonal.pullMonoidal
#print axioms ModuleObjects.Diagonal.pull_μ
#print axioms ModuleObjects.Diagonal.pull_ε
#print axioms ModuleObjects.Diagonal.inclusion
#print axioms ModuleObjects.Diagonal.inclusion_injective
#print axioms ModuleObjects.Diagonal.in_range
#print axioms ModuleObjects.Diagonal.inclusion_act
#print axioms ModuleObjects.Diagonal.invariant
