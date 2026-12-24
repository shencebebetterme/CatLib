/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:01:51 +08:00
-/
module

public import CatLib.TensorCategory.Center.Schauenburg.Linear
public import CatLib.FusionCategory.Center.Colimits
public import CatLib.FusionCategory.Center.Rigid

/-! # Schauenburg’s theorem for rigid bases with coequalizers

Rigidity on the base and its center gives all the tensor preservation
needed to compare the relative products. The module categories themselves
need not be rigid. This includes finite tensor and fusion categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.Schauenburg
open CategoryTheory MonoidalCategory Limits
open scoped CentralMonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] FusionCenter.centerRigid

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] [HasCoequalizers C]
    (A : Center C) [MonObj A] [IsCommMonObj A]

/-- A version for rigid categories requiring only coequalizers in the base. -/
def rigidEquivalence :
    BraidedEquivalence (Center (RightModules (carrier A))) (LocalModules A) :=
  centralEquivalence A

attribute [local instance] CentralMonObj.monoidalPreadditive CentralMonObj.monoidalLinear

/-- The linear statement, in particular DMNO, Theorem 3.20, with no
restriction on the characteristic or on the central algebra beyond
commutativity. -/
def rigidLinearEquivalence (k : Type*) [CommSemiring k] [Preadditive C]
    [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] :
    LinearBraidedEquivalence k (Center (RightModules (carrier A))) (LocalModules A) :=
  linearEquivalence k A

end CatLib.Schauenburg
