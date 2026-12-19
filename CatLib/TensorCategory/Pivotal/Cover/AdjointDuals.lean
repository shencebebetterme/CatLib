/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:17:38 +08:00
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import CatLib.TensorCategory.Pivotal.Cover.Lift
public import CatLib.TensorCategory.ExactSequence.RightAdjoint

/-! # Duality of the adjoints on pivotal covers -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Frobenius.PivotalTransport
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] [RigidCategory C] [RigidCategory D]
  {U : C ⥤ D} [U.Monoidal] {L R : D ⥤ C} (a : L ⊣ U) (b : U ⊣ R)
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- The two choices of dual coincide on the cover. Thus the right
adjoint built from the left one can be used without changing duals. -/
def dualLift (Y : PivotalPair D) :
    dual (induce a (dual Y)) ≅ coinduce b Y :=
  (Adjunction.rightAdjointUniq (TensorFunctor.rightFromLeft (liftLeft a).2).2
    (liftRight b).2).app Y

/-- Shimizu (4.4), the first isomorphism. -/
def induceDual (Y : PivotalPair D) : induce a (dual Y) ≅ dual (coinduce b Y) :=
  bidual _ ≪≫ (dualIso (dualLift a b Y)).symm

/-- Shimizu (4.4), the second isomorphism. -/
def coinduceDual (Y : PivotalPair D) : coinduce b (dual Y) ≅ dual (induce a Y) :=
  (dualLift a b (dual Y)).symm ≪≫ dualIso ((liftLeft a).1.mapIso (bidual Y))

def unitDual (E : Type*) [Category* E] [MonoidalCategory E] [RightRigidCategory E] :
    𝟙_ (PivotalPair E) ≅ dual (𝟙_ (PivotalPair E)) :=
  rightDualIso exactPairingUnit (pairing _)

def adjointUnitDual : dual (induce a (𝟙_ (PivotalPair D))) ≅ coinduce b (𝟙_ (PivotalPair D)) :=
  (coinduceDual a b (𝟙_ (PivotalPair D))).symm ≪≫
    (liftRight b).1.mapIso (unitDual D).symm

/-- The dual of the underlying free pivotal object is the underlying
coinduced pivotal object. -/
def imageUnitDual :
    dual (image U (induce a (𝟙_ (PivotalPair D)))) ≅
      image U (coinduce b (𝟙_ (PivotalPair D))) :=
  dualComparison (map U) _ ≪≫ (map U).mapIso (adjointUnitDual a b)

end CatLib.FusionCenter.PivotalPair
