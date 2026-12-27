/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 11:11:16 +08:00
-/
module

public import CatLib.TensorCategory.TensorPower
public import CatLib.CategoryTheory.Monoidal.Duality.DualPairings

/-! # Right duals of tensor powers -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory

attribute [local instance 2000] RightRigidCategory.rightDual

/-- The canonical comparison between the chosen dual of an iterated tensor
product and the tensor power of the chosen dual, including the empty word. -/
def tensorPowerDualIso {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (X : C) (n : ℕ) : (tensorPowerObject X n)ᘁ ≅ tensorPowerObject (Xᘁ : C) n := by
  induction n with
  | zero => exact FusionCenter.unitRightDual
  | succ n ih =>
    exact rightDualTensorIso X (tensorPowerObject X n) ≪≫
      whiskerRightIso ih (Xᘁ : C) ≪≫ tensorPowerShift (Xᘁ : C) n

end CatLib
