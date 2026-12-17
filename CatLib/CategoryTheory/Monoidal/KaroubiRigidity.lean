/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:53:42 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.Retract
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.CategoryTheory.Monoidal.KaroubiInclusion

/-! # Rigidity of the Karoubi envelope

The inclusion sends dual pairs to dual pairs. Splitting the dual
projector gives a dual to every formal summand.
-/

@[expose] public section
noncomputable section
namespace CatLib.KaroubiTensor
open CategoryTheory Idempotents MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

instance [RigidCategory C] : RigidCategory (Karoubi C) where
  rightDual X := by
    let : HasRightDual ((toKaroubi C).obj X.X) := {
      rightDual := (toKaroubi C).obj (X.Xᘁ : C)
      exact := mapExactPairing (toKaroubi C) _ _ }
    exact RetractDuality.rightDual X.retract
  leftDual X := by
    let : HasLeftDual ((toKaroubi C).obj X.X) := {
      leftDual := (toKaroubi C).obj (ᘁX.X : C)
      exact := mapExactPairing (toKaroubi C) _ _ }
    exact RetractDuality.leftDual X.retract

end CatLib.KaroubiTensor
