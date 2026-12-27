/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:03:02 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralSquare

/-! # Central structures on a prescribed marking -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal RelativeHalfBraiding
variable {B H : Type*} [Category* B] [Category* H] [MonoidalCategory B] [BraidedCategory B]
    [MonoidalCategory H]

/-- The marking lifts to a braided functor to the center, retaining
its objects, arrows and tensorator. -/
structure IsCentralMarking (J : B ⥤ H) [J.Monoidal]
    (b : ∀ T, HalfBraiding (J.obj T)) : Prop where
  natural {X Y : B} (f : X ⟶ Y) (m : H) :
    J.map f ▷ m ≫ ((b Y).β m).hom = ((b X).β m).hom ≫ m ◁ J.map f
  tensor (X Y : B) (m : H) :
    μ J X Y ▷ m ≫ ((b (X ⊗ Y)).β m).hom =
      (crossProduct ((b X).β m) ((b Y).β m)).hom ≫ m ◁ μ J X Y
  braided (X Y : B) :
    μ J X Y ≫ J.map (β_ X Y).hom = ((b X).β (J.obj Y)).hom ≫ μ J Y X

end CatLib
