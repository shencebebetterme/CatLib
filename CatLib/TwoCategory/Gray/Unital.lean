/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:59:31 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Interchange
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # A unital monoidal multiplication induces a braiding

The functor `F : C × C ⥤ C` has its own strong monoidal structure.
Only the two restrictions `F(𝟙,-)` and `F(-,𝟙)` must be monoidally
isomorphic to the identity. This is the one-categorical step in the
Eckmann–Hilton argument. The formula uses `F(𝟙,X)` before `F(Y,𝟙)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory MonoidalCategory RelativeHalfBraiding
open Functor.Monoidal Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
local notation "R" => Prod.sectR (𝟙_ C) C
local notation "L" => Prod.sectL C (𝟙_ C)

/-- Monoidal unit constraints for a strong monoidal functor of two variables.
The two tensor compatibility squares express preservation of composition
by the left and right unit comparisons. -/
structure Unital (F : C × C ⥤ C) [F.Monoidal] where
  /-- The left unit identifies `F(𝟙,X)` with `X`. -/
  left : (R) ⋙ F ≅ 𝟭 C
  /-- The right unit identifies `F(X,𝟙)` with `X`. -/
  right : (L) ⋙ F ≅ 𝟭 C
  /-- The left comparison respects both the unit and the tensorator. -/
  [leftMonoidal : left.hom.IsMonoidal]
  /-- The right comparison respects both the unit and the tensorator. -/
  [rightMonoidal : right.hom.IsMonoidal]

namespace Unital
attribute [instance] leftMonoidal rightMonoidal
variable {F : C × C ⥤ C} [F.Monoidal] (U : Unital F)

/-- Cross two objects by the compositor at `(𝟙,X),(Y,𝟙)` and the
inverse compositor in the other order, inserting the unit comparisons. -/
def crossing (X Y : C) : X ⊗ Y ≅ Y ⊗ X :=
  conjugate (interchange F X Y) (U.left.app X) (U.right.app Y)

/-- The two unitors identify interchange with the induced crossing. -/
theorem square (X Y : C) :
    Square (interchange F X Y) (U.crossing X Y) (U.left.hom.app X) (U.right.hom.app Y) :=
  conjugate_square _ (U.left.app X) (U.right.app Y)

/-- Both unit comparisons are natural, so the induced crossing is natural. -/
theorem natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    Square (U.crossing X Y) (U.crossing X' Y') f g := by
  have h := (Square.inv (i := U.left.app X) (j := U.right.app Y) (U.square X Y)).comp
    ((interchange_natural F f g).comp (U.square X' Y'))
  rw [U.left.hom.naturality f, U.right.hom.naturality g, Iso.app_inv, Iso.app_inv,
    Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_assoc] at h
  exact h

/-- Multiplying the first two objects agrees with two consecutive crossings. -/
theorem crossing_product (X Y Z : C) :
    U.crossing (X ⊗ Y) Z = crossProduct (U.crossing X Z) (U.crossing Y Z) := by
  have h := (interchange_product F X Y Z).comp (U.square (X ⊗ Y) Z)
  erw [NatTrans.IsMonoidal.tensor, id_μ, Category.comp_id, Category.id_comp] at h
  exact h.unique ((U.square X Z).product (U.square Y Z))

/-- Multiplying the last two objects agrees with two consecutive crossings. -/
theorem crossing_tests (X Y Z : C) :
    U.crossing X (Y ⊗ Z) = crossTests (U.crossing X Y) (U.crossing X Z) := by
  have h := (interchange_tests F X Y Z).comp (U.square X (Y ⊗ Z))
  erw [NatTrans.IsMonoidal.tensor, id_μ, Category.comp_id, Category.id_comp] at h
  exact h.unique ((U.square X Y).tests (U.square X Z))

/-- Eckmann–Hilton for a unital strong monoidal multiplication.
The braiding is on the original monoidal category `C`. -/
@[instance_reducible] def braided : BraidedCategory C where
  braiding := U.crossing
  braiding_naturality_right X _ _ g := by
    simpa only [Square, id_tensorHom, tensorHom_id] using U.natural (𝟙 X) g
  braiding_naturality_left f Y := by
    simpa only [Square, id_tensorHom, tensorHom_id] using U.natural f (𝟙 Y)
  hexagon_forward X Y Z := by
    rw [U.crossing_tests]
    simp [crossTests]
  hexagon_reverse X Y Z := by
    rw [U.crossing_product]
    simp [crossProduct]

end Unital
end CatLib.TwoCategory.Gray
