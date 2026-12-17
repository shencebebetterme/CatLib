/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:57:45 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Crossing

/-! # Interchange between the axes of a monoidal product

The two inclusions `X ↦ (𝟙,X)` and `Y ↦ (Y,𝟙)` commute using only the
unitors. Any strong monoidal functor out of the product carries this to
an interchange between its two restrictions. No braiding on any of the
three categories is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory MonoidalCategory RelativeHalfBraiding
open Functor.Monoidal Functor.LaxMonoidal
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]

local notation "R" => Prod.sectR (𝟙_ D) C
local notation "L" => Prod.sectL D (𝟙_ C)

/-- Exchange `(𝟙,X) ⊗ (Y,𝟙)` and `(Y,𝟙) ⊗ (𝟙,X)` by unitors. -/
def axes (X : C) (Y : D) :
    (R).obj X ⊗ (L).obj Y ≅ (L).obj Y ⊗ (R).obj X :=
  ((λ_ Y) ≪≫ (ρ_ Y).symm).prod ((ρ_ X) ≪≫ (λ_ X).symm)

/-- Interchange on the two axes is natural simultaneously in both variables. -/
theorem axes_natural {X X' : C} {Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    Square (axes X Y) (axes X' Y') ((R).map f) ((L).map g) := by
  apply Prod.ext <;> simp [axes, Prod.sectL, Prod.sectR]

/-- The product of two arrows on the second axis crosses the first axis
by crossing each arrow in turn. -/
theorem axes_product (X X' : C) (Y : D) :
    Square (crossProduct (axes X Y) (axes X' Y)) (axes (X ⊗ X') Y)
      (μ (R) X X') (𝟙 ((L).obj Y)) := by
  change (((λ_ (𝟙_ D)).hom ×ₘ 𝟙 (X ⊗ X')) ⊗ₘ 𝟙 ((L).obj Y)) ≫ _ =
    _ ≫ (𝟙 ((L).obj Y) ⊗ₘ ((λ_ (𝟙_ D)).hom ×ₘ 𝟙 (X ⊗ X')))
  apply Prod.ext <;> simp [axes, crossProduct, Prod.sectL, Prod.sectR]

/-- The product of two arrows on the first axis crosses the second axis
by crossing each arrow in turn. -/
theorem axes_tests (X : C) (Y Y' : D) :
    Square (crossTests (axes X Y) (axes X Y')) (axes X (Y ⊗ Y'))
      (𝟙 ((R).obj X)) (μ (L) Y Y') := by
  change (𝟙 ((R).obj X) ⊗ₘ (𝟙 (Y ⊗ Y') ×ₘ (λ_ (𝟙_ C)).hom)) ≫ _ =
    _ ≫ ((𝟙 (Y ⊗ Y') ×ₘ (λ_ (𝟙_ C)).hom) ⊗ₘ 𝟙 ((R).obj X))
  apply Prod.ext <;> simp [axes, crossTests, Prod.sectL, Prod.sectR]
  monoidal

variable (F : D × C ⥤ E) [F.Monoidal]

/-- The tensorator of `F` supplies the crossing between the two restrictions. -/
def interchange (X : C) (Y : D) :
    ((R) ⋙ F).obj X ⊗ ((L) ⋙ F).obj Y ≅ ((L) ⋙ F).obj Y ⊗ ((R) ⋙ F).obj X :=
  mapCrossing F (axes X Y)

/-- Naturality of the induced crossing in both arrows. -/
theorem interchange_natural {X X' : C} {Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    Square (interchange F X Y) (interchange F X' Y') (((R) ⋙ F).map f) (((L) ⋙ F).map g) :=
  (axes_natural f g).map F

/-- Interchange with a composite in the second variable of `F`. -/
theorem interchange_product (X X' : C) (Y : D) :
    Square (crossProduct (interchange F X Y) (interchange F X' Y))
      (interchange F (X ⊗ X') Y) (μ ((R) ⋙ F) X X') (𝟙 (((L) ⋙ F).obj Y)) := by
  have s : Square (crossProduct (interchange F X Y) (interchange F X' Y))
      (mapCrossing F (crossProduct (axes X Y) (axes X' Y)))
      (μ F ((R).obj X) ((R).obj X')) (𝟙 (F.obj ((L).obj Y))) := by
    unfold Square
    erw [tensorHom_id, id_tensorHom]
    exact mapCrossProduct F (axes X Y) (axes X' Y)
  have h := s.comp ((axes_product X X' Y).map F)
  erw [F.map_id, Category.id_comp] at h
  exact h

/-- Interchange with a composite in the first variable of `F`. -/
theorem interchange_tests (X : C) (Y Y' : D) :
    Square (crossTests (interchange F X Y) (interchange F X Y'))
      (interchange F X (Y ⊗ Y')) (𝟙 (((R) ⋙ F).obj X)) (μ ((L) ⋙ F) Y Y') := by
  have s : Square (crossTests (interchange F X Y) (interchange F X Y'))
      (mapCrossing F (crossTests (axes X Y) (axes X Y')))
      (𝟙 (F.obj ((R).obj X))) (μ F ((L).obj Y) ((L).obj Y')) := by
    unfold Square
    erw [id_tensorHom, tensorHom_id]
    exact mapCrossTests F (axes X Y) (axes X Y')
  have h := s.comp ((axes_tests X Y Y').map F)
  erw [F.map_id, Category.id_comp] at h
  exact h

end CatLib.TwoCategory.Gray
