/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:10:09 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Delooping

/-! # Coherence of the one-object delooping

For a one-object bicategory, tensor pseudofunctors are described on the
unique hom category by strong monoidal functors of two variables. A
transformation with identity object components (an icon) is described
by its natural family of 2-cells, preserving the unit and tensorator.

We use this presentation for the associator and both unitors, with
pentagon and triangle as equalities of 2-cells. It specializes to
`tensor C` with the middle interchange from any braiding on `C`.
This is the one-object construction of Douglas–Reutter, *Fusion
2-categories and a state-sum invariant for 4-manifolds*, Construction
2.1.19, before any semisimple completion.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- A coherent associator for a strong monoidal multiplication `F`
with monoidal left and right unitors `U`. The equations `unit` and
`tensor` are the two coherence constraints of an invertible icon. -/
structure Coherent {F : C × C ⥤ C} [F.Monoidal] (U : Unital F) where
  /-- Reassociate the tensor product of three 1-cells. -/
  assoc (X Y Z : C) : F.obj (F.obj (X,Y),Z) ≅ F.obj (X,F.obj (Y,Z))
  /-- Reassociation is natural in the three 2-cells. -/
  natural {X Y Z X' Y' Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    F.map (F.map (f ×ₘ g) ×ₘ h) ≫ (assoc X' Y' Z').hom =
      (assoc X Y Z).hom ≫ F.map (f ×ₘ F.map (g ×ₘ h))
  /-- Reassociation respects the compositor at the identity 1-cell. -/
  unit : ε F ≫ F.map (ε F ×ₘ 𝟙 (𝟙_ C)) ≫ (assoc (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom =
    ε F ≫ F.map (𝟙 (𝟙_ C) ×ₘ ε F)
  /-- Reassociation respects composition of two triples of 1-cells. -/
  tensor (X Y Z X' Y' Z' : C) :
    μ F (F.obj (X,Y),Z) (F.obj (X',Y'),Z') ≫ F.map (μ F (X,Y) (X',Y') ×ₘ 𝟙 (Z ⊗ Z')) ≫
        (assoc (X ⊗ X') (Y ⊗ Y') (Z ⊗ Z')).hom =
      ((assoc X Y Z).hom ⊗ₘ (assoc X' Y' Z').hom) ≫
        μ F (X,F.obj (Y,Z)) (X',F.obj (Y',Z')) ≫ F.map (𝟙 (X ⊗ X') ×ₘ μ F (Y,Z) (Y',Z'))
  /-- The pentagonator can be taken to be the identity. -/
  pentagon (W X Y Z : C) :
    F.map ((assoc W X Y).hom ×ₘ 𝟙 Z) ≫ (assoc W (F.obj (X,Y)) Z).hom ≫
        F.map (𝟙 W ×ₘ (assoc X Y Z).hom) =
      (assoc (F.obj (W,X)) Y Z).hom ≫ (assoc W X (F.obj (Y,Z))).hom
  /-- Reassociation commutes with removing the middle unit. -/
  triangle (X Y : C) :
    (assoc X (𝟙_ C) Y).hom ≫ F.map (𝟙 X ×ₘ U.left.hom.app Y) =
      F.map (U.right.hom.app X ×ₘ 𝟙 Y)

namespace Braided
variable (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- The original associator supplies an invertible icon for the
delooped multiplication with the two unitors of `Braided.unitTensor`. -/
def coherent : Coherent (unitors C) where
  assoc X Y Z := α_ X Y Z
  natural f g h := associator_naturality f g h
  unit := by
    change (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ⊗ₘ 𝟙 (𝟙_ C)) ≫
        (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom =
      (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv)
    rw [tensorHom_id, id_tensorHom]
    monoidal
  tensor X Y Z X' Y' Z' := by
    change tensorμ (X ⊗ Y) Z (X' ⊗ Y') Z' ≫
        (tensorμ X Y X' Y' ⊗ₘ 𝟙 (Z ⊗ Z')) ≫ (α_ (X ⊗ X') (Y ⊗ Y') (Z ⊗ Z')).hom =
      ((α_ X Y Z).hom ⊗ₘ (α_ X' Y' Z').hom) ≫ tensorμ X (Y ⊗ Z) X' (Y' ⊗ Z') ≫
        (𝟙 (X ⊗ X') ⊗ₘ tensorμ Y Z Y' Z')
    rw [tensorHom_id, id_tensorHom, associator_monoidal]
  pentagon W X Y Z := by
    change ((α_ W X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫ (𝟙 W ⊗ₘ (α_ X Y Z).hom) =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom
    rw [tensorHom_id, id_tensorHom, MonoidalCategory.pentagon]
  triangle X Y := by
    change (α_ X (𝟙_ C) Y).hom ≫ (𝟙 X ⊗ₘ (λ_ Y).hom) = ((ρ_ X).hom ⊗ₘ 𝟙 Y)
    rw [tensorHom_id, id_tensorHom, MonoidalCategory.triangle]

end Braided
end CatLib.TwoCategory.Gray
