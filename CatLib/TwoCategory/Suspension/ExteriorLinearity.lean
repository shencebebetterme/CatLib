/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:38:14 +08:00
-/
module

public import CatLib.TwoCategory.Suspension.RelativeTensor
public import CatLib.CategoryTheory.Abelian.FiniteModules.VectFunctor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Right linearity of the exterior pairing

For right module categories the lineator acts in the second variable.
On the carriers it is the associator, natural also in the first variable.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Suspension

open CategoryTheory MonoidalCategory MonoidalRightAction
open scoped MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {A B : C} [MonObj A] [MonObj B]

/-- Fix the first argument of the exterior pairing. -/
abbrev exteriorRight (B : C) [MonObj B] (X : Mod C A) : Mod C B ⥤ Mod C (A ⊗ B) :=
  Prod.sectR X (Mod C B) ⋙ exterior A B

theorem exteriorRight_map (X : Mod C A) {Y Y' : Mod C B} (f : Y ⟶ Y') :
    ((exteriorRight B X).map f).hom = X.X ◁ f.hom := by
  exact (exterior_map (𝟙 X) f).trans (id_tensorHom _ _)

/-- The module associator respects the braided product action. -/
def exteriorLineator (X : Mod C A) (Y : Mod C B) (Z : C) :
    (exteriorRight B X).obj Y ⊙ᵣ Z ≅ (exteriorRight B X).obj (Y ⊙ᵣ Z) := by
  let F := LeftActionModules.fromMod C (A ⊗ B)
  apply (LeftActionModules.toMod C (A ⊗ B)).mapIso
    (X := F.obj ((exteriorRight B X).obj Y ⊙ᵣ Z)) (Y := F.obj ((exteriorRight B X).obj (Y ⊙ᵣ Z)))
  refine Monad.Algebra.isoMk (α_ X.X Y.X Z) ?_
  change (A ⊗ B) ◁ (α_ X.X Y.X Z).hom ≫
      ModObj.smul (M := A ⊗ B) (X := ((exterior A B).obj (X,Y ⊙ᵣ Z)).X) =
    ((α_ (A ⊗ B) (X.X ⊗ Y.X) Z).inv ≫
      ModObj.smul (M := A ⊗ B) (X := ((exterior A B).obj (X,Y)).X) ▷ Z) ≫ (α_ X.X Y.X Z).hom
  rw [exterior_action, exterior_action]
  let f := ModObj.smul (M := A) (X := X.X)
  let g := ModObj.smul (M := B) (X := Y.X)
  change (A ⊗ B) ◁ (α_ X.X Y.X Z).hom ≫ tensorμ A B X.X (Y.X ⊗ Z) ≫
      (f ⊗ₘ ((α_ B Y.X Z).inv ≫ g ▷ Z)) =
    ((α_ (A ⊗ B) (X.X ⊗ Y.X) Z).inv ≫ (tensorμ A B X.X Y.X ≫ (f ⊗ₘ g)) ▷ Z) ≫
      (α_ X.X Y.X Z).hom
  unfold tensorμ
  simp only [MonoidalCategory.tensorHom_def]
  monoidal

/-- Right tensoring commutes with the exterior pairing. -/
instance exteriorRightLinear (B : C) [MonObj B] (X : Mod C A) :
    (exteriorRight B X).RightLinear C := by
  refine FiniteModules.rightLinearOfLineator (exteriorRight B X) (exteriorLineator X)
    (fun Y {Z W} f => Mod.hom_ext _ _ ?_) (fun {Y Y'} f Z => Mod.hom_ext _ _ ?_)
    (fun Y Z W => Mod.hom_ext _ _ ?_) (fun Y => Mod.hom_ext _ _ ?_)
  · simp only [Mod.comp_hom', exteriorRight_map]
    exact associator_naturality_right X.X Y.X f
  · change ((exteriorRight B X).map f).hom ▷ Z ≫ (α_ X.X Y'.X Z).hom =
      (α_ X.X Y.X Z).hom ≫ ((exteriorRight B X).map (f ⊵ᵣ Z)).hom
    rw [exteriorRight_map, exteriorRight_map]
    exact associator_naturality_middle X.X f.hom Z
  · simp only [Mod.comp_hom', exteriorRight_map]
    change (α_ X.X Y.X (Z ⊗ W)).hom ≫ X.X ◁ (α_ Y.X Z W).inv =
      (α_ (X.X ⊗ Y.X) Z W).inv ≫ (α_ X.X Y.X Z).hom ▷ W ≫ (α_ X.X (Y.X ⊗ Z) W).hom
    monoidal
  · simp only [Mod.comp_hom', exteriorRight_map]
    exact (rightUnitor_tensor_hom X.X Y.X)

/-- Naturality of the right lineator in the first argument. -/
theorem exteriorLineator_naturality {X X' : Mod C A} (f : X ⟶ X') (Y : Mod C B) (Z : C) :
    (exterior A B).map (f ×ₘ 𝟙 Y) ⊵ᵣ Z ≫ (exteriorLineator X' Y Z).hom =
      (exteriorLineator X Y Z).hom ≫ (exterior A B).map (f ×ₘ 𝟙 (Y ⊙ᵣ Z)) := by
  apply Mod.hom_ext
  change ((exterior A B).map (f ×ₘ 𝟙 Y)).hom ▷ Z ≫ (α_ X'.X Y.X Z).hom =
    (α_ X.X Y.X Z).hom ≫ ((exterior A B).map (f ×ₘ 𝟙 (Y ⊙ᵣ Z))).hom
  rw [exterior_map, exterior_map]
  change (f.hom ⊗ₘ 𝟙 Y.X) ▷ Z ≫ (α_ X'.X Y.X Z).hom =
    (α_ X.X Y.X Z).hom ≫ (f.hom ⊗ₘ 𝟙 (Y.X ⊗ Z))
  simp

end CatLib.TwoCategory.Suspension
