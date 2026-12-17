/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:48:04 +08:00
-/
module

public import CatLib.FusionCategory.Center.AnnularTransfer
public import CatLib.FusionCategory.Indicators.GeneralizedWindingBlock

/-! # The inverse central rotation as a right annular closure -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- Rotate the first output of a central morphism by moving its dual through
the source between the two rigid tensor adjunctions. -/
def centralBlockEquiv (Z : Center C) (p : PivotalStructure C) (X Y : C) :
    (Z.1 ⟶ X ⊗ Y) ≃ (Z.1 ⟶ Y ⊗ X) :=
  let D := (Xᘁ : C)
  (tensorLeftHomEquiv Z.1 X D Y).symm |>.trans
    (Iso.homCongr (Z.2.β D).symm (Iso.refl Y)) |>.trans
    (tensorRightHomEquiv Z.1 D (Dᘁ : C) Y) |>.trans
    (Iso.homCongr (Iso.refl Z.1) (whiskerLeftIso Y (p.iso.app X).symm))

theorem centralBlockEquiv_apply (Z : Center C) (p : PivotalStructure C) (X Y : C)
    (f : Z.1 ⟶ X ⊗ Y) : centralBlockEquiv Z p X Y f = centralRotate Z p X Y f := by
  let D := (Xᘁ : C)
  let A := (Dᘁ : C)
  let y : A ⟶ X := p.iso.inv.app X
  let h := (Z.2.β D).hom ≫ (tensorLeftHomEquiv Z.1 X D Y).symm f
  change 𝟙 Z.1 ≫ (tensorRightHomEquiv Z.1 D A Y)
    ((Z.2.β D).hom ≫ (tensorLeftHomEquiv Z.1 X D Y).symm f ≫ 𝟙 Y) ≫ Y ◁ y = _
  simp only [Category.comp_id, Category.id_comp]
  calc
    _ = 𝟙 Z.1 ⊗≫ Z.1 ◁ η_ D A ⊗≫ (h ▷ A ≫ Y ◁ y) ⊗≫ 𝟙 (Y ⊗ X) := by
      dsimp only [tensorRightHomEquiv,Equiv.coe_fn_mk,h]; monoidal
    _ = _ := by
      rw [← whisker_exchange]
      dsimp only [h,tensorLeftHomEquiv,Equiv.coe_fn_symm_mk,centralRotate,centralRotateWith,rotationCup,D,A,y]
      monoidal

/-- Right annular closure moves a trailing output to the front. -/
theorem centralBlockEquiv_symm_apply (Z : Center C) (p : PivotalStructure C) (X Y : C)
    (f : Z.1 ⟶ Y ⊗ X) :
    (centralBlockEquiv Z p X Y).symm f =
      pivotalRightClosure p ((Z.2.β X).hom ≫ X ◁ f ≫ (α_ X Y X).inv) := by
  let D := (Xᘁ : C)
  let F : X ⊗ (Z.1 ⊗ D) ⟶ X ⊗ Y :=
    𝟙 _ ⊗≫ X ◁ (f ▷ D) ⊗≫ (X ⊗ Y) ◁ pivotalCap p X ⊗≫ 𝟙 _
  calc
    _ = (𝟙 Z.1 ⊗≫ η_ X D ▷ Z.1 ⊗≫ X ◁ (Z.2.β D).inv ⊗≫ 𝟙 _) ≫ F := by
      let A := (Dᘁ : C)
      let x : X ⟶ A := p.iso.hom.app X
      change (tensorLeftHomEquiv Z.1 X D Y) ((Z.2.β D).inv ≫
        (tensorRightHomEquiv Z.1 D A Y).symm (𝟙 Z.1 ≫ f ≫ Y ◁ x) ≫ 𝟙 Y) = _
      simp only [Category.id_comp,Category.comp_id]
      dsimp only [F,tensorRightHomEquiv,tensorLeftHomEquiv,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk]
      dsimp only [pivotalCap]
      monoidal
    _ = (𝟙 Z.1 ⊗≫ Z.1 ◁ η_ X D ⊗≫ (Z.2.β X).hom ▷ D ⊗≫ 𝟙 _) ≫ F := by
      exact congrArg (· ≫ F) (halfBraiding_coevaluation_slide Z X).symm
    _ = _ := by dsimp only [F,pivotalRightClosure,D]; monoidal

/-- Computing a transfer using this block and rotating it forwards
recovers the original morphism for arbitrary tensor factors. -/
theorem centralRotate_pivotalRightClosure (Z : Center C) (p : PivotalStructure C) (X Y : C)
    (f : Z.1 ⟶ Y ⊗ X) :
    centralRotate Z p X Y (pivotalRightClosure p ((Z.2.β X).hom ≫ X ◁ f ≫ (α_ X Y X).inv)) = f := by
  rw [← centralBlockEquiv_symm_apply, ← centralBlockEquiv_apply, Equiv.apply_symm_apply]

end CatLib.FusionCenter
