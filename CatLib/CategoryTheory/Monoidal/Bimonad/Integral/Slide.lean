/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:33:14 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.LeftDescent
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Transposing a coaction across a dual pair -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Integral
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

variable {X Y B D : C} [ExactPairing X Y]


theorem cupLeft {Z : C} {f g : X ⟶ Z}
    (h : η_ X Y ≫ f ▷ Y = η_ X Y ≫ g ▷ Y) : f = g := by
  have e := congrArg (tensorRightHomEquiv (𝟙_ C) X Y Z).symm h
  rwa [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight,
    tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight,cancel_epi] at e

theorem cupRight {Z : C} {f g : Y ⟶ Z}
    (h : η_ X Y ≫ X ◁ f = η_ X Y ≫ X ◁ g) : f = g := by
  have e := congrArg (tensorLeftHomEquiv (𝟙_ C) X Y Z).symm h
  rwa [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,
    tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,cancel_epi] at e

def Slide (r : X ⟶ X ⊗ B) (l : Y ⟶ B ⊗ Y) : Prop :=
  η_ X Y ≫ r ▷ Y ≫ (α_ X B Y).hom = η_ X Y ≫ X ◁ l

def toLeft (Y : C) [ExactPairing X Y] (r : X ⟶ X ⊗ B) : Y ⟶ B ⊗ Y :=
  (ρ_ Y).inv ≫ (tensorLeftHomEquiv (𝟙_ C) X Y (B ⊗ Y)).symm
    (η_ X Y ≫ r ▷ Y ≫ (α_ X B Y).hom)

def toRight (X : C) [ExactPairing X Y] (l : Y ⟶ B ⊗ Y) : X ⟶ X ⊗ B :=
  (λ_ X).inv ≫ (tensorRightHomEquiv (𝟙_ C) X Y (X ⊗ B)).symm
    (η_ X Y ≫ X ◁ l ≫ (α_ X B Y).inv)

theorem slide_left (r : X ⟶ X ⊗ B) : Slide r (toLeft Y r) := by
  apply (tensorLeftHomEquiv (𝟙_ C) X Y (B ⊗ Y)).symm.injective
  rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,toLeft,Iso.hom_inv_id_assoc]

theorem slide_right (l : Y ⟶ B ⊗ Y) : Slide (toRight X l) l := by
  unfold Slide
  rw [← assoc,← Iso.eq_comp_inv]
  apply (tensorRightHomEquiv (𝟙_ C) X Y (X ⊗ B)).symm.injective
  rw [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight,toRight,Iso.hom_inv_id_assoc,assoc]

namespace Slide
variable {r : X ⟶ X ⊗ B} {l : Y ⟶ B ⊗ Y} (s : Slide r l)

theorem one : Slide (ρ_ X).inv (λ_ Y).inv := by unfold Slide; monoidal

include s in
theorem post (a : B ⟶ D) : Slide (r ≫ X ◁ a) (l ≫ a ▷ Y) := by
  unfold Slide at *
  calc
    _ = (η_ X Y ≫ r ▷ Y ≫ (α_ X B Y).hom) ≫ X ◁ (a ▷ Y) := by monoidal
    _ = _ := by rw [s]; monoidal

include s in
theorem twice : Slide (r ≫ r ▷ B ≫ (α_ X B B).hom)
    (l ≫ B ◁ l ≫ (α_ B B Y).inv) := by
  unfold Slide at *
  calc
    _ = (η_ X Y ≫ r ▷ Y ≫ (α_ X B Y).hom) ≫ r ▷ (B ⊗ Y) ≫
        (α_ X B (B ⊗ Y)).hom ≫ X ◁ (α_ B B Y).inv := by monoidal
    _ = (η_ X Y ≫ r ▷ Y ≫ (α_ X B Y).hom) ≫ X ◁ (B ◁ l) ≫ X ◁ (α_ B B Y).inv := by
      rw [s,assoc,whisker_exchange_assoc]
      conv => rhs; rw [← s]
      monoidal
    _ = _ := by rw [s]; monoidal

end Slide
end CatLib.Bimonad.Integral
