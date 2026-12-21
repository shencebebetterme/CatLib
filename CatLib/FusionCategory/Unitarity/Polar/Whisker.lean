/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:45:54 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Polar.Product
public import CatLib.FusionCategory.Unitarity.Tensorators

/-! # Positive parts and whiskering in a unitary tensor category -/
@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open CStarCategory UnitaryMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [DaggerCategory C] [UnitaryMonoidalCategory C]
    [MonoidalCategory D] [Preadditive D] [Linear ℂ D] [CStarCategory D] [UnitaryMonoidalCategory D]

section
variable {F : C ⥤ D} (H : PreservesDagger F) (M : F.CoreMonoidal)
include H

theorem modulus_left {X Y : C} (f : X ⟶ Y) (Z : C) :
    F.map f ▷ F.obj Z ≫ (modulus (M.μIso Y Z)).hom =
      (modulus (M.μIso X Z)).hom ≫ F.map f ▷ F.obj Z := by
  apply modulus_natural (M.μIso_hom_natural_left f Z)
  rw [dagger_whiskerRight,← H,← H,dagger_whiskerRight,M.μIso_hom_natural_left]

theorem modulus_right {X Y : C} (f : X ⟶ Y) (Z : C) :
    F.obj Z ◁ F.map f ≫ (modulus (M.μIso Z Y)).hom =
      (modulus (M.μIso Z X)).hom ≫ F.obj Z ◁ F.map f := by
  apply modulus_natural (M.μIso_hom_natural_right Z f)
  rw [dagger_whiskerLeft,← H,← H,dagger_whiskerLeft,M.μIso_hom_natural_right]

variable [F.Full] {A : D} {X : C}

theorem phase_left (f : A ≅ F.obj X) (Y : C) :
    (phase (whiskerRightIso f (F.obj Y) ≪≫ M.μIso X Y)).hom =
      (phase f).hom ▷ F.obj Y ≫ (phase (M.μIso X Y)).hom := by
  apply phase_product _ (whiskerRightIso (phase f) _) _ _ _ (phase_unitary _)
  · change Positive (f.hom ▷ _ ≫ (phase f).inv ▷ _)
    rw [← comp_whiskerRight,phase_cancel]
    obtain ⟨a,h⟩ := modulus_positive f
    rw [h,comp_whiskerRight,← dagger_whiskerRight]
    exact positive_square _
  · rw [phase_cancel]; exact modulus_positive _
  · rw [phase_cancel]
    change ((phase f).inv ▷ _ ≫ f.hom ▷ _) ≫ _ = _ ≫ ((phase f).inv ▷ _ ≫ f.hom ▷ _)
    rw [← comp_whiskerRight]
    simpa only [Functor.map_preimage] using modulus_left H M
      (F.preimage ((phase f).inv ≫ f.hom)) Y
  · change dagger ((phase f).hom ▷ _) = (phase f).inv ▷ _
    rw [dagger_whiskerRight,phase_unitary]

theorem phase_right (f : A ≅ F.obj X) (Y : C) :
    (phase (whiskerLeftIso (F.obj Y) f ≪≫ M.μIso Y X)).hom =
      F.obj Y ◁ (phase f).hom ≫ (phase (M.μIso Y X)).hom := by
  apply phase_product _ (whiskerLeftIso _ (phase f)) _ _ _ (phase_unitary _)
  · change Positive (_ ◁ f.hom ≫ _ ◁ (phase f).inv)
    rw [← whiskerLeft_comp,phase_cancel]
    obtain ⟨a,h⟩ := modulus_positive f
    rw [h,whiskerLeft_comp,← dagger_whiskerLeft]
    exact positive_square _
  · rw [phase_cancel]; exact modulus_positive _
  · rw [phase_cancel]
    change (_ ◁ (phase f).inv ≫ _ ◁ f.hom) ≫ _ = _ ≫ (_ ◁ (phase f).inv ≫ _ ◁ f.hom)
    rw [← whiskerLeft_comp]
    simpa only [Functor.map_preimage] using modulus_right H M
      (F.preimage ((phase f).inv ≫ f.hom)) Y
  · change dagger (_ ◁ (phase f).hom) = _ ◁ (phase f).inv
    rw [dagger_whiskerLeft,phase_unitary]

end

end CatLib.Unitary
