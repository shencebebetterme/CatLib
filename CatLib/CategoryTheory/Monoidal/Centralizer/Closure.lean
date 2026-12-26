/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 23:59:22 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Centralizer.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono

/-! # Order and closure properties of the Müger centralizer

Naturality of double braiding permits cancellation along a tensor-preserved
mono or epi. In a rigid category these give closure under subobjects and
quotients. Compare PaperLib's `FusionCategory.MugerCentralizer` (e40841e3).
-/

@[expose] public section
open CategoryTheory MonoidalCategory

namespace CatLib
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
variable {X Y Z : C}

/-- Naturality of monodromy in its first variable. -/
@[reassoc] theorem doubleBraiding_naturality_left {X Y : C} (f : X ⟶ Y) (A : C) :
    f ▷ A ≫ (doubleBraiding Y A).hom = (doubleBraiding X A).hom ≫ f ▷ A := by
  simp [doubleBraiding]

theorem Centralizes.of_mono_left (h : Centralizes Z Y) (f : X ⟶ Z) [Mono (f ▷ Y)] :
    Centralizes X Y := by
  apply (cancel_mono (f ▷ Y)).mp
  rw [← doubleBraiding_naturality_left, h, Category.comp_id, Category.id_comp]

theorem Centralizes.of_epi_left (h : Centralizes X Y) (f : X ⟶ Z) [Epi (f ▷ Y)] :
    Centralizes Z Y := by
  apply (cancel_epi (f ▷ Y)).mp
  rw [doubleBraiding_naturality_left, h, Category.id_comp, Category.comp_id]

/-- Naturality of monodromy when a map is inserted on the second strand. -/
theorem doubleBraiding_naturality_right (X : C) (f : Y ⟶ Z) :
    (doubleBraiding X Y).hom ≫ X ◁ f = X ◁ f ≫ (doubleBraiding X Z).hom := by
  change ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ X ◁ f =
    X ◁ f ≫ (β_ X Z).hom ≫ (β_ Z X).hom
  rw [Category.assoc, ← BraidedCategory.braiding_naturality_left, ← Category.assoc,
    ← BraidedCategory.braiding_naturality_right, Category.assoc]

theorem Centralizes.of_mono_right (h : Centralizes X Z) (f : Y ⟶ Z) [Mono (X ◁ f)] :
    Centralizes X Y := by
  apply (cancel_mono (X ◁ f)).mp
  rw [doubleBraiding_naturality_right, h, Category.comp_id, Category.id_comp]

theorem Centralizes.of_epi_right (h : Centralizes X Y) (f : Y ⟶ Z) [Epi (X ◁ f)] :
    Centralizes X Z := by
  apply (cancel_epi (X ◁ f)).mp
  rw [← doubleBraiding_naturality_right, h, Category.id_comp, Category.comp_id]

instance [RightRigidCategory C] (P : ObjectProperty C) :
    (braidedCentralizer P).IsClosedUnderSubobjects where
  prop_of_mono f _ h X hX := by
    let := (tensorLeftAdjunction X Xᘁ).isRightAdjoint
    have : Mono (X ◁ f) := (tensorLeft X).map_mono f
    exact ((h X hX).symm.of_mono_right f).symm

instance [LeftRigidCategory C] (P : ObjectProperty C) :
    (braidedCentralizer P).IsClosedUnderQuotients where
  prop_of_epi f _ h X hX := by
    let := (tensorLeftAdjunction (ᘁX) X).isLeftAdjoint
    have : Epi (X ◁ f) := (tensorLeft X).map_epi f
    exact ((h X hX).symm.of_epi_right f).symm

theorem braidedCentralizer_antitone : Antitone (braidedCentralizer (C := C)) :=
  fun _ _ h _ hX Y hY => hX Y (h Y hY)

theorem le_doubleCentralizer (P : ObjectProperty C) :
    P ≤ braidedCentralizer (braidedCentralizer P) :=
  (le_braidedCentralizer_iff ..).mpr le_rfl

@[simp] theorem tripleCentralizer (P : ObjectProperty C) :
    braidedCentralizer (braidedCentralizer (braidedCentralizer P)) = braidedCentralizer P :=
  le_antisymm (braidedCentralizer_antitone (le_doubleCentralizer P)) (le_doubleCentralizer _)

end CatLib
