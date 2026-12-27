/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:43:14 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Crossing

/-! # The tensor equation on the free crossing -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {D C : Type*} [Category* D] [Category* C] [MonoidalCategory C]
namespace Relative
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
variable [MonoidalCategory D] {U : D ⥤ C} [U.Monoidal]
variable (P : Relative U) (X : C)

@[reassoc]
theorem mixed (U : D ⥤ C) [U.Monoidal] (A B : D) {V W Z : C} (f : V ⊗ W ⟶ Z) :
    l U A B V ▷ W ≫ (α_ _ _ _).hom ≫ U.obj A ◁ (α_ _ _ _).hom ≫
      U.obj A ◁ U.obj B ◁ f =
    (α_ _ _ _).hom ≫ U.obj (A ⊗ B) ◁ f ≫ l U A B Z := by
  rw [l,l,comp_whiskerRight,assoc,whisker_exchange_assoc]
  monoidal

variable [∀ A : D, HasRightDual (U.obj A)]
local notation "Z" => Universal.obj (P X)

theorem triple (A B E : D) :
    ((P X).part.app A ▷ U.obj B ≫ (α_ _ _ _).hom ≫ U.obj A ◁ P.crossing X B) ▷ U.obj E ≫
      (α_ _ _ _).hom ≫ U.obj A ◁ (α_ _ _ _).hom ≫ U.obj A ◁ U.obj B ◁ P.crossing X E =
    (α_ _ _ _).hom ≫ (X ⊗ U.obj A) ◁ μ U B E ≫ r U X A (B ⊗ E) ≫
      (P X).part.app (A ⊗ B ⊗ E) ≫ l U A (B ⊗ E) Z ≫ U.obj A ◁ l U B E Z := by
  rw [P.cross,comp_whiskerRight,comp_whiskerRight,assoc,assoc,mixed,
    P.cross_assoc,← l_assoc,← P.part_nat_assoc,r_assoc_assoc]

theorem crossing_tensor (B E : D) :
    r U Z B E ≫ P.crossing X (B ⊗ E) ≫ l U B E Z =
      P.crossing X B ▷ U.obj E ≫ (α_ _ _ _).hom ≫ U.obj B ◁ P.crossing X E := by
  apply (cancel_epi (α_ Z (U.obj B) (U.obj E)).inv).mp
  let := hasRightDualTensor (X := U.obj B) (Y := U.obj E)
  apply P.tensor_ext X
  intro A
  apply (cancel_epi (α_ (X ⊗ U.obj A) (U.obj B) (U.obj E)).hom).mp
  let ζ := (P X).part.app A
  change (α_ _ _ _).hom ≫ ζ ▷ _ ≫ _ ≫ _ = (α_ _ _ _).hom ≫ ζ ▷ _ ≫ _ ≫ _
  calc
    _ = (α_ (X ⊗ U.obj A) _ _).hom ≫ (X ⊗ U.obj A) ◁ μ U B E ≫ ζ ▷ U.obj (B ⊗ E) ≫
        (α_ _ _ _).hom ≫ U.obj A ◁ P.crossing X (B ⊗ E) ≫ U.obj A ◁ l U B E Z := by
      rw [whisker_exchange_assoc,r]
      monoidal
    _ = _ := by
      dsimp only [ζ]
      rw [P.cross_assoc,← P.triple]
      monoidal

end Relative
end CatLib.HopfDouble
