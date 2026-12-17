/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:40:32 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Retract
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Extending one hexagon along tensor products and retracts

Fix a natural family `u(Y) : X ⊗ Y ⟶ Y ⊗ X`. If moving `X` past `Y ⊗ Z`
agrees with the two individual crossings for all `Y`, call the hexagon valid
at `Z`. The objects where it is valid are closed under tensor products and
retracts. Invertibility of the crossings and rigidity are unnecessary.
-/

@[expose] public section
open CategoryTheory MonoidalCategory
namespace CatLib

variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y Z W : C}

/-- Move `X` past `Y ⊗ Z` by first moving it past `Y` and then past `Z`. -/
def crossTensor (f : X ⊗ Y ⟶ Y ⊗ X) (g : X ⊗ Z ⟶ Z ⊗ X) :
    X ⊗ (Y ⊗ Z) ⟶ (Y ⊗ Z) ⊗ X :=
  (α_ X Y Z).inv ≫ f ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ g ≫ (α_ Y Z X).inv

/-- The two parenthesizations of three successive crossings agree. -/
theorem crossTensor_assoc (f : X ⊗ Y ⟶ Y ⊗ X) (g : X ⊗ Z ⟶ Z ⊗ X)
    (h : X ⊗ W ⟶ W ⊗ X) :
    X ◁ (α_ Y Z W).hom ≫ crossTensor f (crossTensor g h) =
      crossTensor (crossTensor f g) h ≫ (α_ Y Z W).hom ▷ X := by
  unfold crossTensor
  monoidal

/-- A morphism intertwining the second crossing also intertwines their composite. -/
theorem crossTensor_naturality (f : X ⊗ Y ⟶ Y ⊗ X) (g : X ⊗ Z ⟶ Z ⊗ X)
    (h : X ⊗ W ⟶ W ⊗ X) (i : Z ⟶ W) (hi : X ◁ i ≫ h = g ≫ i ▷ X) :
    X ◁ Y ◁ i ≫ crossTensor f h = crossTensor f g ≫ (Y ◁ i) ▷ X := by
  unfold crossTensor
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← Category.assoc (Y ◁ X ◁ i), ← whiskerLeft_comp,
    hi, whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle]
  simp only [Category.assoc]

/-- The forward hexagon for `u`, with the last object fixed at `Z`. -/
def RightHexagon (u : tensorLeft X ⟶ tensorRight X) (Z : C) : Prop :=
  ∀ Y : C, u.app (Y ⊗ Z) = crossTensor (u.app Y) (u.app Z)

namespace RightHexagon
variable {u : tensorLeft X ⟶ tensorRight X}

/-- The equivalent form with the two forward associators on the left side. -/
theorem iff_associator : RightHexagon u Z ↔ ∀ Y : C,
    (α_ X Y Z).hom ≫ u.app (Y ⊗ Z) ≫ (α_ Y Z X).hom =
      (u.app Y) ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (u.app Z) := by
  unfold RightHexagon
  refine forall_congr' fun Y ↦ ?_
  rw [← cancel_epi (α_ X Y Z).hom, ← cancel_mono (α_ Y Z X).hom]
  simp only [crossTensor, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The hexagon at `Z` and at `W` implies the hexagon at `Z ⊗ W`. -/
theorem tensor (hZ : RightHexagon u Z) (hW : RightHexagon u W) :
    RightHexagon u (Z ⊗ W) := by
  intro Y
  apply (cancel_epi (X ◁ (α_ Y Z W).hom)).mp
  have h : X ◁ (α_ Y Z W).hom ≫ u.app (Y ⊗ Z ⊗ W) =
      u.app ((Y ⊗ Z) ⊗ W) ≫ (α_ Y Z W).hom ▷ X := u.naturality _
  rw [h, hW, hZ, hW, crossTensor_assoc]

/-- A retract inherits the hexagon from the containing object. -/
theorem of_retract (hW : RightHexagon u W) (r : Retract Z W) : RightHexagon u Z := by
  intro Y
  apply (cancel_mono (r.map (tensorLeft Y ⋙ tensorRight X)).i).mp
  have h : X ◁ Y ◁ r.i ≫ u.app (Y ⊗ W) = u.app (Y ⊗ Z) ≫ (Y ◁ r.i) ▷ X :=
    u.naturality (Y ◁ r.i)
  change u.app (Y ⊗ Z) ≫ (Y ◁ r.i) ▷ X = crossTensor (u.app Y) (u.app Z) ≫ (Y ◁ r.i) ▷ X
  rw [← h, hW, crossTensor_naturality _ _ _ r.i (u.naturality r.i)]

end RightHexagon
end CatLib
