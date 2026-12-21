/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 18:09:07 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.LaxCenter
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Interchange for a left crossing -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category CentralHopf
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}

def doubleCross {X : C} (b : H ⊗ X ⟶ X ⊗ H) : (H ⊗ H) ⊗ X ⟶ X ⊗ H ⊗ H :=
  (α_ H H X).hom ≫ H ◁ b ≫ (α_ H X H).inv ≫ b ▷ H ≫ (α_ X H H).hom

namespace LaxCentralCoalgebra
variable [ComonObj H] (r : LaxCentralCoalgebra H)

theorem rows (X Y Z : C) :
    cross (H ⊗ H) (r.s (X ⊗ Y)) Z ≫ cross H (r.s X) Y ▷ (H ⊗ Z) ≫
        (α_ (H ⊗ X) (H ⊗ Y) (H ⊗ Z)).hom =
      ((α_ H H H).hom ⊗ₘ (α_ X Y Z).hom) ≫
        cross H (doubleCross (r.s X)) (Y ⊗ Z) ≫ (H ⊗ X) ◁ cross H (r.s Y) Z := by
  unfold cross doubleCross
  rw [r.tensor]
  calc
    _ = 𝟙 _ ⊗≫ H ◁ H ◁ r.s X ▷ Y ▷ Z ⊗≫
      H ◁ ((H ⊗ X) ◁ r.s Y ≫ r.s X ▷ (Y ⊗ H)) ▷ Z ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

@[reassoc] theorem columns (X Y : C) :
    (H ⊗ H) ◁ cross H (r.s X) Y ≫ cross H (r.s (H ⊗ X)) (H ⊗ Y) ≫
        ((α_ H H X).inv ⊗ₘ (α_ H H Y).inv) =
      (α_ (H ⊗ H) (H ⊗ H) (X ⊗ Y)).inv ≫
        cross H (r.s H) H ▷ (X ⊗ Y) ≫ cross (H ⊗ H) (doubleCross (r.s X)) Y := by
  unfold cross doubleCross
  rw [r.tensor]
  calc
    _ = 𝟙 _ ⊗≫ H ◁ ((H ⊗ H) ◁ r.s X ≫ r.s H ▷ (X ⊗ H)) ▷ Y ⊗≫
      H ◁ H ◁ r.s X ▷ H ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end LaxCentralCoalgebra
end CatLib.Bimonad
