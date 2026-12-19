/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:25:22 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Strength.Central

/-! # Centrality and commutativity of multiplication as strength laws -/

@[expose] public section
noncomputable section
namespace CatLib.CentralStrength
open CategoryTheory Category MonoidalCategory MonObj MonadExtension
variable {C : Type*} [Category* C] [MonoidalCategory C]
  (M : C) [MonObj M] [CentralMonObj M] (X Y Z : C)
local notation "P" => rightModuleMonad M
local notation "σ" => CentralMonObj.crossing M
set_option maxHeartbeats 700000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

theorem rm :
    ((α_ X M M).hom ≫ X ◁ μ[M]) ▷ Y ≫ r M X Y =
      r M (X ⊗ M) Y ≫ r M X Y ▷ M ≫ (α_ (X ⊗ Y) M M).hom ≫ (X ⊗ Y) ◁ μ[M] := by
  unfold r
  rw [comp_whiskerRight,assoc,associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc,CentralMonObj.mul]
  monoidal

theorem commute :
    l M (X ⊗ M) Y ≫ r M X Y ▷ M ≫ (α_ (X ⊗ Y) M M).hom ≫ (X ⊗ Y) ◁ μ[M] =
      r M X (Y ⊗ M) ≫ l M X Y ▷ M ≫ (α_ (X ⊗ Y) M M).hom ≫ (X ⊗ Y) ◁ μ[M] := by
  have h : r M X (Y ⊗ M) ≫ l M X Y ▷ M ≫ (α_ (X ⊗ Y) M M).hom =
      l M (X ⊗ M) Y ≫ r M X Y ▷ M ≫ (α_ (X ⊗ Y) M M).hom ≫
        (X ⊗ Y) ◁ ((σ).β M).hom := by
    unfold l r
    rw [HalfBraiding.monoidal]
    monoidal
  rw [← assoc (l M X Y ▷ M),← assoc (r M X (Y ⊗ M)),h,assoc,assoc,assoc,
    ← whiskerLeft_comp,CentralMonObj.comm]

end CatLib.CentralStrength
