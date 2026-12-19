/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:25:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Strength.Basic
public import CatLib.TensorCategory.Module.InternalRightModules
public import CatLib.TensorCategory.Deequivariantization.CentralModules
public import CatLib.TensorCategory.Center.EndHalfBraiding
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The central crossing gives the right strength -/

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

def l := (α_ X Y M).inv

def r := (α_ X M Y).hom ≫ X ◁ ((σ).β Y).hom ≫ (α_ X Y M).inv

theorem natural {U V : C} (f : U ⟶ V) :
    (X ⊗ M) ◁ f ≫ r M X V = r M X U ≫ (X ◁ f) ▷ M := by
  unfold r
  rw [associator_naturality_right_assoc,← whiskerLeft_comp_assoc,
    HalfBraiding.naturality,whiskerLeft_comp]
  monoidal

theorem unit_r :
    ((ρ_ X).inv ≫ X ◁ η[M]) ▷ Y ≫ r M X Y =
      (ρ_ (X ⊗ Y)).inv ≫ (X ⊗ Y) ◁ η[M] := by
  unfold r
  rw [comp_whiskerRight,assoc,associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc,CentralMonObj.one]
  monoidal

theorem right : r M X (𝟙_ C) ≫ (ρ_ X).hom ▷ M = (ρ_ (X ⊗ M)).hom := by
  have h : ((σ).β (𝟙_ C)).hom = (ρ_ M).hom ≫ (λ_ M).inv :=
    FusionCenter.halfBraiding_unit ⟨M, σ⟩
  rw [r,h]
  monoidal

theorem rr :
    (r M X Y ▷ Z) ≫ r M (X ⊗ Y) Z ≫ (α_ X Y Z).hom ▷ M =
      (α_ (X ⊗ M) Y Z).hom ≫ r M X (Y ⊗ Z) := by
  unfold r
  rw [HalfBraiding.monoidal]
  monoidal

theorem lr :
    (l M X Y ▷ Z) ≫ r M (X ⊗ Y) Z ≫ (α_ X Y Z).hom ▷ M =
      (α_ X (Y ⊗ M) Z).hom ≫ X ◁ r M Y Z ≫ l M X (Y ⊗ Z) := by
  unfold l r
  monoidal

end CatLib.CentralStrength
