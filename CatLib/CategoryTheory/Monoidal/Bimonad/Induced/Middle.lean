/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:44:29 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Representation
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The middle equalizer condition of Proposition 6.9 -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Induced
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C} (a : F ⊣ U) [F.OplaxMonoidal]
local notation "H" => F.obj (𝟙_ C)
local notation "d" => l F (𝟙_ C)
local notation "e" => counit a

def MiddleLimit (F : C ⥤ D) [F.OplaxMonoidal] : Prop :=
  ∀ X Y, Nonempty (IsLimit (Fork.ofι _ (middle F X Y)))

def step (F : C ⥤ D) [F.OplaxMonoidal] (X : C) (M : D) :=
  r F X ▷ M ≫ (α_ _ _ _).hom

def back (F : C ⥤ D) [F.OplaxMonoidal] (M : D) (X : C) :=
  M ◁ l F X ≫ (α_ _ _ _).inv

variable (X : C) (M : D)

theorem step_assoc : step F X M ≫ step F X (H ⊗ M) =
    step F X M ≫ F.obj X ◁ (d ▷ M ≫ (α_ H H M).hom) := by
  unfold step
  calc
    _ = 𝟙 _ ⊗≫ (r F X ≫ r F X ▷ H ≫ (α_ _ _ _).hom) ▷ M ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [rr]; monoidal

theorem back_assoc : back F M X ≫ back F (M ⊗ H) X =
    back F M X ≫ (M ◁ d ≫ (α_ M H H).inv) ▷ F.obj X := by
  unfold back
  calc
    _ = 𝟙 _ ⊗≫ M ◁ (l F X ≫ H ◁ l F X) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ll]; monoidal

instance : Mono (step F X M) := by
  have c : r F X ≫ F.obj X ◁ η F = (ρ_ _).inv := by
    rw [r,assoc,← right_unitality]
  have : Mono (r F X ▷ M) := mono_of_mono_fac
    (show r F X ▷ M ≫ (F.obj X ◁ η F) ▷ M = (ρ_ _).inv ▷ M by rw [← comp_whiskerRight,c])
  unfold step
  infer_instance

instance : Mono (back F M X) := by
  have c : l F X ≫ η F ▷ F.obj X = (λ_ _).inv := by
    rw [l,assoc,← left_unitality]
  have : Mono (M ◁ l F X) := mono_of_mono_fac
    (show M ◁ l F X ≫ M ◁ (η F ▷ F.obj X) = M ◁ (λ_ _).inv by rw [← whiskerLeft_comp,c])
  unfold back
  infer_instance

theorem left_step : Adjunction.left a X M ≫ step F X M =
    δ F X (U.obj M) ≫ F.obj X ◁ u a M := by
  change (δ F X (U.obj M) ≫ F.obj X ◁ e M) ≫ _ = _
  rw [assoc,step,whisker_exchange_assoc,associator_naturality_right,middle_assoc,
    u,whiskerLeft_comp]

theorem right_back : Adjunction.right a M X ≫ back F M X =
    δ F (U.obj M) X ≫ v a M ▷ F.obj X := by
  change (δ F (U.obj M) X ≫ e M ▷ F.obj X) ≫ _ = _
  rw [assoc,back,← whisker_exchange_assoc,associator_inv_naturality_left,
    ← middle_assoc,Iso.hom_inv_id_assoc,v,comp_whiskerRight]

end CatLib.Bimonad.Induced
