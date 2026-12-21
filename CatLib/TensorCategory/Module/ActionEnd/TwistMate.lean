/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:59:25 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.LinkMate

/-! # The balancing equation through the copairing -/

@[expose] public section
noncomputable section
namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category ActionEnd TensorFunctor MonObj
attribute [local instance] regularLinearModuleCategory Abelian.hasFiniteBiproducts
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable (k : Type v) [Field k] (C : Type*) [Category.{v} C] [FiniteTensorCategory k C]
local notation "A" => obj k C
local notation "U" => right k C C
local notation "I" => identity k C C
local notation "π" => projection k C
local notation "B" => Mon.X (inducedUnitAlgebra (adj k C C))

open BraidedCategory MonoidalOpposite DualModuleCategory
local notation "Z" => Mon.X (inducedUnitAlgebra (liftAdj k C C))
set_option maxRecDepth 4500

variable [BraidedCategory C]
local notation "a" => act k C
local notation "b" => slide k C
local notation "p" => insert k C

variable (r : RibbonStructure C)
local notation "t" => Iso.hom (twistOperator k C r)
local notation "u" => twistElement k C r
local notation "θ" => r.θ.hom.app

def spun (D : C) : D ⟶ D ⊗ A :=
  (λ_ D).inv ≫ u ▷ D ≫ (b D).hom

theorem spun_act (D X : C) :
    spun k C r D ▷ X ≫ (α_ D A X).hom ≫ D ◁ a X = θ (D ⊗ X) := by
  calc
    _ = (λ_ (D ⊗ X)).inv ≫ u ▷ (D ⊗ X) ≫ a (D ⊗ X) := by
      rw [act_tensor]
      unfold spun
      monoidal
    _ = _ := by rw [twistElement_act,Iso.inv_hom_id_assoc]

def close {Y D : C} (e : Y ⊗ D ⟶ 𝟙_ C) (f : D ⟶ D ⊗ A) : Y ⊗ D ⟶ A :=
  Y ◁ f ≫ (α_ _ _ _).inv ≫ e ▷ A ≫ (λ_ A).hom

omit [BraidedCategory C] in
theorem close_act {Y D : C} (e : Y ⊗ D ⟶ 𝟙_ C) (f : D ⟶ D ⊗ A) (X : C) :
    close k C e f ▷ X ≫ a X =
    (α_ _ _ _).hom ≫ Y ◁ (f ▷ X ≫ (α_ D A X).hom ≫ D ◁ a X) ≫
      (α_ _ _ _).inv ≫ e ▷ X ≫ (λ_ X).hom := by
  calc
    _ = (Y ◁ f ≫ (α_ _ _ _).inv) ▷ X ≫ (α_ _ _ _).hom ≫
        e ▷ (A ⊗ X) ≫ (𝟙_ C) ◁ a X ≫ (λ_ X).hom := by
      rw [leftUnitor_naturality]
      unfold close
      monoidal
    _ = _ := by
      rw [← whisker_exchange_assoc]
      monoidal

theorem mate_twist {Y D : C} (e : Y ⊗ D ⟶ 𝟙_ C) :
    Y ◁ θ D ≫ mate k C e ≫ t = close k C e (spun k C r D) := by
  apply act_ext k C
  intro X
  rw [close_act,spun_act,comp_whiskerRight,comp_whiskerRight,assoc,assoc,twist_act,
    ← assoc (mate k C e ▷ X),mate_act,r.tensor]
  have h : (θ D ⊗ₘ 𝟙 X) ≫ (doubleBraiding D X).hom =
      (doubleBraiding D X).hom ≫ (θ D ⊗ₘ 𝟙 X) := by
    let d : D ⟶ D := θ D
    change (d ⊗ₘ 𝟙 X) ≫ (β_ D X).hom ≫ (β_ X D).hom =
      ((β_ D X).hom ≫ (β_ X D).hom) ≫ (d ⊗ₘ 𝟙 X)
    rw [braiding_naturality_assoc,braiding_naturality,assoc]
  simp only [tensorHom_id] at h
  rw [MonoidalCategory.tensorHom_def,← assoc (doubleBraiding D X).hom,← h]
  simp only [assoc,Functor.id_obj]
  rw [← leftUnitor_naturality,← whisker_exchange_assoc e]
  monoidal

end CatLib.AdjointEnd
