/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:29:15 +08:00
-/
module

public import CatLib.FusionCategory.ModuleCoinduction.Adjunction
public import CatLib.TwoCategory.Modules.Relative.Translations
public import CatLib.TensorCategory.Module.BimoduleFunctorLinear

/-! # Coinduction of a right module functor

Using the interchange of the two actions, the universal evaluation family
inherits a right lineator. Its equations follow by testing against each
component of that family.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleCoinduction
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  MonoidalRightAction.monoidalOppositeRightAction

variable (C D : Type*) [Category* C] [Category* D] [FusionCategory ℂ C] [MonoidalCategory D]
  [Fintype (SimpleClass C)]
  {M N : Type*} [Category* M] [Category* N] [Abelian M] [Abelian N] [Linear ℂ M] [Linear ℂ N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [LinearModuleCategory C M ℂ] [LinearModuleCategory C N ℂ]
  [MonoidalRightAction D M] [MonoidalRightAction D N]
  [bM : BimoduleCategory C D M] [bN : BimoduleCategory C D N]
  (F : ModuleFunctor Dᴹᵒᵖ M N) [F.toFunctor.Additive] [F.toFunctor.Linear ℂ]

local notation "U" => F.toFunctor
local notation "R" => MonoidalRightAction.actionRight
local notation "A" => obj C F.toFunctor
local notation "V" => ev C F.toFunctor

def right (Y : D) (m : M) : A m ⊙ᵣ Y ⟶ A (m ⊙ᵣ Y) :=
  lift C U (m := m ⊙ᵣ Y) (fun X =>
    μₗ (R N Y) X (A m) ≫ V m X ⊵ᵣ Y ≫ μₗ U (mop Y) (X ⊙ₗ m) ≫
      (U).map (δₗ (R M Y) X m)) (by
    intro X Z g
    erw [μₗ_naturality_left_assoc (R N Y) g (A m),Category.assoc,Category.assoc,Category.assoc]
    change _ ≫ (g ⊵ₗ A m) ⊵ᵣ Y ≫ V m Z ⊵ᵣ Y ≫ _ = _
    rw [← MonoidalRightAction.comp_actionHomLeft_assoc]
    rw [ev_nat,MonoidalRightAction.comp_actionHomLeft,Category.assoc]
    erw [μₗ_naturality_right_assoc U (mop Y) (g ⊵ₗ m)]
    erw [← (U).map_comp,← (U).map_comp,δₗ_naturality_left (R M Y) g m]
    rfl)

@[reassoc] theorem right_ev (Y : D) (m : M) (X : C) :
    X ⊴ₗ right C D F Y m ≫ V (m ⊙ᵣ Y) X =
    μₗ (R N Y) X (A m) ≫ V m X ⊵ᵣ Y ≫ μₗ U (mop Y) (X ⊙ₗ m) ≫
      (U).map (δₗ (R M Y) X m) := by
  unfold right
  rw [← app,lift,Equiv.apply_symm_apply]

@[instance_reducible] def rightLax : (functor C U).LaxLeftLinear Dᴹᵒᵖ where
  μₗ Y m := right C D F Y.unmop m
  μₗ_naturality_left {Y Z} g m := by
    apply ext C U
    intro X
    change X ⊴ₗ (A m ⊴ᵣ g.unmop ≫ right C D F Z.unmop m) ≫ V (m ⊙ᵣ Z.unmop) X =
      X ⊴ₗ (right C D F Y.unmop m ≫ map C U (m ⊴ᵣ g.unmop)) ≫ V (m ⊙ᵣ Z.unmop) X
    simp only [actionHomRight_comp,Category.assoc,right_ev,map_ev',right_ev_assoc]
    let := bM.flipTranslation X
    erw [← reassoc_of% (bN.naturality g.unmop X (A m)),
      MonoidalRightAction.action_exchange_assoc (V m X) g.unmop,
      μₗ_naturality_left_assoc U g (X ⊙ₗ m),← (U).map_comp,← (U).map_comp,
      μₗ_naturality_left (actionLeft M X) g m]
    rfl
  μₗ_naturality_right Y {m n} f := by
    apply ext C U
    intro X
    change X ⊴ₗ (map C U f ⊵ᵣ Y.unmop ≫ right C D F Y.unmop n) ≫ V (n ⊙ᵣ Y.unmop) X =
      X ⊴ₗ (right C D F Y.unmop m ≫ map C U (f ⊵ᵣ Y.unmop)) ≫ V (n ⊙ᵣ Y.unmop) X
    simp only [actionHomRight_comp,Category.assoc,right_ev,map_ev',right_ev_assoc]
    erw [μₗ_naturality_right_assoc (R N Y.unmop) X (map C U f),
      ← MonoidalRightAction.comp_actionHomLeft_assoc (X ⊴ₗ map C U f) (V n X)]
    rw [map_ev',MonoidalRightAction.comp_actionHomLeft,Category.assoc]
    erw [μₗ_naturality_right_assoc U Y (X ⊴ₗ f), ← (U).map_comp, ← (U).map_comp,
      δₗ_naturality_right (R M Y.unmop) X f]
    rfl
  μₗ_associativity Y Z m := by
    apply ext C U
    intro X
    change X ⊴ₗ (right C D F (Z.unmop ⊗ Y.unmop) m ≫ map C U (αᵣ m Z.unmop Y.unmop).hom) ≫ V ((m ⊙ᵣ Z.unmop) ⊙ᵣ Y.unmop) X =
      X ⊴ₗ ((αᵣ (A m) Z.unmop Y.unmop).hom ≫ right C D F Z.unmop m ⊵ᵣ Y.unmop ≫
        right C D F Y.unmop (m ⊙ᵣ Z.unmop)) ≫ V ((m ⊙ᵣ Z.unmop) ⊙ᵣ Y.unmop) X
    simp only [actionHomRight_comp,Category.assoc,right_ev,map_ev',right_ev_assoc]
    erw [μₗ_naturality_right_assoc (R N Y.unmop) X (right C D F Z.unmop m),
      ← MonoidalRightAction.comp_actionHomLeft_assoc (X ⊴ₗ right C D F Z.unmop m)
        (V (m ⊙ᵣ Z.unmop) X)]
    rw [right_ev, ← (U).map_comp,bM.interchange_assoc_inv,(U).map_comp]
    erw [μₗ_associativity_assoc U Y Z (X ⊙ₗ m)]
    simp only [MonoidalRightAction.comp_actionHomLeft,Category.assoc,Functor.map_comp]
    erw [μₗ_naturality_right_assoc U Y (δₗ (R M Z.unmop) X m)]
    rw [MonoidalRightAction.actionHomLeft_tensor_assoc,← Category.assoc,
      bN.interchange_assoc_hom]
    erw [Iso.inv_hom_id_assoc (αᵣ _ _ _)]
    simp only [Category.assoc]
    rfl
  μₗ_unitality m := by
    apply ext C U
    intro X
    change X ⊴ₗ (ρᵣ[D] (A m)).hom ≫ _ =
      X ⊴ₗ (right C D F (𝟙_ D) m ≫ map C U (ρᵣ[D] m).hom) ≫ _
    simp only [actionHomRight_comp,Category.assoc,right_ev_assoc,map_ev']
    rw [← (U).map_comp, ← bM.unit, δₗ_comp_μₗ_assoc]
    erw [← μₗ_unitality U (X ⊙ₗ m),← MonoidalRightAction.actionUnitIso_hom_naturality,
      ← Category.assoc,bN.unit]

end CatLib.ModuleCoinduction
