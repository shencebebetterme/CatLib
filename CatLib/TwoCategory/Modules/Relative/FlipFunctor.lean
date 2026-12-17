/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:23:16 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Flip
public import CatLib.TensorCategory.Module.BimoduleFunctorLinear

/-! # Reversing the two actions of a bimodule functor

Exchanging the two lineators and inverting both interchange maps
realizes the equivalence between bimodule functor categories. The
underlying linear functors and natural transformations are unchanged.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction BimoduleFlip
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  MonoidalRightAction.monoidalOppositeRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C D M N : Type*} [Category* C] [Category* D] [Category* M] [Category* N]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M]
  [MonoidalLeftAction C N]

namespace ModuleFunctor
/-- Change the acting tensor category by reversing its tensor twice. -/
def mopMop (F : ModuleFunctor C M N) : ModuleFunctor Cᴹᵒᵖᴹᵒᵖ M N where
  toFunctor := F.toFunctor
  linear := {
    μₗ X m := μₗ F.toFunctor X.unmop.unmop m
    δₗ X m := δₗ F.toFunctor X.unmop.unmop m
    μₗ_naturality_left f m := μₗ_naturality_left F.toFunctor f.unmop.unmop m
    μₗ_naturality_right X {_ _} f := μₗ_naturality_right F.toFunctor X.unmop.unmop f
    μₗ_associativity X Y m := μₗ_associativity F.toFunctor X.unmop.unmop Y.unmop.unmop m
    μₗ_unitality m := μₗ_unitality (C := C) F.toFunctor m
    δₗ_naturality_left f m := δₗ_naturality_left F.toFunctor f.unmop.unmop m
    δₗ_naturality_right X {_ _} f := δₗ_naturality_right F.toFunctor X.unmop.unmop f
    δₗ_associativity X Y m := δₗ_associativity F.toFunctor X.unmop.unmop Y.unmop.unmop m
    δₗ_unitality_inv m := δₗ_unitality_inv (C := C) F.toFunctor m
    μₗ_comp_δₗ X m := μₗ_comp_δₗ F.toFunctor X.unmop.unmop m
    δₗ_comp_μₗ X m := δₗ_comp_μₗ F.toFunctor X.unmop.unmop m }

/-- Change the action back from the twice reversed tensor category. -/
def unmopMop (F : ModuleFunctor Cᴹᵒᵖᴹᵒᵖ M N) : ModuleFunctor C M N where
  toFunctor := F.toFunctor
  linear := {
    μₗ X m := μₗ F.toFunctor (mop (mop X)) m
    δₗ X m := δₗ F.toFunctor (mop (mop X)) m
    μₗ_naturality_left f m := μₗ_naturality_left F.toFunctor f.mop.mop m
    μₗ_naturality_right X {_ _} f := μₗ_naturality_right F.toFunctor (mop (mop X)) f
    μₗ_associativity X Y m := μₗ_associativity F.toFunctor (mop (mop X)) (mop (mop Y)) m
    μₗ_unitality m := μₗ_unitality (C := Cᴹᵒᵖᴹᵒᵖ) F.toFunctor m
    δₗ_naturality_left f m := δₗ_naturality_left F.toFunctor f.mop.mop m
    δₗ_naturality_right X {_ _} f := δₗ_naturality_right F.toFunctor (mop (mop X)) f
    δₗ_associativity X Y m := δₗ_associativity F.toFunctor (mop (mop X)) (mop (mop Y)) m
    δₗ_unitality_inv m := δₗ_unitality_inv (C := Cᴹᵒᵖᴹᵒᵖ) F.toFunctor m
    μₗ_comp_δₗ X m := μₗ_comp_δₗ F.toFunctor (mop (mop X)) m
    δₗ_comp_μₗ X m := δₗ_comp_μₗ F.toFunctor (mop (mop X)) m }

end ModuleFunctor

variable [MonoidalRightAction D M] [MonoidalRightAction D N]
  [BimoduleCategory C D M] [BimoduleCategory C D N]

namespace BimoduleFunctor

local notation "R" => MonoidalRightAction.actionRight

/-- Exchange the actions and both lineators. -/
def flip (F : BimoduleFunctor C D M N) : BimoduleFunctor Dᴹᵒᵖ Cᴹᵒᵖ M N where
  toModuleFunctor := F.asRight
  rightLinear := F.toModuleFunctor.mopMop.linear
  interchange Y m X := by
    let x := X.unmop
    let y := Y.unmop
    change δₗ (R N y) x (F.toFunctor.obj m) ≫ x ⊴ₗ μₗ F.toFunctor (mop y) m ≫
        μₗ F.toFunctor x (m ⊙ᵣ y) =
      μₗ F.toFunctor x m ⊵ᵣ y ≫ μₗ F.toFunctor (mop y) (x ⊙ₗ m) ≫
        F.toFunctor.map (δₗ (R M y) x m)
    apply (cancel_epi (μₗ (R N y) x (F.toFunctor.obj m))).mp
    erw [μₗ_comp_δₗ_assoc, reassoc_of% (F.interchange x m y), ← F.toFunctor.map_comp, μₗ_comp_δₗ,
      F.toFunctor.map_id (x ⊙ₗ (R M y).obj m), Category.comp_id]

/-- Undo the exchange of lineators. -/
def unflip (F : BimoduleFunctor Dᴹᵒᵖ Cᴹᵒᵖ M N) : BimoduleFunctor C D M N where
  toModuleFunctor := F.asRight.unmopMop
  rightLinear := F.linear
  interchange X m Y := F.flip.interchange (mop (mop X)) m (mop (mop Y))

variable (k : Type*) [Field k] [Preadditive N] [Linear k N]
  [∀ X : C, (MonoidalLeftAction.actionLeft N X).Additive] [∀ Y : D, (R N Y).Additive]
  [∀ X : C, (MonoidalLeftAction.actionLeft N X).Linear k]
  [∀ Y : D, (R N Y).Linear k]

local instance addFlipLeft (Y : Dᴹᵒᵖ) : (MonoidalLeftAction.actionLeft N Y).Additive :=
  inferInstanceAs (R N Y.unmop).Additive

local instance addFlipRight (X : Cᴹᵒᵖ) : (R N X).Additive :=
  inferInstanceAs (MonoidalLeftAction.actionLeft N X.unmop).Additive

local instance linFlipLeft (Y : Dᴹᵒᵖ) : (MonoidalLeftAction.actionLeft N Y).Linear k :=
  inferInstanceAs ((R N Y.unmop).Linear k)

local instance linFlipRight (X : Cᴹᵒᵖ) : (R N X).Linear k :=
  inferInstanceAs ((MonoidalLeftAction.actionLeft N X.unmop).Linear k)

/-- Reversal identifies the two spaces of simultaneous transformations. -/
def flipHom (F : BimoduleFunctor C D M N) (G : BimoduleFunctor Dᴹᵒᵖ Cᴹᵒᵖ M N) :
    (F ⟶ G.unflip) ≃ₗ[k] (F.flip ⟶ G) where
  toFun a := ⟨a.hom, a.right, fun X m => a.left X.unmop.unmop m⟩
  invFun b := ⟨b.hom, fun X m => b.right (mop (mop X)) m, b.left⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The dual direction on simultaneous transformations. -/
def unflipHom (F : BimoduleFunctor Dᴹᵒᵖ Cᴹᵒᵖ M N) (G : BimoduleFunctor C D M N) :
    (F.unflip ⟶ G) ≃ₗ[k] (F ⟶ G.flip) where
  toFun a := ⟨a.hom, a.right, fun X m => a.left X.unmop.unmop m⟩
  invFun b := ⟨b.hom, fun X m => b.right (mop (mop X)) m, b.left⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end BimoduleFunctor

namespace ModuleFunctor

variable (k : Type*) [Field k] [Preadditive N] [Linear k N]
  [∀ X : C, (MonoidalLeftAction.actionLeft N X).Additive]
  [∀ X : C, (MonoidalLeftAction.actionLeft N X).Linear k]

local instance addMopTwice (X : Cᴹᵒᵖᴹᵒᵖ) : (MonoidalLeftAction.actionLeft N X).Additive :=
  inferInstanceAs (MonoidalLeftAction.actionLeft N X.unmop.unmop).Additive

local instance linMopTwice (X : Cᴹᵒᵖᴹᵒᵖ) : (MonoidalLeftAction.actionLeft N X).Linear k :=
  inferInstanceAs ((MonoidalLeftAction.actionLeft N X.unmop.unmop).Linear k)

/-- The double reversal preserves module transformation spaces. -/
def mopMopHom (F G : ModuleFunctor C M N) :
    (F ⟶ G) ≃ₗ[k] (F.mopMop ⟶ G.mopMop) where
  toFun a := ⟨a.hom, fun X m => a.comm X.unmop.unmop m⟩
  invFun b := ⟨b.hom, fun X m => b.comm (mop (mop X)) m⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end ModuleFunctor
end CatLib
