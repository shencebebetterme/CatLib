/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:38:19 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleReverse

/-! # Reversal of actions over the monoidal opposite

A module functor over the twice reversed tensor category acts by its original
underlying functor. The same construction undoes reversal of a bimodule
category, with the middle isomorphism inverted.
-/

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:23:16 +08:00
-/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open Functor.LaxRightLinear Functor.OplaxRightLinear Functor.RightLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  MonoidalRightAction.monoidalOppositeRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- View a left linear functor as right linear over the reversed tensor category. -/
@[instance_reducible] def ModuleFunctor.flipLeftLinear (C : Type*) [Category* C] [MonoidalCategory C]
    {M P : Type*} [Category* M] [Category* P] [MonoidalLeftAction C M] [MonoidalLeftAction C P]
    (F : M ⥤ P) [F.LeftLinear C] : F.RightLinear Cᴹᵒᵖ where
  μᵣ m x := μₗ F x.unmop m
  δᵣ m x := δₗ F x.unmop m
  μᵣ_naturality_left f x := μₗ_naturality_right F x.unmop f
  μᵣ_naturality_right m {_ _} f := μₗ_naturality_left F f.unmop m
  μᵣ_associativity m x y := μₗ_associativity F y.unmop x.unmop m
  μᵣ_unitality m := μₗ_unitality (C := C) F m
  δᵣ_naturality_left f x := δₗ_naturality_right F x.unmop f
  δᵣ_naturality_right m {_ _} f := δₗ_naturality_left F f.unmop m
  δᵣ_associativity m x y := δₗ_associativity F y.unmop x.unmop m
  δᵣ_unitality_inv m := δₗ_unitality_inv (C := C) F m
  μᵣ_comp_δᵣ m x := μₗ_comp_δₗ F x.unmop m
  δᵣ_comp_μᵣ m x := δₗ_comp_μₗ F x.unmop m

variable {C D M N : Type*} [Category* C] [Category* D] [Category* M] [Category* N]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M]
  [MonoidalLeftAction C N]

namespace ModuleFunctor
/-- Change the acting tensor category by reversing its tensor twice. -/
def mopMop (F : ModuleFunctor C M N) : ModuleFunctor Cᴹᵒᵖᴹᵒᵖ M N :=
  letI := ModuleFunctor.flipLeftLinear C F.toFunctor
  ofRightLinear Cᴹᵒᵖ F.toFunctor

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

@[simp] theorem unmopMop_mopMop (F : ModuleFunctor C M N) : F.mopMop.unmopMop = F := rfl

@[simp] theorem mopMop_unmopMop (F : ModuleFunctor Cᴹᵒᵖᴹᵒᵖ M N) :
    F.unmopMop.mopMop = F := rfl

end ModuleFunctor

namespace BimoduleCategory

variable [MonoidalRightAction D M]

/-- Recover a bimodule category from a reversed action. -/
@[instance_reducible] def unreverse (b : BimoduleCategory Dᴹᵒᵖ Cᴹᵒᵖ M) :
    BimoduleCategory C D M where
  translation Y := (b.reverse.rightTranslations.obj (mop (mop Y))).unmopMop.linear
  naturality f X m := b.reverse.naturality f.mop.mop (mop (mop X)) m
  tensor X m Y Z := b.reverse.tensor (mop (mop X)) m (mop (mop Y)) (mop (mop Z))
  unit X m := b.reverse.unit (mop (mop X)) m

@[simp] theorem unreverse_reverse (b : BimoduleCategory C D M) :
    b.reverse.unreverse = b := rfl

@[simp] theorem reverse_unreverse (b : BimoduleCategory Dᴹᵒᵖ Cᴹᵒᵖ M) :
    b.unreverse.reverse = b := rfl

end BimoduleCategory
end CatLib
