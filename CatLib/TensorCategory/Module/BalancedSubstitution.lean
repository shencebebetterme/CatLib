/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:47:21 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedLift
public import CatLib.TensorCategory.Module.BalancedSlices

/-! # Full faithfulness of substitution in balanced pairings -/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped CategoryTheory.Prod MonoidalRightAction MonoidalLeftAction
open BifunctorSubstitution Functor.LaxLeftLinear
set_option maxHeartbeats 650000
variable {A B C M V : Type*} [Category* A] [Category* B] [Category* C] [Category* M] [Category* V]
    [MonoidalCategory A] [MonoidalRightAction A B] [MonoidalLeftAction A C]
    [MonoidalLeftAction A M]
set_option backward.isDefEq.respectTransparency false

variable (S : BalancedBifunctor A B C V)

variable (M) in
/-- Substitute a module functor into the second argument of a balanced pairing. -/
def substituteModule : ModuleFunctor A M C ⥤ BalancedBifunctor A B M V where
  obj F := S.pullLeft F
  map α := S.pullLeftMap α
  map_id F := Hom.ext ((substitute M S.toFunctor).map_id F.toFunctor)
  map_comp α β := Hom.ext ((substitute M S.toFunctor).map_comp α.hom β.hom)

variable [(family S.toFunctor).Faithful]

instance substituteModule_faithful : (S.substituteModule M).Faithful where
  map_injective {F G} α β h := by
    apply ModuleFunctor.Hom.ext
    apply (substitute M S.toFunctor).map_injective
    exact congrArg (fun f => forget.map f) h

theorem module_of_balanced {F G : ModuleFunctor A M C} (α : F.toFunctor ⟶ G.toFunctor)
    (β : S.pullLeft F ⟶ S.pullLeft G)
    (eq : (substitute M S.toFunctor).map α = β.hom) :
    IsModuleNatTrans A α := by
  intro a m
  apply S.map_second_ext
  intro b
  apply (cancel_epi (S.balance b a (F.toFunctor.obj m)).hom).mp
  have comm := β.comm b a m
  rw [← eq] at comm
  have w := S.balance_natural_second b (𝟙 a) (α.app m)
  simp only [id_actionHom,MonoidalRightAction.actionHom_id,MonoidalRightAction.id_actionHomLeft] at w
  rw [map_second_comp,map_second_comp,reassoc_of% w,← Category.assoc]
  exact comm

instance substituteModule_full [(family S.toFunctor).Full] : (S.substituteModule M).Full where
  map_surjective {F G} β := by
    obtain ⟨α,h⟩ := (substitute M S.toFunctor).map_surjective
      (X := F.toFunctor) (Y := G.toFunctor) β.hom
    exact ⟨⟨α,S.module_of_balanced α β h⟩,Hom.ext h⟩
end CatLib.BalancedBifunctor
