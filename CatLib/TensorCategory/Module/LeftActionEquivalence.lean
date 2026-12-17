/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:42:14 +08:00
-/
module

public import CatLib.TensorCategory.Module.LeftActionFunctor
public import CatLib.TensorCategory.Module.ModuleEquivalence

/-! # A module equivalence induces an equivalence on internal modules -/

@[expose] public section
noncomputable section
namespace CatLib.LeftActionModules
open CategoryTheory MonoidalCategory MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N] (A : C) [MonObj A]

/-- Apply the functors and the unit and counit of the module equivalence
to left algebra modules. On carriers this acts by the original functor. -/
def mapEquivalence (E : ModuleEquivalence C M N) :
    LeftActionModules M A ≌ LeftActionModules N A :=
  CategoryTheory.Equivalence.mk (mapFunctor A E.toFunctor) (mapFunctor A E.inverse.toFunctor)
    (mapId A M ≪≫ (map A).mapIso E.unitIso ≪≫
      (mapComp A E.toModuleFunctor E.inverse.toModuleFunctor).symm)
    (mapComp A E.inverse.toModuleFunctor E.toModuleFunctor ≪≫
      (map A).mapIso E.counitIso ≪≫ (mapId A N).symm)

end CatLib.LeftActionModules
