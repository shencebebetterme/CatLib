/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:53:00 +08:00
-/
module

public import CatLib.TensorCategory.Module.LineatorTransport
public import CatLib.TensorCategory.Module.BimoduleFunctors

/-!
# Transporting bimodule functors along right module isomorphisms

An identification of the underlying right module functors transports
the left module structure and preserves interchange.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleFunctor
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C D M N : Type*} [Category* C] [Category* D] [Category* M] [Category* N]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [MonoidalRightAction D M] [MonoidalRightAction D N] [BimoduleCategory C D M] [BimoduleCategory C D N]
  (F : BimoduleFunctor C D M N)
local notation "R" => MonoidalRightAction.actionRight

/-- Interchange can be checked after a natural isomorphism respecting both actions. -/
theorem interchange_of_iso {J : M ⥤ N} [J.LeftLinear C] [J.LeftLinear Dᴹᵒᵖ]
    (e : J ≅ F.toFunctor) (l : IsModuleNatTrans C e.hom) (r : IsModuleNatTrans Dᴹᵒᵖ e.hom)
    (X : C) (m : M) (Y : D) :
    μₗ (R N Y) X (J.obj m) ≫ μₗ J X m ⊵ᵣ Y ≫ μₗ J (mop Y) (X ⊙ₗ m) =
      X ⊴ₗ μₗ J (mop Y) m ≫ μₗ J X (m ⊙ᵣ Y) ≫ J.map (μₗ (R M Y) X m) := by
  apply (cancel_mono (e.hom.app ((X ⊙ₗ m) ⊙ᵣ Y))).mp
  simp only [Category.assoc]
  erw [r, e.hom.naturality, reassoc_of% l, ← MonoidalRightAction.comp_actionHomLeft_assoc,
    l, MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, r, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  erw [← μₗ_naturality_right_assoc (R N Y) X (e.hom.app m), F.interchange]
  rfl

variable {J : ModuleFunctor Dᴹᵒᵖ M N} (e : J ≅ F.asRight)

/-- Install the transported lineator on the given right module functor. -/
@[instance_reducible] def leftOnRight : J.toFunctor.LeftLinear C :=
  ModuleFunctor.transportLinear C (F := F.toFunctor) (ModuleFunctor.forget.mapIso e).symm

theorem leftOnRight_comm :
    letI := F.leftOnRight e
    IsModuleNatTrans C (F := J.toFunctor) (G := F.toFunctor) (ModuleFunctor.forget.mapIso e).hom := by
  intro X m
  let i := ModuleFunctor.forget.mapIso e
  change (X ⊴ₗ i.hom.app m ≫ μₗ F.toFunctor X m ≫ i.inv.app (X ⊙ₗ m)) ≫
    i.hom.app (X ⊙ₗ m) = _
  erw [Category.assoc, Category.assoc, i.inv_hom_id_app, Category.comp_id]

/-- Replacing the underlying right module functor keeps the prescribed right lineator. -/
def overRight : BimoduleFunctor C D M N := by
  letI := F.leftOnRight e
  exact { toFunctor := J.toFunctor
          interchange := F.interchange_of_iso (ModuleFunctor.forget.mapIso e)
            (F.leftOnRight_comm e) e.hom.comm }

/-- The original right module comparison now respects both actions. -/
def overRightIso : F.overRight e ≅ F :=
  isoMk (ModuleFunctor.forget.mapIso e) (F.leftOnRight_comm e) e.hom.comm

end CatLib.BimoduleFunctor
