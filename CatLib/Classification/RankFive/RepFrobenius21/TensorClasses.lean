/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:12:41 +08:00
-/
module

public import CatLib.Classification.RankFive.RepFrobenius21.Tensor
public import CatLib.Classification.BraidedModelResize
public import CatLib.Classification.SingletonBraided

/-! # Classes and forgetful maps for the order-twenty-one rule

The fixed symmetry gives a braiding on every tensor realization.
All choices below are counted modulo tensor autoequivalence. The
object and morphism universes of the realization are arbitrary.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepFrobenius21
open CategoryTheory FusionTable
universe u v
set_option backward.isDefEq.respectTransparency false
local notation "laws" => table_laws Model.repFrobenius21

theorem braidable (P : Realization ℂ (table_laws .repFrobenius21)) :
    Nonempty (BraidedCategory P.C) :=
  (admits_symmetry P.table_eq).map fun s => s.toBraidedCategory

/-- The unique tensor class is represented by the ordinary representation category. -/
def tensorClasses : Quotient (Realization.tensorSetoid.{u,v} ℂ laws) ≃ Unit :=
  (BraidedModels.resize.{u,v} models).tensorClasses braidable

theorem card_tensor : Nat.card (Quotient (Realization.tensorSetoid.{u,v} ℂ laws)) = 1 :=
  (Nat.card_congr tensorClasses).trans (by simp)

theorem forgetBraiding_bijective :
    Function.Bijective (BraidedRealization.forgetBraiding.{u,v} ℂ laws) :=
  (BraidedModels.resize.{u,v} models).forgetBraiding_bijective braidable

theorem card_braidings (P : Realization.{u,v} ℂ laws) :
    Nat.card (Quotient P.braidingSetoid) = 1 :=
  ((BraidedModels.resize.{u,v} models).card_braidings braidable P).trans (by simp)

theorem card_ribbon_choices (P : Realization.{u,v} ℂ laws) :
    Nat.card (Quotient P.ribbonChoiceSetoid) = 1 :=
  ((BraidedModels.resize.{u,v} models).card_ribbon_choices braidable support P).trans (by simp)

end CatLib.RankFive.RepFrobenius21
