/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:06:27 +08:00
-/
module

public import CatLib.Classification.RankFive.RepAffine20.Tensor
public import CatLib.Classification.SingletonBraided
public import CatLib.Classification.BraidedModelResize

/-! # One tensor class for the affine rule and its lifts -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepAffine20
open CategoryTheory FusionTable
universe u v
set_option backward.isDefEq.respectTransparency false

local notation "laws" => table_laws Model.repAffine20

/-- A braiding exists on the specified realization, with its given tensor structure. -/
theorem braidable (P : Realization ℂ (table_laws .repAffine20)) : Nonempty (BraidedCategory P.C) :=
  (admits_symmetry P.table_eq).map fun s => s.toBraidedCategory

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

end CatLib.RankFive.RepAffine20
