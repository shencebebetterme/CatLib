/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:48:07 +08:00
-/
module

public import CatLib.Classification.RankFive.RepA5.Choices
public import CatLib.Classification.SingletonBraided
public import CatLib.Classification.BraidedModelResize

/-! # The tensor class of the ordinary alternating group of degree five -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepA5
open CategoryTheory FusionTable
universe u v
set_option backward.isDefEq.respectTransparency false

local notation "laws" => table_laws Model.repA5

theorem braidable (P : Realization ℂ laws) : Nonempty (BraidedCategory P.C) :=
  (admits_symmetry P.table_eq).map fun s => s.toBraidedCategory

/-- All tensor realizations form one class, represented by Rep(A₅). -/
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

end CatLib.RankFive.RepA5
