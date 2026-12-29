/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:10:32 +08:00
-/
module

public import CatLib.Models.Ising.Classification
public import CatLib.FusionCategory.Grothendieck.ForgetRealization

/-! # Forgetful maps between Ising equivalence classes

The class maps forget the actual twists and braidings of the
representatives. The first has two-element fibers and the second has
four-element fibers. The formulas describe precisely which classes lie
in each fiber.
-/

@[expose] public section
noncomputable section
namespace CatLib.Ising
open CategoryTheory FusionTable
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "I" => RankThree.table_laws RankThree.Model.ising
abbrev TensorClass := Quotient (Realization.tensorSetoid.{1,0} ℂ I)
abbrev BraidedClass := Quotient (BraidedRealization.braidedSetoid.{1,0} ℂ I)
abbrev RibbonClass := Quotient (RibbonRealization.ribbonSetoid.{1,0} ℂ I)
local notation "U" => BraidedRealization.forgetBraiding ℂ I
local notation "V" => RibbonRealization.forgetRibbon ℂ I

/-- Forgetting braiding takes the sign of the charged representative. -/
theorem tensorClasses_forget (x : BraidedClass) :
    tensorClasses ((U) x) = (braidedClasses x).marking.sign := by
  induction x using Quotient.inductionOn with
  | _ P =>
    let := BraidedFusionCategory.ofExisting ℂ P.C
    exact Marking.sign_eq_charge_sign P.identification

/-- Forgetting the ribbon keeps the positive spin charge. -/
theorem braidedClasses_forget (x : RibbonClass) :
    braidedClasses ((V) x) = (ribbonClasses x).1 := by
  induction x using Quotient.inductionOn
  rfl

/-- Braided classes over a fixed tensor class are the charges of the
corresponding sign. -/
def braidedFiberClasses (x : TensorClass) :
    {y : BraidedClass // (U) y = x} ≃ {z : Charge // z.marking.sign = tensorClasses x} :=
  braidedClasses.subtypeEquiv fun y => by
    rw [← tensorClasses_forget, tensorClasses.injective.eq_iff]

/-- The two twists distinguish the ribbon classes above each braided class. -/
def ribbonFiberClasses (x : BraidedClass) : {y : RibbonClass // (V) y = x} ≃ Bool where
  toFun y := (ribbonClasses y.val).2
  invFun b := ⟨ribbonClasses.symm (braidedClasses x, b), by
    apply braidedClasses.injective
    rw [braidedClasses_forget, ribbonClasses.apply_symm_apply]⟩
  left_inv y := by
    apply Subtype.ext
    apply ribbonClasses.symm_apply_eq.mpr
    exact Prod.ext ((congrArg braidedClasses y.property.symm).trans
      (braidedClasses_forget y.val)) rfl
  right_inv b := congrArg Prod.snd (ribbonClasses.apply_symm_apply _)

theorem card_braided_fiber (x : TensorClass) : Nat.card {y : BraidedClass // (U) y = x} = 4 := by
  rw [Nat.card_congr (braidedFiberClasses x), card_sign_fiber]

theorem card_ribbon_fiber (x : BraidedClass) : Nat.card {y : RibbonClass // (V) y = x} = 2 := by
  rw [Nat.card_congr (ribbonFiberClasses x)]
  simp

end CatLib.Ising
