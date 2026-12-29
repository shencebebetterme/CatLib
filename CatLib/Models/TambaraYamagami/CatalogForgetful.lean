/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:54:49 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.CatalogClasses

/-! # Forgetful maps on Tambara–Yamagami classes

Forgetting the braiding forgets the quadratic exchange parameters.
Forgetting the ribbon has precisely two choices on each braided class,
even after quotienting by braided autoequivalences. -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.CatalogRow
open CategoryTheory FusionTable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {n : ℕ} {t : FusionTable n} {u d} {h : t.Laws u d} (R : CatalogRow A h)

local notation "U" => BraidedRealization.forgetBraiding ℂ h
local notation "V" => RibbonRealization.forgetRibbon ℂ h

theorem tensorClasses_forget (x : BraidedClass h) :
    R.tensorClasses ((U) x) = BraidedData.forget (R.braidedClasses x) := by
  induction x using Quotient.inductionOn
  rfl

theorem braidedClasses_forget (x : RibbonClass h) :
    R.braidedClasses ((V) x) = (R.ribbonClasses x).1 := by
  induction x using Quotient.inductionOn
  rfl

/-- The fiber on actual equivalence classes is the fiber on isometry classes. -/
def braidedFiber (x : TensorClass h) :
    {y : BraidedClass h // (U) y = x} ≃
      {z : BraidedData.Classes A // BraidedData.forget z = R.tensorClasses x} :=
  R.braidedClasses.subtypeEquiv fun y => by
    rw [← R.tensorClasses_forget,R.tensorClasses.injective.eq_iff]

include R in
theorem forgetBraiding_surjective (a : ∀ x : A, x+x=0) :
    Function.Surjective ((U) : BraidedClass h → TensorClass h) := by
  intro x
  obtain ⟨z,e⟩ := BraidedData.forget_surjective a (R.tensorClasses x)
  obtain ⟨y,hy⟩ := (R.braidedFiber x).symm ⟨z,e⟩
  exact ⟨y,hy⟩

include R in
def ribbonFiber (x : BraidedClass h) : {y : RibbonClass h // (V) y = x} ≃ TwistSign where
  toFun y := (R.ribbonClasses y.val).2
  invFun s := ⟨R.ribbonClasses.symm (R.braidedClasses x,s),by
    apply R.braidedClasses.injective
    rw [R.braidedClasses_forget,R.ribbonClasses.apply_symm_apply]⟩
  left_inv y := by
    apply Subtype.ext
    apply R.ribbonClasses.symm_apply_eq.mpr
    exact Prod.ext ((congrArg R.braidedClasses y.property.symm).trans
      (R.braidedClasses_forget y.val)) rfl
  right_inv s := congrArg Prod.snd (R.ribbonClasses.apply_symm_apply _)

include R in
theorem card_ribbon_fiber (x : BraidedClass h) :
    Nat.card {y : RibbonClass h // (V) y = x} = 2 :=
  (Nat.card_congr (R.ribbonFiber x)).trans card_twistSign

include R in
theorem card_ribbon_classes :
    Nat.card (RibbonClass h) = Nat.card (BraidedClass h) * 2 := by
  rw [Nat.card_congr R.ribbonClasses,Nat.card_prod,card_twistSign,
    Nat.card_congr R.braidedClasses]

end CatLib.TambaraYamagami.CatalogRow
