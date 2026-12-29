/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:09:35 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Klein.Braided
public import CatLib.Models.TambaraYamagami.CatalogBraidings
public import CatLib.Models.TambaraYamagami.CatalogForgetful

/-! # The Klein four-group row of the rank-five catalog

There are four tensor classes, twenty braided classes and forty ribbon
classes. Each class has a concrete graded model. The two alternating
tensor categories admit four braided classes each, and the two
nonalternating ones admit six each. On the fixed category there are
eight braidings in either case. -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Klein
open FusionTable CatalogRow
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

local notation "T" => RankFive.table_laws RankFive.Model.tyKlein
local notation "U" => BraidedRealization.forgetBraiding ℂ T
local notation "V" => RibbonRealization.forgetRibbon ℂ T

abbrev RibbonLabel := BraidedLabel × TwistSign

/-- Independent signs for the tensor normalization, exchange root and twist. -/
def ribbonSigns : ((Shape × ℤˣ) × ℤˣ) × ℤˣ ≃ RibbonLabel :=
  Equiv.prodCongr braidedSigns (signedRoots one_ne_zero)

def tensorModel (t : TensorLabel) : Realization.{1,0} ℂ T :=
  kleinFourRow.tensorModel (tensorData t)

def braidedModel (p : BraidedLabel) : BraidedRealization.{1,0} ℂ T :=
  kleinFourRow.braidedModel (braidedData p)

def ribbonModel (r : RibbonLabel) : RibbonRealization.{1,0} ℂ T :=
  kleinFourRow.ribbonModel (braidedData r.1) r.2

/-- Every realization, in any universe, is tensor equivalent to exactly
one of the four standard models. -/
theorem existsUnique_tensor (P : Realization ℂ T) :
    ∃! t, TensorCategory.IsTensorEquivalent ℂ P.C (tensorModel t).C :=
  kleinFourRow.existsUnique_tensor P tensorData tensor_bijective

theorem existsUnique_braided (P : BraidedRealization ℂ T) :
    ∃! p, TensorCategory.IsBraidedEquivalent ℂ P.C (braidedModel p).C :=
  kleinFourRow.existsUnique_braided P braidedData braided_bijective

theorem existsUnique_ribbon (P : RibbonRealization ℂ T) :
    ∃! r, TensorCategory.IsRibbonEquivalent ℂ P.ribbon.θ (ribbonModel r).ribbon.θ :=
  kleinFourRow.existsUnique_ribbon P braidedData braided_bijective

def tensorClasses : TensorClass T ≃ TensorLabel := kleinFourRow.tensorClasses.trans tensorLabels.symm

def braidedClasses : BraidedClass T ≃ BraidedLabel :=
  kleinFourRow.braidedClasses.trans braidedLabels.symm

def ribbonClasses : RibbonClass T ≃ RibbonLabel :=
  kleinFourRow.ribbonClasses.trans (Equiv.prodCongr braidedLabels.symm (Equiv.refl _))

@[simp] theorem tensorClasses_model (t : TensorLabel) :
    tensorClasses (Quotient.mk _ (tensorModel t)) = t :=
  tensorLabels.symm_apply_eq.mpr (kleinFourRow.tensorInvariant_model (tensorData t))

@[simp] theorem braidedClasses_model (p : BraidedLabel) :
    braidedClasses (Quotient.mk _ (braidedModel p)) = p :=
  braidedLabels.symm_apply_eq.mpr (kleinFourRow.braidedInvariant_model (braidedData p))

@[simp] theorem ribbonClasses_model (r : RibbonLabel) :
    ribbonClasses (Quotient.mk _ (ribbonModel r)) = r :=
  (Equiv.prodCongr braidedLabels (Equiv.refl TwistSign)).symm_apply_eq.mpr
    (kleinFourRow.ribbonInvariant_model (braidedData r.1) r.2)

theorem tensor_iff (t u : TensorLabel) :
    TensorCategory.IsTensorEquivalent ℂ (tensorModel t).C (tensorModel u).C ↔ t = u := by
  rw [← Realization.tensorSetoid_iff,← Quotient.eq,← tensorClasses.injective.eq_iff,
    tensorClasses_model,tensorClasses_model]

theorem braided_iff (p q : BraidedLabel) :
    TensorCategory.IsBraidedEquivalent ℂ (braidedModel p).C (braidedModel q).C ↔ p = q := by
  rw [← BraidedRealization.braidedSetoid_iff,← Quotient.eq,← braidedClasses.injective.eq_iff,
    braidedClasses_model,braidedClasses_model]

theorem ribbon_iff (r s : RibbonLabel) :
    TensorCategory.IsRibbonEquivalent ℂ (ribbonModel r).ribbon.θ (ribbonModel s).ribbon.θ ↔
      r = s := by
  rw [← RibbonRealization.ribbonSetoid_iff,← Quotient.eq,← ribbonClasses.injective.eq_iff,
    ribbonClasses_model,ribbonClasses_model]

theorem tensorClasses_forget (p : BraidedClass T) :
    tensorClasses ((U) p) = underlying (braidedClasses p) := by
  apply tensorLabels.injective
  rw [tensorClasses,Equiv.trans_apply,Equiv.apply_symm_apply,kleinFourRow.tensorClasses_forget,
    ← forget_labels,braidedClasses,Equiv.trans_apply,Equiv.apply_symm_apply]

theorem braidedClasses_forget (r : RibbonClass T) :
    braidedClasses ((V) r) = (ribbonClasses r).1 := by
  rw [braidedClasses,Equiv.trans_apply,kleinFourRow.braidedClasses_forget]
  rfl

theorem card_classes :
    Nat.card (TensorClass T) = 4 ∧ Nat.card (BraidedClass T) = 20 ∧
      Nat.card (RibbonClass T) = 40 := by
  rw [kleinFourRow.card_ribbon_classes,Nat.card_congr braidedClasses,card_braidedLabel,
    Nat.card_congr tensorClasses,Nat.card_eq_fintype_card]
  decide

/-- A braided class above a given tensor class is specified by a quadratic
shape of its polar type and a square root. -/
def braidedFiber (x : TensorClass T) :
    {p : BraidedClass T // (U) p = x} ≃ Fiber (tensorClasses x) :=
  (braidedClasses.subtypeEquiv fun p => by
    rw [← tensorClasses_forget,tensorClasses.injective.eq_iff]).trans (fiberEquiv _)

theorem card_braided_fiber (x : TensorClass T) :
    Nat.card {p : BraidedClass T // (U) p = x} =
      if (tensorClasses x).1 = .hyperbolic then 4 else 6 :=
  (Nat.card_congr (braidedFiber x)).trans (card_fiber _)

theorem card_ribbon_fiber (x : BraidedClass T) :
    Nat.card {r : RibbonClass T // (V) r = x} = 2 :=
  kleinFourRow.card_ribbon_fiber x

/-- Forgetting both structures retains the form and scalar alone. -/
def ribbonTensorFiber (x : TensorClass T) :
    {r : RibbonClass T // (U) ((V) r) = x} ≃ Fiber (tensorClasses x) × TwistSign :=
  (ribbonClasses.subtypeEquiv (q:=fun r => underlying r.1 = tensorClasses x) (fun r => by
    rw [← braidedClasses_forget,← tensorClasses_forget,tensorClasses.injective.eq_iff])).trans
      (Equiv.prodSubtypeFstEquivSubtypeProd.trans
        (Equiv.prodCongr (fiberEquiv _) (Equiv.refl _)))

theorem card_ribbon_tensor_fiber (x : TensorClass T) :
    Nat.card {r : RibbonClass T // (U) ((V) r) = x} =
      if (tensorClasses x).1 = .hyperbolic then 8 else 12 := by
  rw [Nat.card_congr (ribbonTensorFiber x),Nat.card_prod,card_fiber,card_twistSign]
  split <;> rfl

end CatLib.TambaraYamagami.Klein
