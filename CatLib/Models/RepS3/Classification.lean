/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:11:06 +08:00
-/
module

public import CatLib.Models.RepS3.RibbonClassification
public import CatLib.FusionCategory.Grothendieck.ForgetRealization
public import CatLib.Classification.Invariant

/-! # The three classification sets for the rank-three representation ring

The three quotient sets have the same cardinality, but the forgetful
maps differ. Forgetting the twist is bijective. Forgetting the braiding
is constant at the untwisted class, so precisely two tensor classes have
no braided realization.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepS3
open CategoryTheory FusionTable
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

local notation "I" => RankThree.table_laws RankThree.Model.repS3

def tensorParameter (P : Realization ℂ I) : Phase := Marking.parameter P.identification

def braidedParameter (P : BraidedRealization ℂ I) : Phase :=
  Marking.exchangeParameter P.identification

def ribbonParameter (P : RibbonRealization ℂ I) : Phase := braidedParameter P.toBraidedRealization

def tensorRepresentative (z : Phase) : Realization.{1,0} ℂ I :=
  ⟨TensorModel z,tensorMarking z⟩

def braidedRepresentative (z : Phase) : BraidedRealization.{1,0} ℂ I where
  C := BraidedModel z
  identification := braidedMarking z

def ribbonRepresentative (z : Phase) : RibbonRealization.{1,0} ℂ I where
  toBraidedRealization := braidedRepresentative z
  ribbon := modelRibbon z

theorem tensor_classification :
    ClassifiedBy (Realization.tensorSetoid.{1,0} ℂ I) tensorParameter (fun _ => True) where
  exists_iff z := ⟨fun _ => ⟨tensorRepresentative z,parameter_tensorMarking z⟩,fun _ => True.intro⟩
  equiv_iff P Q := (Realization.tensorSetoid_iff P Q).trans
    (Marking.tensor_iff_parameter P.identification Q.identification)

theorem braided_classification :
    ClassifiedBy (BraidedRealization.braidedSetoid.{1,0} ℂ I) braidedParameter (fun _ => True) where
  exists_iff z :=
    ⟨fun _ => ⟨braidedRepresentative z,exchangeParameter_braidedMarking z⟩,fun _ => True.intro⟩
  equiv_iff P Q := Marking.braided_iff_parameter P.identification Q.identification

theorem ribbon_classification :
    ClassifiedBy (RibbonRealization.ribbonSetoid.{1,0} ℂ I) ribbonParameter (fun _ => True) where
  exists_iff z :=
    ⟨fun _ => ⟨ribbonRepresentative z,exchangeParameter_braidedMarking z⟩,fun _ => True.intro⟩
  equiv_iff P Q := by
    let := BraidedFusionCategory.ofExisting ℂ P.C
    let := BraidedFusionCategory.ofExisting ℂ Q.C
    exact Marking.ribbon_iff_parameter P.identification Q.identification P.ribbon Q.ribbon

abbrev TensorClass := Quotient (Realization.tensorSetoid.{1,0} ℂ I)
abbrev BraidedClass := Quotient (BraidedRealization.braidedSetoid.{1,0} ℂ I)
abbrev RibbonClass := Quotient (RibbonRealization.ribbonSetoid.{1,0} ℂ I)

def tensorClasses : TensorClass ≃ Phase :=
  tensor_classification.classesEquiv.trans (Equiv.subtypeUnivEquiv fun _ => True.intro)

def braidedClasses : BraidedClass ≃ Phase :=
  braided_classification.classesEquiv.trans (Equiv.subtypeUnivEquiv fun _ => True.intro)

def ribbonClasses : RibbonClass ≃ Phase :=
  ribbon_classification.classesEquiv.trans (Equiv.subtypeUnivEquiv fun _ => True.intro)

theorem card_classes :
    Nat.card TensorClass = 3 ∧ Nat.card BraidedClass = 3 ∧ Nat.card RibbonClass = 3 := by
  rw [Nat.card_congr tensorClasses,Nat.card_congr braidedClasses,
    Nat.card_congr ribbonClasses,card_phase]
  exact ⟨rfl,rfl,rfl⟩

local notation "U" => BraidedRealization.forgetBraiding ℂ I
local notation "V" => RibbonRealization.forgetRibbon ℂ I

/-- All three braidings have the same tensor class. -/
theorem tensorClasses_forget (x : BraidedClass) : tensorClasses ((U) x) = trivial := by
  induction x using Quotient.inductionOn with
  | _ P => exact Marking.untwisted P.identification

theorem braidedClasses_forget (x : RibbonClass) :
    braidedClasses ((V) x) = ribbonClasses x := by
  induction x using Quotient.inductionOn
  rfl

theorem forgetRibbon_bijective : Function.Bijective ((V) : RibbonClass → BraidedClass) := by
  have e : ((V) : RibbonClass → BraidedClass) = ribbonClasses.trans braidedClasses.symm :=
    funext fun x => braidedClasses.eq_symm_apply.mpr (braidedClasses_forget x)
  rw [e]
  exact Equiv.bijective _

theorem braidable_iff (x : TensorClass) :
    (∃ y : BraidedClass, (U) y = x) ↔ tensorClasses x = trivial := by
  constructor
  · rintro ⟨y,rfl⟩
    exact tensorClasses_forget y
  · intro e
    exact ⟨braidedClasses.symm trivial,tensorClasses.injective ((tensorClasses_forget _).trans e.symm)⟩

theorem card_nonbraidable :
    Nat.card {x : TensorClass // ¬ ∃ y : BraidedClass, (U) y = x} = 2 := by
  let e := tensorClasses.subtypeEquiv (p := fun x => ¬ ∃ y : BraidedClass, (U) y = x)
    (q := fun z => z ≠ trivial) (fun x => (braidable_iff x).not)
  rw [Nat.card_congr e]
  exact card_nontrivial

theorem card_braided_fiber (x : TensorClass) :
    Nat.card {y : BraidedClass // (U) y = x} =
      if tensorClasses x = trivial then 3 else 0 := by
  split_ifs with e
  · let f : {y : BraidedClass // (U) y = x} ≃ BraidedClass :=
      Equiv.subtypeUnivEquiv (fun y => tensorClasses.injective ((tensorClasses_forget y).trans e.symm))
    rw [Nat.card_congr f,card_classes.2.1]
  · let : IsEmpty {y : BraidedClass // (U) y = x} :=
      ⟨fun y => e ((braidable_iff x).mp ⟨_,y.property⟩)⟩
    exact Nat.card_of_isEmpty

end CatLib.RepS3
