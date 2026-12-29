/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:52:28 +08:00
-/
module

public import CatLib.Classification.RankFour.RepD10.Symmetry
public import CatLib.Classification.Invariant
public import CatLib.Classification.Modular.RankClasses
public import CatLib.FusionCategory.Grothendieck.RealizationChoices

/-! # Actual equivalence classes and forgetful maps for dihedral categories

The three ribbon classes map bijectively to the three braided classes.
All have the same underlying tensor class, that of ordinary complex
representations. This also counts choices on a fixed tensor realization
modulo its tensor autoequivalences.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepD10
open CategoryTheory FusionTable
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1250000

abbrev laws := RankFour.Model.repD10.table_laws
abbrev TensorClass := Quotient (Realization.tensorSetoid.{1,0} ℂ laws)
abbrev BraidedClass := Quotient (BraidedRealization.braidedSetoid.{1,0} ℂ laws)
abbrev RibbonClass := Quotient (RibbonRealization.ribbonSetoid.{1,0} ℂ laws)

local notation "U" => BraidedRealization.forgetBraiding ℂ laws
local notation "V" => RibbonRealization.forgetRibbon ℂ laws

def braidedParameter (P : BraidedRealization ℂ laws) : Fin 3 := parameter P.table_eq
def ribbonParameter (P : RibbonRealization ℂ laws) : Fin 3 := braidedParameter P.toBraidedRealization

theorem braided_classification :
    ClassifiedBy (BraidedRealization.braidedSetoid.{1,0} ℂ laws)
      braidedParameter (fun _ => True) where
  exists_iff t :=
    ⟨fun _ => ⟨(realization t).toBraidedRealization,parameter_model t⟩,fun _ => True.intro⟩
  equiv_iff P Q :=
    (BraidedRealization.braidedSetoid_iff P Q).trans (braided_iff P.table_eq Q.table_eq)

theorem ribbon_classification :
    ClassifiedBy (RibbonRealization.ribbonSetoid.{1,0} ℂ laws)
      ribbonParameter (fun _ => True) where
  exists_iff t := ⟨fun _ => ⟨realization t,parameter_model t⟩,fun _ => True.intro⟩
  equiv_iff P Q :=
    (RibbonRealization.ribbonSetoid_iff P Q).trans (ribbon_iff P.table_eq Q.table_eq P.ribbon Q.ribbon)

def braidedClasses : BraidedClass ≃ Fin 3 :=
  braided_classification.classesEquiv.trans (Equiv.subtypeUnivEquiv fun _ => True.intro)

def ribbonClasses : RibbonClass ≃ Fin 3 :=
  ribbon_classification.classesEquiv.trans (Equiv.subtypeUnivEquiv fun _ => True.intro)

theorem card_braided : Nat.card BraidedClass = 3 :=
  (Nat.card_congr braidedClasses).trans (Nat.card_fin _)

theorem card_ribbon : Nat.card RibbonClass = 3 :=
  (Nat.card_congr ribbonClasses).trans (Nat.card_fin _)

theorem card_nondegenerate :
    Nat.card (Quotient (BraidedRealization.nondegenerateSetoid.{1,0} laws)) = 0 := by
  let : IsEmpty (BraidedRealization.Nondegenerate.{1,0} laws) :=
    ⟨fun P => by
      let := BraidedFusionCategory.ofExisting ℂ P.val.C
      exact not_nondegenerate P.val.table_eq P.property⟩
  exact Nat.card_eq_zero.mpr (.inl inferInstance)

theorem card_modular :
    Nat.card (Quotient (RibbonRealization.modularSetoid.{1,0} laws)) = 0 := by
  let : IsEmpty (RibbonRealization.Modular.{1,0} laws) :=
    ⟨fun P => not_modular P.val.table_eq P.val.ribbon P.property⟩
  exact Nat.card_eq_zero.mpr (.inl inferInstance)

theorem ribbon_forget (x : RibbonClass) : braidedClasses ((V) x) = ribbonClasses x := by
  induction x using Quotient.inductionOn
  rfl

theorem forgetRibbon_bijective : Function.Bijective ((V) : RibbonClass → BraidedClass) := by
  have e : ((V) : RibbonClass → BraidedClass) = ribbonClasses.trans braidedClasses.symm :=
    funext fun x => braidedClasses.eq_symm_apply.mpr (ribbon_forget x)
  rw [e]
  exact Equiv.bijective _

/-- The ordinary representation category, with its tensor structure only. -/
def ordinary : TensorClass := Quotient.mk _ repD10_ribbon.toRealization

theorem braided_forget (x : BraidedClass) : (U) x = ordinary := by
  induction x using Quotient.inductionOn with
  | _ P =>
    apply Quotient.sound
    exact (Realization.tensorSetoid_iff P.toRealization repD10_ribbon.toRealization).mpr
      (tensor P.table_eq)

theorem braidable_iff (x : TensorClass) : (∃ y : BraidedClass, (U) y = x) ↔ x = ordinary :=
  ⟨fun ⟨y,h⟩ => h.symm.trans (braided_forget y),
    fun h => ⟨braidedClasses.symm 0,(braided_forget _).trans h.symm⟩⟩

private theorem card_fiber {A : Type*} (f : A → BraidedClass) (n : Nat.card A = 3)
    (x : TensorClass) :
    Nat.card {y : A // (U) (f y) = x} = if x = ordinary then 3 else 0 := by
  split_ifs with e
  · let g : {y : A // (U) (f y) = x} ≃ A :=
      Equiv.subtypeUnivEquiv fun y => (braided_forget (f y)).trans e.symm
    exact (Nat.card_congr g).trans n
  · let : IsEmpty {y : A // (U) (f y) = x} :=
      ⟨fun y => e (y.property.symm.trans (braided_forget _))⟩
    exact Nat.card_of_isEmpty

theorem card_braided_fiber (x : TensorClass) :
    Nat.card {y : BraidedClass // (U) y = x} = if x = ordinary then 3 else 0 :=
  card_fiber id card_braided x

theorem card_braidings (P : Realization.{1,0} ℂ laws) :
    Nat.card (Quotient P.braidingSetoid) = if Quotient.mk _ P = ordinary then 3 else 0 := by
  rw [Nat.card_congr P.braidingClasses,card_braided_fiber]

theorem card_ribbon_choices (P : Realization.{1,0} ℂ laws) :
    Nat.card (Quotient P.ribbonChoiceSetoid) = if Quotient.mk _ P = ordinary then 3 else 0 :=
  (Nat.card_congr P.ribbonChoiceClasses).trans (card_fiber (V) card_ribbon _)

end CatLib.RankFour.RepD10
