/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:26:31 +08:00
-/
module

public import CatLib.Classification.RankFive.RepD14.Classes
public import CatLib.Classification.RankFive.RepD14.Phase
public import CatLib.Classification.UniqueBraidable
public import CatLib.Models.RepD14.TensorClassification
public import CatLib.NumberTheory.PrimitiveRootCount

/-! # Seven marked and three unmarked tensor classes for the dihedral rule

The marked seventh root is an associator invariant, independent of the
braided twist parameter. All three braided classes lie over its trivial
value. The two nontrivial orbits of marked roots admit no braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepD14
open CategoryTheory TensorCategory RankFive
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

theorem Marking.ordinary_iff (Q : Marking C) :
    IsTensorEquivalent ℂ C (FDRep ℂ (DihedralGroup 7)) ↔ (Q.parameter : ℂ) = 1 := by
  have h := Q.tensor_iff_parameter IntegralRule.repD14.ribbon.identification
  rw [Marking.untwisted IntegralRule.repD14.ribbon.identification,one_pow,one_pow,or_self,or_self] at h
  exact h

theorem Marking.braidable_iff (Q : Marking C) :
    Nonempty (BraidedCategory C) ↔ (Q.parameter : ℂ) = 1 := by
  refine ⟨fun ⟨_⟩ => Q.untwisted,fun h => ?_⟩
  exact (Q.ordinary_iff.mpr h).braidable_iff.mpr ⟨inferInstance⟩

theorem tensorModel_braidable_iff (z : Root) :
    Nonempty (BraidedCategory (TensorModel z)) ↔ (z : ℂ) = 1 := by
  rw [(tensorMarking z).braidable_iff,parameter_tensorMarking]

end CatLib.RepD14

namespace CatLib.RankFive.RepD14
open CategoryTheory FusionTable TensorCategory
open CatLib.RepD14 (Marking Root TensorModel tensorMarking parameter_tensorMarking)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

abbrev laws := table_laws .repD14
abbrev TensorClass := Quotient (Realization.tensorSetoid.{1,0} ℂ laws)
abbrev BraidedClass := Quotient (BraidedRealization.braidedSetoid.{1,0} ℂ laws)
abbrev RibbonClass := Quotient (RibbonRealization.ribbonSetoid.{1,0} ℂ laws)
abbrev MarkedClass := Quotient (Realization.markedSetoid.{1,0} ℂ laws)

/-- The phase of the associator, with the order of the three doublets retained. -/
def markedParameter (P : Realization ℂ laws) : Root := Marking.parameter P.identification

/-- The phase of the associator up to the action of rotating the doublets. -/
def tensorParameter (P : Realization ℂ laws) : Fin 3 :=
  tensorIndex (markedParameter P)

def markedRepresentative (z : Root) : Realization.{1,0} ℂ laws :=
  ⟨TensorModel z,tensorMarking z⟩

def tensorRepresentative (t : Fin 3) : Realization.{1,0} ℂ laws :=
  markedRepresentative (roots (representative t))

theorem marked_classification :
    ClassifiedBy (Realization.markedSetoid.{1,0} ℂ laws) markedParameter (fun _ => True) where
  exists_iff z := ⟨fun _ => ⟨markedRepresentative z,parameter_tensorMarking z⟩,fun _ => True.intro⟩
  equiv_iff P Q := Marking.based_iff_parameter P.identification Q.identification

@[simp] theorem tensorParameter_representative (t : Fin 3) :
    tensorParameter (tensorRepresentative t) = t := by
  change tensorIndex (Marking.parameter (tensorMarking _)) = t
  rw [parameter_tensorMarking,index_representative]

theorem tensor_classification :
    ClassifiedBy (Realization.tensorSetoid.{1,0} ℂ laws) tensorParameter (fun _ => True) where
  exists_iff t :=
    ⟨fun _ => ⟨tensorRepresentative t,tensorParameter_representative t⟩,fun _ => True.intro⟩
  equiv_iff P Q := (Realization.tensorSetoid_iff P Q).trans
    ((Marking.tensor_iff_parameter P.identification Q.identification).trans
      (index_iff _ _).symm)

def markedClasses : MarkedClass ≃ Root :=
  marked_classification.labelsEquiv

def tensorClasses : TensorClass ≃ Fin 3 :=
  tensor_classification.labelsEquiv

theorem card_marked : Nat.card MarkedClass = 7 :=
  (Nat.card_congr markedClasses).trans (Complex.natCard_pow_eq 7 one_ne_zero)

theorem card_tensor : Nat.card TensorClass = 3 :=
  (Nat.card_congr tensorClasses).trans (Nat.card_fin _)

theorem forget_marking (x : MarkedClass) :
    tensorClasses (Realization.forgetMarking ℂ laws x) = tensorIndex (markedClasses x) := by
  induction x using Quotient.inductionOn with
  | _ P => rfl

theorem marked_forget_iff (x y : MarkedClass) :
    Realization.forgetMarking ℂ laws x = Realization.forgetMarking ℂ laws y ↔
      (markedClasses x : ℂ) = markedClasses y ∨ (markedClasses x : ℂ) = (markedClasses y : ℂ) ^ 2 ∨
      (markedClasses x : ℂ) = (markedClasses y : ℂ) ^ 4 := by
  rw [← tensorClasses.injective.eq_iff,forget_marking,forget_marking,index_iff]

/-- The relation on associator phases is the actual table group orbit. -/
theorem marked_orbit_iff (x y : MarkedClass) :
    (∃ σ : (RankFive.table .repD14).automorphisms, σ • x = y) ↔
      (markedClasses x : ℂ) = markedClasses y ∨ (markedClasses x : ℂ) = (markedClasses y : ℂ) ^ 2 ∨
      (markedClasses x : ℂ) = (markedClasses y : ℂ) ^ 4 :=
  (Realization.forgetMarking_eq_iff ℂ laws x y).symm.trans (marked_forget_iff x y)

def ordinary : TensorClass := Quotient.mk _ IntegralRule.repD14.realization

theorem ordinary_tensor : tensorClasses ordinary = 0 :=
  (index_zero _).mpr (Marking.untwisted IntegralRule.repD14.ribbon.identification)

theorem card_marked_fiber (x : TensorClass) :
    Nat.card {y : MarkedClass // Realization.forgetMarking ℂ laws y = x} =
      if x = ordinary then 1 else 3 := by
  let e := marked_classification.markingFiberEquiv tensor_classification x roots.symm
    (fun i => orbit i = tensorClasses x) (fun _ => Iff.rfl)
  rw [Nat.card_congr e,card_orbit,← ordinary_tensor]
  simp only [tensorClasses.injective.eq_iff]

local notation "U" => BraidedRealization.forgetBraiding ℂ laws

theorem braided_forget (x : BraidedClass) : (U) x = ordinary := by
  induction x using Quotient.inductionOn with
  | _ P =>
    apply tensorClasses.injective
    rw [ordinary_tensor]
    exact (index_zero _).mpr (Marking.untwisted P.identification)

theorem only_ordinary : OnlyBraidable ordinary := braided_forget

theorem braidable_iff (x : TensorClass) : (∃ y : BraidedClass, (U) y = x) ↔ x = ordinary :=
  only_ordinary.image_iff (braidedClasses.symm 0) x

theorem card_braided_fiber (x : TensorClass) :
    Nat.card {y : BraidedClass // (U) y = x} = if x = ordinary then 3 else 0 :=
  only_ordinary.card_fiber id card_braided x

theorem card_braidings (P : Realization.{1,0} ℂ laws) :
    Nat.card (Quotient P.braidingSetoid) = if Quotient.mk _ P = ordinary then 3 else 0 :=
  only_ordinary.card_braidings card_braided P

theorem card_ribbon_choices (P : Realization.{1,0} ℂ laws) :
    Nat.card (Quotient P.ribbonChoiceSetoid) = if Quotient.mk _ P = ordinary then 3 else 0 :=
  only_ordinary.card_ribbon_choices card_ribbon P

/-- Every table automorphism lifts precisely on the braidable realizations. -/
theorem labelHom_surjective_iff (P : Realization ℂ laws) :
    Function.Surjective P.labelHom ↔ Nonempty (BraidedCategory P.C) :=
  only_ordinary.labelHom_surjective_iff (braidedClasses.symm 0)
    (fun z => by rw [card_marked_fiber]; split_ifs <;> simp_all)
    P (markedRepresentative (markedParameter P)) (Marking.tensor P.identification)

theorem card_nonbraidable :
    Nat.card {x : TensorClass // ¬ ∃ y : BraidedClass, (U) y = x} = 2 :=
  only_ordinary.card_nonbraidable (braidedClasses.symm 0) tensorClasses

theorem representative_braidable_iff (t : Fin 3) :
    Nonempty (BraidedCategory (tensorRepresentative t).C) ↔ t = 0 :=
  (CatLib.RepD14.tensorModel_braidable_iff (roots (representative t))).trans
    ((index_zero _).symm.trans (by rw [index_representative]))

theorem card_classes : Nat.card TensorClass = 3 ∧ Nat.card BraidedClass = 3 ∧
    Nat.card RibbonClass = 3 := ⟨card_tensor,card_braided,card_ribbon⟩

end CatLib.RankFive.RepD14
