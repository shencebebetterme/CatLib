/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:03:53 +08:00
-/
module

public import CatLib.Classification.Modular.StandardClasses
public import CatLib.FusionCategory.Finiteness.ModularDataFiber
public import CatLib.FusionCategory.Grothendieck.RealizationChoices
public import CatLib.FusionCategory.Dimension.PositiveRibbon
public import CatLib.TensorCategory.Equivalence.PseudoUnitary

/-! # Positive modular categories as a subfamily of braided classes

The choice of positive ribbon is unique. Its existence, unlike
positivity of a particular ribbon, depends only on the underlying
tensor category.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularRankModel
open CategoryTheory TensorCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u v
variable {n : ℕ}

namespace BraidedClasses

def perron : BraidedClasses.{u} n → Prop :=
  Quotient.lift (fun P => IsPseudoUnitary P.carrier) fun _ _ h =>
    propext ((isBraidedEquivalent_iff_nonempty ℂ _ _).mpr h).isTensorEquivalent.pseudoUnitary_iff

@[simp] theorem perron_mk (P : ModularRankModel n) :
    perron (Quotient.mk (underlyingBraidedSetoid n) P) ↔ IsPseudoUnitary P.carrier := Iff.rfl

@[simp] theorem perron_braidedClassOf {C : Type*} [Category* C]
    [FusionCategory ℂ C] [BraidedCategory C] {r : RibbonStructure C}
    (m : r.IsModular ℂ) (rank : Nat.card (SimpleClass C) = n) :
    perron (braidedClassOf m rank) ↔ IsPseudoUnitary C := by
  obtain ⟨E,_⟩ := (exists_standard m rank).choose_spec
  exact ((isBraidedEquivalent_iff_nonempty ℂ _ _).mpr ⟨E⟩).isTensorEquivalent.pseudoUnitary_iff

@[simp] theorem perron_resize (x : BraidedClasses.{u} n) :
    perron (braidedClassesResize.{u,v} n x) ↔ perron x := by
  obtain ⟨P,rfl⟩ := Quotient.exists_rep x
  obtain ⟨E,_⟩ := resize_equivalent.{v} P
  exact ((isBraidedEquivalent_iff_nonempty ℂ _ _).mpr ⟨E⟩).isTensorEquivalent.pseudoUnitary_iff

end BraidedClasses

namespace Positive

/-- A different, possibly nonpositive twist on the same braiding does not
affect the existence of a positive representative. -/
def perronClasses (n : ℕ) :
    Classes.{u} n ≃ {x : BraidedClasses.{u} n // x.perron} := by
  refine Equiv.trans (FusionTable.quotientFiberEquiv (underlyingBraidedSetoid n) BraidedClasses.perron True
    (Subtype.val : Positive.{u} n → _) ?_ ?_) (Equiv.subtypeEquivRight fun _ => ⟨of_eq_true,eq_true⟩)
  · exact fun X => eq_true ((pseudoUnitary_iff_positiveRibbon (C := X.val.carrier)).mpr
      ⟨X.val.twist,X.property⟩)
  · intro X e
    obtain ⟨r,p⟩ := (pseudoUnitary_iff_positiveRibbon (C := X.carrier)).mp (of_eq_true e)
    let m := r.isModular_of_isMugerNondegenerate ℂ
      (X.twist.isMugerNondegenerate_of_isModular ℂ X.modular.modular)
    let := PremodularCategory.ofRibbon ℂ r
    exact ⟨⟨{ carrier := X.carrier
              modular := ModularFusionCategory.ofModular ℂ m
              numbering := X.numbering },p⟩,⟨LinearBraidedEquivalence.refl⟩⟩

@[simp] theorem perronClasses_apply (X : Positive n) :
    (perronClasses n (classOf X)).val = Quotient.mk _ X.val := rfl

def classesResize (n : ℕ) : Classes.{u} n ≃ Classes.{v} n :=
  (perronClasses n).trans (((braidedClassesResize.{u,v} n).subtypeEquiv
    (fun x => (BraidedClasses.perron_resize x).symm)).trans (perronClasses n).symm)

end Positive
end CatLib.ModularRankModel
