/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:41:27 +08:00
-/
module

public import CatLib.Classification.TwistInvariant
public import CatLib.Classification.Modular.EmptyClasses
public import CatLib.Classification.RankFour.RepA4.Recognition

/-! # Two braided and two ribbon classes of the A₄ representation rule

The scalar on the unique noninvertible simple is a complete invariant.
The classification counts equivalences of actual categories and forgets
the numbering of the two nontrivial invertible simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory FusionCenter FusionTable TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

abbrev laws := RankFour.Model.repA4.table_laws
abbrev BraidedModel := BraidedRealization.{1,0,0} ℂ laws
abbrev RibbonModel := RibbonRealization.{1,0,0} ℂ laws
abbrev braidedRel : Setoid BraidedModel := BraidedRealization.braidedSetoid ℂ _
abbrev ribbonRel : Setoid RibbonModel := RibbonRealization.ribbonSetoid ℂ _

def canonicalRibbon (P : BraidedModel) : RibbonStructure P.C := (ribbon P.table_eq).some

def braidedInvariant (P : BraidedModel) : ℂ := twistScalar ℂ (canonicalRibbon P) (P.labels 1)

def ribbonInvariant (P : RibbonModel) : ℂ := twistScalar ℂ P.ribbon (P.labels 1)

theorem braidedInvariant_forget (P : RibbonModel) :
    braidedInvariant P.toBraidedRealization = ribbonInvariant P :=
  congrArg (fun r => twistScalar ℂ r (P.labels 1)) ((unique_ribbon P.table_eq).elim _ _)

/-- The two concrete equivariantizations as unmarked ribbon realizations. -/
def realization (b : Bool) : RibbonModel :=
  RibbonRealization.ofTable ℂ laws (Model b) (labels b) (table b) (triality b).ribbon

theorem realization_twist (b : Bool) : ribbonInvariant (realization b) = BoolSign.sign b :=
  triplet_twist b

/-- The parameter space of exceptional twists, indexed by the choice of plane. -/
def signs : Bool ≃ {z : ℂ // z ^ 2 = 1} := by
  refine Equiv.ofBijective
    (fun b => ⟨BoolSign.sign b,by rw [← Units.val_pow_eq_pow_val,spin_sq]; rfl⟩) ⟨?_,?_⟩
  · exact fun b c h => spin_injective (Units.ext (congrArg Subtype.val h))
  · rintro ⟨z,h⟩
    rcases sq_eq_one_iff.mp h with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩

theorem ribbon_classification :
    ClassifiedBy ribbonRel ribbonInvariant (fun z => z ^ 2 = 1) where
  exists_iff z := by
    constructor
    · intro hz
      obtain ⟨b,hb⟩ := signs.surjective ⟨z,hz⟩
      exact ⟨realization b,(realization_twist b).trans (congrArg Subtype.val hb)⟩
    rintro ⟨P,rfl⟩
    exact twist_sq P.table_eq P.ribbon
  equiv_iff P Q :=
    (RibbonRealization.ribbonSetoid_iff P Q).trans (ribbon_iff P.table_eq Q.table_eq P.ribbon Q.ribbon)

theorem braided_classification :
    ClassifiedBy braidedRel braidedInvariant (fun z => z ^ 2 = 1) :=
  ribbon_classification.braided_of_unique_pivot canonicalRibbon (fun P => unique_pivot P.table_eq)

theorem card_ribbon : Nat.card (Quotient ribbonRel) = 2 := by
  rw [Nat.card_congr ribbon_classification.classesEquiv,Nat.card_congr signs.symm,
    Nat.card_eq_fintype_card,Fintype.card_bool]

theorem card_braided : Nat.card (Quotient braidedRel) = 2 :=
  (Nat.card_congr (braided_classification.classesEquiv.trans
    ribbon_classification.classesEquiv.symm)).trans card_ribbon

theorem card_nondegenerate :
    Nat.card (Quotient (BraidedRealization.nondegenerateSetoid.{1,0} laws)) = 0 :=
  BraidedRealization.card_nondegenerate_eq_zero_iff.mpr (fun P => not_nondegenerate P.table_eq)

theorem card_modular :
    Nat.card (Quotient (RibbonRealization.modularSetoid.{1,0} laws)) = 0 :=
  RibbonRealization.card_modular_eq_zero card_nondegenerate

end CatLib.RankFour.RepA4
