/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:51:38 +08:00
-/
module

public import CatLib.Models.Ising.Indices
public import CatLib.Models.Ising.RibbonClassification
public import CatLib.FusionCategory.Grothendieck.RealizationClasses
public import CatLib.Classification.Invariant

/-! # Tensor, braided and ribbon classes of the Ising fusion ring

These are quotients of all realizations of the rank-three table in the
standard model universes. Equivalence forgets the numbering. The rigidity
of the Ising labelling shows that the tensor quotient also classifies
categorifications with the based-ring isomorphism fixed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Ising
open CategoryTheory FusionTable
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

local notation "I" => RankThree.table_laws RankThree.Model.ising

/-- The tensor invariant on all realizations of the Ising table. -/
def tensorSign (P : Realization.{1,0} ℂ I) : ℤˣ :=
  Marking.sign P.identification

/-- The positive spin twist on all braided realizations of the Ising table. -/
def braidedCharge (P : BraidedRealization.{1,0} ℂ I) : Charge :=
  letI := BraidedFusionCategory.ofExisting ℂ P.C
  Marking.charge P.identification

/-- The positive spin twist together with the choice of ribbon. -/
def ribbonParameter (P : RibbonRealization.{1,0} ℂ I) : Charge × Bool :=
  letI := BraidedFusionCategory.ofExisting ℂ P.C
  Marking.ribbonParameter P.identification P.ribbon

/-- A representative of each tensor class, with its based-ring identification. -/
def tensorRepresentative (ε : ℤˣ) : Realization.{1,0} ℂ I :=
  ⟨TensorModel ε, tensorMarking ε⟩

/-- A representative of each braided class. -/
def braidedRepresentative (z : Charge) : BraidedRealization.{1,0} ℂ I where
  C := z.model.C
  identification := z.marking

/-- A representative of each ribbon class. -/
def ribbonRepresentative (p : Charge × Bool) : RibbonRealization.{1,0} ℂ I where
  toBraidedRealization := braidedRepresentative p.1
  ribbon := p.1.numbering.ribbons p.2

/-- Both tensor signs occur and distinguish unmarked equivalence classes. -/
theorem tensor_classification :
    ClassifiedBy (Realization.tensorSetoid ℂ I) tensorSign (fun _ => True) where
  exists_iff ε := ⟨fun _ => ⟨tensorRepresentative ε, sign_tensorMarking ε⟩, fun _ => trivial⟩
  equiv_iff P Q :=
    (Realization.tensorSetoid_iff P Q).trans
      ((Marking.based_iff P.identification Q.identification).symm.trans
        (Marking.based_iff_sign P.identification Q.identification))

/-- All and only the eight positive charges, with actual braided equivalences. -/
theorem braided_classification :
    ClassifiedBy (BraidedRealization.braidedSetoid ℂ I) braidedCharge (fun _ => True) where
  exists_iff z := ⟨fun _ => ⟨braidedRepresentative z, z.marking_charge⟩, fun _ => trivial⟩
  equiv_iff P Q := by
    let := BraidedFusionCategory.ofExisting ℂ P.C
    let := BraidedFusionCategory.ofExisting ℂ Q.C
    exact Marking.braided_iff_charge P.identification Q.identification

/-- All and only the sixteen signed classes, with actual ribbon equivalences. -/
theorem ribbon_classification :
    ClassifiedBy (RibbonRealization.ribbonSetoid ℂ I) ribbonParameter (fun _ => True) where
  exists_iff p := ⟨fun _ => ⟨ribbonRepresentative p, p.1.ribbonParameter p.2⟩, fun _ => trivial⟩
  equiv_iff P Q := by
    let := BraidedFusionCategory.ofExisting ℂ P.C
    let := BraidedFusionCategory.ofExisting ℂ Q.C
    exact Marking.ribbon_iff_parameter P.identification Q.identification P.ribbon Q.ribbon

/-- The set of tensor equivalence classes. -/
def tensorClasses : Quotient (Realization.tensorSetoid.{1,0} ℂ I) ≃ ℤˣ :=
  tensor_classification.classesEquiv.trans (Equiv.subtypeUnivEquiv fun _ => trivial)

/-- The set of braided equivalence classes. -/
def braidedClasses : Quotient (BraidedRealization.braidedSetoid.{1,0} ℂ I) ≃ Charge :=
  braided_classification.classesEquiv.trans (Equiv.subtypeUnivEquiv fun _ => trivial)

/-- The set of ribbon equivalence classes. -/
def ribbonClasses : Quotient (RibbonRealization.ribbonSetoid.{1,0} ℂ I) ≃ Charge × Bool :=
  ribbon_classification.classesEquiv.trans (Equiv.subtypeUnivEquiv fun _ => trivial)

/-- Exact counts of classes, with no primeness or positivity hypotheses. -/
theorem card_classes :
    Nat.card (Quotient (Realization.tensorSetoid.{1,0} ℂ I)) = 2 ∧
    Nat.card (Quotient (BraidedRealization.braidedSetoid.{1,0} ℂ I)) = 8 ∧
    Nat.card (Quotient (RibbonRealization.ribbonSetoid.{1,0} ℂ I)) = 16 := by
  rw [Nat.card_congr tensorClasses, Nat.card_congr braidedClasses, Nat.card_congr ribbonClasses,
    Nat.card_prod, Charge.card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide +kernel

end CatLib.Ising
