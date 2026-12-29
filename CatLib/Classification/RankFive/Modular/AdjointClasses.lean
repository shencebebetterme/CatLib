/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:18:41 +08:00
-/
module

public import CatLib.Classification.InvariantEquivalence
public import CatLib.Classification.Modular.PrimeModelClasses
public import CatLib.Classification.Modular.RankClasses
public import CatLib.Classification.RankFive.Modular.AdjointModels
public import CatLib.NumberTheory.PrimitiveRootPairs

/-! # The six braided and ribbon classes of the adjoint A₂ rule

Taking quotients by equivalences of actual categories forgets the chosen
numbering. The two orientations of each tensor form have reciprocal twists.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory MonoidalCategory FusionCenter FusionTable TensorCategory PrimeModularRule
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

abbrev braidedRel : Setoid BraidedModel := BraidedRealization.braidedSetoid ℂ _
abbrev ribbonRel : Setoid RibbonModel := RibbonRealization.ribbonSetoid ℂ _

theorem ribbon_classification :
    ClassifiedBy ribbonRel ribbonInvariant (fun z => IsPrimitiveRoot z 7) where
  exists_iff z := by
    constructor
    · intro h
      obtain ⟨σ,p⟩ := realizes h
      exact ⟨_,p⟩
    rintro ⟨M,rfl⟩
    exact primitive_parameter M
  equiv_iff P Q := by
    let := BraidedFusionCategory.ofExisting ℂ P.C
    exact (RibbonRealization.ribbonSetoid_iff P Q).trans (ribbon_invariant_iff P.table_eq P.ribbon Q)

theorem braided_classification :
    ClassifiedBy braidedRel braidedInvariant (fun z => IsPrimitiveRoot z 7) := by
  apply ribbon_classification.descend RibbonRealization.toBraidedRealization _ braidedInvariant_forget
  · intro P Q
    let := unique_pivot P.table_eq
    exact (BraidedRealization.braidedSetoid_iff P.toBraidedRealization Q.toBraidedRealization).trans
      ((P.ribbon.ribbon_iff_braided_of_unique_pivot ℂ Q.ribbon).symm.trans
        (RibbonRealization.ribbonSetoid_iff P Q).symm)
  intro B
  exact ⟨⟨B,canonicalRibbon B⟩,rfl⟩

theorem card_braided : Nat.card (Quotient braidedRel) = 6 :=
  (Nat.card_congr braided_classification.classesEquiv).trans
    ((Complex.natCard_isPrimitiveRoot 7).trans (by decide))

theorem card_ribbon : Nat.card (Quotient ribbonRel) = 6 :=
  (Nat.card_congr ribbon_classification.classesEquiv).trans
    ((Complex.natCard_isPrimitiveRoot 7).trans (by decide))

theorem exists_ribbon (P : BraidedRealization.Nondegenerate.{1,0} (entry .adjointThreeFour).laws) :
    Nonempty (RibbonStructure P.val.C) :=
  ribbon P.val.table_eq

theorem card_nondegenerate :
    Nat.card (Quotient (BraidedRealization.nondegenerateSetoid.{1,0}
      (entry .adjointThreeFour).laws)) = 6 := by
  refine (Nat.card_congr (BraidedRealization.nondegenerateClassesEquiv _ ?_)).trans card_braided
  intro P
  let := BraidedFusionCategory.ofExisting ℂ P.C
  exact nondegenerate P.table_eq

theorem card_modular :
    Nat.card (Quotient (RibbonRealization.modularSetoid.{1,0}
      (entry .adjointThreeFour).laws)) = 6 := by
  refine (Nat.card_congr (RibbonRealization.modularClassesEquiv _ ?_)).trans card_ribbon
  intro P
  let := BraidedFusionCategory.ofExisting ℂ P.C
  exact P.ribbon.isModular_iff_isMugerNondegenerate.mpr (nondegenerate P.table_eq)

def primeModels : PrimeModularRule.Model .adjointThreeFour ≃ RibbonModel where
  toFun P := P.toRibbonRealization
  invFun P := ⟨P,by
    let := BraidedFusionCategory.ofExisting ℂ P.C
    exact prime P.table_eq P.ribbon⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem prime_ribbon_classes :
    ClassifiedBy (PrimeModularRule.Model.ribbonSetoid .adjointThreeFour)
      (ribbonInvariant ∘ primeModels) (fun z => IsPrimitiveRoot z 7) :=
  ribbon_classification.comap primeModels primeModels.surjective

end CatLib.AdjointThreeFour
