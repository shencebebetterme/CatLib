/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:20:05 +08:00
-/
module

public import CatLib.Classification.RankThree.Consequences
public import CatLib.Classification.Modular.RankClasses
public import CatLib.Models.RankThree.UnitaryRealizations
public import CatLib.Models.RepS3.Classification
public import CatLib.Models.RepS3.OrthogonalComparison

/-! # Rank three and global Frobenius–Perron dimension six

There is no need to choose an ordering of the simples before applying
the categorical classification. The rank and Frobenius–Perron dimension
recognize the row, and the phases distinguish its tensor, braided and
ribbon realizations.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepS3
open CategoryTheory TensorCategory RibbonStructure
open scoped FiniteGroupRepresentations
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1450000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- A numerical characterization in arbitrary object and morphism universes. -/
theorem marking_iff :
    Nonempty (Marking C) ↔
      Nat.card (SimpleClass C) = 3 ∧ fusionGlobalFPDim (C := C) ℂ = 6 := by
  let := SimpleClass.fintype ℂ C
  rw [Nat.card_eq_fintype_card]
  constructor
  · rintro ⟨Q⟩
    exact ⟨(Fintype.card_congr Q.indices).symm.trans (Fintype.card_fin _), Q.dimension⟩
  · rintro ⟨rank,dim⟩
    exact (RankThree.category_dimension_classification rank .repS3).mpr dim

/-- The rank and global dimension identify exactly the three tensor classes. -/
theorem rank_dimension_iff_tensor :
    (Nat.card (SimpleClass C) = 3 ∧ fusionGlobalFPDim (C := C) ℂ = 6) ↔
      ∃! z : Phase, IsTensorEquivalent ℂ C (TensorModel z) := by
  rw [← marking_iff]
  constructor
  · rintro ⟨Q⟩
    exact Q.existsUnique_tensor
  · rintro ⟨z,h,_⟩
    obtain ⟨E,m,a,l⟩ := (isTensorEquivalent_iff _ _ _).mp h.symm
    exact ⟨(tensorMarking z).transport E⟩

/-- Among categories of this size, the existence of a braiding singles
out exactly the ordinary tensor category of representations. -/
theorem rank_dimension_braidable (hr : Nat.card (SimpleClass C) = 3)
    (hd : fusionGlobalFPDim (C := C) ℂ = 6) :
    Nonempty (BraidedCategory C) ↔ IsTensorEquivalent ℂ C (FDRep ℂ G) :=
  (marking_iff.mpr ⟨hr,hd⟩).some.rep_iff.symm

section Braided
variable [BraidedCategory C]

theorem rank_dimension_iff_braided :
    (Nat.card (SimpleClass C) = 3 ∧ fusionGlobalFPDim (C := C) ℂ = 6) ↔
      ∃! z : Phase, Nonempty (LinearBraidedEquivalence ℂ C (BraidedModel z)) := by
  rw [← marking_iff]
  constructor
  · rintro ⟨Q⟩
    exact Q.existsUnique_braided
  · rintro ⟨z,⟨E⟩,_⟩
    exact ⟨(braidedMarking z).transport E.symm.equiv⟩

theorem rank_dimension_iff_ribbon (r : RibbonStructure C) :
    (Nat.card (SimpleClass C) = 3 ∧ fusionGlobalFPDim (C := C) ℂ = 6) ↔
      ∃! z : Phase, EquivalentOver ℂ r (modelRibbon z) := by
  let := BraidedFusionCategory.ofExisting ℂ C
  rw [← marking_iff]
  constructor
  · rintro ⟨Q⟩
    exact Q.existsUnique_ribbon r
  · rintro ⟨z,⟨E,_⟩,_⟩
    exact ⟨(braidedMarking z).transport E.symm.equiv⟩

theorem rank_dimension_degenerate (hr : Nat.card (SimpleClass C) = 3)
    (hd : fusionGlobalFPDim (C := C) ℂ = 6) : ¬ IsMugerNondegenerate C :=
  (marking_iff.mpr ⟨hr,hd⟩).some.degenerate

end Braided

/-- The original unitary and character-table entries represent the same
tensor category, with their given based-ring identifications. -/
theorem catalogue_based :
    (RankThree.unitaryRealization .repS3).identification.BasedEquivalent
      (RankThree.realization .repS3).identification :=
  (Orthogonal.marking.based_iff_parameter repMarking).mpr
    (Orthogonal.parameter.trans rep_parameter.symm)

open FusionTable
local notation "I" => RankThree.table_laws RankThree.Model.repS3

/-- This row contributes no nondegenerate braided categories. -/
theorem card_nondegenerate :
    Nat.card (Quotient (BraidedRealization.nondegenerateSetoid.{1,0} I)) = 0 := by
  let : IsEmpty (BraidedRealization.Nondegenerate.{1,0} I) :=
    ⟨fun P => Marking.degenerate P.val.identification P.property⟩
  exact Nat.card_of_isEmpty

/-- Neither a choice of braiding nor of twist can make the row modular. -/
theorem card_modular :
    Nat.card (Quotient (RibbonRealization.modularSetoid.{1,0} I)) = 0 := by
  let : IsEmpty (RibbonRealization.Modular.{1,0} I) := by
    refine ⟨fun P => ?_⟩
    let := BraidedFusionCategory.ofExisting ℂ P.val.C
    exact Marking.not_modular P.val.identification P.val.ribbon P.property
  exact Nat.card_of_isEmpty

end CatLib.RepS3
