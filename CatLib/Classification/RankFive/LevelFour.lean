/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:46:23 +08:00
-/
module

public import CatLib.Models.SlTwo.LevelFour.Recognition
public import CatLib.Models.SlTwo.Catalog
public import CatLib.Models.RankFive.Verification
public import CatLib.FusionCategory.Grothendieck.ConjugateRealization
public import CatLib.FusionCategory.Grothendieck.BraidedMarking
public import CatLib.FusionCategory.Grothendieck.MarkingInvariant
public import CatLib.NumberTheory.PrimitiveRootCount

/-!
# Classes of categorifications of the level-four rank-five table

There are two tensor categories and four braided categories up to linear
equivalence. With the numbering retained there are eight braided categories.
All classes have concrete representatives obtained from the recoupling
category by changing scalars. The recognition theorems for arbitrary object
and morphism universes are in `SlTwo.LevelFour.Recognition`.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.LevelFour
open CategoryTheory MonoidalCategory FusionTable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

abbrev TensorModel := Realization.{1,0,0} ℂ (RankFive.table_laws .su2Level4)
abbrev BraidedModel := BraidedRealization.{1,0,0} ℂ (RankFive.table_laws .su2Level4)
abbrev RibbonModel := RibbonRealization.{1,0,0} ℂ (RankFive.table_laws .su2Level4)

abbrev tensorRel : Setoid TensorModel := Realization.tensorSetoid ℂ _
abbrev braidedRel : Setoid BraidedModel := BraidedRealization.braidedSetoid ℂ _
abbrev ribbonRel : Setoid RibbonModel := RibbonRealization.ribbonSetoid ℂ _

theorem rule (P : TensorModel) : categoryTable ℂ P.labels = table 4 :=
  P.table_eq.trans levelFour_table

def tensorInvariant (P : TensorModel) := loop P.labels (rule P)

def markedInvariant (P : BraidedModel) := bracket P.labels (rule P.toRealization)

def braidedInvariant (P : BraidedModel) := markedInvariant P ^ 2

/-- Linear braided equivalence respecting the specified matching of simple classes. -/
abbrev markedBraidedRel : Setoid BraidedModel := BraidedRealization.markedSetoid ℂ _

/-- The ordinary Racah category, with the catalog numbering. -/
def standard : RibbonModel :=
  let M := SU2.data 4
  RibbonRealization.ofTable ℂ _ M.Category M.labels
    (M.categoryTable_eq.trans levelFour_table.symm) M.ribbon

theorem tensorInvariant_conjugate (P : TensorModel) (σ : ℂ ≃+* ℂ) :
    tensorInvariant (P.conjugate σ) = σ (tensorInvariant P) :=
  loop_conjugate P.labels (rule P) σ

theorem markedInvariant_conjugate (P : BraidedModel) (σ : ℂ ≃+* ℂ) :
    markedInvariant (P.conjugate σ) = σ (markedInvariant P) :=
  bracket_conjugate P.labels (rule P.toRealization) σ

theorem braidedInvariant_conjugate (P : BraidedModel) (σ : ℂ ≃+* ℂ) :
    braidedInvariant (P.conjugate σ) = σ (braidedInvariant P) := by
  rw [braidedInvariant,markedInvariant_conjugate,braidedInvariant,map_pow]

theorem standard_loop : tensorInvariant standard.toRealization = -(Real.sqrt 3 : ℂ) :=
  recoupling_loop (SU2.data 4)

theorem standard_bracket : markedInvariant standard.toBraidedRealization = Racah.phase 4 2 :=
  recoupling_bracket (SU2.data 4)

theorem standard_parameter : braidedInvariant standard.toBraidedRealization = qPhase 4 1 := by
  rw [braidedInvariant,standard_bracket,sq,fundamental_phase_square]

/-- An unmarked tensor equivalence exists exactly when one exists respecting
the original Grothendieck ring identification. -/
theorem tensor_iff_based (P Q : TensorModel) :
    tensorRel.r P Q ↔ P.identification.BasedEquivalent Q.identification := by
  rw [Realization.tensorSetoid_iff,tensor_iff P.labels (rule P) Q.labels (rule Q),
    ← tensor_marked_iff]
  constructor
  · rintro ⟨E,m,l,w⟩
    exact ⟨E,l,⟨m⟩,w⟩
  · rintro ⟨E,l,⟨m⟩,w⟩
    exact ⟨E,m,l,w⟩

/-- Every symmetry of the fusion table lifts to a tensor autoequivalence. -/
theorem labelHom_surjective (P : TensorModel) : Function.Surjective P.labelHom :=
  Realization.labelHom_surjective_of_based tensor_iff_based P

theorem tensor_classification : ClassifiedBy tensorRel tensorInvariant (fun a => a ^ 2 = 3) where
  exists_iff a := by
    constructor
    · intro h
      obtain ⟨σ,e⟩ := exists_aut_loop standard.labels (rule standard.toRealization) h
      exact ⟨standard.toRealization.conjugate σ,(tensorInvariant_conjugate _ _).trans e⟩
    · rintro ⟨P,rfl⟩
      exact loop_sq P.labels (rule P)
  equiv_iff P Q := (Realization.tensorSetoid_iff P Q).trans
    (tensor_iff P.labels (rule P) Q.labels (rule Q))

/-- Prescribing the simple labels does not refine the tensor invariant. -/
theorem marked_tensor_classification :
    ClassifiedBy (Realization.markedSetoid.{1,0} ℂ (RankFive.table_laws .su2Level4))
      tensorInvariant (fun a => a ^ 2 = 3) :=
  tensor_classification.withMarkings_iff.mpr labelHom_surjective

theorem marked_classification :
    ClassifiedBy markedBraidedRel markedInvariant (fun a => IsPrimitiveRoot a 24) where
  exists_iff a := by
    constructor
    · intro h
      obtain ⟨σ,e⟩ := (bracket_primitive standard.labels (rule standard.toRealization)).exists_aut h
      exact ⟨standard.toBraidedRealization.conjugate σ.toRingEquiv,
        (markedInvariant_conjugate _ _).trans e⟩
    · rintro ⟨P,rfl⟩
      exact bracket_primitive P.labels (rule P.toRealization)
  equiv_iff P Q :=
    braided_marked_iff P.labels (rule P.toRealization) Q.labels (rule Q.toRealization)

theorem braided_classification :
    ClassifiedBy braidedRel braidedInvariant (fun a => IsPrimitiveRoot a 12) where
  exists_iff a := by
    constructor
    · intro h
      obtain ⟨σ,e⟩ := (square_primitive standard.labels (rule standard.toRealization)).exists_aut h
      exact ⟨standard.toBraidedRealization.conjugate σ.toRingEquiv,
        (braidedInvariant_conjugate _ _).trans e⟩
    · rintro ⟨P,rfl⟩
      exact square_primitive P.labels (rule P.toRealization)
  equiv_iff P Q := (BraidedRealization.braidedSetoid_iff P Q).trans
    (braided_iff P.labels (rule P.toRealization) Q.labels (rule Q.toRealization))

theorem card_tensor : Nat.card (Quotient tensorRel) = 2 :=
  (Nat.card_congr tensor_classification.classesEquiv).trans (Complex.natCard_pow_eq 2 (by norm_num))

theorem card_marked : Nat.card (Quotient markedBraidedRel) = 8 := by
  rw [Nat.card_congr marked_classification.classesEquiv,Complex.natCard_isPrimitiveRoot]
  decide

theorem card_braided : Nat.card (Quotient braidedRel) = 4 := by
  rw [Nat.card_congr braided_classification.classesEquiv,Complex.natCard_isPrimitiveRoot]
  decide

end CatLib.SlTwo.LevelFour
