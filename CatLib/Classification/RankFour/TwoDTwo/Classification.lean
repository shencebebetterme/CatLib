/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:57:09 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Common
public import CatLib.Classification.RankFour.TwoDTwo.Recognition
public import CatLib.Classification.RankFour.TwoDTwo.Forms
public import CatLib.Classification.DimensionInvariant
public import CatLib.FusionCategory.FusionChannels.TensorRecognition
public import CatLib.FusionCategory.Grothendieck.MarkingInvariant
public import CatLib.FusionCategory.Grothendieck.RealizationUniverses

/-! # Rigidity of the unmarked and marked 2D2 realizations

The common transition system distinguishes precisely the two possible
dimensions. Its comparison respects the labeling, including the two
large simple objects of equal dimension. Changing the labeling introduces
no extra classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
open CategoryTheory FusionTable TensorCategory ModelDimension Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

universe u v
local notation "L" => Model.evenPart2D2.table_laws
local notation "D" => (Model.evenPart2D2.table.globalFPDim : ℂ)
local notation "R" => CatLib.TwoDTwo.realization

theorem based_of_dimension (P : Realization ℂ L) (Q : Realization ℂ L) (h : globalDim ℂ P.C = globalDim ℂ Q.C) :
    P.identification.BasedEquivalent Q.identification := by
  let A := Realization.resize.{1,0} P
  let B := Realization.resize.{1,0} Q
  have a := Realization.resize_basedEquivalent.{1,0} P
  have b := Realization.resize_basedEquivalent.{1,0} Q
  have d : globalDim ℂ A.C = globalDim ℂ B.C :=
    a.tensor.globalDim_eq.trans (h.trans b.tensor.globalDim_eq.symm)
  obtain ⟨M,X,Y,x,y⟩ := common_matrices (P := A) (Q := B) d
  exact a.symm.trans ((based_equivalence (P := A) (Q := B) x y).trans b)

theorem same_dimension_iff (P : Realization ℂ L) (Q : Realization ℂ L) :
    globalDim ℂ P.C = globalDim ℂ Q.C ↔ IsTensorEquivalent ℂ P.C Q.C :=
  ⟨fun h => (based_of_dimension P Q h).tensor,fun e => e.globalDim_eq⟩

theorem based_iff (P : Realization ℂ L) (Q : Realization ℂ L) :
    P.identification.BasedEquivalent Q.identification ↔ IsTensorEquivalent ℂ P.C Q.C :=
  ⟨fun e => e.tensor,fun e => based_of_dimension P Q e.globalDim_eq⟩

theorem parameter_eq_iff (P : Realization ℂ L) (Q : Realization ℂ L) :
    parameter P = parameter Q ↔ IsTensorEquivalent ℂ P.C Q.C :=
  (dimension_eq_iff_parameter P Q).symm.trans (same_dimension_iff P Q)

theorem pivotal_parameter_iff (P : Realization ℂ L) (Q : Realization ℂ L)
    (p : PivotalStructure P.C) (q : PivotalStructure Q.C) :
    PivotallyEquivalent ℂ p q ↔ parameter P = parameter Q := by
  rw [parameter_eq_iff]
  refine ⟨fun e => e.tensor,fun e => ?_⟩
  obtain ⟨E,l,⟨m⟩,_⟩ := (based_iff P Q).mpr e
  let := unique_pivot P
  exact pivotallyEquivalent_of_unique p q E l

theorem dimension_classification :
    ClassifiedBy (Realization.tensorSetoid.{u,v} ℂ L)
      (fun P => globalDim ℂ P.C) (fun z => aeval z (principal .evenPart2D2) = 0) :=
  Model.classifiedByDimension (by decide : Model.evenPart2D2 ≠ .fibonacciSquared) R
    (fun A B => (same_dimension_iff A B).mp)

/-- The comparison with a common transition system realizes every
permutation preserving the fusion table. -/
theorem labelHom_surjective (P : Realization ℂ L) : Function.Surjective P.labelHom :=
  Realization.labelHom_surjective_of_based
    (fun A B => (Realization.tensorSetoid_iff A B).trans (based_iff A B).symm) P

theorem marked_classification :
    ClassifiedBy (Realization.markedSetoid.{u,v} ℂ L)
      (fun P => globalDim ℂ P.C) (fun z => aeval z (principal .evenPart2D2) = 0) :=
  dimension_classification.withMarkings_iff.mpr labelHom_surjective

theorem tensorCount : Nat.card (Quotient (Realization.tensorSetoid.{u,v} ℂ L)) = 2 := by
  rw [Nat.card_congr dimension_classification.classesEquiv,card_principal_roots,principal_degree]
  rfl

theorem pseudoUnitary_count :
    Nat.card (Realization.DimensionFiber.{u,v} L D) = 1 :=
  dimension_classification.dimension_fiber_one (principal_perron .evenPart2D2)

end CatLib.RankFour.TwoDTwo
