/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:21:07 +08:00
-/
import CatLib.Classification.RankThree.RepS3

/-! # Tensor, braided and ribbon realizations of the S₃ fusion ring -/

open CategoryTheory CatLib CatLib.RepS3 CatLib.FusionTable CatLib.RibbonStructure
open CatLib.TensorCategory
open scoped FiniteGroupRepresentations Classical
noncomputable section
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

local notation "I" => RankThree.table_laws RankThree.Model.repS3

example : Nat.card TensorClass = 3 ∧ Nat.card BraidedClass = 3 ∧ Nat.card RibbonClass = 3 :=
  card_classes

example : Nat.card (Quotient (BraidedRealization.nondegenerateSetoid.{1,0} I)) = 0 ∧
    Nat.card (Quotient (RibbonRealization.modularSetoid.{1,0} I)) = 0 :=
  ⟨card_nondegenerate,card_modular⟩

example : Nat.card {x : TensorClass // ¬ ∃ y : BraidedClass,
    BraidedRealization.forgetBraiding ℂ I y = x} = 2 := card_nonbraidable

example : Function.Bijective
    (RibbonRealization.forgetRibbon ℂ I : RibbonClass → BraidedClass) :=
  forgetRibbon_bijective

example (z w : Phase) :
    (IsTensorEquivalent ℂ (TensorModel z) (TensorModel w) ↔ z = w) ∧
    (Nonempty (LinearBraidedEquivalence ℂ (BraidedModel z) (BraidedModel w)) ↔ z = w) ∧
    (EquivalentOver ℂ (modelRibbon z) (modelRibbon w) ↔ z = w) :=
  ⟨tensor_iff z w,braided_iff z w,ribbon_iff z w⟩

example (z : Phase) (hz : z ≠ RepS3.trivial) :
    IsEmpty (BraidedCategory (TensorModel z)) := no_braiding hz

example : Function.Bijective RepS3.braiding := braiding_bijective

section Tensor
variable {C : Type*} [Category* C] [FusionCategory ℂ C] (Q : Marking C)

example : ∃! z : Phase, Q.BasedEquivalent (tensorMarking z) := Q.existsUnique_based

example :
    (Nat.card (SimpleClass C) = 3 ∧ fusionGlobalFPDim (C := C) ℂ = 6) ↔
      ∃! z : Phase, IsTensorEquivalent ℂ C (TensorModel z) :=
  rank_dimension_iff_tensor

example (h : Q.parameter = RepS3.trivial) (z : Phase) :
    ∃! s : RibbonChoices C, letI := s.1; EquivalentOver ℂ s.2 (modelRibbon z) :=
  Q.existsUnique_ribbonChoice h z

example (h : Q.parameter = RepS3.trivial) :
    ∃! b : BraidedCategory C, letI := b; ∀ X Y : C, Centralizes X Y :=
  Q.existsUnique_symmetric h

example : Nat.card (BraidedCategory C) = if Q.parameter = RepS3.trivial then 3 else 0 :=
  Q.card_braidings

include Q in
example : IsTensorEquivalent ℂ C (FDRep ℂ G) ↔ Nonempty (BraidedCategory C) := Q.rep_iff
end Tensor

section Braided
variable {C D : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Category* D] [BraidedFusionCategory ℂ D] (Q : Marking C)

include Q in
example (r : RibbonStructure C) :
    FusionCenter.PositiveRibbon r ∧ ¬ r.IsModular ℂ ∧
      ∃! z : Phase, EquivalentOver ℂ r (modelRibbon z) :=
  ⟨Q.positive r, Q.not_modular r, Q.existsUnique_ribbon r⟩

include Q in
example (E : LinearBraidedEquivalence ℂ C D) (r : RibbonStructure C) (s : RibbonStructure D) :
    PreservesTwist E.equiv.functor r.θ s.θ := Q.map_twist E r s

example (r : RibbonStructure C) :
    FusionCenter.twistScalar ℂ r (Q.labels 2) = (Q.exchangeParameter : ℂ) := by
  rw [Q.twists,ite_eq_left rfl]

example : braidedCentralizer (⊤ : ObjectProperty C) (Q.labels 1).rep :=
  Q.sign_transparent
end Braided

example : Nat.card (BraidedCategory (FDRep ℂ G)) = 3 := rep_braidings

example : (RankThree.unitaryRealization .repS3).identification.BasedEquivalent
    (RankThree.realization .repS3).identification := catalogue_based

example : letI := Orthogonal.symmetry
    EquivalentOver ℂ (symmetricRibbon Orthogonal.Category) (symmetricRibbon (FDRep ℂ G)) :=
  Orthogonal.symmetric_ribbon_rep
