/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:36:39 +08:00
-/
module

import CatLib.Classification.RankFive.LevelFourUnitary
import CatLib.Classification.RankFive.LevelFourBraidings

/-! # Classification and concrete models of the level-four fusion rule -/

noncomputable section
open CatLib CategoryTheory MonoidalCategory
open CatLib.FusionTable CatLib.FusionCenter CatLib.TensorCategory
open CatLib.QuantumSL2 CatLib.SlTwo CatLib.SlTwo.LevelFour

example : Nat.card (Quotient tensorRel) = 2 ∧ Nat.card (Quotient markedBraidedRel) = 8 ∧
    Nat.card (Quotient braidedRel) = 4 ∧ Nat.card (Quotient ribbonRel) = 8 :=
  ⟨card_tensor,card_marked,card_braided,card_ribbon⟩

-- Reversing the parity sign keeps the braiding and changes the ribbon class.
example : braidedRel.r (signedModel (-1) (by norm_num)).toBraidedRealization
      standard.toBraidedRealization ∧
    ¬ ribbonRel.r (signedModel (-1) (by norm_num)) standard := by
  refine ⟨braidedRel.refl _,fun h => ?_⟩
  have a := (ribbon_classification.equiv_iff _ _).mp h
  rw [signedModel_invariant,standard_invariant] at a
  norm_num at a

local notation "H" => RankFive.table_laws RankFive.Model.su2Level4

example : UnitaryRealization.unitaryTensorCount H = 2 := unitary_card

example : Nonempty (GradedHilbert.UnitaryModel (TemperleyLieb.Completion 4)) :=
  completion_unitary

example : IsTensorEquivalent ℂ (unitaryRepresentative true).C (TemperleyLieb.Completion 4) :=
  positive_equiv

example : IsTensorEquivalent ℂ (unitaryRepresentative false).C (SU2 4) :=
  negative_equiv

example (x : Quotient braidedRel) :
    Nat.card {y : Quotient ribbonRel // RibbonRealization.forgetRibbon ℂ (H) y = x} = 2 :=
  card_ribbon_fiber x

example (x : Quotient tensorRel) :
    Nat.card {y : Quotient braidedRel // BraidedRealization.forgetBraiding ℂ (H) y = x} = 2 :=
  card_braided_fiber x

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Weight 4 ≃ SimpleClass C) (he : categoryTable ℂ e = table 4)
include he

example : Nonempty (GradedHilbert.UnitaryModel C) := unitarizable e he

example : ∃! b, IsTensorEquivalent ℂ (unitaryRepresentative b).C C :=
  unique_unitary_model e he

example (b : Bool) : IsTensorEquivalent ℂ (unitaryRepresentative b).C C ↔
    loop e he = if b then (Real.sqrt 3 : ℂ) else -(Real.sqrt 3 : ℂ) :=
  unitaryRepresentative_iff e he b

-- The two loop signs characterize the actual tensor categories, even
-- when the equivalence may exchange the two possible generators.
example : Xor (IsTensorEquivalent ℂ C (SU2 4))
    (IsTensorEquivalent ℂ C (TemperleyLieb.Completion 4)) :=
  concrete_dichotomy e he

omit he in
example {q r : ℂˣ} (hq : IsPrimitiveRoot ((q : ℂ)^2) (4+2))
    (hr : IsPrimitiveRoot ((r : ℂ)^2) (4+2)) :
    letI := Weyl.tensorStable hq
    letI := Weyl.tensorStable hr
    IsTensorEquivalent ℂ (Tilting.Quotient q) (Tilting.Quotient r) ↔ q = r ∨ q = r⁻¹ :=
  tilting_equivalence_iff hq hr

-- These are actual structures on the fixed tensor category.
example : Nat.card (BraidedCategory C) = 4 ∧ Nat.card (RibbonChoices C) = 8 :=
  ⟨card_braidings e he,card_ribbonChoices e he⟩

example (x : CompatibleClass e he) :
    Nat.card {b : BraidedCategory C // classOfBraiding e he b = x} = 2 :=
  card_braidingFiber e he x

variable [BraidedCategory C]

example : Nat.card (RibbonStructure C) = 2 := card_ribbons e he

example (r : RibbonStructure C) :
    letI := BraidedFusionCategory.ofExisting ℂ C
    r.IsPrimeModular ℂ :=
  prime e he r

open scoped QuantumSL2.Weyl.Principal in
example (r : RibbonStructure C) :
    IsRibbonEquivalent ℂ r.θ (Weyl.Principal.ribbon 4).θ ↔
      bracket e he ^ 2 = qPhase 4 1 ∧ ribbonSign e he r = 1 :=
  principal_ribbon_iff e he r

#print axioms LevelFour.tensor_iff
#print axioms LevelFour.braided_iff
#print axioms LevelFour.ribbon_iff
#print axioms LevelFour.card_braided_fiber
#print axioms LevelFour.card_ribbon_fiber
#print axioms LevelFour.principal_ribbon_iff
#print axioms LevelFour.card_braidings
#print axioms LevelFour.card_ribbonChoices

#print axioms LevelFour.Positive.loop_eq_sqrt
#print axioms LevelFour.recognize_unitary
#print axioms LevelFour.unitary_card
