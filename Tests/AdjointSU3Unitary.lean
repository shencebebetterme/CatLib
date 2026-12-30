/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:00:09 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointUnitaryClasses

/-! # Unitary modular transport and the two adjoint SU(3) orientations -/

@[expose] public section
noncomputable section
open CategoryTheory CatLib FusionCenter FusionTable TensorCategory AdjointThreeFour
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
universe u v

section
open WZW.SpecialLinearThree

example : GradedHilbert.UnitaryModel Integral :=
  hilbertModel standard positiveModel_phase

example : UMTC unitaryRealization.C := umtc

example (i : Fin 5) :
    SimpleClass.equivOfEquivalence (comparisonOfPhase standard positiveModel_phase).equiv
      (unitaryRealization.labels i) = integralLabels i :=
  comparisonOfPhase_labels standard positiveModel_phase i

example (i j : Fin 5) :
    modularRealization.ribbon.sMatrix ℂ (modularRealization.labels i)
      (modularRealization.labels j) = integralRibbon.sMatrix ℂ (integralLabels i) (integralLabels j) :=
  markedRibbonOfPhase_sMatrix standard positiveModel_phase i j

example (i : Fin 5) :
    twistScalar ℂ modularRealization.ribbon (modularRealization.labels i) =
      twistScalar ℂ integralRibbon (integralLabels i) :=
  markedRibbonOfPhase_twist standard positiveModel_phase i

example : oppositeRealization.toUnitaryRealization = modularRealization.toUnitaryRealization :=
  unitaryReverse_underlying modularRealization

example (i : Fin 5) :
    twistScalar ℂ oppositeRealization.ribbon (oppositeRealization.labels i) =
      (twistScalar ℂ integralRibbon (integralLabels i))⁻¹ :=
  oppositeRealization_twist i

open scoped ComplexConjugate in
example (i j : Fin 5) :
    oppositeRealization.ribbon.sMatrix ℂ (oppositeRealization.labels i)
      (oppositeRealization.labels j) =
      conj (integralRibbon.sMatrix ℂ (integralLabels i) (integralLabels j)) :=
  oppositeRealization_sMatrix i j

end

example (P : RibbonRealization ℂ laws) (p : 0 < (twistScalar ℂ P.ribbon (P.labels 3)).re) :
    ∃ (Q : UnitaryModularRealization.{u,v} laws) (E : LinearBraidedEquivalence ℂ Q.C P.C),
      PreservesTwist E.equiv.functor Q.ribbon.θ P.ribbon.θ ∧
      ∀ i, SimpleClass.equivOfEquivalence E.equiv (Q.labels i) = P.labels i := by
  let := BraidedFusionCategory.ofExisting ℂ P.C
  exact (marked_modular_iff P).mpr ((positive_phases P.table_eq P.ribbon).mp p)

example (P : UnitaryModularRealization laws) (Q : UnitaryModularRealization laws) :
    P.toUnitaryRibbonRealization.MarkedEquivalent Q.toUnitaryRibbonRealization ↔
      twistScalar ℂ P.ribbon (P.labels 3) = twistScalar ℂ Q.ribbon (Q.labels 3) :=
  unitaryMarked_iff P Q

example : ∃ Q : UnitaryModularRealization.{u,v} laws,
    unitaryPhase Q = (ribbonInvariant standard)⁻¹ ∧
    ¬ modularRealization.toUnitaryRibbonRealization.MarkedEquivalent
      Q.toUnitaryRibbonRealization := by
  obtain ⟨Q,e⟩ := (unitary_exists_iff.{u,v} (ribbonInvariant standard)⁻¹).mp (Or.inr rfl)
  refine ⟨Q,e,fun a => Complex.primitive_ne_inv (by decide : 2 < 7)
    (primitive_parameter standard) ?_⟩
  exact (unitaryPhase_model standard positiveModel_phase).symm.trans
    (((unitaryMarked_iff _ _).mp a).trans e)

example : UnitaryModularRealization.unitaryModularCount laws = 2 :=
  card_unitary_modular.{1,0}

#print axioms CatLib.AdjointThreeFour.unitaryRealization
#print axioms CatLib.AdjointThreeFour.standard_positive
#print axioms CatLib.AdjointThreeFour.unitary_model_iff_phase
#print axioms CatLib.AdjointThreeFour.modularRealization
#print axioms CatLib.AdjointThreeFour.opposite_inequivalent
#print axioms CatLib.AdjointThreeFour.unitary_cases
#print axioms CatLib.AdjointThreeFour.unitary_marked_iff_unmarked
#print axioms CatLib.AdjointThreeFour.card_unitary_modular
#print axioms CatLib.FusionTable.UnitaryBraidedRealization.canonicalEquiv
#print axioms CatLib.FusionTable.RibbonRealization.marked_modular_iff
