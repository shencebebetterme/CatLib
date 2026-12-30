/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:39:58 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointUnitarity
public import CatLib.Models.GradedHilbert.MarkedModular

/-! # The marked unitary modular adjoint SU(3) model

In either positive orientation the Hilbert tensor equivalence preserves
the chosen braiding, the twist and all five simple labels. In particular
the S and T entries are preserved in their original order.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory FusionCenter FusionTable TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
universe u

variable (M : RibbonRealization.{u,0,0} ℂ laws)
    (pos : 0 < (twistScalar ℂ M.ribbon (M.labels 3)).re)

/-- The marked ribbon model carried by the unitary realization. -/
def markedRibbonOfPhase : RibbonModel := by
  let := BraidedFusionCategory.ofExisting ℂ M.C
  exact laws.hilbertRibbon M.identification (hilbertModel M pos) M.ribbon

theorem markedRibbonOfPhase_underlying :
    (markedRibbonOfPhase M pos).toRealization = (unitaryOfPhase M pos).toRealization := rfl

/-- The model with its actual marking and nondegenerate ribbon. -/
def modularRealizationOfPhase : UnitaryModularRealization.{1,0} laws := by
  let := BraidedFusionCategory.ofExisting ℂ M.C
  exact laws.hilbertUnitaryModular M.identification (hilbertModel M pos) M.ribbon
    ((positive_iff_phase M.table_eq M.ribbon).mpr pos)
    (M.ribbon.isModular_iff_isMugerNondegenerate.mpr (nondegenerate M.table_eq))

theorem modularRealizationOfPhase_ribbon :
    (modularRealizationOfPhase M pos).toRibbonRealization = markedRibbonOfPhase M pos := rfl

theorem modularRealizationOfPhase_underlying :
    (modularRealizationOfPhase M pos).toUnitaryRealization = unitaryOfPhase M pos := rfl

/-- The actual C*-tensor model with the specified positive ribbon. -/
@[instance_reducible] def umtcOfPhase : UMTC (unitaryOfPhase M pos).C :=
  inferInstanceAs (UMTC (modularRealizationOfPhase M pos).C)

theorem umtcOfPhase_ribbon :
    (umtcOfPhase M pos).ribbon = (markedRibbonOfPhase M pos).ribbon := rfl

/-- The forgetful comparison preserves the specified braiding. -/
def comparisonOfPhase : LinearBraidedEquivalence ℂ (markedRibbonOfPhase M pos).C M.C := by
  let := BraidedFusionCategory.ofExisting ℂ M.C
  exact (hilbertModel M pos).braidedComparison

theorem comparisonOfPhase_ribbon :
    PreservesTwist (comparisonOfPhase M pos).equiv.functor
      (markedRibbonOfPhase M pos).ribbon.θ M.ribbon.θ := by
  let := BraidedFusionCategory.ofExisting ℂ M.C
  exact (hilbertModel M pos).preserves_twist M.ribbon

theorem comparisonOfPhase_labels (i : Fin 5) :
    SimpleClass.equivOfEquivalence (comparisonOfPhase M pos).equiv
      ((markedRibbonOfPhase M pos).labels i) = M.labels i :=
  unitaryOfPhase_labels M pos i

theorem markedRibbonOfPhase_sMatrix (i j : Fin 5) :
    (markedRibbonOfPhase M pos).ribbon.sMatrix ℂ ((markedRibbonOfPhase M pos).labels i)
      ((markedRibbonOfPhase M pos).labels j) = M.ribbon.sMatrix ℂ (M.labels i) (M.labels j) := by
  let := BraidedFusionCategory.ofExisting ℂ M.C
  exact laws.hilbertRibbon_sMatrix M.identification (hilbertModel M pos) M.ribbon i j

theorem markedRibbonOfPhase_twist (i : Fin 5) :
    twistScalar ℂ (markedRibbonOfPhase M pos).ribbon ((markedRibbonOfPhase M pos).labels i) =
      twistScalar ℂ M.ribbon (M.labels i) := by
  let := BraidedFusionCategory.ofExisting ℂ M.C
  exact laws.hilbertRibbon_twist M.identification (hilbertModel M pos) M.ribbon i

/-- The positive orientation of the unitary modular model. -/
def modularRealization : UnitaryModularRealization.{1,0} laws :=
  modularRealizationOfPhase positiveModel positiveModel_phase

/-- The chosen five-label unitary realization with its modular structure. -/
@[instance_reducible] def umtc : UMTC unitaryRealization.C :=
  umtcOfPhase positiveModel positiveModel_phase

/-- Reverse the crossings and twist on a marked unitary adjoint category. -/
def unitaryReverse (P : UnitaryModularRealization laws) : UnitaryModularRealization laws := by
  let B : UnitaryBraidedRealization laws :=
    .mk P.toUnitaryRealization (braiding := reverseBraiding P.C)
  let r : RibbonStructure B.C := P.ribbon.reverse
  have pos : PositiveRibbon r := P.toUnitaryRibbonRealization.positive.reverse
  exact ⟨⟨B,r,(isUnitaryRibbon_iff_positive r).mpr pos⟩,
    r.isModular_iff_isMugerNondegenerate.mpr (nondegenerate B.table_eq)⟩

theorem unitaryReverse_underlying (P : UnitaryModularRealization laws) :
    (unitaryReverse P).toUnitaryRealization = P.toUnitaryRealization := rfl

theorem unitaryReverse_braiding (P : UnitaryModularRealization laws) :
    (unitaryReverse P).braiding = reverseBraiding P.C := rfl

@[simp] theorem unitaryReverse_involutive (P : UnitaryModularRealization laws) :
    unitaryReverse (unitaryReverse P) = P := rfl

theorem unitaryReverse_twist (P : UnitaryModularRealization laws) (i : Fin 5) :
    twistScalar ℂ (unitaryReverse P).ribbon ((unitaryReverse P).labels i) =
      (twistScalar ℂ P.ribbon (P.labels i))⁻¹ :=
  reverseRibbon_twist P.ribbon (P.labels i)

open scoped ComplexConjugate in
theorem unitaryReverse_sMatrix (P : UnitaryModularRealization laws) (i j : Fin 5) :
    (unitaryReverse P).ribbon.sMatrix ℂ ((unitaryReverse P).labels i) ((unitaryReverse P).labels j) =
      conj (P.ribbon.sMatrix ℂ (P.labels i) (P.labels j)) := by
  let := Fintype.ofEquiv (Fin 5) P.labels
  exact reverseRibbon_sMatrix P.ribbon (P.labels i) (P.labels j)

/-- The second orientation has the same tensor category, dagger and
simple representatives as the positive quantum group model. -/
def oppositeRealization : UnitaryModularRealization.{1,0} laws := unitaryReverse modularRealization

theorem oppositeRealization_underlying :
    oppositeRealization.toUnitaryRealization = unitaryRealization := rfl

theorem oppositeRealization_twist (i : Fin 5) :
    twistScalar ℂ oppositeRealization.ribbon (oppositeRealization.labels i) =
      (twistScalar ℂ standard.ribbon (standard.labels i))⁻¹ :=
  (unitaryReverse_twist modularRealization i).trans
    (congrArg Inv.inv (markedRibbonOfPhase_twist standard positiveModel_phase i))

open scoped ComplexConjugate in
theorem oppositeRealization_sMatrix (i j : Fin 5) :
    oppositeRealization.ribbon.sMatrix ℂ (oppositeRealization.labels i)
      (oppositeRealization.labels j) = conj (standard.ribbon.sMatrix ℂ (standard.labels i)
      (standard.labels j)) := by
  exact (unitaryReverse_sMatrix modularRealization i j).trans
      (congrArg conj (markedRibbonOfPhase_sMatrix standard positiveModel_phase i j))

end CatLib.AdjointThreeFour
