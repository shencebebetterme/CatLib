/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:54:44 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointUMTC
public import CatLib.Classification.Invariant
public import CatLib.NumberTheory.PrimitiveRootPairs
public import CatLib.FusionCategory.Grothendieck.UnitaryMarkedComparison
public import CatLib.FusionCategory.Grothendieck.UnitaryMarkedTransport
public import CatLib.FusionCategory.Grothendieck.UnitaryRibbonClasses

/-! # Unitary modular representatives of the adjoint SU(3) rule

There are exactly two orientations. The generator twist distinguishes
them, and equality of twists gives a unitary equivalence preserving the
specified numbering, with unitary isomorphisms on every simple object.
The construction and the comparison allow arbitrary universes.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory FusionCenter FusionTable TensorCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
universe u v

/-- The allowed orientations, relative to the chosen positive model. -/
def unitaryOrientation (z : ℂ) : Prop :=
  z = ribbonInvariant positiveModel ∨ z = (ribbonInvariant positiveModel)⁻¹

/-- The exact criterion for a comparison preserving the numbered generators
and the twist, including for an input in different universes. -/
theorem marked_modular_iff (P : RibbonRealization ℂ laws) :
    (∃ (Q : UnitaryModularRealization.{u,v} laws) (E : LinearBraidedEquivalence ℂ Q.C P.C),
      PreservesTwist E.equiv.functor Q.ribbon.θ P.ribbon.θ ∧
      ∀ i, SimpleClass.equivOfEquivalence E.equiv (Q.labels i) = P.labels i) ↔
      unitaryOrientation (twistScalar ℂ P.ribbon (P.labels 3)) := by
  let := BraidedFusionCategory.ofExisting ℂ P.C
  rw [P.marked_modular_iff.{u,v},unitary_model_iff_phase P.table_eq P.ribbon,
    positive_iff_phase P.table_eq P.ribbon,positive_phases P.table_eq P.ribbon]
  exact ⟨fun h => h.1,fun h => ⟨h,h,
    P.ribbon.isModular_iff_isMugerNondegenerate.mpr (nondegenerate P.table_eq)⟩⟩

/-- Read the orientation on the actual unitary modular category. -/
def unitaryPhase (P : UnitaryModularRealization laws) : ℂ :=
  twistScalar ℂ P.ribbon (P.labels 3)

theorem unitaryPhase_model (M : RibbonModel) (p : 0 < (ribbonInvariant M).re) :
    unitaryPhase (modularRealizationOfPhase M p) = ribbonInvariant M :=
  markedRibbonOfPhase_twist M p 3

/-- Equality of orientations suffices even with the marking fixed. -/
theorem unitaryMarked_iff (P : UnitaryModularRealization laws)
    (Q : UnitaryModularRealization laws) :
    P.toUnitaryRibbonRealization.MarkedEquivalent Q.toUnitaryRibbonRealization ↔
      unitaryPhase P = unitaryPhase Q := by
  rw [UnitaryRibbonRealization.markedEquivalent_iff]
  constructor
  · rintro ⟨E,_⟩
    exact twist_invariant P.table_eq Q.table_eq
      P.ribbon Q.ribbon ((isBraidedEquivalent_iff_nonempty ℂ _ _).mpr ⟨E⟩)
  exact marked_braided P.table_eq Q.table_eq
    P.ribbon Q.ribbon

theorem unitaryPhase_standard : unitaryPhase modularRealization = ribbonInvariant standard :=
  unitaryPhase_model standard positiveModel_phase

theorem unitaryPhase_opposite : unitaryPhase oppositeRealization = (ribbonInvariant standard)⁻¹ :=
  oppositeRealization_twist 3

theorem unitary_exists_iff (z : ℂ) :
    unitaryOrientation z ↔ ∃ P : UnitaryModularRealization.{u,v} laws, unitaryPhase P = z := by
  constructor
  · intro hz
    obtain ⟨P,hP⟩ : ∃ P : UnitaryModularRealization.{1,0} laws, unitaryPhase P = z := by
      rcases hz with rfl|rfl
      · exact ⟨modularRealization,unitaryPhase_standard⟩
      exact ⟨oppositeRealization,unitaryPhase_opposite⟩
    obtain ⟨Q,E,_,_⟩ := (marked_modular_iff.{u,v} P.toRibbonRealization).mpr
      (show unitaryOrientation (unitaryPhase P) by rw [hP]; exact hz)
    exact ⟨Q,(twist_invariant Q.table_eq P.table_eq Q.ribbon P.ribbon
      ((isBraidedEquivalent_iff_nonempty ℂ _ _).mpr ⟨E⟩)).trans hP⟩
  rintro ⟨Q,rfl⟩
  exact (positive_phases Q.table_eq Q.ribbon).mp
    ((positive_iff_phase Q.table_eq Q.ribbon).mp
      Q.toUnitaryRibbonRealization.positive)

/-- Classify all unitary modular realizations using their standard
equivalence relation, which need not prescribe a marking. -/
theorem unitary_classification :
    ClassifiedBy (UnitaryModularRealization.ribbonSetoid.{u,v} laws)
      unitaryPhase unitaryOrientation where
  exists_iff := unitary_exists_iff
  equiv_iff P Q := by
    have w : (UnitaryModularRealization.ribbonSetoid laws).r P Q ↔
        IsRibbonEquivalent ℂ P.ribbon.θ Q.ribbon.θ :=
      RibbonRealization.ribbonSetoid_iff P.toRibbonRealization Q.toRibbonRealization
    exact w.trans (ribbon_iff P.table_eq Q.table_eq P.ribbon Q.ribbon)

/-- Imposing the original numbering does not split either class. -/
theorem unitary_marked_iff_unmarked (P Q : UnitaryModularRealization.{u,v} laws) :
    P.toUnitaryRibbonRealization.MarkedEquivalent Q.toUnitaryRibbonRealization ↔
      (UnitaryModularRealization.ribbonSetoid laws).r P Q :=
  (unitaryMarked_iff P Q).trans (unitary_classification.equiv_iff P Q).symm

/-- Both representatives use the same marked dagger category. Their
braidings are inequivalent even if the numbering can be permuted. -/
theorem opposite_inequivalent :
    ¬ IsBraidedEquivalent ℂ modularRealization.C oppositeRealization.C := by
  intro h
  exact Complex.primitive_ne_inv (by decide : 2 < 7) (primitive_parameter standard)
    (unitaryPhase_standard.symm.trans ((twist_invariant modularRealization.table_eq
      oppositeRealization.table_eq modularRealization.ribbon oppositeRealization.ribbon h).trans
        unitaryPhase_opposite))

/-- Every realization has a marked unitary comparison with one of the
two concrete models. -/
theorem unitary_cases (P : UnitaryModularRealization laws) :
    P.toUnitaryRibbonRealization.MarkedEquivalent modularRealization.toUnitaryRibbonRealization ∨
    P.toUnitaryRibbonRealization.MarkedEquivalent oppositeRealization.toUnitaryRibbonRealization := by
  rw [unitaryMarked_iff,unitaryMarked_iff,unitaryPhase_standard,unitaryPhase_opposite]
  exact unitary_classification.allowed P

theorem card_unitary_modular :
    Nat.card (Quotient (UnitaryModularRealization.ribbonSetoid.{u,v} laws)) = 2 := by
  let z := ribbonInvariant positiveModel
  let s : Finset ℂ := {z,z⁻¹}
  have e : {x : ℂ // unitaryOrientation x} ≃ s :=
    Equiv.subtypeEquivRight (fun x => by
      simp only [s,Finset.mem_insert,Finset.mem_singleton]; rfl)
  have nz : z ≠ z⁻¹ := Complex.primitive_ne_inv (by decide : 2 < 7)
    (primitive_parameter positiveModel)
  rw [Nat.card_congr unitary_classification.classesEquiv,Nat.card_congr e,
    Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_pair nz]

end CatLib.AdjointThreeFour
