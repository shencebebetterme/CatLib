/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:32:22 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointCalibration
public import CatLib.Classification.RankFive.Modular.AdjointConjugation
public import CatLib.Classification.RankFive.Modular.AdjointUnitaryPhases
public import CatLib.FusionCategory.Unitarity.HilbertEquivalence
public import CatLib.Models.GradedHilbert.MarkedTable

/-! # A marked unitary realization of the adjoint SU(3) level-four rule

Use the integral sector of the original quantum group model.
The calibrated dagger and its induced C*-norm give a unitary tensor
presentation of that very model. Passing to a finite Hilbert grading
keeps all five marked simple classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory FusionCenter FusionTable TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
universe u

variable (M : RibbonRealization.{u,0,0} ℂ laws)

/-- A Hilbert presentation of any marked model in the positive orientation. -/
def hilbertModel (h : 0 < (twistScalar ℂ M.ribbon (M.labels 3)).re) :
    GradedHilbert.UnitaryModel M.C := by
  let := BraidedFusionCategory.ofExisting ℂ M.C
  let D := (simple_forms M).choose
  let s : D.SimpleForms := (simple_forms M).choose_spec.some
  let K := (calibrated M.table_eq M.ribbon h s).some
  let : K.equivalence.functor.Monoidal := by change K.forget.Monoidal; infer_instance
  let : K.equivalence.functor.Additive := by change K.forget.Additive; infer_instance
  let : K.equivalence.functor.Linear ℂ := by change K.forget.Linear ℂ; infer_instance
  exact (GradedHilbert.UnitaryModel.ofUnitary K.Obj).postcompose K.equivalence

variable (h : 0 < (twistScalar ℂ M.ribbon (M.labels 3)).re)

/-- The original based-ring marking transported by this tensor equivalence. -/
def unitaryOfPhase : UnitaryRealization.{1,0} laws :=
  laws.unitaryRealization M.identification (hilbertModel M h)

theorem unitaryOfPhase_labels (i : Fin 5) :
    SimpleClass.equivOfEquivalence (hilbertModel M h).tensorEquivalence
      ((unitaryOfPhase M h).labels i) = M.labels i :=
  (SimpleClass.equivOfEquivalence (hilbertModel M h).tensorEquivalence).apply_symm_apply _

/-- The five labeled simple classes of the unitary adjoint SU(3) model. -/
def unitaryRealization : UnitaryRealization.{1,0} laws :=
  unitaryOfPhase positiveModel positiveModel_phase

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (he : categoryTable ℂ e = rule) (r : RibbonStructure C)
include he

open GradedHilbert in
/-- Unitarizability holds exactly in those two orientations, even if
the original category has large object or morphism universes. -/
theorem unitary_model_iff_phase :
    Nonempty (UnitaryModel C) ↔ 0 < (twistScalar ℂ r (e 3)).re := by
  let := BraidedFusionCategory.ofExisting ℂ positiveModel.C
  constructor
  · exact fun hU => (pseudoUnitary_iff_phase he r).mp hU.some.pseudoUnitary
  intro pos
  have e := (tensor_iff_twist he positiveModel.table_eq r positiveModel.ribbon).mpr
    ((positive_phases he r).mp pos)
  exact e.symm.unitaryModel ⟨hilbertModel positiveModel positiveModel_phase⟩

end CatLib.AdjointThreeFour
