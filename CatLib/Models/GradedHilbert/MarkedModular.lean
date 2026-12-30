/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:38:57 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.UnitaryRibbonRealization
public import CatLib.Models.GradedHilbert.ModularTransport

/-! # Marked ribbon transport to a graded Hilbert model

The underlying marked category is the existing unitary realization.
The induced bijection of simple classes keeps the original indexing,
so neither matrix needs an extra permutation.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable.Laws
open CategoryTheory FusionCenter TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000

variable {n : ℕ} {t : FusionTable n} {u d} (h : t.Laws u d)
    {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (Q : Categorification h.basedRingData ℂ C) (V : GradedHilbert.UnitaryModel C)
    (r : RibbonStructure C)

attribute [local instance] GradedHilbert.UnitaryModel.braiding
attribute [local instance] GradedHilbert.UnitaryModel.braidedFusion

/-- The marked Hilbert model with its induced unitary braiding. -/
def hilbertUnitaryBraided : UnitaryBraidedRealization.{1,0} h :=
  .mk (h.unitaryRealization Q V) (braiding := V.braiding)

/-- The lifted ribbon has the same marking as the unitary fusion model. -/
def hilbertRibbon : RibbonRealization.{1,0,0} ℂ h :=
  .mk (h.hilbertUnitaryBraided Q V).toBraidedRealization (V.pulledRibbon r)

theorem hilbertRibbon_marking :
    (h.hilbertRibbon Q V r).toRealization = (h.unitaryRealization Q V).toRealization := rfl

theorem hilbertRibbon_labels (i : Fin n) :
    (V.modularComparison r).labels ((h.hilbertRibbon Q V r).labels i) = Q.indices i := by
  rw [V.modularComparison_labels]
  exact (SimpleClass.equivOfEquivalence V.tensorEquivalence).apply_symm_apply _

/-- The S-matrix agrees entry by entry in the original numbering. -/
theorem hilbertRibbon_sMatrix (i j : Fin n) :
    (h.hilbertRibbon Q V r).ribbon.sMatrix ℂ
      ((h.hilbertRibbon Q V r).labels i) ((h.hilbertRibbon Q V r).labels j) =
      r.sMatrix ℂ (Q.indices i) (Q.indices j) := by
  rw [← h.hilbertRibbon_labels Q V r i,← h.hilbertRibbon_labels Q V r j]
  exact (V.modularComparison r).entry _ _

/-- Likewise for the diagonal of T. -/
theorem hilbertRibbon_twist (i : Fin n) :
    twistScalar ℂ (h.hilbertRibbon Q V r).ribbon ((h.hilbertRibbon Q V r).labels i) =
      twistScalar ℂ r (Q.indices i) := by
  rw [← h.hilbertRibbon_labels Q V r i]
  exact (V.modularComparison r).twist _

/-- Positivity alone gives a bundled unitary ribbon presentation. -/
def hilbertUnitaryRibbon (p : PositiveRibbon r) : UnitaryRibbonRealization.{1,0} h :=
  ⟨h.hilbertUnitaryBraided Q V, V.pulledRibbon r, V.unitaryOfPositive r p⟩

/-- The same presentation, with the nondegeneracy witness. -/
def hilbertUnitaryModular (p : PositiveRibbon r) (m : r.IsModular ℂ) :
    UnitaryModularRealization.{1,0} h :=
  (h.hilbertUnitaryRibbon Q V r p).withModular (V.modularOfPositive r p m).modular

theorem hilbertUnitaryRibbon_forget (p : PositiveRibbon r) :
    (h.hilbertUnitaryRibbon Q V r p).toRibbonRealization = h.hilbertRibbon Q V r := rfl

theorem hilbertUnitaryModular_forget (p : PositiveRibbon r) (m : r.IsModular ℂ) :
    (h.hilbertUnitaryModular Q V r p m).toUnitaryRealization = h.unitaryRealization Q V := rfl

end CatLib.FusionTable.Laws
