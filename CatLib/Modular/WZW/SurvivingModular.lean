/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:52:33 +08:00
-/
module

public import CatLib.Modular.WZW.SurvivingSupport

/-! # Modularity from tensor closure of the surviving alcove simples

The actual Hopf matrix already proves nondegeneracy. The full alcove
indexes the resulting modular category whenever every labelled simple
has nonzero pivotal dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction.SurvivingClosed
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
attribute [local instance] projectedTensorCategory
variable {t : DynkinType} {k : ℕ} {h : t.LongestAction k} (hc : h.SurvivingClosed)

local instance (priority := high) : Abelian hc.Supported := hc.ribbonFusion.abelian

/-- The actual Hopf pairing is the categorical S-matrix on these representatives. -/
theorem sMatrix :
    ((RibbonCategory.ribbon (C := hc.Supported)).sMatrix ℂ).submatrix hc.labels hc.labels =
      h.survivingMatrix := by
  have e := simpleSupport.smul_sMatrix_eq ℂ h.survivingSupport h.projected_semisimple hc.closed
    h.projectedRibbon (Equiv.ofInjective _ h.survivingClasses.injective)
    h.survivingLine h.survivingRepIso 1 h.survivingMatrix
    (fun i j => (one_smul ℂ _).trans (h.surviving_hopfLink i j))
  exact (one_smul ℂ _).symm.trans e

/-- Tensor closure alone suffices for modularity of the surviving lines. -/
@[instance_reducible] def modular : ModularTensorCategory ℂ hc.Supported :=
  simpleSupport.modular ℂ h.survivingSupport h.projected_semisimple hc.closed h.projectedRibbon
    (Equiv.ofInjective _ h.survivingClasses.injective) h.survivingLine h.survivingRepIso
    1 h.survivingMatrix (fun i j => (one_smul ℂ _).trans (h.surviving_hopfLink i j))
    h.survivingMatrix_isUnit

variable (hn : ∀ a, h.dimension a ≠ 0)

/-- All alcove labels are present under the nonvanishing condition. -/
def fullLabels : Weight t k ≃ SimpleClass hc.Supported :=
  (show Weight t k ≃ h.Survivor from
    ⟨fun a => ⟨a,hn a⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩).trans hc.labels

theorem fullLabels_vacuum : hc.fullLabels hn (Weight.vacuum t k) = fusionUnitClass ℂ :=
  hc.labels_vacuum

theorem fullLabels_sMatrix (a b : Weight t k) :
    (RibbonCategory.ribbon (C := hc.Supported)).sMatrix ℂ (hc.fullLabels hn a) (hc.fullLabels hn b) =
      h.dimension a * b.actualCharacter a :=
  congrFun (congrFun hc.sMatrix ⟨a,hn a⟩) ⟨b,hn b⟩

end CatLib.WZW.DynkinType.LongestAction.SurvivingClosed
