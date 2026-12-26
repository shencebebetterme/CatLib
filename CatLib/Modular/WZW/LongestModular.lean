/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:40:26 +08:00
-/
module

public import CatLib.Modular.WZW.LongestSupported
public import CatLib.Modular.WZW.LongestTrace
public import CatLib.Modular.WZW.Fusion

/-! # Modularity of the alcove-supported tensor category

Given the Weyl characters of the chosen alcove simples and tensor closure
of their images, the longest crossing gives the normalized Kac–Peterson
matrix. Its invertibility proves modularity. The categorical Verlinde
formula then gives the actual intertwiner dimensions and dual labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
attribute [local instance] projectedTensorCategory
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)
  (hw : ∀ a : Weight t k, a.HasAlcoveCharacter)

theorem projectedAlcove_hopfLink (a b : Weight t k) :
    t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) •
      (h.projectedRibbon.trace
        (doubleBraiding (h.projectedAlcove hw a) (h.projectedAlcove hw b)).hom).asHom =
      t.normalizedS k a b • 𝟙 (𝟙_ h.AmbientQuotient) := by
  have eq := (h.projected_hopfLink_iff a b (h.dimension_ne_zero a (hw a))
    (h.dimension_ne_zero b (hw b)) _).mpr (h.hopfLink a b (hw a) (hw b))
  unfold projectedAlcove
  rw [eq, smul_smul, mul_div_cancel₀ _ (t.normalizedS_vacuum_ne_zero k _)]

namespace TensorClosed
variable {h hw} (hc : h.TensorClosed hw)

local instance (priority := high) : Abelian hc.Supported := hc.ribbonFusion.abelian

set_option maxRecDepth 4096 in
/-- The double-braid traces are the WZW matrix after normalization by the vacuum. -/
theorem normalizedS :
    t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) •
      ((RibbonCategory.ribbon (C := hc.Supported)).sMatrix ℂ).submatrix hc.labels hc.labels =
    t.normalizedS k :=
  simpleSupport.smul_sMatrix_eq ℂ (h.support hw) h.projected_semisimple hc.closed h.projectedRibbon
    (Equiv.ofInjective _ (h.projectedAlcoveClasses hw).injective)
    (h.projectedAlcove hw) (h.projectedRepIso hw) _ _ (h.projectedAlcove_hopfLink hw)

set_option maxRecDepth 4096 in
/-- The quantum-group construction needs no separate assumption on the modular matrix. -/
@[instance_reducible] def modular : ModularTensorCategory ℂ hc.Supported :=
  simpleSupport.modular ℂ (h.support hw) h.projected_semisimple hc.closed h.projectedRibbon
    (Equiv.ofInjective _ (h.projectedAlcoveClasses hw).injective)
    (h.projectedAlcove hw) (h.projectedRepIso hw) _ _ (h.projectedAlcove_hopfLink hw)
    (t.normalizedS_isUnit k)

theorem labels_charge (a : Weight t k) :
    hc.labels (t.charge k a) = fusionDualClass ℂ (hc.labels a) :=
  t.categorical_charge k (RibbonCategory.ribbon (C := hc.Supported))
    hc.labels hc.labels_vacuum _ (fun i j => congrFun (congrFun hc.normalizedS i) j) a

theorem verlinde_finrank (a b c : Weight t k) :
    t.verlinde k a b c =
      (Module.finrank ℂ (hc.line c ⟶ hc.line a ⊗ hc.line b) : ℂ) := by
  refine (t.categorical_verlinde k (RibbonCategory.ribbon (C := hc.Supported))
    hc.labels hc.labels_vacuum _ (fun i j => congrFun (congrFun hc.normalizedS i) j) a b c).trans ?_
  exact congrArg Nat.cast (Linear.homCongr ℂ (hc.lineIso c)
    ((hc.lineIso a) ⊗ᵢ (hc.lineIso b))).finrank_eq

end TensorClosed
end CatLib.WZW.DynkinType.LongestAction
