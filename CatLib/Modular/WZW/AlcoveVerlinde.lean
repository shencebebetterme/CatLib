/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:25:11 +08:00
-/
module

public import CatLib.Modular.WZW.AlcoveOrthogonality
public import CatLib.Modular.WZW.Fusion

/-! # Categorical modular data from closure and the dimension formula

The labels in these statements are the original surviving alcove lines.
The character theorem identifies their normalized Hopf pairing, so the
general categorical Verlinde formula supplies the intertwiner dimensions.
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
  (hd : ∀ a : Weight t k, h.dimension a = (a.qdim : ℂ))
local instance (priority := high) : Abelian hc.Supported := hc.ribbonFusion.abelian
include hd

/-- Double braiding gives the Kac–Peterson matrix with the vacuum normalization. -/
theorem alcove_normalizedS :
    t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) •
      ((RibbonCategory.ribbon (C := hc.Supported)).sMatrix ℂ).submatrix hc.alcoveLabels hc.alcoveLabels =
    t.normalizedS k := by
  ext a b
  rw [Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul, hc.alcove_sMatrix, hd,
    b.actualCharacter_eq a (hc.characters hd b), t.character_alcove, ← mul_assoc, mul_comm _ (a.qdim : ℂ),
    ← t.normalizedS_vacuum_qdim, mul_div_cancel₀ _ (t.normalizedS_vacuum_ne_zero k a),
    t.normalizedS_symmetric]

theorem alcove_labels_charge (a : Weight t k) :
    hc.alcoveLabels (t.charge k a) = fusionDualClass ℂ (hc.alcoveLabels a) :=
  t.categorical_charge k (RibbonCategory.ribbon (C := hc.Supported))
    hc.alcoveLabels hc.alcoveLabels_vacuum _
    (fun i j => congrFun (congrFun (hc.alcove_normalizedS hd) i) j) a

/-- The algebraic structure constants are dimensions of the actual Hom spaces. -/
theorem alcove_verlinde_finrank (a b c : Weight t k) :
    t.verlinde k a b c =
      (Module.finrank ℂ (hc.alcoveLine c ⟶ hc.alcoveLine a ⊗ hc.alcoveLine b) : ℂ) := by
  refine (t.categorical_verlinde k (RibbonCategory.ribbon (C := hc.Supported))
    hc.alcoveLabels hc.alcoveLabels_vacuum _
    (fun i j => congrFun (congrFun (hc.alcove_normalizedS hd) i) j) a b c).trans ?_
  exact congrArg Nat.cast (Linear.homCongr ℂ (hc.alcoveLineIso c)
    ((hc.alcoveLineIso a) ⊗ᵢ (hc.alcoveLineIso b))).finrank_eq

end CatLib.WZW.DynkinType.LongestAction.SurvivingClosed
