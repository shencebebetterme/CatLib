/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:54:55 +08:00
-/
import CatLib.Modular.WZW.SurvivingModular

/-! # Nondegeneracy without assuming individual Weyl character identities -/

open CatLib CatLib.WZW CategoryTheory
open scoped Classical
noncomputable section
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)

example : IsUnit h.survivingMatrix := h.survivingMatrix_isUnit

example (hc : h.SurvivingClosed) : ModularTensorCategory ℂ hc.Supported := hc.modular

example (hn : ∀ a, h.dimension a ≠ 0) :
    IsUnit (Matrix.of fun a b : Weight t k => h.dimension a * b.actualCharacter a) :=
  h.actualHopfMatrix_isUnit hn

#print axioms DynkinType.LongestAction.survivingMatrix_isUnit
#print axioms DynkinType.LongestAction.SurvivingClosed.modular
#print axioms DynkinType.LongestAction.SurvivingClosed.fullLabels_sMatrix
