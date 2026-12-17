/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:41:12 +08:00
-/
import CatLib.Models.WZW.Quantum

/-! # The alcove-supported modular category and its WZW model -/

open CatLib CatLib.WZW CategoryTheory MonoidalCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)
  (hw : ∀ a : Weight t k, a.HasAlcoveCharacter) (hc : h.TensorClosed hw)
  (a b c : Weight t k)

example : ModularTensorCategory ℂ hc.Supported := hc.modular
example : Weight t k ≃ SimpleClass hc.Supported := hc.labels
example : hc.line (Weight.vacuum t k) ≅ 𝟙_ hc.Supported := hc.vacuumIso
example : t.verlinde k a b c =
    (Module.finrank ℂ (hc.line c ⟶ hc.line a ⊗ hc.line b) : ℂ) := hc.verlinde_finrank a b c

example : Nat.card (SimpleClass (Model.quantum h hw hc).C) = Fintype.card (Weight t k) :=
  (Model.quantum h hw hc).rank

#print axioms DynkinType.LongestAction.TensorClosed.of_split
#print axioms DynkinType.LongestAction.TensorClosed.closed
#print axioms DynkinType.LongestAction.TensorClosed.ribbonFusion
#print axioms DynkinType.LongestAction.TensorClosed.normalizedS
#print axioms DynkinType.LongestAction.TensorClosed.modular
#print axioms DynkinType.LongestAction.TensorClosed.labels_charge
#print axioms DynkinType.LongestAction.TensorClosed.verlinde_finrank
#print axioms Model.quantum
