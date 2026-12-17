/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:41:02 +08:00
-/
module

public import CatLib.Modular.WZW.LongestModular
public import CatLib.Models.WZW.Model

/-! # The WZW model from the longest-word quantum-group construction -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Model
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

/-- The simple alcove modules with the longest-word crossing. The hypotheses
are the action of the longest word on generators, the Weyl character identities
and tensor closure after quotienting by negligible morphisms. -/
def quantum {t : DynkinType} {k : ℕ} (h : t.LongestAction k)
    (hw : ∀ a : Weight t k, a.HasAlcoveCharacter) (hc : h.TensorClosed hw) : Model t k where
  C := hc.Supported
  modular := hc.modular
  labels := hc.labels
  line := hc.line
  repIso := hc.lineIso
  twist := hc.twist_line

end CatLib.WZW.Model
