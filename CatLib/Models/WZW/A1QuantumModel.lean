/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:07:41 +08:00
-/
module

public import CatLib.Models.WZW.A1Quantum
public import CatLib.Models.WZW.Model

/-! # The quantum-group realization of the rank-one WZW model -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Model
set_option backward.isDefEq.respectTransparency false

/-- The alcove subcategory of the quantum-group trace quotient with its
induced braiding, conformal twists and Dynkin-coordinate labelling. -/
def quantumRankOne (k : ℕ) : Model (.A 1) k where
  C := A1Step.Supported k
  modular := A1Step.modular k
  labels := A1Step.labels k
  line := A1Step.line k
  repIso := A1Step.lineIso k
  twist := A1Step.twist_line k

end CatLib.WZW.Model
