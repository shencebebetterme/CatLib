/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:20:56 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Complete
public import CatLib.Modular.WZW.TypeE8Solve

/-! # The quantum-group modular tensor category for E₈ at every level -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {k : ℕ}

theorem closed (k : ℕ) : (E₈.longestAction k).SurvivingClosed :=
  closed_of_rows all_rows k

@[instance_reducible] def modular (k : ℕ) : ModularTensorCategory ℂ (closed k).Supported :=
  (closed k).modular

theorem dimension (h : E₈.LongestAction k) (a : Weight E₈ k) : h.dimension a = (a.qdim : ℂ) :=
  dimension_of_rows all_rows h a

theorem characters (a : Weight E₈ k) : a.HasAlcoveCharacter :=
  characters_of_rows all_rows a

end CatLib.WZW.TypeE8
