/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:03:43 +08:00
-/
import CatLib.Modular.WZW.VacuumExtensions

/-! # Isolation of the unit and survival of all alcove modules -/

open CatLib CatLib.WZW CategoryTheory
noncomputable section
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k) (a : Weight t k)

example : (t.typeOnePivotal k).leftTrace (𝟙 a.integrableModule) ≠ 0 := h.leftTrace_ne_zero a

example : h.dimension a ≠ 0 := h.dimension_nonzero a

#print axioms CatLib.leftQuantumTrace_ne_zero_of_isolated_unit
#print axioms DynkinType.affineRelated_vacuum
#print axioms DynkinType.LongestAction.dimension_nonzero
