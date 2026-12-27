/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:58:07 +08:00
-/
import CatLib.OperatorAlgebra.Subfactor.IndexValues

open VonNeumannAlgebra
open scoped ENNReal

universe u

example : (jonesIndices.{u} ∩ Set.Ico 1 4).Countable := by
  rw [jonesIndices_below_four]
  exact discreteJonesIndices_countable

example : (⊤ : ℝ≥0∞) ∈ jonesIndices.{u} := by
  rw [jonesIndex_values]
  exact Or.inr (Set.mem_Ici.mpr (show (4 : ℝ≥0∞) ≤ ⊤ from le_top))

#print axioms VonNeumannAlgebra.jonesIndex_values
#print axioms VonNeumannAlgebra.exists_nonintegral_jonesIndex
