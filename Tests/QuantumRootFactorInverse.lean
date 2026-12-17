/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:59:10 +08:00
-/
import CatLib.HopfAlgebra.Quantum.RootFactorInverse

open CatLib QuantumGroup QuantumGroup.Lusztig WeightModule RootSeries

section
variable {k ι : Type} [Field k] {D : Datum k ι} (X Y : WeightModule D) (i : ι)

example : series X Y i (coefficient D i) * series X Y i (inverseCoefficient D i) = 1 := by
  rw [← simpleRootFactor_symm]
  apply LinearMap.ext
  intro z
  exact (simpleRootFactor X Y i).apply_symm_apply z

example : series X Y i (inverseCoefficient D i) * series X Y i (coefficient D i) = 1 :=
  inverse_mul_series X Y i
end

#print axioms inverseCoefficient_eq
#print axioms inverseCoefficient_succ
#print axioms simpleRootFactor_symm
#print axioms simpleRootFactor_symm_tmul
