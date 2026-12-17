/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:20:20 +08:00
-/
import CatLib.LieTheory.TraceCriterion

open CatLib.LieTheory LieAlgebra

variable (K L : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L]

example [IsSolvable L] (x y z : L) : killingForm K L x ⁅y,z⁆ = 0 := by
  apply (isSolvable_iff_killingForm_apply_lie_eq_zero K L).mp inferInstance
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)

example (M : Type*) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] (h : (LieModule.traceForm K L M).Nondegenerate) :
    radical K L = center K L := by
  have := hasCentralRadical_of_nondegenerate_traceForm K L M h
  exact radical_eq_center

#print axioms quotient_isIrreducible_of_isCoatom
#print axioms traceForm_solvableIdeal_bracket
#print axioms solvableIdeal_baseChange
#print axioms traceForm_radical_bracket
#print axioms hasCentralRadical_of_nondegenerate_traceForm
#print axioms radical_eq_killingCompl_derived
#print axioms isSolvable_iff_killingForm_apply_lie_eq_zero
