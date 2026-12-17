/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:07:00 +08:00
-/
import CatLib.LieTheory.PerfectSpecialLinear
import CatLib.LieTheory.HighestWeight.IntegrablePart
import Mathlib.Basic.Real.Basic

open LieAlgebra CatLib.LieTheory
attribute [local instance 100] LieRing.ofAssociativeRing

example (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A ∈ derivedSeries ℝ (Matrix (Fin 3) (Fin 3) ℝ) 1 ↔ A.trace = 0 :=
  mem_matrix_derived_iff_trace_zero_charZero A

example {K L V ι : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule K L V] (S : ι → LieSubalgebra K L) (v : V)
    (h : ∀ i, FiniteDimensional K (LieSubmodule.lieSpan K (S i) {v})) (x : L) :
    ∀ i, FiniteDimensional K (LieSubmodule.lieSpan K (S i) {⁅x,v⁆}) :=
  (mem_integrablePart S _).mp ((integrablePart S V).lie_mem ((mem_integrablePart S v).mpr h))

#print axioms specialLinear_perfect
#print axioms mem_matrix_derived_iff_trace_zero_charZero
#print axioms integrablePart
#print axioms mem_integrablePart
#print axioms isIntegrableFor_integrablePart
