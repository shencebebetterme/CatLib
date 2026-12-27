/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:13:10 +08:00
-/
import CatLib.HopfAlgebra.Quantum.CompleteReducibility
import Mathlib.Analysis.Complex.Polynomial.Basic

open CatLib.QuantumGroup

variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

example (C : CartanDatum I) (hC : C.IsFiniteType) (q : ℂˣ) (hq : ¬ IsOfFinOrder q)
    [Module (U (Datum.ofInfiniteOrder C hq)) V]
    [IsScalarTower ℂ (U (Datum.ofInfiniteOrder C hq)) V] :
    IsSemisimpleModule (U (Datum.ofInfiniteOrder C hq)) V :=
  isSemisimpleModule_of_finiteDimensional two_ne_zero hC hq
