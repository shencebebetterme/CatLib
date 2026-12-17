/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:11:09 +08:00
-/
import CatLib.LieTheory.DerivedNilpotent
import CatLib.LieTheory.InvariantFlag
import CatLib.LieTheory.SimpleSlTwo
import CatLib.LieTheory.TriangularMatrices
import Mathlib.Analysis.Complex.Polynomial.Basic

open CatLib.LieTheory LieAlgebra

example : LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ)
    (SpecialLinear.sl (Fin 2) ℂ) := slTwo_adjoint_irreducible ℂ

example : LieRing.IsNilpotent (triangularMatrixLie ℤ 4 1) :=
  strictlyUpperTriangular_isNilpotent ℤ 4

example (L : Type*) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [LieRing.IsNilpotent (derivedSeries ℂ L 1)] : IsSolvable L :=
  (isSolvable_iff_isNilpotent_derived ℂ L).mpr inferInstance

#print axioms triangularMatrixLie
#print axioms upperTriangular_isSolvable
#print axioms strictlyUpperTriangular_isNilpotent
#print axioms exists_upperTriangular_basis
#print axioms exists_ideal_flag_basis
#print axioms isNilpotent_toEnd_of_mem_derived
#print axioms isSolvable_iff_isNilpotent_derived
#print axioms finrank_slTwo
#print axioms slTwo_isSimple
#print axioms slTwo_adjoint_irreducible
