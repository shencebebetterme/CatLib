/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:05:51 +08:00
-/
module

import CatLib.LieTheory.RegularLocus
import CatLib.LieTheory.BracketSeries
import CatLib.LieTheory.RootSystem.ChamberOrbit
import CatLib.LieTheory.HighestWeight.TypeAExamples
import CatLib.LieTheory.HighestWeight.WeightCalculations

open CatLib.LieTheory Matrix

-- Concrete clients of the rank-one orbit criterion and the standard highest vector.
example (μ ν : ℚ) (h : μ * (μ + 2) / 2 = ν * (ν + 2) / 2) : μ = ν ∨ μ = -ν - 2 :=
  (slTwo_casimirScalar_eq_iff μ ν).mp h

example (A : Matrix (Fin 3) (Fin 3) ℚ) (h : ∀ i j, j ≤ i → A i j = 0) :
    A *ᵥ Pi.single 0 1 = 0 := strictlyUpper_mulVec_first A h

#print axioms span_balancedLieBrackets
#print axioms solvable_iff_balancedLieBrackets
#print axioms solvable_iff_bracket_filtration
#print axioms mem_ucs_iff_nested
#print axioms nilpotent_iff_nested
#print axioms nilpotent_iff_central_filtration
#print axioms finite_weylGroup
#print axioms weylGroup_regular
#print axioms exists_weylGroup_weak_sign
#print axioms exists_weylGroup_mem_chamber
#print axioms weylGroup_chamber_image
#print axioms weylGroup_transitive_chambers
#print axioms simpleReflections_transitive_chambers
#print axioms weylGroup_transitive_simpleSystems
#print axioms diagonal_weight_iff_coordinate
#print axioms strictlyUpper_mulVec_first
#print axioms strictlyUpper_lie_highestRoot
#print axioms tensor_weightVector
#print axioms vermaLift_ne_zero
#print axioms slTwo_casimirScalar_eq_iff
#print axioms polynomial_nonvanishing_locus
#print axioms regularLocus_topology
