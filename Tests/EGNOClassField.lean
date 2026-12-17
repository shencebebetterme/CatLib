/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:31:39 +08:00
-/
import Lib.ClassField.Global.AlbertBrauerHasseNoether

-- The cohomological local-to-global theorem actually used by the descent.
#print axioms albert_brauer_hasse_noether

-- Check the changes needed to expose the upstream declarations as Lean modules.
#print axioms pairMapZ1
#print axioms pairMapH2
#print axioms U.map
#print axioms U.mem_range_map
#print axioms U.det
#print axioms evalₐ_adicMap
#print axioms cokerKerIndex_mul_of_exact
#print axioms abs_discr_eq_rootDiscr_pow
#print axioms isAnalyticFamily_of_differentiable
