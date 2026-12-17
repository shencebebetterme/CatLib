/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:00:25 +08:00
-/
import CatLib.TensorCategory.Module.CanonicalAlgebraPrefix

open CategoryTheory MonoidalCategory
open CatLib CatLib.CanonicalAlgebra CatLib.FusionCenter

#check coefficient_product
#check trace_transpose
#check trace_ratio
#check orbitEquiv
#check component
#check diagonalDecomposition
#check trace_decomposition
#check exteriorDecomposition
#check exterior_component
#check exterior_dimension
#check oppositeLift_trace
#check fourthCoordinate_eq_iff
#check regularIsoOfFunctional
#check regularSelfDual
#check ext_of_diagonal_traces
#check fusionComparison_unique
#check fusion_component_iff
#check fusion_component
#check fusion_dimension

#print axioms coefficient_product
#print axioms trace_ratio
#print axioms component
#print axioms diagonalDecomposition
#print axioms oppositeLift_trace
#print axioms regularSelfDual
#print axioms fusionComparison_unique
#print axioms fusion_component_iff
#print axioms fusion_component
#print axioms fusion_dimension

#check prefixTrace_eval
#check fusion_prefix_iff
#check fusion_prefix_eq_iff
#print axioms fusion_prefix_iff
#print axioms fusion_prefix_eq_iff
