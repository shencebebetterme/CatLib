/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 20:01:19 +08:00
-/
module

public import CatLib.TwoCategory.StateSum

/-! # Four-dimensional state sums -/

open CatLib.TwoCategory.StateSum

/-! ## From traces to the partition function -/

-- Spherical traces and perfect tetrahedral pairings supply the contractions.
#check Surface.spherical_iff
#check Surface.dim_fusion
#check TenJ.Tetra.perfect
#check TenJ.Tetra.copairing

-- Contract the two oriented simplex forms. Expand the partition function in local bases.
#check TenJ.Simplex.form_pos
#check TenJ.Simplex.form_neg
#check TenJ.Network.amplitude_eq_sum
#check TenJ.Geometry.partition
#check TenJ.Geometry.partition_expansion

-- Build the incidence data of an ordered presentation and evaluate it.
#check Incidence.geometry
#check Incidence.evaluate

/-! ## Oriented singular PL four-manifolds -/

open CatLib.TwoCategory.Gray
#check CatLib.TwoCategory.componentDim_componentOf
#check IsPrefusion.dimension_ne_zero
#check IsPrefusion.trace_eq_backTrace
#check IsPrefusion.simpleDim_eq_denominator
#check IsPrefusion.stateSum
#check IsPrefusion.stateSum_dual_basis
#check IsPrefusion.stateSumWith_independent
#check IsPrefusion.stateSumWith_bistellar
#check IsPrefusion.stateSumWith_pl
#check IsPrefusion.stateSum_pl
#check IsPrefusion.stateSum_pl_of_mates
#check IsPrefusion.existsUnique_stateSum

/-! ## Pointed invariance -/

-- For finite gauge groups, the sum is invariant under Pachner moves and changes of cocycle representative.
#check Z
#check pachner
#check Z_gauge
#check Order.Z_reorder
#check Presentation.ofClass

-- Evaluate the sphere and compose transfer matrices across a common boundary.
#check Sphere.value
#check Sphere.ofClass
#check Transfer.matrix_append
#check Transfer.relative_append
#check Transfer.relative_move

#check TenJ.Edge.sphere_mul_weight
#check TenJ.Edge.sphere_mul_weight_real
#check TenJ.Edge.weights_cyclotomic
