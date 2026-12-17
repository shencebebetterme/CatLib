/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:29:33 +08:00
-/
import CatLib.HopfAlgebra.PointedDual

open CatLib

universe u v
variable {k : Type u} [Field k] [IsAlgClosed k]
    {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]

example (h : ∀ a b : WithConv (C →ₗ[k] k),
    a * b - b * a ∈ Ring.jacobson (WithConv (C →ₗ[k] k))) :
    IsPointedCoalgebra k C :=
  isPointedCoalgebra_of_commutative_mod_jacobson h

#print axioms RightCoaction.isSimpleModule_of_stable
#print axioms finrank_simple_of_commutative_mod_jacobson
#print axioms isPointedCoalgebra_of_commutative_mod_jacobson
