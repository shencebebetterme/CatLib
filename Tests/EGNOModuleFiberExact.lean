/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:33:50 +08:00
-/
import CatLib.HopfAlgebra.ModuleFiberExact

open CatLib CategoryTheory Limits
open scoped ModuleCat

universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

example : (moduleFiber k A).Faithful := inferInstance
example : (moduleFiber k A).Additive := inferInstance
example : (moduleFiber k A).Linear k := inferInstance
example : PreservesFiniteLimits (moduleFiber k A) := by
  have := IsNoetherianRing.of_finite k A
  infer_instance
example : PreservesFiniteColimits (moduleFiber k A) := inferInstance
example (X : FGModuleCat.{u} A) : FiniteDimensional k ((moduleFiber k A).obj X) := inferInstance

example [IsAlgClosed k] (h : IsMulCommutative (A ⧸ Ring.jacobson A))
    (X : FGModuleCat.{u} A) [Simple X] : Module.finrank k ((moduleFiber k A).obj X) = 1 :=
  finrank_moduleFiber_obj_simple k A h X

#print axioms moduleFiber_faithful_exact
#print axioms moduleFiber_obj_finite
#print axioms finrank_moduleFiber_obj_simple
