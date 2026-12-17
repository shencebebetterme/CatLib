/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:50:24 +08:00
-/
import CatLib.TensorCategory.Module.FiniteFunctorCategory

open CatLib CategoryTheory MonoidalCategory

universe u v w z
variable (k : Type*) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [FiniteAbelianCategory k C] (M : Type w) (N : Type z)
    [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    [Category.{v} N] [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction C N] [LinearModuleCategory C N k]

example :
    letI := RightExactModuleFunctor.abelian k C M N
    FiniteAbelianCategory k (RightExactModuleFunctor C M N k) :=
  RightExactModuleFunctor.finiteAbelian k C M N

#print axioms CatLib.RightExactModuleFunctor.evaluate
#print axioms CatLib.RightExactModuleFunctor.finiteBimodules
#print axioms CatLib.RightExactModuleFunctor.exists_presentation
#print axioms CatLib.RightExactModuleFunctor.abelian
#print axioms CatLib.RightExactModuleFunctor.finiteAbelian
