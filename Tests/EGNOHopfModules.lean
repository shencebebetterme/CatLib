/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:50:24 +08:00
-/
import CatLib.HopfAlgebra.Heisenberg.HopfModules
import CatLib.HopfAlgebra.Heisenberg.InternalHom

open CatLib CategoryTheory MonoidalCategory

universe u v
variable {k : Type u} [Field k] {H : Type v} [Ring H]

noncomputable example [Bialgebra k H] {A : FiniteModuleRep k H} [MonObj A]
    {B : Type*} [Ring B] [Algebra k B] (s : SmashProductPresentation A B) :
    FiniteModuleRep k B ≌ LeftActionModules (FiniteModuleRep k H) A :=
  s.moduleEquivalence

noncomputable example [HopfAlgebra k H] [FiniteDimensional k H] :
    FGModuleCat.{u} k ≌ HopfModules k H := HopfModules.equivalence k H

#print axioms CatLib.SmashProductPresentation.moduleEquivalence
#print axioms CatLib.HopfModules.equivalence
#print axioms CatLib.HopfModules.action_tmul
#print axioms CatLib.HopfModules.smul_tmul
#print axioms CatLib.HopfModules.map_tmul
