/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:44:15 +08:00
-/
import CatLib.HopfAlgebra.Heisenberg.InternalHom

open CategoryTheory MonoidalCategory CatLib CatLib.FiniteModuleRep

#check vecAction
#check dualHomEquiv
#check dualInternalHom
#check dualInternalHom_eval
#check dualInternalHom_composition
#check dualInternalHom_endAlgebra

#print axioms vecAction
#print axioms dualHomEquiv
#print axioms dualInternalHom
#print axioms dualInternalHom_eval
#print axioms dualInternalHom_composition
#print axioms dualInternalHom_endAlgebra

universe u v
variable (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H]

example :
    letI := vecAction k H
    ∃ e : ModuleInternalHom (FiniteModuleRep k H) (𝟙_ (FGModuleCat.{u} k)) (𝟙_ (FGModuleCat.{u} k))
      (dualAlgebra k H), ModuleInternalHom.endAlgebra e = Mon.mk (dualAlgebra k H) :=
  ⟨dualInternalHom k H, dualInternalHom_endAlgebra k H⟩
