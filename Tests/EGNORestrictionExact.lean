import CatLib.HopfAlgebra.FiniteModuleRep.RestrictionExact

open CategoryTheory Limits CatLib CatLib.FiniteModuleRep

universe u v w
variable (k : Type u) [Field k] {B : Type v} {H : Type w} [Ring B] [Ring H]
    [Algebra k B] [Algebra k H] (f : B →ₐ[k] H)

example : PreservesFiniteLimits (restrict k f) := inferInstance
example : PreservesFiniteColimits (restrict k f) := inferInstance

example [FiniteDimensional k H] (hf : Function.Injective f) : IsDominant (restrict k f) :=
  restrict_dominant k f hf

#print axioms CatLib.FiniteModuleRep.restrict_preservesFiniteLimits
#print axioms CatLib.FiniteModuleRep.restrict_preservesFiniteColimits
#print axioms CatLib.FiniteModuleRep.isSeparator_of_bijective_eval
#print axioms CatLib.FiniteModuleRep.restrict_dominant_of_injective_eval
#print axioms CatLib.FiniteModuleRep.restrict_dominant
