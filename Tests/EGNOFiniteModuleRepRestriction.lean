import CatLib.HopfAlgebra.FiniteModuleRep.Restriction

open CategoryTheory CatLib CatLib.FiniteModuleRep

universe u v w
variable (k : Type u) [Field k] {A : Type v} {B : Type w} [Ring A] [Ring B]

section Algebra
variable [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)

example : (restrict k f).Linear k := inferInstance
example (X : FiniteModuleRep k B) (a : A) : ((restrict k f).obj X).ρ a = X.ρ (f a) := rfl
example (e : A ≃ₐ[k] B) : FiniteModuleRep k B ≌ FiniteModuleRep k A := restrictEquivalence k e

end Algebra

variable [Bialgebra k A] [Bialgebra k B] (f : A →ₐc[k] B)

example : (restrict k f.toAlgHom).Monoidal := restrictMonoidal k f

example (e : A ≃ₐc[k] B) :
    FiberEquivalent k (FiniteModuleRep.forget k B) (FiniteModuleRep.forget k A) :=
  restrict_fiberEquivalent k e

#print axioms CatLib.FiniteModuleRep.restrictEquivalence
#print axioms CatLib.FiniteModuleRep.restrict_tensor_ρ
#print axioms CatLib.FiniteModuleRep.restrictMonoidal
#print axioms CatLib.FiniteModuleRep.restrict_forget_monoidallyIsomorphic
#print axioms CatLib.FiniteModuleRep.restrict_fiberEquivalent
