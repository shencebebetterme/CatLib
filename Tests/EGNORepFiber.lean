/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:22:48 +08:00
-/
import CatLib.HopfAlgebra.FiniteModuleRep.Fiber

/-! EGNO 5.2.3. The underlying algebra and the exact faithful vector-space functor. -/

namespace CatLib.FiniteModuleRep
open CategoryTheory Limits

universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

noncomputable example : Abelian (FiniteModuleRep k A) := inferInstance
example : Linear k (FiniteModuleRep k A) := inferInstance
example : FiniteAbelianCategory k (FiniteModuleRep k A) := inferInstance
example : (forget k A).Faithful := inferInstance
example : (forget k A).Additive := inferInstance
example : (forget k A).Linear k := inferInstance
example : PreservesFiniteLimits (forget k A) := inferInstance
example : PreservesFiniteColimits (forget k A) := inferInstance
example (X : FiniteModuleRep k A) : FiniteDimensional k ((forget k A).obj X) := inferInstance

example (a : A) (X : FiniteModuleRep k A) (x : X.V) :
    ((endAlgEquiv k A a).asHom.app X).hom x = X.ρ a x := endAlgEquiv_apply k A a X x

#print axioms CatLib.FiniteModuleRep.forget_obj_finite
#print axioms CatLib.FiniteModuleRep.toFGForgetIso
#print axioms CatLib.FiniteModuleRep.fgEquivalence
#print axioms CatLib.FiniteModuleRep.fgEquivalence_linear
#print axioms CatLib.FiniteModuleRep.abelian
#print axioms CatLib.FiniteModuleRep.finiteAbelian
#print axioms CatLib.FiniteModuleRep.forget_preservesFiniteLimits
#print axioms CatLib.FiniteModuleRep.forget_preservesFiniteColimits
#print axioms CatLib.FiniteModuleRep.endAlgEquiv
#print axioms CatLib.FiniteModuleRep.endAlgEquiv_apply
#print axioms CatLib.FiniteModuleRep.endAlgEquiv_symm_apply

end CatLib.FiniteModuleRep
