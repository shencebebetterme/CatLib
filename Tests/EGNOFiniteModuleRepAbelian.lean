/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:41:41 +08:00
-/
import CatLib.HopfAlgebra.FiniteModuleRep.TensorCategory

/-! EGNO 5.3.7. Only the last two examples use finiteness of the algebra. -/

noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Limits
universe u v

variable (k : Type u) (A : Type v) [Field k] [Ring A]

section Algebra
variable [Algebra k A]

example : Abelian (FiniteModuleRep k A) := abelian k A
example : PreservesFiniteLimits (forget k A) := forget_preservesFiniteLimits k A
example : PreservesFiniteColimits (forget k A) := forget_preservesFiniteColimits k A
example : (forget k A).ReflectsIsomorphisms := inferInstance

end Algebra

section Bialgebra
variable [Bialgebra k A]

example : IsFiberFunctor k (forget k A) := isFiberFunctor k A
example : RingCategory k (FiniteModuleRep k A) := ringCategory k A

end Bialgebra

variable [HopfAlgebra k A] (h : HasBijectiveAntipode k A)

example : letI := rigidCategory h; IsTensorCategory k (FiniteModuleRep k A) :=
  isTensorCategory h

example : TensorCategory k (FiniteModuleRep k A) := tensorCategory h

example [FiniteDimensional k A] : FiniteAbelianCategory k (FiniteModuleRep k A) :=
  finiteAbelianOfLarge k A

example [FiniteDimensional k A] : FiniteTensorCategory k (FiniteModuleRep k A) :=
  finiteTensorCategory h

#print axioms CatLib.FiniteModuleRep.mapDiagramAction
#print axioms CatLib.FiniteModuleRep.limitConeIsLimit
#print axioms CatLib.FiniteModuleRep.colimitCoconeIsColimit
#print axioms CatLib.FiniteModuleRep.forget_preservesFiniteLimits
#print axioms CatLib.FiniteModuleRep.forget_preservesFiniteColimits
#print axioms CatLib.FiniteModuleRep.abelian
#print axioms CatLib.FiniteModuleRep.ringCategory
#print axioms CatLib.FiniteModuleRep.isTensorCategory
#print axioms CatLib.FiniteModuleRep.tensorCategory
#print axioms CatLib.FiniteModuleRep.finiteAbelianOfLarge
#print axioms CatLib.FiniteModuleRep.finiteTensorCategory

end CatLib.FiniteModuleRep
