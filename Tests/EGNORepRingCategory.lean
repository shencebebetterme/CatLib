/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:27:57 +08:00
-/
import CatLib.HopfAlgebra.FiniteModuleRep.RingCategory

/-! EGNO 5.2.3. Tensoring is exact on both sides, without a Hopf algebra assumption. -/

namespace CatLib.FiniteModuleRep
open CategoryTheory Limits MonoidalCategory

universe u
variable (k A : Type u) [Field k] [Ring A] [Bialgebra k A] [FiniteDimensional k A]

example : RingCategory k (FiniteModuleRep k A) := inferInstance
example : IsFiberFunctor k (forget k A) := isFiberFunctor k A

example (X : FiniteModuleRep k A) (S : ShortComplex (FiniteModuleRep k A)) (h : S.ShortExact) :
    (S.map (tensorLeft X)).ShortExact ∧ (S.map (tensorRight X)).ShortExact :=
  ⟨MultiringCategory.exact_left (k := k) X S h, MultiringCategory.exact_right (k := k) X S h⟩

#print axioms CatLib.IsFiberFunctorBase.locallyFinite
#print axioms CatLib.IsFiberFunctorBase.unit_scalars
#print axioms CatLib.IsFiberFunctorBase.ringCategory
#print axioms CatLib.FiniteModuleRep.isFiberFunctor
#print axioms CatLib.FiniteModuleRep.ringCategory

end CatLib.FiniteModuleRep
