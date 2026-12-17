/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:45:21 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.Monoidal
public import CatLib.HopfAlgebra.FiniteModuleRep.RingCategory

/-! # The ring category and fiber functor of a bialgebra (EGNO Theorem 5.4.1) -/

@[expose] public section
namespace CatLib.FiniteRightComodule

universe u
variable (k H : Type u) [Field k] [Ring H] [Bialgebra k H]

/-- Forgetting a finite-dimensional right coaction defines a fiber functor.
The coalgebra itself may be infinite dimensional. -/
theorem isFiberFunctor : IsFiberFunctor k (forget k H) where
  faithful := inferInstance
  linear := inferInstance
  preservesFiniteLimits := inferInstance
  preservesFiniteColimits := inferInstance
  finite := fun X => forget_obj_finite X

/-- The ring category in the reverse assignment of EGNO 5.4.1(1). -/
instance ringCategory : RingCategory k (FiniteRightComodule k H) :=
  IsFiberFunctorBase.ringCategory (isFiberFunctor k H)

end CatLib.FiniteRightComodule
