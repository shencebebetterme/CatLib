/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:52:58 +08:00
-/
import CatLib.HopfAlgebra.FiniteModuleRep.FiberTransport

/-! EGNO 5.14.4 with independent universes for H and its representation spaces. -/
open CategoryTheory MonoidalCategory Functor.LaxMonoidal CatLib
universe u v

example (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    (F : FiniteModuleRep k H ⥤ ModuleCat.{u} k) [F.Monoidal] (hF : IsFiberFunctor k F) :
    ∃ m : (FiniteModuleRep.forget k H).Monoidal, letI := m
      ε (FiniteModuleRep.forget k H) = 𝟙 _ ∧
        ∃ e : F ≅ FiniteModuleRep.forget k H, e.hom.IsMonoidal :=
  FiniteModuleRep.exists_forget_monoidal k H F hF

#print axioms CatLib.IsFiberFunctorBase.quasiFiberStructure
#print axioms CatLib.IsFiberFunctorBase.exists_monoidal_on
#print axioms CatLib.FiniteModuleRep.exists_forget_monoidal
