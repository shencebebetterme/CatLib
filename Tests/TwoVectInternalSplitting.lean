/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:16:47 +08:00
-/
import CatLib.TwoCategory.Local.TwoVect.InternalSplitting

namespace TwoVectInternalSplittingTests
open CategoryTheory CatLib CatLib.TwoCategory CatLib.TwoCategory.TwoVect
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (A : TwoVect.{u,u+1} k) [MonoidalCategory A.carrier] [RigidCategory A.carrier]
  [MonoidalPreadditive A.carrier] [IsMultifusionCategory k A.carrier] [BraidedCategory A.carrier]

example (h : IsCondensationComplete (ModCat.{u,u+1} k A.carrier)) :
    CauchyComplete (LocalModule A) :=
  ⟨LocalModule.hasFiniteSums, LocalModule.condensationComplete h⟩

example (h : FiniteSemisimple k (ModCat.{u,u+1} k A.carrier))
    (b : ∀ N : ModCat.{u,u+1} k A.carrier, SimpleObject N → BraidedModCat.FiniteBraidingOrbits N) :
    FiniteSemisimple k (LocalModule A) :=
  (LocalModule.finiteSemisimple_iff h).mpr b

#print axioms Condensation.changeTarget
#print axioms Condensation.change_mul
#print axioms Condensation.change_comul
#print axioms CondensationMonad.Splitting.changeTarget
#print axioms LocalModule.externalMonad
#print axioms LocalModule.internalSplitting
#print axioms LocalModule.condensationComplete
#print axioms LocalModule.finiteSemisimple_iff

end TwoVectInternalSplittingTests
