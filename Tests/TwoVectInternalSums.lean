/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:15:36 +08:00
-/
import CatLib.TwoCategory.Local.TwoVect.InternalSums

namespace TwoVectInternalSumsTests
open CategoryTheory CatLib CatLib.TwoCategory CatLib.TwoCategory.TwoVect
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (A : TwoVect.{u,u+1} k) [MonoidalCategory A.carrier] [RigidCategory A.carrier]
  [MonoidalPreadditive A.carrier] [IsMultifusionCategory k A.carrier] [BraidedCategory A.carrier]

example : HasFiniteSums (LocalModule A) := LocalModule.hasFiniteSums
example : HasSimpleDecompositions (LocalModule A) := LocalModule.hasSimpleDecompositions

#print axioms CatLib.TwoCategory.DirectSum.changeSummands
#print axioms LocalModule.ofExternalSum
#print axioms LocalModule.internalSum
#print axioms LocalModule.hasFiniteSums
#print axioms LocalModule.internalDecomposition
#print axioms LocalModule.hasSimpleDecompositions
#print axioms LocalModule.ofExternalEquivalence
#print axioms LocalModule.finiteSimpleObjects_iff

end TwoVectInternalSumsTests
