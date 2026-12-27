/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:45:36 +08:00
-/
import CatLib.RingTheory.Frobenius.RankTwo

open Frobenius.RankTwo

example {R : Type*} [CommRing R] [Algebra Parameters R] (y : (Fiber R)ˣ) :
    letI := fiberCoalgebra R y
    Coalgebra.IsFrobenius R (Fiber R) :=
  isFrobenius R y

#print axioms Frobenius.existsUnique_comul
#print axioms Frobenius.RankTwo.exists_baseChange_twist
#print axioms Frobenius.RankTwo.classification
