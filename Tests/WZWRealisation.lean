/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:37:47 +08:00
-/
import CatLib.Modular.WZW.Realisation

/-! # The Cartan realisation is a finite, based, irreducible root system -/

open CatLib.WZW

variable (t : DynkinType) (R : Type*) [Field R] [CharZero R]

example : (t.rootPairing R).IsReduced := inferInstance
example : (t.rootPairing R).IsCrystallographic := inferInstance
example : (t.rootPairing R).IsRootSystem := inferInstance
example : (t.rootPairing R).IsIrreducible := inferInstance
example : Finite (t.realisation R).idx := inferInstance

example (i j : Fin t.rank) :
    (t.rootPairing R).pairingIn ℤ (t.simpleIndex R i) (t.simpleIndex R j) =
      t.cartan i j := by simp

#print axioms DynkinType.finiteCartan
#print axioms DynkinType.base
#print axioms DynkinType.irreducible
#print axioms DynkinType.simple_coroot
