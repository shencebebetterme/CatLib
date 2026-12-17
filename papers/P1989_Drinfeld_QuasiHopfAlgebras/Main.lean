/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Dual
public import CatLib.HopfAlgebra.QuasiRep.Gauge
public import CatLib.HopfAlgebra.QuasiRep.Monoidal

/-! # Quasi-Hopf algebras

Vladimir G. Drinfeld (1989). [Source](https://www.mathnet.ru/eng/aa53)

Construct tensor products and duals of modules and the equivalence induced by a change of gauge.

[Paper 77 · scope and proofs](../../docs/papers/Reconstruction.md#p77)
-/

open CategoryTheory CatLib

#check QuasiBialgebra.monoidalCategory
#check QuasiBialgebra.GaugeEquiv.quasiFiberEquivalent
#check QuasiAntipode.exactPairing
#check QuasiAntipode.rigidCategory
#check QuasiAntipode.isTensorCategory
