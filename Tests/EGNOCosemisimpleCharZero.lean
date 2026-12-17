/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:01:17 +08:00
-/
import CatLib.HopfAlgebra.CosemisimpleCharZero

open CatLib CatLib.IntegralPairing

#print axioms trace_antipode_sq_eq_categoricalDim
#print axioms cosemisimple_of_semisimple_charZero
#print axioms larson_radford

example (k H : Type*) [Field k] [CharZero k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] : IsCosemisimpleCoalgebra k H :=
  cosemisimple_of_semisimple_charZero k H
