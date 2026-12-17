/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:49:06 +08:00
-/
module

import CatLib.HopfAlgebra.IntegralPairingBaseChange

open CatLib CatLib.IntegralPairing HopfAlgebra
open scoped TensorProduct

#check leftIntegral_baseChange
#check isSemisimpleRing_baseChange
#check trace_antipode_sq_baseChange
#check cosemisimple_of_algClosure_trace

-- The reduction does not require that the original field embed into ℂ.
example (k H : Type*) [Field k] [CharZero k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H]
    (h : ∀ [IsSemisimpleRing (AlgebraicClosure k ⊗[k] H)],
      LinearMap.trace (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] H)
        (antipode (AlgebraicClosure k) ^ 2) ≠ 0) : IsCosemisimpleCoalgebra k H :=
  cosemisimple_of_algClosure_trace k H fun _ => h

#print axioms leftIntegral_baseChange
#print axioms isSemisimpleRing_baseChange
#print axioms trace_antipode_sq_baseChange
#print axioms cosemisimple_of_algClosure_trace
