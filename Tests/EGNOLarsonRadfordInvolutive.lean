/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:05:21 +08:00
-/
import CatLib.HopfAlgebra.LarsonRadfordInvolutive

open CatLib HopfAlgebra IntegralPairing
universe u v
variable (k : Type u) (H : Type v) [Field k] [CharZero k] [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H] [IsSemisimpleRing H]

example (x : H) : antipode k (antipode k x) = x :=
  LinearMap.congr_fun (antipode_sq_eq_one k H) x

example {p : Type*} [Field p] (A : Type*) [Ring A] [HopfAlgebra p A] [FiniteDimensional p A]
    [IsSemisimpleRing A] [IsSemisimpleRing (WithConv (Module.Dual p A))] :
    (antipode p (A := A)) ^ 4 = 1 :=
  antipode_four_of_semisimple_dual p A

#print axioms ScalarDescent.exists_field_of_definition
#print axioms ScalarDescent.DefinedOver.hopf
#print axioms exists_complex_ringHom_of_countable
#print axioms IntegralPairing.antipode_four_of_semisimple_dual
#print axioms IntegralPairing.trace_antipode_sq_eq_finrank_complex
#print axioms IntegralPairing.antipode_sq_eq_one
#print axioms IntegralPairing.trace_antipode_sq_eq_finrank
