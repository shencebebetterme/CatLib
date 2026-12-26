/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:54:39 +08:00
-/
import CatLib.HopfAlgebra.QuantumDouble.AntipodeOrder

open CatLib CatLib.QuantumDouble

#print axioms winding_pair
#print axioms radford_fourth
#print axioms antipode_order_dvd

universe u v
example (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] :
    orderOf (HopfAlgebra.antipode k (A := H)) ∣ 4 * Module.finrank k H :=
  antipode_order_dvd k H

example (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] :
    HopfAlgebra.antipode k (A := H) ^ (4 * Module.finrank k H) = 1 :=
  finite_antipode_pow_finrank k H

#print axioms CatLib.QuantumDouble.fourth_iterate
#print axioms CatLib.finite_antipode_pow_finrank
