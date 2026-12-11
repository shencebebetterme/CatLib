import CatLib.HopfAlgebra.QuantumDouble.AntipodeOrder

open CatLib CatLib.QuantumDouble

#print axioms winding_pair
#print axioms radford_fourth
#print axioms antipode_order_dvd

universe u
example (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] :
    orderOf (HopfAlgebra.antipode k (A := H)) ∣ 4 * Module.finrank k H :=
  antipode_order_dvd k H
