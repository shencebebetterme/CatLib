module

import CatLib.HopfAlgebra.Lifting.EtingofGelaki

open CatLib CatLib.HopfLifting CatLib.IntegralPairing HopfAlgebra Module

#check hasWittBialgebraLift
#check antipode_sq_and_finrank
#check semisimple_pair_iff
#print axioms character_unique
#print axioms counit_identities
#print axioms specialFiberEquiv
#print axioms bialgebraLift
#print axioms algebraLift
#print axioms hasWittBialgebraLift
#print axioms antipode_sq_and_finrank
#print axioms semisimple_pair_iff

example (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] (co : IsCosemisimpleCoalgebra k H) :
    antipode k (A := H) ^ 2 = 1 ∧ (finrank k H : k) ≠ 0 :=
  antipode_sq_and_finrank co
