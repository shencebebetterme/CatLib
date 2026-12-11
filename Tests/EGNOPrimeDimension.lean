import CatLib.HopfAlgebra.PrimeDimension
import CatLib.HopfAlgebra.PrimeDimensionField

open CatLib.PrimeDimension CatLib Module

#check isSemisimpleRing
#check cyclicGroupAlgebraEquiv
#check groupAlgebraEquiv_basis
#check trace_ne_zero_of_involution
#check finrank_rationalCyclicFunctions
#check rationalCyclicFunctions_not_groupAlgebra

example (k H : Type*) [Field k] [CharZero k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] (p : (finrank k H).Prime) : IsSemisimpleRing H :=
  isSemisimpleRing k H p

#print axioms CatLib.PrimeDimension.isSemisimpleRing
#print axioms CatLib.PrimeDimension.cyclicGroupAlgebraEquiv
#print axioms CatLib.PrimeDimension.antipode_sq_of_dual_groupLike
#print axioms CatLib.PrimeDimension.trace_ne_zero_of_involution
#print axioms CatLib.PrimeDimension.rationalCyclicFunctions_not_groupAlgebra

