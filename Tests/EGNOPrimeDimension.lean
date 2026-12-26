/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:12:39 +08:00
-/
import CatLib.HopfAlgebra.PrimeDimensionClassification

open CatLib.PrimeDimension CatLib Module

#check isSemisimpleRing
#check cyclicGroupAlgebraEquiv
#check groupAlgebraEquiv_basis
#check trace_ne_zero_of_involution

example (k H : Type*) [Field k] [CharZero k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] (p : (finrank k H).Prime) : IsSemisimpleRing H :=
  isSemisimpleRing k H p

#print axioms CatLib.PrimeDimension.isSemisimpleRing
#print axioms CatLib.PrimeDimension.cyclicGroupAlgebraEquiv
#print axioms CatLib.PrimeDimension.antipode_sq_of_dual_groupLike
#print axioms CatLib.PrimeDimension.trace_ne_zero_of_involution
#print axioms CatLib.PrimeDimension.kacZhu
#print axioms CatLib.PrimeDimension.kacZhu_baseChange

-- The rank equality alone supplies finite-dimensionality.
example (k H : Type*) [Field k] [CharZero k] [IsAlgClosed k]
    [Ring H] [HopfAlgebra k H] (hp : (finrank k H).Prime) :
    Nat.card (GroupLike k H) = finrank k H :=
  (cyclic_groupLike k H hp).2

#print axioms unique_of_prime
#print axioms cyclic_groupLike
#print axioms exists_cyclic_equiv
