import CatLib.HopfAlgebra.PrimeSquareDimension
import CatLib.HopfAlgebra.PrimeDimensionField

noncomputable section

open CatLib
open scoped CatLib.FiniteFunctions

example : HopfAlgebra ℚ (Multiplicative (ZMod 9) → ℚ) := inferInstance
example : IsSemisimpleRing (Multiplicative (ZMod 9) → ℚ) := inferInstance
example : Module.finrank ℚ (Multiplicative (ZMod 9) → ℚ) = 3^2 := by
  rw [Module.finrank_pi]
  decide

#check group_prime_square_cases
#check FiniteFunctions.groupAlgebraEquiv_of_dual_commute
#check PrimeSquareDimension.commute
#check PrimeSquareDimension.dual_commute
#check PrimeSquareDimension.groupAlgebraEquiv
#check PrimeSquareDimension.classification
#check PrimeSquareDimension.classification_baseChange
#check PrimeDimension.rationalCyclicFunctionsNine_not_groupAlgebra

#print axioms group_prime_square_cases
#print axioms PrimeSquareDimension.commute
#print axioms PrimeSquareDimension.classification
#print axioms PrimeSquareDimension.classification_baseChange
#print axioms PrimeDimension.rationalCyclicFunctionsNine_not_groupAlgebra

