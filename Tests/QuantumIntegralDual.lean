import CatLib.HopfAlgebra.Quantum.IntegralDual

open CatLib QuantumGroup QuantumGroup.Lusztig

variable {K ι : Type} [Field K] [CharZero K] {D : Datum K ι} {X : WeightModule D}

example (hx : X.HasIntegralWeights) : X.dual.HasIntegralWeights := hx.dual

example (hx : X.HasIntegralWeights) : X.inverseDual.HasIntegralWeights := hx.inverseDual

example : (WeightModule.unit D).HasIntegralWeights := WeightModule.HasIntegralWeights.unit D

#print axioms antipode_toralBinomial
#print axioms inverseAntipode_toralBinomial
#print axioms counit_toralBinomial
#print axioms WeightModule.HasIntegralWeights.dual
#print axioms WeightModule.HasIntegralWeights.inverseDual
#print axioms WeightModule.HasIntegralWeights.unit
