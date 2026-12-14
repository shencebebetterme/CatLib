import CatLib.HopfAlgebra.Quantum.WeightDual

/-! # The full grading on both duals -/

open CatLib CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig
noncomputable section
variable {k ι α : Type*} [Field k] [CharZero k] {D : Datum k ι}
  {X : FiniteModuleRep k (Specialized D)} (p : WeightBasis D X α)

example : WeightBasis D (FiniteModuleRep.dual X) α := p.dual
example : WeightBasis D (FiniteModuleRep.inverseDual (Lusztig.hasBijectiveAntipode D) X) α :=
  p.inverseDual

example (a : α) : p.dual.degree a = -p.degree a := rfl
example (a : α) : p.inverseDual.degree a = -p.degree a := rfl

#print axioms WeightBasis.dual
#print axioms WeightBasis.inverseDual
