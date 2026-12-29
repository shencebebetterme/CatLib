/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:44:28 +08:00
-/
import CatLib.HopfAlgebra.Quantum.WeightDual

/-! # The full grading on both duals -/

open CatLib CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig
noncomputable section
variable {k ι α : Type*} [Field k] [CharZero k] {D : Datum k ι}
  {X : FiniteModuleRep k (Specialized D)} (p : WeightBasis D X α)

omit [CharZero k] in
example (b : α) (i : ι) :
    X.ρ (specialize D (torusInv D i)) (p.basis b) =
      weight (D.param i) (-(p.degree b i)) • p.basis b :=
  (p.toral b).torusInv_apply i

example : WeightBasis D (FiniteModuleRep.dual X) α := p.dual
example : WeightBasis D (FiniteModuleRep.inverseDual (Lusztig.hasBijectiveAntipode D) X) α :=
  p.inverseDual

example (a : α) : p.dual.degree a = -p.degree a := rfl
example (a : α) : p.inverseDual.degree a = -p.degree a := rfl

example : (p.dual.tensor p).Preserves (WeightBasis.unit D) (FiniteModuleRep.dualEvaluation X) :=
  p.dualEvaluation_preserves

example : (WeightBasis.unit D).Preserves (p.tensor p.dual) (FiniteModuleRep.dualCoevaluation X) :=
  p.dualCoevaluation_preserves

#print axioms WeightBasis.dual
#print axioms WeightBasis.inverseDual
#print axioms WeightBasis.dualEvaluation_preserves
#print axioms WeightBasis.dualCoevaluation_preserves
#print axioms WeightBasis.inverseEvaluation_preserves
#print axioms WeightBasis.inverseCoevaluation_preserves
