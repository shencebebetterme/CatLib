import CatLib.Modular.WZW.HighestRankOne

/-! # The type A₁ highest module, for arbitrary level -/

open CatLib CatLib.WZW CatLib.QuantumGroup Lusztig CategoryTheory
noncomputable section
variable {k : ℕ} (a : Weight (.A 1) k)

example : Simple a.highestRep_A1 := inferInstance
example : Simple a.highestModule_A1 := inferInstance

example : FiniteDimensional ℂ a.highestQuotient.V :=
  a.highestRep_A1.finite

example : Module.finrank ℂ a.highestRep_A1.V = a.val 0 + 1 :=
  a.finrank_highestQuotient_A1

example : GradedHighest a.val a.highestModule_A1 a.highestVector :=
  a.highestModule_A1_highest

example (j : Fin (a.val 0 + 1)) : a.highestModule_A1.p.degree j 0 =
    (a.val 0 : ℤ) - j.val * 2 := a.highestModule_A1_degree j 0

#print axioms rankOne_span
#print axioms Weight.finrank_highestQuotient_A1
#print axioms Weight.simple_highestRep_A1
#print axioms Weight.simple_highestModule_A1
#print axioms Weight.highestModule_A1_highest
