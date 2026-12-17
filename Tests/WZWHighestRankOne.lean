/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:04:35 +08:00
-/
import CatLib.Modular.WZW.HighestRankOneTrace

/-! # The type A₁ highest module, for arbitrary level -/

open CatLib CatLib.WZW CatLib.QuantumGroup Lusztig CategoryTheory
noncomputable section
variable {k : ℕ} (a : Weight (.A 1) k)

example : Simple a.highestRep_A1 := inferInstance
example : Simple a.highestModule_A1 := inferInstance
example : IsIso (a.simpleProjection a.realizable_A) := inferInstance

example : FiniteDimensional ℂ a.highestQuotient.V :=
  a.highestRep_A1.finite

example : Module.finrank ℂ a.highestRep_A1.V = a.val 0 + 1 :=
  a.finrank_highestQuotient_A1

example : GradedHighest a.val a.highestModule_A1 a.highestVector :=
  a.highestModule_A1_highest

example (j : Fin (a.val 0 + 1)) : a.highestModule_A1.p.degree j 0 =
    (a.val 0 : ℤ) - j.val * 2 := a.highestModule_A1_degree j 0

example : Module.finrank ℂ (a.simpleModule a.realizable_A).obj.V = a.val 0 + 1 :=
  a.finrank_simpleModule_A1

example : (((DynkinType.A 1).weightPivotal k).dim (a.simpleModule a.realizable_A)).asHom.val.hom.hom
    (1 : ℂ) ≠ 0 := by
  rw [a.simpleModule_A1_pivotalDim]
  exact Complex.ofReal_ne_zero.mpr a.qdim_pos.ne'

#print axioms rankOne_span
#print axioms Weight.finrank_highestQuotient_A1
#print axioms Weight.simple_highestRep_A1
#print axioms Weight.simple_highestModule_A1
#print axioms Weight.highestModule_A1_highest
#print axioms Weight.isIso_simpleProjection_A1
#print axioms Weight.simpleModule_A1_pivotalDim
