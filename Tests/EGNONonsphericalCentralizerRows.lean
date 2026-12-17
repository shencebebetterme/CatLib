/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:27:06 +08:00
-/
import CatLib.FusionCategory.CentralizerRows

open CategoryTheory CatLib CatLib.BraidedFusionTrace
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (S : ClosedSimpleClasses k C)
    [Fintype (SimpleClass C)] (ψ : 𝟭 C ≅ doubleDual C)

example (V : C) [Simple V] (h : ¬ ∀ U : S.Category, Centralizes U.obj V) :
    S.weightedRow ψ V = 0 := S.weightedRow_eq_zero_of_not_centralizes ψ h

example [CharZero k] (V : C) [Simple V] :
    S.weightedRow ψ V = 0 ↔ ¬ ∀ U : S.Category, Centralizes U.obj V :=
  S.weightedRow_eq_zero_iff ψ V

#print axioms ClosedSimpleClasses.weightedRow_eq_zero_iff
#print axioms doubleDualTensor_braiding
#print axioms normalizedS_comm
#print axioms ClosedSimpleClasses.weightedRow_eq_column
#print axioms ClosedSimpleClasses.weightedRow_eq_zero_of_not_centralizes
