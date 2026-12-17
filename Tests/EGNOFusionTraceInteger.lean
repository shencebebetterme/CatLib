/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:36:43 +08:00
-/
import CatLib.Modular.FusionTraceInteger

open CategoryTheory MonoidalCategory CatLib CatLib.BraidedFusionTrace
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

example : ∃ ψ : 𝟭 C ≅ doubleDual C, ∀ Y Z W : C, ∃ n : ℤ,
    (n : k) = LinearMap.trace k _ (Linear.rightComp k W (tensorDefect k ψ Y Z).hom) :=
  exists_comparison_integer_fusionTrace k

#print axioms trace_int_of_involutive
#print axioms exists_comparison_integer_fusionTrace
#print axioms pivotal_fusionTrace
