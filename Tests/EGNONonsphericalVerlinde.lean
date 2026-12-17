/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:20:18 +08:00
-/
import CatLib.Modular.NormalizedVerlinde

open CategoryTheory CatLib CatLib.BraidedFusionTrace
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [BraidedCategory C] [Fintype (SimpleClass C)] (ψ : 𝟭 C ≅ doubleDual C)

example (X Y Z : C) [Simple X] [Simple Y] [Simple Z] :
    normalizedS k ψ X Y * normalizedS k ψ X Z =
      ∑ i : SimpleClass C, normalizedFusion k ψ Y Z i.rep * normalizedS k ψ X i.rep :=
  normalizedS_product k ψ X Y Z

#print axioms normalizedS_product
#print axioms negativeLoop_simple
#print axioms positiveLoop_simple
#print axioms positiveTrace_blocks
#print axioms normalizedS_eq_loop
#print axioms partialTrace_middle
