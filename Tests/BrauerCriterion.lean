/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:48:36 +08:00
-/
import CatLib.FusionCategory.Grading.BrauerCriterion

/-! # Burnside–Brauer for a braided fusion category -/

open CategoryTheory MonoidalCategory CatLib
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]

example {X : C} (h : HasTrivialCharacterKernel k X) (Y : C) [Simple Y] :
    ∃ n : ℕ, n < Fintype.card (SimpleClass C) ∧ ∃ f : Y ⟶ tensorPowerObject X n, Mono f :=
  h.simple_power k (fusionClassBasis_comm k) Y

#print axioms exists_nonzero_moment_of_isolated
#print axioms BasedRingData.exists_power_of_trivial_kernel_table
#print axioms BasedRingData.exists_power_of_trivial_kernel
#print axioms tensorPower_coeff_iff
#print axioms HasTrivialCharacterKernel.simple_power
#print axioms HasTrivialCharacterKernel.embeds_sum
#print axioms HasTrivialCharacterKernel.tensorGenerator
