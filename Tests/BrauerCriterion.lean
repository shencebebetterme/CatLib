/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:48:36 +08:00
-/
import CatLib.FusionCategory.Grading.GeneratorIndex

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

-- Proposition 3.14 and the spectral index in Section 4.
#print axioms isTensorGenerator_iff_powerGenerates
#print axioms IsTensorGenerator.trivialKernel
#print axioms trivialKernel_iff_tensorGenerator
#print axioms PositiveBasis.mem_leftSpectrum_iff
#print axioms BasedRingData.eigenfunctional_on_power
#print axioms BasedRingData.peripheral_iff_pow_eq_one
#print axioms BasedRingData.imprimitivityIndex_eq_orderOf
#print axioms BasedRingData.modEq_of_common_constituent
#print axioms IsTensorGenerator.power_modEq
#print axioms IsTensorGenerator.index_eq_universalCard
#print axioms IsTensorGenerator.indexEquiv
#print axioms IsTensorGenerator.indexEquiv_one
#print axioms IsTensorGenerator.index_dvd_order

-- The index calculation itself uses no braiding.
omit [BraidedCategory C] in
example {X : C} [Simple X] (h : IsTensorGenerator X) :
    Nonempty (Multiplicative (ZMod (tensorIndex k X)) ≃* fusionUniversalGradingGroup k C) ∧
      tensorIndex k X ∣ simpleTensorOrder k X :=
  ⟨⟨h.indexEquiv k⟩, h.index_dvd_order k⟩
