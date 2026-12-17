/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:27:57 +08:00
-/
import CatLib.FusionCategory.Dimension.TwoPrimeSimples
import CatLib.FusionCategory.Grading.PrimePowerSolvability

open CategoryTheory CatLib
noncomputable section

example {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] (s : IsSlightlyDegenerate ℂ C)
    (integral : IsIntegralFusion (C := C) ℂ) (large : 2 < fusionGlobalFPDim (C := C) ℂ)
    {q a b : ℕ} (hq : q.Prime) (total : fusionGlobalFPDim (C := C) ℂ = (2 ^ a * q ^ b : ℕ))
    (two : Nat.card (Skeleton C)ˣ = 2) :
    ∃ i : SimpleClass C, ∃ e : ℕ, 0 < e ∧ fusionFPDim ℂ i.rep = (q ^ e : ℕ) ∧
      ¬ ∀ Y, Centralizes i.rep Y :=
  s.some.exists_odd_prime_power_simple integral large hq total two

#print axioms IsIntegralFusion.simple_dimension_dvd
#print axioms exists_nonunit_prime_to_dimension
#print axioms invertible_or_symmetric_of_two_prime_dimension
#print axioms SuperCenter.invertible_is_transparent_of_card_two
#print axioms SuperCenter.exists_odd_prime_power_simple
#print axioms solvable_of_primePower
