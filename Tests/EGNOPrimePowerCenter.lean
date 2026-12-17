/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:31:08 +08:00
-/
import CatLib.FusionCategory.Grading.PrimePowerCenter

open CategoryTheory CatLib

example {C : Type*} [Category* C] [FusionCategory ℂ C] {p : ℕ} (hp : p.Prime)
    (h : IsIntegralFusion (C := C) ℂ) (dim : fusionGlobalFPDim (C := C) ℂ = ((p ^ 2 : ℕ) : ℝ)) :
    IsGroupTheoreticalFusion ℂ C :=
  FusionCenter.groupTheoretical_of_prime_or_prime_square hp h (Or.inr dim)

#print axioms FusionCenter.integral_center
#print axioms FusionCenter.nilpotent_center_of_primePower
#print axioms FusionCenter.exists_symmetric_center_of_primePower
#print axioms FusionCenter.groupTheoretical_of_prime_or_prime_square
