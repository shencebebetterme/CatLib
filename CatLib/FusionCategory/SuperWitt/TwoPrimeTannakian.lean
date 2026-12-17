/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:41:22 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.TwoPrimeSimples
public import CatLib.FusionCategory.SuperWitt.PrimePowerTannakian

/-! # A Tannakian subcategory in dimension 2ʳqˢ (EGNO 9.15.8) -/

@[expose] public section
noncomputable section
namespace CatLib.SuperCenter
open CategoryTheory
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

/-- In a slightly degenerate integral fusion category over ℂ of dimension
2ʳqˢ > 2 with exactly two invertible classes, the odd prime-power simple
outside the symmetric center gives a nontrivial Tannakian subcategory. -/
theorem exists_tannakian_of_two_invertibles (s : SuperCenter ℂ C)
    (integral : IsIntegralFusion (C := C) ℂ) (large : 2 < fusionGlobalFPDim (C := C) ℂ)
    {q r t : ℕ} (hq : q.Prime) (odd : 2 < q)
    (dim : fusionGlobalFPDim (C := C) ℂ = (2 ^ r * q ^ t : ℕ))
    (two : Nat.card (Skeleton C)ˣ = 2) : HasNontrivialTannakianSubcategory ℂ C := by
  obtain ⟨i, e, pos, power, _⟩ := s.exists_odd_prime_power_simple integral large hq dim two
  exact s.exists_tannakian_of_prime_power integral hq odd pos i power

end CatLib.SuperCenter
