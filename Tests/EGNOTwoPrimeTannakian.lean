/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:43:03 +08:00
-/
import CatLib.FusionCategory.SuperWitt.TwoPrimeTannakian

open CategoryTheory CatLib

example {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] (s : IsSlightlyDegenerate ℂ C)
    (integral : IsIntegralFusion (C := C) ℂ) (large : 2 < fusionGlobalFPDim (C := C) ℂ)
    {p a b : ℕ} (hp : p.Prime) (odd : 2 < p)
    (dim : fusionGlobalFPDim (C := C) ℂ = (2 ^ a * p ^ b : ℕ))
    (two : Nat.card (Skeleton C)ˣ = 2) : HasNontrivialTannakianSubcategory ℂ C :=
  s.some.exists_tannakian_of_two_invertibles integral large hp odd dim two

#print axioms SuperCenter.exists_tannakian_of_two_invertibles
