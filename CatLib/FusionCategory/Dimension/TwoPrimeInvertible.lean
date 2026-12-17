/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:02:02 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.TwoPrimeCharacter
public import CatLib.Models.FiniteGroupRepresentations.TwoPrime

/-! # Invertible objects in a nondegenerate category of two-prime dimension -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts

/-- EGNO 9.15.7. A nontrivial nondegenerate integral complex braided fusion
category of dimension `p^a q^b` contains a nonunit invertible object. -/
theorem exists_invertible_of_two_prime_dimension {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (nd : IsMugerNondegenerate C) (integral : IsIntegralFusion (C := C) ℂ)
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (large : 1 < p ^ a * q ^ b)
    (total : fusionGlobalFPDim (C := C) ℂ = (p ^ a * q ^ b : ℕ)) :
    ∃ i : SimpleClass C, i ≠ fusionUnitClass ℂ ∧ IsTensorInvertible i.rep :=
  exists_invertible_of_two_prime_dimension_of_solvable nd integral hp hq large total fun G _ _ h =>
    FiniteGroupCharacter.solvable_of_card_dvd_two_prime_powers hp hq G h

end CatLib
