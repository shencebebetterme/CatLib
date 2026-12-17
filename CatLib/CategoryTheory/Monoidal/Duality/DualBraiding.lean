/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.Rigid

/-! # Braiding a dual object -/

@[expose] public section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
namespace CatLib

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- The crossing of a dual strand is the mate of the opposite crossing on the
original strand (EGNO 8.9.1, equation 8.28). -/
theorem braiding_dual_mate (X D T : C) [ExactPairing X D] :
    (β_ D T).hom = tensorRightHomEquiv (D ⊗ T) X D T
      ((α_ D T X).hom ≫ D ◁ (β_ X T).inv ≫ (α_ D X T).inv ≫ ε_ X D ▷ T ≫ (λ_ T).hom) := by
  apply (tensorRightHomEquiv (D ⊗ T) X D T).symm.injective
  rw [Equiv.symm_apply_apply]
  change (β_ D T).hom ▷ X ≫ (α_ T D X).hom ≫ T ◁ ε_ X D ≫ (ρ_ T).hom = _
  apply (cancel_epi ((α_ D X T).hom ≫ D ◁ (β_ X T).hom ≫ (α_ D T X).inv)).mp
  have nat := braiding_naturality_left_assoc (ε_ X D) T (ρ_ T).hom
  simpa [braiding_tensor_left_hom, Category.assoc, ← whiskerLeft_comp_assoc] using nat.symm

/-- The inverse crossing past a dual strand is the mate of the forward crossing
on the original strand (EGNO 8.9.1, equation 8.29). -/
theorem inverse_braiding_dual_mate (X D T : C) [ExactPairing X D] :
    (β_ T D).inv = tensorRightHomEquiv (D ⊗ T) X D T
      ((α_ D T X).hom ≫ D ◁ (β_ T X).hom ≫ (α_ D X T).inv ≫ ε_ X D ▷ T ≫ (λ_ T).hom) :=
  @braiding_dual_mate C _ _ (reverseBraiding C) X D T _

end CatLib
