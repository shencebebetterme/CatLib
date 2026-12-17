/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:51:25 +08:00
-/
module

public import CatLib.FusionCategory.Center.IdentityAut
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible

/-! # Closing the monodromy of an invertible object (EGNO 8.22.9, equation 8.95) -/

@[expose] public section
noncomputable section
namespace CatLib.TensorIdentityAut
open CategoryTheory MonoidalCategory BraidedCategory
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] {X : C}

/-- Right whiskering the automorphism by the invertible object gives the monodromy
with that object on the right. -/
theorem ofInvertible_whiskerRight (hx : IsTensorInvertible X) (Y : C) :
    (ofInvertible hx).app Y ▷ X = (doubleBraiding Y X).hom := by
  apply (cancel_epi (β_ X Y).hom).mp
  rw [← braiding_naturality_right, ofInvertible_spec]
  simp [doubleBraiding, Category.assoc]

/-- Equation (8.95) for an arbitrary choice of right dual. -/
theorem ofInvertible_coevaluation (hx : IsTensorInvertible X) (D : C) [ExactPairing X D] (Y : C) :
    letI := (hx.pairing_isIso D).2
    (ofInvertible hx).app Y =
      (ρ_ Y).inv ≫ Y ◁ η_ X D ≫ (α_ Y X D).inv ≫ (doubleBraiding Y X).hom ▷ D ≫
        (α_ Y X D).hom ≫ Y ◁ inv (η_ X D) ≫ (ρ_ Y).hom := by
  let := (hx.pairing_isIso D).2
  rw [← ofInvertible_whiskerRight hx]
  have slide := whisker_exchange ((ofInvertible hx).app Y) (η_ X D)
  calc
    _ = (ρ_ Y).inv ≫ ((ofInvertible hx).app Y ▷ (𝟙_ C)) ≫ (ρ_ Y).hom := by simp
    _ = (ρ_ Y).inv ≫ (((ofInvertible hx).app Y ▷ (𝟙_ C)) ≫ Y ◁ η_ X D) ≫
        Y ◁ inv (η_ X D) ≫ (ρ_ Y).hom := by simp [Category.assoc, ← whiskerLeft_comp_assoc]
    _ = _ := by rw [← slide]; monoidal

end CatLib.TensorIdentityAut
