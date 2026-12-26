/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.SVec.Laws
public import CatLib.TensorCategory.Center.Fusion
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

@[expose] public section
/-! # The unit object of `sVec` with the parity half-braiding -/

noncomputable section

namespace CatLib.TensorCategory

namespace SVec

open CategoryTheory MonoidalCategory

/-- The parity involution of a super vector space, as an isomorphism. -/
def parityIso (X : SVec.1) : X ≅ X where
  hom := parity X
  inv := parity X
  hom_inv_id := parity_comp_parity X
  inv_hom_id := parity_comp_parity X

/-- The half-braiding `𝟙 ⊗ U ≅ U ≅ U ≅ U ⊗ 𝟙` on the unit object of `SVec` whose middle
isomorphism is the parity involution of `U`. -/
def parityHalfBraiding : HalfBraiding (𝟙_ SVec.1) where
  β U := λ_ U ≪≫ parityIso U ≪≫ (ρ_ U).symm
  monoidal U U' := by
    change (λ_ (U ⊗ U')).hom ≫ parity (U ⊗ U') ≫ (ρ_ (U ⊗ U')).inv =
      (α_ _ _ _).inv ≫ ((λ_ U).hom ≫ parity U ≫ (ρ_ U).inv) ▷ U' ≫ (α_ _ _ _).hom ≫
        U ◁ ((λ_ U').hom ≫ parity U' ≫ (ρ_ U').inv) ≫ (α_ _ _ _).inv
    rw [parity_tensor, MonoidalCategory.tensorHom_def]
    monoidal
  naturality {U U'} f := by
    change 𝟙_ SVec.1 ◁ f ≫ (λ_ U').hom ≫ parity U' ≫ (ρ_ U').inv =
      ((λ_ U).hom ≫ parity U ≫ (ρ_ U).inv) ≫ f ▷ 𝟙_ SVec.1
    rw [leftUnitor_naturality_assoc, ← reassoc_of% (parity_naturality f), Category.assoc,
      Category.assoc, rightUnitor_inv_naturality]

end SVec

open CategoryTheory MonoidalCategory

universe v u

end CatLib.TensorCategory
