/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Properties
/-
Objects covered by objects that centralize a given object.
-/

@[expose] public section
/-!
# Centralizing passes to objects covered by centralizing objects

In a braided monoidal category whose tensor product is additive, an object whose identity is a
finite sum of morphisms factoring through objects that centralize `X` centralizes `X`
(`CatLib.Centralizes.of_sum_comp_eq_id`).  This is the form of closure under retracts of
direct sums that needs no biproducts.
-/

universe v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- An object whose identity is a finite sum of morphisms that factor through objects
centralizing `X` centralizes `X`. -/
theorem Centralizes.of_sum_comp_eq_id [Preadditive C] [MonoidalPreadditive C] {X Y : C}
    {J : Type*} [Fintype J] {Z : J → C} (u : ∀ j, Y ⟶ Z j) (v : ∀ j, Z j ⟶ Y)
    (huv : ∑ j, u j ≫ v j = 𝟙 Y) (h : ∀ j, Centralizes (Z j) X) : Centralizes Y X := by
  simp only [Centralizes, doubleBraiding, Iso.trans_hom]
  have h1 : ∀ j, u j ▷ X ≫ v j ▷ X ≫ (β_ Y X).hom ≫ (β_ X Y).hom =
      u j ▷ X ≫ v j ▷ X := by
    intro j
    rw [braiding_comp_naturality_left (v j) X, ← Category.assoc (β_ (Z j) X).hom,
      centralize_iff.mp (h j), Category.id_comp]
  calc (β_ Y X).hom ≫ (β_ X Y).hom
      = (∑ j, u j ≫ v j) ▷ X ≫ (β_ Y X).hom ≫ (β_ X Y).hom := by
        rw [huv, id_whiskerRight, Category.id_comp]
    _ = ∑ j, (u j ≫ v j) ▷ X := by
        rw [sum_whiskerRight, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun j _ => by
          rw [comp_whiskerRight, Category.assoc, h1]
    _ = 𝟙 (Y ⊗ X) := by
        rw [← sum_whiskerRight, huv, id_whiskerRight]

end CatLib.TensorCategory
