/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.TensorCat.Unitary.
-/
module
public import Canon.Lemmas.TensorCat.Unitary

@[expose] public section
/-! # Daggers and unitary fusion categories: first consequences -/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

namespace DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

theorem dagger_hom_comp_dagger_inv {X Y : C} (e : X ≅ Y) :
    dagger e.hom ≫ dagger e.inv = 𝟙 Y := by
  rw [← dagger_comp, e.inv_hom_id, dagger_id]

theorem dagger_inv_comp_dagger_hom {X Y : C} (e : X ≅ Y) :
    dagger e.inv ≫ dagger e.hom = 𝟙 X := by
  rw [← dagger_comp, e.hom_inv_id, dagger_id]

/-- The dagger of an isomorphism is an isomorphism, with inverse the dagger of the inverse. -/
@[simps]
def daggerIso {X Y : C} (e : X ≅ Y) : Y ≅ X where
  hom := dagger e.hom
  inv := dagger e.inv
  hom_inv_id := dagger_hom_comp_dagger_inv e
  inv_hom_id := dagger_inv_comp_dagger_hom e

end DaggerCategory

open DaggerCategory

namespace IsUnitaryFusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C]

theorem dagger_whiskerLeft (X : C) {Y Z : C} (f : Y ⟶ Z) : dagger (X ◁ f) = X ◁ dagger f := by
  rw [← id_tensorHom, dagger_tensorHom, dagger_id, id_tensorHom]

theorem dagger_whiskerRight {X Y : C} (f : X ⟶ Y) (Z : C) : dagger (f ▷ Z) = dagger f ▷ Z := by
  rw [← tensorHom_id, dagger_tensorHom, dagger_id, tensorHom_id]

theorem dagger_associator_inv (X Y Z : C) : dagger (α_ X Y Z).inv = (α_ X Y Z).hom :=
  dagger_inv_of_dagger_hom _ (dagger_associator X Y Z)

theorem dagger_leftUnitor_inv (X : C) : dagger (λ_ X).inv = (λ_ X).hom :=
  dagger_inv_of_dagger_hom _ (dagger_leftUnitor X)

theorem dagger_rightUnitor_inv (X : C) : dagger (ρ_ X).inv = (ρ_ X).hom :=
  dagger_inv_of_dagger_hom _ (dagger_rightUnitor X)

end IsUnitaryFusion

namespace IsUnitaryBraidedFusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryBraidedFusion C]

theorem dagger_braiding_inv (X Y : C) : dagger (β_ X Y).inv = (β_ X Y).hom :=
  dagger_inv_of_dagger_hom _ (dagger_braiding X Y)

end IsUnitaryBraidedFusion

end TensorCat
