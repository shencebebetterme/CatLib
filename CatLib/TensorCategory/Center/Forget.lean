/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Center.Fusion

@[expose] public section
/-!
# The forgetful functor of the Drinfeld centre on the monoidal structure

The forgetful functor `Center.forget C` sends the whiskerings, the tensor
product of morphisms, the associator and the unitors of the Drinfeld centre to those of `C`.
These lemmas let an equation between morphisms of the centre be checked in `C`.
-/

namespace CatLib.TensorCategory

namespace Center
open CategoryTheory.Center

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Whiskering a morphism of the centre on the left is whiskering in `C`. -/
@[simp]
theorem forget_map_whiskerLeft (X : Center C) {Y Z : Center C} (f : Y ⟶ Z) :
    (Center.forget C).map (X ◁ f) = (Center.forget C).obj X ◁ (Center.forget C).map f :=
  rfl

/-- Whiskering a morphism of the centre on the right is whiskering in `C`. -/
@[simp]
theorem forget_map_whiskerRight {X Y : Center C} (f : X ⟶ Y) (Z : Center C) :
    (Center.forget C).map (f ▷ Z) = (Center.forget C).map f ▷ (Center.forget C).obj Z :=
  rfl

/-- The tensor product of two morphisms of the centre is their tensor product in `C`. -/
@[simp]
theorem forget_map_tensorHom {X Y X' Y' : Center C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (Center.forget C).map (f ⊗ₘ g) = (Center.forget C).map f ⊗ₘ (Center.forget C).map g :=
  rfl

/-- The associator of the centre is the associator of `C`. -/
@[simp]
theorem forget_map_associator_hom (X Y Z : Center C) :
    (Center.forget C).map (α_ X Y Z).hom =
      (α_ ((Center.forget C).obj X) ((Center.forget C).obj Y) ((Center.forget C).obj Z)).hom :=
  rfl

/-- The inverse associator of the centre is the inverse associator of `C`. -/
@[simp]
theorem forget_map_associator_inv (X Y Z : Center C) :
    (Center.forget C).map (α_ X Y Z).inv =
      (α_ ((Center.forget C).obj X) ((Center.forget C).obj Y) ((Center.forget C).obj Z)).inv :=
  Center.associator_inv_f (C := C) X Y Z

/-- The left unitor of the centre is the left unitor of `C`. -/
@[simp]
theorem forget_map_leftUnitor_hom (X : Center C) :
    (Center.forget C).map (λ_ X).hom = (λ_ ((Center.forget C).obj X)).hom :=
  rfl

/-- The inverse left unitor of the centre is the inverse left unitor of `C`. -/
@[simp]
theorem forget_map_leftUnitor_inv (X : Center C) :
    (Center.forget C).map (λ_ X).inv = (λ_ ((Center.forget C).obj X)).inv :=
  Center.leftUnitor_inv_f (C := C) X

/-- The right unitor of the centre is the right unitor of `C`. -/
@[simp]
theorem forget_map_rightUnitor_hom (X : Center C) :
    (Center.forget C).map (ρ_ X).hom = (ρ_ ((Center.forget C).obj X)).hom :=
  rfl

/-- The inverse right unitor of the centre is the inverse right unitor of `C`. -/
@[simp]
theorem forget_map_rightUnitor_inv (X : Center C) :
    (Center.forget C).map (ρ_ X).inv = (ρ_ ((Center.forget C).obj X)).inv :=
  Center.rightUnitor_inv_f (C := C) X

/-- The inverse braiding of the centre is the inverse of the half-braiding of its second
argument at the underlying object of the first. -/
@[simp]
theorem forget_map_braiding_inv (X Y : Center C) :
    (Center.forget C).map (β_ X Y).inv = (X.2.β ((Center.forget C).obj Y)).inv := by
  have h : (Center.forget C).map (β_ X Y).hom ≫ (Center.forget C).map (β_ X Y).inv = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  exact (Iso.inv_ext (f := X.2.β ((Center.forget C).obj Y)) h).symm

end Center

end CatLib.TensorCategory
