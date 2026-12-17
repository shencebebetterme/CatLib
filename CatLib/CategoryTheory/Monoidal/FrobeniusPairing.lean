/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:29:38 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing

/-! # Frobenius monoidal functors preserve duality

Day and Pastro, *Note on Frobenius monoidal functors*, Theorem 2.
The two mixed composites can be transported for arbitrary input and
output maps. Taking these maps to be a cup and cap transports duality.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal]

/-- The lax product `μ` and oplax coproduct `δ` commute on overlapping
tensor factors in both orders. No condition is imposed on `δ ≫ μ`. -/
class IsFrobeniusMonoidal : Prop where
  frobenius (X Y Z : C) :
    δ F X Y ▷ F.obj Z ≫ (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ μ F Y Z =
      μ F (X ⊗ Y) Z ≫ F.map (α_ X Y Z).hom ≫ δ F X (Y ⊗ Z)
  frobenius_inv (X Y Z : C) :
    F.obj X ◁ δ F Y Z ≫ (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫ μ F X Y ▷ F.obj Z =
      μ F X (Y ⊗ Z) ≫ F.map (α_ X Y Z).inv ≫ δ F (X ⊗ Y) Z

namespace IsFrobeniusMonoidal
attribute [reassoc] frobenius frobenius_inv

instance ofSeparable [IsSeparableFrobenius F] : IsFrobeniusMonoidal F where
  frobenius := IsSeparableFrobenius.frobenius
  frobenius_inv := IsSeparableFrobenius.frobenius_inv

variable [IsFrobeniusMonoidal F] {A B X Y Z : C}

/-- Transport `f ▷ Z ≫ (α_ X Y Z).hom ≫ X ◁ g` between the product and
coproduct by first splitting off `X` and then multiplying `Y` and `Z`. -/
theorem map_whiskerRight_whiskerLeft (f : A ⟶ X ⊗ Y) (g : Y ⊗ Z ⟶ B) :
    (F.map f ≫ δ F X Y) ▷ F.obj Z ≫ (α_ _ _ _).hom ≫ F.obj X ◁ (μ F Y Z ≫ F.map g) =
      μ F A Z ≫ F.map (f ▷ Z ≫ (α_ X Y Z).hom ≫ X ◁ g) ≫ δ F X B := by
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, frobenius_assoc,
    μ_natural_left_assoc, δ_natural_right, Functor.map_comp]

/-- The inverse-associator version transports
`X ◁ f ≫ (α_ X Y Z).inv ≫ g ▷ Z`. -/
theorem map_whiskerLeft_whiskerRight (f : A ⟶ Y ⊗ Z) (g : X ⊗ Y ⟶ B) :
    F.obj X ◁ (F.map f ≫ δ F Y Z) ≫ (α_ _ _ _).inv ≫ (μ F X Y ≫ F.map g) ▷ F.obj Z =
      μ F X A ≫ F.map (X ◁ f ≫ (α_ X Y Z).inv ≫ g ▷ Z) ≫ δ F B Z := by
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, frobenius_inv_assoc,
    μ_natural_right_assoc, δ_natural_left, Functor.map_comp]

end IsFrobeniusMonoidal

/-- A Frobenius functor transports `X ⊣ Y` using the cup
`ε F ≫ F.map (η_ X Y) ≫ δ F X Y` and cap `μ F Y X ≫ F.map (ε_ X Y) ≫ η F`. -/
@[instance_reducible] def mapFrobeniusPairing [IsFrobeniusMonoidal F]
    (X Y : C) [ExactPairing X Y] : ExactPairing (F.obj X) (F.obj Y) where
  coevaluation' := ε F ≫ F.map (η_ X Y) ≫ δ F X Y
  evaluation' := μ F Y X ≫ F.map (ε_ X Y) ≫ η F
  evaluation_coevaluation' := by
    rw [comp_whiskerRight, Category.assoc, ← Category.assoc (μ F Y X), whiskerLeft_comp,
      ← Category.assoc (α_ _ _ _).hom, ← Category.assoc _ _ (_ ◁ η F),
      IsFrobeniusMonoidal.map_whiskerRight_whiskerLeft, ExactPairing.evaluation_coevaluation]
    simp only [Functor.map_comp, Category.assoc, Functor.LaxMonoidal.left_unitality,
      Functor.OplaxMonoidal.right_unitality]
  coevaluation_evaluation' := by
    rw [whiskerLeft_comp, Category.assoc, ← Category.assoc (μ F Y X), comp_whiskerRight,
      ← Category.assoc (α_ _ _ _).inv, ← Category.assoc _ _ (η F ▷ _),
      IsFrobeniusMonoidal.map_whiskerLeft_whiskerRight, ExactPairing.coevaluation_evaluation]
    simp only [Functor.map_comp, Category.assoc, Functor.LaxMonoidal.right_unitality,
      Functor.OplaxMonoidal.left_unitality]

/-- On separable functors the two constructions give the same pairing. -/
theorem mapFrobeniusPairing_of_separable [IsSeparableFrobenius F]
    (X Y : C) [ExactPairing X Y] : mapFrobeniusPairing F X Y = mapExactPairing F X Y := rfl

end CatLib
