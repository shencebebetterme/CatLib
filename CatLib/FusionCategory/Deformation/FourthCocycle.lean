/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:21:36 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.ThirdCohomology

/-! # Four-cochains in pentagon coordinates

A four-cochain goes from the fully left-associated product to the
fully right-associated product. The alternating sum on five arguments
has six terms, one for each pentagonal face of the associahedron. The
three square faces express naturality.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

abbrev PentagonFamily (C : Type*) [Category* C] [MonoidalCategory C] :=
  ∀ W X Y Z : C, ((W ⊗ X) ⊗ Y) ⊗ Z ⟶ W ⊗ (X ⊗ (Y ⊗ Z))

namespace PentagonFamily
variable {C : Type*} [Category* C] [MonoidalCategory C] (p : PentagonFamily C)

/-- Naturality of a four-cochain. -/
def Natural : Prop :=
  ∀ {W X Y Z W' X' Y' Z' : C} (w : W ⟶ W') (x : X ⟶ X') (y : Y ⟶ Y') (z : Z ⟶ Z'),
    (((w ⊗ₘ x) ⊗ₘ y) ⊗ₘ z) ≫ p W' X' Y' Z' = p W X Y Z ≫ (w ⊗ₘ (x ⊗ₘ (y ⊗ₘ z)))

/-- Expose the last tensor factor on both sides before averaging. -/
def exposed (W X Y Z : C) : ((W ⊗ X) ⊗ Y) ⊗ Z ⟶ (W ⊗ (X ⊗ Y)) ⊗ Z :=
  p W X Y Z ≫ W ◁ (α_ X Y Z).inv ≫ (α_ W (X ⊗ Y) Z).inv

theorem exposed_natural (h : p.Natural)
    {W X Y Z W' X' Y' Z' : C} (w : W ⟶ W') (x : X ⟶ X') (y : Y ⟶ Y') (z : Z ⟶ Z') :
    (((w ⊗ₘ x) ⊗ₘ y) ⊗ₘ z) ≫ p.exposed W' X' Y' Z' =
      p.exposed W X Y Z ≫ ((w ⊗ₘ (x ⊗ₘ y)) ⊗ₘ z) := by
  have aux : (w ⊗ₘ (x ⊗ₘ (y ⊗ₘ z))) ≫ W' ◁ (α_ X' Y' Z').inv =
      W ◁ (α_ X Y Z).inv ≫ (w ⊗ₘ ((x ⊗ₘ y) ⊗ₘ z)) := by
    rw [← id_tensorHom,← id_tensorHom,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
      Category.id_comp,Category.comp_id,associator_inv_naturality]
  rw [exposed,exposed,← Category.assoc,h,Category.assoc,← Category.assoc _ (_ ◁ _),aux]
  simp only [Category.assoc,associator_inv_naturality]

variable [Preadditive C]

/-- The six-term cocycle equation. A positive sign corresponds to an
even face number, starting with the left whiskering as face zero. -/
def Closed : Prop :=
  ∀ W X Y Z T : C,
    (α_ ((W ⊗ X) ⊗ Y) Z T).hom ≫ p W X Y (Z ⊗ T) +
    ((α_ W X Y).hom ▷ Z) ▷ T ≫ p W (X ⊗ Y) Z T ≫ W ◁ (α_ X Y (Z ⊗ T)).hom +
    ((α_ W X Y).hom ▷ Z) ▷ T ≫ (α_ W (X ⊗ Y) Z).hom ▷ T ≫
      (α_ W ((X ⊗ Y) ⊗ Z) T).hom ≫ W ◁ p X Y Z T =
    p W X Y Z ▷ T ≫ (α_ W (X ⊗ (Y ⊗ Z)) T).hom ≫
      W ◁ (α_ X (Y ⊗ Z) T).hom ≫ W ◁ X ◁ (α_ Y Z T).hom +
    p (W ⊗ X) Y Z T ≫ (α_ W X (Y ⊗ (Z ⊗ T))).hom +
    (α_ (W ⊗ X) Y Z).hom ▷ T ≫ p W X (Y ⊗ Z) T ≫ W ◁ X ◁ (α_ Y Z T).hom

end PentagonFamily
end CatLib.DavydovYetter
