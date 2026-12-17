/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:28:24 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.HexagonInduction
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Composing crossings with changing labels

For `f : X ⊗ A ⟶ A ⊗ Y` and `g : Y ⊗ B ⟶ B ⊗ Z` the composite
crossing carries `X` past `A ⊗ B` and ends with `Z`. This operation is
associative up to the ambient associator and respects intertwiners.
These identities do not require a braiding.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]
    {X Y Z W A B D : C}

/-- Move `X` past `A` and then `B`, changing its label at each step. -/
def crossTensorTo (f : X ⊗ A ⟶ A ⊗ Y) (g : Y ⊗ B ⟶ B ⊗ Z) :
    X ⊗ (A ⊗ B) ⟶ (A ⊗ B) ⊗ Z :=
  (α_ X A B).inv ≫ f ▷ B ≫ (α_ A Y B).hom ≫ A ◁ g ≫ (α_ A B Z).inv

theorem crossTensorTo_self (f : X ⊗ A ⟶ A ⊗ X) (g : X ⊗ B ⟶ B ⊗ X) :
    crossTensorTo f g = crossTensor f g := rfl

instance (f : X ⊗ A ⟶ A ⊗ Y) (g : Y ⊗ B ⟶ B ⊗ Z) [IsIso f] [IsIso g] :
    IsIso (crossTensorTo f g) := by
  unfold crossTensorTo
  infer_instance

/-- Each parenthesization moves the label through the same three objects. -/
@[reassoc] theorem crossTensorTo_assoc (f : X ⊗ A ⟶ A ⊗ Y) (g : Y ⊗ B ⟶ B ⊗ Z)
    (h : Z ⊗ D ⟶ D ⊗ W) :
    X ◁ (α_ A B D).hom ≫ crossTensorTo f (crossTensorTo g h) =
      crossTensorTo (crossTensorTo f g) h ≫ (α_ A B D).hom ▷ W := by
  unfold crossTensorTo
  monoidal

/-- Relabelling the output after the second step acts on the output
of the whole composite crossing. -/
@[reassoc] theorem crossTensorTo_post (f : X ⊗ A ⟶ A ⊗ Y) (g : Y ⊗ B ⟶ B ⊗ Z)
    (j : Z ⟶ W) :
    crossTensorTo f (g ≫ B ◁ j) = crossTensorTo f g ≫ (A ⊗ B) ◁ j := by
  unfold crossTensorTo
  monoidal

/-- An intertwiner from `g` to `h` transports a change of the intermediate label
past the second crossing. -/
@[reassoc] theorem crossTensorTo_intertwine {Y' : C}
    (f : X ⊗ A ⟶ A ⊗ Y) (g : Y ⊗ B ⟶ B ⊗ Z) (h : Y' ⊗ B ⟶ B ⊗ W)
    (i : Y ⟶ Y') (j : Z ⟶ W) (w : i ▷ B ≫ h = g ≫ B ◁ j) :
    crossTensorTo (f ≫ A ◁ i) h = crossTensorTo f g ≫ (A ⊗ B) ◁ j := by
  rw [← crossTensorTo_post, ← w]
  unfold crossTensorTo
  monoidal

/-- Relabelling three successive crossings in two stages yields the same
output map in either order, provided the composite crossings agree and
tensoring by `A ⊗ (B ⊗ D)` detects equality. -/
theorem crossTensorTo_compare {U V Z' W' : C}
    (f : X ⊗ A ⟶ A ⊗ Y) (g : Y ⊗ B ⟶ B ⊗ Z) (h : Z ⊗ D ⟶ D ⊗ W)
    [IsIso f] [IsIso g] [IsIso h] [(tensorLeft (A ⊗ B ⊗ D)).Faithful]
    (h' : Z' ⊗ D ⟶ D ⊗ W') (i : Z ⟶ Z') (j : W ⟶ W')
    (r : W ⟶ U) (s : U ⟶ V) (t : W' ⟶ V)
    (nat : i ▷ D ≫ h' = h ≫ D ◁ j)
    (w : X ◁ (α_ A B D).hom ≫
        crossTensorTo f (crossTensorTo g h ≫ (B ⊗ D) ◁ r) ≫ (A ⊗ B ⊗ D) ◁ s =
      (crossTensorTo (crossTensorTo f g ≫ (A ⊗ B) ◁ i) h' ≫ ((A ⊗ B) ⊗ D) ◁ t) ≫
        (α_ A B D).hom ▷ V) :
    r ≫ s = j ≫ t := by
  apply (tensorLeft (A ⊗ B ⊗ D)).map_injective
  apply (cancel_epi (crossTensorTo f (crossTensorTo g h))).mp
  apply (cancel_epi (X ◁ (α_ A B D).hom)).mp
  rw [crossTensorTo_post_assoc, crossTensorTo_intertwine _ h h' i j nat,
    Category.assoc, Category.assoc, ← whiskerLeft_comp_assoc,
    whisker_exchange, ← crossTensorTo_assoc_assoc] at w
  rw [← whiskerLeft_comp] at w
  exact w

end CatLib
