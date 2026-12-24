/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:31:21 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Checking crossed hexagons after mapping to equivariant objects

These pasting lemmas compare each side of a crossed hexagon with the
corresponding side of an ordinary hexagon. The maps used for the test
need not be isomorphisms. Split monomorphisms suffice to cancel them
afterwards.
-/

@[expose] public section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

section Forward

variable {X Y Z A B D U V : C}
    {c : X ⊗ Y ⟶ A ⊗ X} {d : X ⊗ Z ⟶ B ⊗ X} {e : X ⊗ (Y ⊗ Z) ⟶ D ⊗ X}
    {b : X ⊗ U ⟶ U ⊗ X} {a : X ⊗ V ⟶ V ⊗ X} {t : X ⊗ (U ⊗ V) ⟶ (U ⊗ V) ⊗ X}
    {f : Y ⟶ U} {g : Z ⟶ V} {p : A ⟶ U} {q : B ⟶ V} {l : D ⟶ A ⊗ B}

/-- Map a forward hexagon into the ordinary one on a pair of test objects. -/
theorem forward_test
    (hf : c ≫ p ▷ X = X ◁ f ≫ b) (hg : d ≫ q ▷ X = X ◁ g ≫ a)
    (ht : e ≫ (l ≫ (p ⊗ₘ q)) ▷ X = X ◁ (f ⊗ₘ g) ≫ t)
    (h : (α_ X U V).hom ≫ t ≫ (α_ U V X).hom = b ▷ V ≫ (α_ U X V).hom ≫ U ◁ a) :
    ((α_ X Y Z).hom ≫ e ≫ l ▷ X ≫ (α_ A B X).hom) ≫ (p ⊗ₘ q ▷ X) =
      (c ▷ Z ≫ (α_ A X Z).hom ≫ A ◁ d) ≫ (p ⊗ₘ q ▷ X) := by
  have h₁ := associator_naturality p q (𝟙 X)
  have h₂ := associator_naturality (𝟙 X) f g
  have h₃ := associator_naturality p (𝟙 X) g
  simp only [tensorHom_id, id_tensorHom] at h₁ h₂ h₃
  have h₄ : (X ◁ f ⊗ₘ g) ≫ b ▷ V = c ▷ Z ≫ (p ▷ X ⊗ₘ g) := by
    rw [tensorHom_comp_whiskerRight, whiskerRight_comp_tensorHom, hf]
  have h₅ : A ◁ d ≫ (p ⊗ₘ q ▷ X) = (p ⊗ₘ X ◁ g) ≫ U ◁ a := by
    rw [whiskerLeft_comp_tensorHom, tensorHom_comp_whiskerLeft, hg]
  simp only [Category.assoc]
  rw [← h₁, ← comp_whiskerRight_assoc, reassoc_of% ht, ← reassoc_of% h₂, h, h₅,
    reassoc_of% h₄, reassoc_of% h₃]

end Forward

section Reverse
variable {X Y Z A B D U : C}
    {c : X ⊗ B ⟶ A ⊗ X} {d : Y ⊗ Z ⟶ B ⊗ Y} {e : (X ⊗ Y) ⊗ Z ⟶ D ⊗ (X ⊗ Y)}
    {b : X ⊗ U ⟶ U ⊗ X} {a : Y ⊗ U ⟶ U ⊗ Y} {t : (X ⊗ Y) ⊗ U ⟶ U ⊗ (X ⊗ Y)}
    {f : B ⟶ U} {g : Z ⟶ U} {p : A ⟶ U} {l : D ⟶ A}

/-- Map a reverse hexagon into the ordinary one on a single test object. -/
theorem reverse_test
    (hf : c ≫ p ▷ X = X ◁ f ≫ b) (hg : d ≫ f ▷ Y = Y ◁ g ≫ a)
    (ht : e ≫ (l ≫ p) ▷ (X ⊗ Y) = (X ⊗ Y) ◁ g ≫ t)
    (h : (α_ X Y U).inv ≫ t ≫ (α_ U X Y).inv = X ◁ a ≫ (α_ X U Y).inv ≫ b ▷ Y) :
    ((α_ X Y Z).inv ≫ e ≫ l ▷ (X ⊗ Y) ≫ (α_ A X Y).inv) ≫ p ▷ X ▷ Y =
      (X ◁ d ≫ (α_ X B Y).inv ≫ c ▷ Y) ≫ p ▷ X ▷ Y := by
  simp only [Category.assoc]
  rw [← associator_inv_naturality_left, ← comp_whiskerRight_assoc, reassoc_of% ht,
    ← associator_inv_naturality_right_assoc, h, ← comp_whiskerRight,
    hf, comp_whiskerRight, ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    ← hg, whiskerLeft_comp, Category.assoc]

end Reverse
end CatLib.CrossedBraiding
