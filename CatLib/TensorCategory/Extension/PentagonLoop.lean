/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:46:12 +08:00
-/
module

public import CatLib.TensorCategory.Extension.GradedReassociation

/-! # The pentagon automorphism

Before imposing the pentagon, following its long path and returning along
its short path gives an automorphism of `(((W ⋆ X) ⋆ Y) ⋆ Z)`. The five
naturality squares imply naturality of this automorphism, both for
ordinary morphisms and for changes of bracketing involving actions.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe u v
variable {H : Type*} [Category* H] (A : TensorReassociation H)
local infixr:70 " ⋆ " => A.tensor
local infixr:81 " ◁ " => A.left
local infixl:81 " ▷ " => A.right

/-- The three forward edges of the pentagon. -/
def longPath (W X Y Z : H) : (((W ⋆ X) ⋆ Y) ⋆ Z) ⟶ (W ⋆ X ⋆ Y ⋆ Z) :=
  A.α W X Y ▷ Z ≫ A.α W (X ⋆ Y) Z ≫ W ◁ A.α X Y Z

/-- The two forward edges of the pentagon. -/
def shortPath (W X Y Z : H) : (((W ⋆ X) ⋆ Y) ⋆ Z) ⟶ (W ⋆ X ⋆ Y ⋆ Z) :=
  A.α (W ⋆ X) Y Z ≫ A.α W X (Y ⋆ Z)

variable {k G : Type*} [Field k] [Group G] [Preadditive H] [Linear k H] {A}
    (D : A.GradedStructure k G)

namespace GradedStructure

/-- Follow the long path and undo the short one. The result is an
automorphism of the left-associated tensor, without any scalar assumption. -/
def loop (W X Y Z : H) : (((W ⋆ X) ⋆ Y) ⋆ Z) ≅ (((W ⋆ X) ⋆ Y) ⋆ Z) := by
  let := D.iso
  let : IsIso (A.longPath W X Y Z) := by unfold longPath; infer_instance
  let : IsIso (A.shortPath W X Y Z) := by unfold shortPath; infer_instance
  exact asIso (A.longPath W X Y Z) ≪≫ (asIso (A.shortPath W X Y Z)).symm

@[reassoc] theorem loop_shortPath (W X Y Z : H) :
    (D.loop W X Y Z).hom ≫ A.shortPath W X Y Z = A.longPath W X Y Z := by
  let := D.iso
  let : IsIso (A.shortPath W X Y Z) := by unfold shortPath; infer_instance
  change (A.longPath W X Y Z ≫ inv (A.shortPath W X Y Z)) ≫ _ = _
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Five commuting squares imply that the pentagon automorphisms
intertwine. The comparison on the source vertex need not be invertible. -/
theorem loop_square (F : H ⥤ H) (W X Y Z W' X' Y' Z' : H)
    (s : F.obj (((W ⋆ X) ⋆ Y) ⋆ Z) ⟶ (((W' ⋆ X') ⋆ Y') ⋆ Z'))
    (p : F.obj ((W ⋆ X ⋆ Y) ⋆ Z) ⟶ ((W' ⋆ X' ⋆ Y') ⋆ Z'))
    (q : F.obj (W ⋆ (X ⋆ Y) ⋆ Z) ⟶ (W' ⋆ (X' ⋆ Y') ⋆ Z'))
    (u : F.obj ((W ⋆ X) ⋆ Y ⋆ Z) ⟶ ((W' ⋆ X') ⋆ Y' ⋆ Z'))
    (t : F.obj (W ⋆ X ⋆ Y ⋆ Z) ⟶ (W' ⋆ X' ⋆ Y' ⋆ Z'))
    (e₁ : s ≫ A.α W' X' Y' ▷ Z' = F.map (A.α W X Y ▷ Z) ≫ p)
    (e₂ : p ≫ A.α W' (X' ⋆ Y') Z' = F.map (A.α W (X ⋆ Y) Z) ≫ q)
    (e₃ : q ≫ W' ◁ A.α X' Y' Z' = F.map (W ◁ A.α X Y Z) ≫ t)
    (e₄ : s ≫ A.α (W' ⋆ X') Y' Z' = F.map (A.α (W ⋆ X) Y Z) ≫ u)
    (e₅ : u ≫ A.α W' X' (Y' ⋆ Z') = F.map (A.α W X (Y ⋆ Z)) ≫ t) :
    s ≫ (D.loop W' X' Y' Z').hom = F.map (D.loop W X Y Z).hom ≫ s := by
  have l : s ≫ A.longPath W' X' Y' Z' = F.map (A.longPath W X Y Z) ≫ t := by
    simp only [longPath, F.map_comp, Category.assoc, reassoc_of% e₁, reassoc_of% e₂, e₃]
  have r : s ≫ A.shortPath W' X' Y' Z' = F.map (A.shortPath W X Y Z) ≫ t := by
    simp only [shortPath, F.map_comp, Category.assoc, reassoc_of% e₄, e₅]
  let := D.iso
  let : IsIso (A.shortPath W' X' Y' Z') := by unfold shortPath; infer_instance
  apply (cancel_mono (A.shortPath W' X' Y' Z')).mp
  rw [Category.assoc, loop_shortPath, l, Category.assoc, r, ← Category.assoc,
    ← F.map_comp, loop_shortPath]

/-- Ordinary naturality of the pentagon automorphism in all four variables. -/
theorem loop_naturality {W X Y Z W' X' Y' Z' : H} (f : W ⟶ W') (g : X ⟶ X')
    (h : Y ⟶ Y') (i : Z ⟶ Z') :
    A.map (A.map (A.map f g) h) i ≫ (D.loop W' X' Y' Z').hom =
      (D.loop W X Y Z).hom ≫ A.map (A.map (A.map f g) h) i := by
  refine D.loop_square (𝟭 H) W X Y Z W' X' Y' Z' _
    (A.map (A.map f (A.map g h)) i) (A.map f (A.map (A.map g h) i))
    (A.map (A.map f g) (A.map h i)) (A.map f (A.map g (A.map h i)))
    ?_ (A.naturality f (A.map g h) i) ?_ (A.naturality (A.map f g) h i) (A.naturality f g (A.map h i))
  · simp only [Functor.id_map, right, A.map_comp, Category.comp_id, Category.id_comp, A.naturality]
  · simp only [Functor.id_map, left, A.map_comp, Category.comp_id, Category.id_comp, A.naturality]

end GradedStructure
end CatLib.TensorReassociation
