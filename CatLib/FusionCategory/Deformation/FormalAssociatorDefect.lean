/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:45:26 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.ThirdCohomology

/-! # Comparing the pentagons of two associators

A natural endomorphism `a` of the tensor bifunctor acts at every internal
vertex of a parenthesized product. Comparing its two paths on three inputs
defines the associator defect. On four inputs the five edge defects telescope.
No invertibility of `a` is needed for this identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

namespace TwoCochain
variable (a : TwoCochain (𝟭 C))

/-- Naturality for a gauge on the fixed tensor product. -/
@[reassoc] theorem natural_tensor {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ a.atTensor X' Y' = a.atTensor X Y ≫ (f ⊗ₘ g) := a.natural f g

@[reassoc] theorem natural_first {X X' : C} (f : X ⟶ X') (Y : C) :
    f ▷ Y ≫ a.atTensor X' Y = a.atTensor X Y ≫ f ▷ Y :=
  NatTrans.congr_app (a.naturality f) Y

@[reassoc] theorem natural_second (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    X ◁ g ≫ a.atTensor X Y' = a.atTensor X Y ≫ X ◁ g :=
  (a.app X).naturality g

/-- The gauge on `(X ⊗ Y) ⊗ Z`. -/
def leftTree (X Y Z : C) : (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Y) ⊗ Z :=
  a.atTensor X Y ▷ Z ≫ a.atTensor (X ⊗ Y) Z

/-- The gauge on `X ⊗ (Y ⊗ Z)`. -/
def rightTree (X Y Z : C) : X ⊗ (Y ⊗ Z) ⟶ X ⊗ (Y ⊗ Z) :=
  X ◁ a.atTensor Y Z ≫ a.atTensor X (Y ⊗ Z)

@[reassoc] theorem leftTree_natural {X Y Z X' Y' Z' : C}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ a.leftTree X' Y' Z' = a.leftTree X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) := by
  rw [leftTree, leftTree, tensorHom_comp_whiskerRight_assoc, a.natural_tensor f g,
    ← whiskerRight_comp_tensorHom_assoc, a.natural_tensor, Category.assoc]

@[reassoc] theorem rightTree_natural {X Y Z X' Y' Z' : C}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (f ⊗ₘ (g ⊗ₘ h)) ≫ a.rightTree X' Y' Z' = a.rightTree X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) := by
  rw [rightTree, rightTree, tensorHom_comp_whiskerLeft_assoc, a.natural_tensor g h,
    ← whiskerLeft_comp_tensorHom_assoc, a.natural_tensor, Category.assoc]

end TwoCochain

namespace AssociatorDefect

variable [Preadditive C]

/-- Compare a family `A` with the original associator by the gauge `a`. -/
def error (A : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)) (a : TwoCochain (𝟭 C))
    (X Y Z : C) : (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z) :=
  a.leftTree X Y Z ≫ A X Y Z - (α_ X Y Z).hom ≫ a.rightTree X Y Z

variable (A : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)) (a : TwoCochain (𝟭 C))

/-- Naturality of the defect whenever the proposed associator is natural. -/
theorem natural {X Y Z X' Y' Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')
    (hA : ((f ⊗ₘ g) ⊗ₘ h) ≫ A X' Y' Z' = A X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h))) :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ error A a X' Y' Z' = error A a X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) := by
  simp only [error, Preadditive.comp_sub, Preadditive.sub_comp, a.leftTree_natural_assoc,
    hA, associator_naturality_assoc, a.rightTree_natural, Category.assoc]

omit [MonoidalCategory C] in
/-- Telescoping around a pentagon. The two paths from `P` to `S` have
three and two edges respectively. -/
theorem telescope {P Q R S T : C}
    (f₁ : P ⟶ Q) (f₂ : Q ⟶ R) (f₃ : R ⟶ S) (f₄ : P ⟶ T) (f₅ : T ⟶ S)
    (g₁ : P ⟶ Q) (g₂ : Q ⟶ R) (g₃ : R ⟶ S) (g₄ : P ⟶ T) (g₅ : T ⟶ S)
    (p : P ⟶ P) (q : Q ⟶ Q) (r : R ⟶ R) (s : S ⟶ S) (t : T ⟶ T)
    (hf : f₁ ≫ f₂ ≫ f₃ = f₄ ≫ f₅) (hg : g₁ ≫ g₂ ≫ g₃ = g₄ ≫ g₅) :
    (p ≫ f₁ - g₁ ≫ q) ≫ f₂ ≫ f₃ + g₁ ≫ (q ≫ f₂ - g₂ ≫ r) ≫ f₃ +
      g₁ ≫ g₂ ≫ (r ≫ f₃ - g₃ ≫ s) =
    (p ≫ f₄ - g₄ ≫ t) ≫ f₅ + g₄ ≫ (t ≫ f₅ - g₅ ≫ s) := by
  simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, hf]
  rw [← Category.assoc g₂ g₃, ← Category.assoc g₁ (g₂ ≫ g₃), hg, Category.assoc]
  abel

variable [MonoidalPreadditive C]

/-- Along a pentagon edge inside the left subtree only the inner
three-input gauge contributes an error. -/
theorem edge₁ (W X Y Z : C) :
    (a.leftTree W X Y ▷ Z ≫ a.atTensor ((W ⊗ X) ⊗ Y) Z) ≫ A W X Y ▷ Z -
      (α_ W X Y).hom ▷ Z ≫ a.rightTree W X Y ▷ Z ≫ a.atTensor (W ⊗ (X ⊗ Y)) Z =
    error A a W X Y ▷ Z ≫ a.atTensor (W ⊗ (X ⊗ Y)) Z := by
  have hw {U V : C} (f g : U ⟶ V) : (f - g) ▷ Z = f ▷ Z - g ▷ Z := (tensorRight Z).map_sub
  rw [error, hw, Preadditive.sub_comp, comp_whiskerRight, comp_whiskerRight,
    Category.assoc, ← a.natural_first (A W X Y) Z, Category.assoc, Category.assoc]

/-- Symmetrically, the last edge lies inside the right subtree. -/
theorem edge₃ (W X Y Z : C) :
    (W ◁ a.leftTree X Y Z ≫ a.atTensor W ((X ⊗ Y) ⊗ Z)) ≫ W ◁ A X Y Z -
      W ◁ (α_ X Y Z).hom ≫ W ◁ a.rightTree X Y Z ≫ a.atTensor W (X ⊗ (Y ⊗ Z)) =
    W ◁ error A a X Y Z ≫ a.atTensor W (X ⊗ (Y ⊗ Z)) := by
  have hw {U V : C} (f g : U ⟶ V) : W ◁ (f - g) = W ◁ f - W ◁ g := (tensorLeft W).map_sub
  rw [error, hw, Preadditive.sub_comp, whiskerLeft_comp, whiskerLeft_comp,
    Category.assoc, ← a.natural_second W (A X Y Z), Category.assoc, Category.assoc]

omit [MonoidalPreadditive C] in
/-- The middle edge acts on the triple `(W, X ⊗ Y, Z)`. -/
theorem edge₂ (W X Y Z : C) :
    (a.rightTree W X Y ▷ Z ≫ a.atTensor (W ⊗ (X ⊗ Y)) Z) ≫ A W (X ⊗ Y) Z -
      (α_ W (X ⊗ Y) Z).hom ≫ W ◁ a.leftTree X Y Z ≫ a.atTensor W ((X ⊗ Y) ⊗ Z) =
    (W ◁ a.atTensor X Y) ▷ Z ≫ error A a W (X ⊗ Y) Z := by
  simp only [error, TwoCochain.leftTree, TwoCochain.rightTree, Preadditive.comp_sub,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc]

omit [MonoidalPreadditive C] in
/-- The short path starts by grouping the first two inputs. -/
theorem edge₄ (W X Y Z : C) :
    (a.leftTree W X Y ▷ Z ≫ a.atTensor ((W ⊗ X) ⊗ Y) Z) ≫ A (W ⊗ X) Y Z -
      (α_ (W ⊗ X) Y Z).hom ≫ (a.atTensor W X ⊗ₘ a.atTensor Y Z) ≫ a.atTensor (W ⊗ X) (Y ⊗ Z) =
    a.atTensor W X ▷ Y ▷ Z ≫ error A a (W ⊗ X) Y Z := by
  simp only [error, TwoCochain.leftTree, TwoCochain.rightTree, Preadditive.comp_sub,
    comp_whiskerRight, Category.assoc, associator_naturality_left_assoc, tensorHom_def]

omit [MonoidalPreadditive C] in
/-- The last two inputs are grouped at the end of the short path. -/
theorem edge₅ (W X Y Z : C) :
    ((a.atTensor W X ⊗ₘ a.atTensor Y Z) ≫ a.atTensor (W ⊗ X) (Y ⊗ Z)) ≫ A W X (Y ⊗ Z) -
      (α_ W X (Y ⊗ Z)).hom ≫ W ◁ a.rightTree X Y Z ≫ a.atTensor W (X ⊗ (Y ⊗ Z)) =
    (W ⊗ X) ◁ a.atTensor Y Z ≫ error A a W X (Y ⊗ Z) := by
  simp only [error, TwoCochain.leftTree, TwoCochain.rightTree, Preadditive.comp_sub,
    whiskerLeft_comp, Category.assoc, associator_naturality_right_assoc, tensorHom_def']

/-- The nonlinear identity relating the five edge errors. Taking the first
possibly nonzero coefficient of this equation gives the third cocycle law. -/
theorem pentagon_error (W X Y Z : C)
    (h : A W X Y ▷ Z ≫ A W (X ⊗ Y) Z ≫ W ◁ A X Y Z = A (W ⊗ X) Y Z ≫ A W X (Y ⊗ Z)) :
    (error A a W X Y ▷ Z ≫ a.atTensor (W ⊗ (X ⊗ Y)) Z) ≫ A W (X ⊗ Y) Z ≫ W ◁ A X Y Z +
    (α_ W X Y).hom ▷ Z ≫ ((W ◁ a.atTensor X Y) ▷ Z ≫ error A a W (X ⊗ Y) Z) ≫ W ◁ A X Y Z +
    (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫
      W ◁ error A a X Y Z ≫ a.atTensor W (X ⊗ (Y ⊗ Z)) =
    (a.atTensor W X ▷ Y ▷ Z ≫ error A a (W ⊗ X) Y Z) ≫ A W X (Y ⊗ Z) +
    (α_ (W ⊗ X) Y Z).hom ≫ (W ⊗ X) ◁ a.atTensor Y Z ≫ error A a W X (Y ⊗ Z) := by
  rw [← edge₁, ← edge₂, ← edge₃, ← edge₄, ← edge₅]
  exact telescope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h (pentagon W X Y Z)

end AssociatorDefect
end CatLib.DavydovYetter
