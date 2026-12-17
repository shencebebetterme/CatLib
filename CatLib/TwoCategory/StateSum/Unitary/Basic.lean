/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:54:12 +08:00
-/
module

public import CatLib.TwoCategory.Rewriting
public import CatLib.TensorCategory.Unitary.Basic
public import CatLib.CategoryTheory.Dagger.Norm

/-! # Dagger bicategories and reflection of string diagrams

A dagger on each hom category is compatible with a bicategory when
whiskering preserves the dagger and the coherence maps are unitary.
This is the locally dagger part of the conventions in Chen, Hernández
Palomares, Jones and Penneys, *Q-system completion for C* 2-categories*
(https://arxiv.org/abs/2105.12010). We keep the local C*-category
hypotheses separate from the reflection laws.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory
open scoped Bicategory

variable (B : Type*) [Bicategory B]

/-- Unitary structural isomorphisms and reflection of both whiskerings
for the given local dagger categories. -/
class DaggerBicategory [∀ X Y : B, DaggerCategory (X ⟶ Y)] : Prop where
  left {X Y Z : B} (f : X ⟶ Y) {p q : Y ⟶ Z} (v : p ⟶ q) :
    dagger (f ◁ v) = f ◁ dagger v
  right {X Y Z : B} {f g : X ⟶ Y} (u : f ⟶ g) (p : Y ⟶ Z) :
    dagger (u ▷ p) = dagger u ▷ p
  assoc {W X Y Z : B} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    IsUnitaryIso (α_ f g h)
  unitLeft {X Y : B} (f : X ⟶ Y) : IsUnitaryIso (λ_ f)
  unitRight {X Y : B} (f : X ⟶ Y) : IsUnitaryIso (ρ_ f)

/-- A bicategory enriched locally in CatLib's C*-categories. Composition
is complex bilinear, respects the dagger and has unitary constraints. -/
class CStarBicategory [∀ X Y : B, Preadditive (X ⟶ Y)] [∀ X Y : B, Linear ℂ (X ⟶ Y)]
    [∀ X Y : B, CStarCategory (X ⟶ Y)] : Prop extends LocallyLinear ℂ B, DaggerBicategory B

attribute [simp] DaggerBicategory.left DaggerBicategory.right

namespace DaggerBicategory
variable {B} [∀ X Y : B, DaggerCategory (X ⟶ Y)] [DaggerBicategory B]
  {W X Y Z : B} {f g : X ⟶ Y} {p q : Y ⟶ Z}

@[simp] theorem assoc_hom (l : W ⟶ X) (f : X ⟶ Y) (p : Y ⟶ Z) :
    dagger (α_ l f p).hom = (α_ l f p).inv := assoc l f p

@[simp] theorem assoc_inv (l : W ⟶ X) (f : X ⟶ Y) (p : Y ⟶ Z) :
    dagger (α_ l f p).inv = (α_ l f p).hom := (assoc l f p).symm

@[simp] theorem left_hom (f : X ⟶ Y) : dagger (λ_ f).hom = (λ_ f).inv := unitLeft f
@[simp] theorem left_inv (f : X ⟶ Y) : dagger (λ_ f).inv = (λ_ f).hom := (unitLeft f).symm
@[simp] theorem right_hom (f : X ⟶ Y) : dagger (ρ_ f).hom = (ρ_ f).inv := unitRight f
@[simp] theorem right_inv (f : X ⟶ Y) : dagger (ρ_ f).inv = (ρ_ f).hom := (unitRight f).symm

/-- Reflection reverses the order of a vertical composite. The exchange law
restores the order of the horizontal neighbours. -/
@[simp] theorem horizontal_dagger (u : f ⟶ g) (v : p ⟶ q) :
    dagger (horizontal u v) = horizontal (dagger u) (dagger v) := by
  rw [horizontal,DaggerCategory.dagger_comp,left,right,horizontal_flip]

/-- Horizontal composition on loops gives a unitary monoidal category. -/
instance endUnitary (X : B) : UnitaryMonoidalCategory (X ⟶ X) where
  tensor_dagger u v := horizontal_dagger u v
  associator_unitary := assoc
  leftUnitor_unitary := unitLeft
  rightUnitor_unitary := unitRight

open Bicategory

variable {r : Y ⟶ X}

/-- Turning the cup and cap upside down turns the left zigzag into the right one. -/
@[simp] theorem reflect_left (η : 𝟙 X ⟶ f ≫ r) (ε : r ≫ f ⟶ 𝟙 Y) :
    dagger (leftZigzag η ε) = rightZigzag (dagger ε) (dagger η) := by
  simp [leftZigzag,rightZigzag,bicategoricalComp]

@[simp] theorem reflect_right (η : 𝟙 X ⟶ f ≫ r) (ε : r ≫ f ⟶ 𝟙 Y) :
    dagger (rightZigzag η ε) = leftZigzag (dagger ε) (dagger η) := by
  simp [leftZigzag,rightZigzag,bicategoricalComp]

/-- Every adjunction gives an adjunction in the opposite direction
with the adjoint of the counit as its unit. -/
def reverse (a : f ⊣ r) : r ⊣ f where
  unit := dagger a.counit
  counit := dagger a.unit
  left_triangle := by
    simpa only [reflect_right,DaggerCategory.dagger_comp,left_inv,right_hom] using congrArg dagger a.right_triangle
  right_triangle := by
    simpa only [reflect_left,DaggerCategory.dagger_comp,right_inv,left_hom] using congrArg dagger a.left_triangle

@[simp] theorem reverse_reverse (a : f ⊣ r) : reverse (reverse a) = a := by
  ext <;> simp [reverse]

/-- On each pair of 1-cells, swapping the two adjoint roles is an equivalence. -/
def adjunctionEquiv (f : X ⟶ Y) (r : Y ⟶ X) : (f ⊣ r) ≃ (r ⊣ f) :=
  ⟨reverse,reverse,reverse_reverse,reverse_reverse⟩

/-- A reflected adjunction recovers the missing side of rigidity. -/
theorem adjoints_iff (f : X ⟶ Y) : IsLeftAdjoint f ↔ IsRightAdjoint f := by
  constructor
  · intro h
    exact IsRightAdjoint.mk (reverse (Bicategory.Adjunction.ofIsLeftAdjoint f))
  · intro h
    exact IsLeftAdjoint.mk (reverse (Bicategory.Adjunction.ofIsRightAdjoint f))

end DaggerBicategory
end CatLib.TwoCategory
