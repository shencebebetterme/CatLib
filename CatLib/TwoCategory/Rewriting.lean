/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:13:57 +08:00
-/
module

public import CatLib.TwoCategory.Linear
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-! # Rewriting linear pasting diagrams

The two ways of composing two horizontal neighbours agree. Vertical
composition of rows distributes across the columns. The usual mate
bijection is linear in the input 2-cell.
-/

@[expose] public section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
variable {B : Type*} [Bicategory B] {X Y Z W : B}
    {f g h : X ⟶ Y} {p q r : Y ⟶ Z}

/-- Horizontal composition of parallel 2-cells, first moving the left factor. -/
def horizontal (u : f ⟶ g) (v : p ⟶ q) : f ≫ p ⟶ g ≫ q :=
  u ▷ p ≫ g ◁ v

/-- The alternative order is related by the exchange law. -/
@[reassoc] theorem horizontal_flip (u : f ⟶ g) (v : p ⟶ q) :
    horizontal u v = f ◁ v ≫ u ▷ q :=
  (whisker_exchange u v).symm

@[simp] theorem horizontal_id (u : f ⟶ g) (p : Y ⟶ Z) :
    horizontal u (𝟙 p) = u ▷ p := by simp [horizontal]

@[simp] theorem id_horizontal (f : X ⟶ Y) (v : p ⟶ q) :
    horizontal (𝟙 f) v = f ◁ v := by simp [horizontal]

/-- Interchange normalizes two consecutive rows into a single horizontal composite. -/
@[reassoc] theorem horizontal_comp (u : f ⟶ g) (u' : g ⟶ h) (v : p ⟶ q) (v' : q ⟶ r) :
    horizontal u v ≫ horizontal u' v' = horizontal (u ≫ u') (v ≫ v') := by
  simp only [horizontal, Category.assoc, whisker_exchange_assoc, comp_whiskerRight,
    whiskerLeft_comp]

variable (k : Type*) [Field k] [∀ X Y : B, Preadditive (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyLinear k B]

/-- Horizontal composition as a bilinear map of spaces of 2-cells. -/
def horizontalLinear (f g : X ⟶ Y) (p q : Y ⟶ Z) :
    (f ⟶ g) →ₗ[k] (p ⟶ q) →ₗ[k] (f ≫ p ⟶ g ≫ q) where
  toFun u := {
    toFun := horizontal u
    map_add' v w := by rw [horizontal, LocallyAdditive.whiskerLeft_add, Preadditive.comp_add]; rfl
    map_smul' a v := by
      simp only [horizontal, LocallyLinear.whiskerLeft_smul, Linear.comp_smul, RingHom.id_apply] }
  map_add' u v := by
    ext w
    exact (show horizontal (u + v) w = horizontal u w + horizontal v w by
      rw [horizontal, LocallyAdditive.add_whiskerRight, Preadditive.add_comp]; rfl)
  map_smul' a u := by
    ext v
    exact (show horizontal (a • u) v = a • horizontal u v by
      rw [horizontal, LocallyLinear.smul_whiskerRight, Linear.smul_comp]; rfl)

variable {l₁ : X ⟶ Y} {r₁ : Y ⟶ X} {l₂ : Z ⟶ W} {r₂ : W ⟶ Z}

/-- Taking mates across a square is a linear equivalence. The underlying
bijection is Mathlib's `mateEquiv`, so both pasting rules apply directly. -/
def mateLinearEquiv (a : Bicategory.Adjunction l₁ r₁) (b : Bicategory.Adjunction l₂ r₂)
    (s : X ⟶ Z) (t : Y ⟶ W) :
    (s ≫ l₂ ⟶ l₁ ≫ t) ≃ₗ[k] (r₁ ≫ s ⟶ t ≫ r₂) where
  toEquiv := mateEquiv a b
  map_add' u v := by
    change mateEquiv a b (u + v) = mateEquiv a b u + mateEquiv a b v
    simp only [mateEquiv_apply', bicategoricalComp, LocallyAdditive.whiskerLeft_add,
      LocallyAdditive.add_whiskerRight, Preadditive.comp_add, Preadditive.add_comp]
  map_smul' r u := by
    change mateEquiv a b (r • u) = r • mateEquiv a b u
    simp only [mateEquiv_apply', bicategoricalComp, LocallyLinear.whiskerLeft_smul,
      LocallyLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp]

end CatLib.TwoCategory
