/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:54:37 +08:00
-/
module
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Monoidal.Linear

/-! # Linear bicategories

Use the given preadditive and linear structures on the hom categories.
Whiskering is additive and linear in the moving 2-cell. On each endomorphism
category this induces Mathlib's monoidal versions of these laws.
-/

@[expose] public section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory

variable (B : Type*) [Bicategory B] [∀ X Y : B, Preadditive (X ⟶ Y)]

/-- Both functors of horizontal composition preserve sums of parallel 2-cells. -/
class LocallyAdditive : Prop where
  whiskerLeft_add {X Y Z : B} (f : X ⟶ Y) {g h : Y ⟶ Z} (u v : g ⟶ h) :
    f ◁ (u + v) = f ◁ u + f ◁ v
  add_whiskerRight {X Y Z : B} {g h : X ⟶ Y} (u v : g ⟶ h) (f : Y ⟶ Z) :
    (u + v) ▷ f = u ▷ f + v ▷ f

/-- A locally linear bicategory has bilinear composition on hom categories.
The scalar action `r • u` is the given one on each space of 2-cells. -/
class LocallyLinear (k : Type*) [Semiring k] (B : Type*) [Bicategory B]
    [∀ X Y : B, Preadditive (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)] : Prop
    extends LocallyAdditive B where
  whiskerLeft_smul {X Y Z : B} (f : X ⟶ Y) {g h : Y ⟶ Z} (r : k) (u : g ⟶ h) :
    f ◁ (r • u) = r • (f ◁ u)
  smul_whiskerRight {X Y Z : B} {g h : X ⟶ Y} (r : k) (u : g ⟶ h) (f : Y ⟶ Z) :
    (r • u) ▷ f = r • (u ▷ f)

variable {B} {X Y Z : B}

section Additive
variable [LocallyAdditive B]

instance precompAdditive (Z : B) (f : X ⟶ Y) : (precomp Z f).Additive where
  map_add {_g _h u v} := LocallyAdditive.whiskerLeft_add f u v

instance postcompAdditive (X : B) (f : Y ⟶ Z) : (postcomp X f).Additive where
  map_add {_g _h u v} := LocallyAdditive.add_whiskerRight u v f

/-- Left whiskering is the action of a precomposition functor on a finite sum. -/
theorem LocallyAdditive.whiskerLeft_sum {I : Type*} (f : X ⟶ Y) {g h : Y ⟶ Z}
    (s : Finset I) (η : I → (g ⟶ h)) : f ◁ (∑ i ∈ s, η i) = ∑ i ∈ s, f ◁ η i :=
  (precomp Z f).map_sum η s

/-- Right whiskering is the action of a postcomposition functor on a finite sum. -/
theorem LocallyAdditive.sum_whiskerRight {I : Type*} {f g : X ⟶ Y} (s : Finset I)
    (η : I → (f ⟶ g)) (h : Y ⟶ Z) : (∑ i ∈ s, η i) ▷ h = ∑ i ∈ s, η i ▷ h :=
  (postcomp X h).map_sum η s

/-- Both horizontal composition functors preserve zero 2-cells. -/
theorem LocallyAdditive.whiskerLeft_zero (f : X ⟶ Y) {g h : Y ⟶ Z} :
    f ◁ (0 : g ⟶ h) = 0 :=
  (precomp Z f).map_zero g h

theorem LocallyAdditive.zero_whiskerRight {f g : X ⟶ Y} (h : Y ⟶ Z) :
    (0 : f ⟶ g) ▷ h = 0 :=
  (postcomp X h).map_zero f g

/-- Horizontal composition by a fixed 1-cell preserves zero objects. -/
theorem LocallyAdditive.isZero_whiskerLeft (f : X ⟶ Y) {g : Y ⟶ Z} (hg : Limits.IsZero g) :
    Limits.IsZero (f ≫ g) :=
  (precomp Z f).map_isZero hg

theorem LocallyAdditive.isZero_whiskerRight {f : X ⟶ Y} (g : Y ⟶ Z) (hf : Limits.IsZero f) :
    Limits.IsZero (f ≫ g) :=
  (postcomp X g).map_isZero hf

/-- The monoidal product on `EndMonoidal X` is additive on morphisms in each variable. -/
instance endPreadditive (X : B) : MonoidalPreadditive (X ⟶ X) where
  whiskerLeft_zero {f g h} := (precomp X f).map_zero g h
  zero_whiskerRight {f g h} := (postcomp X f).map_zero g h
  whiskerLeft_add {f _g _h} u v := LocallyAdditive.whiskerLeft_add f u v
  add_whiskerRight {f _g _h} u v := LocallyAdditive.add_whiskerRight u v f

end Additive

variable (k : Type*) [Semiring k] [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyLinear k B]

instance precompLinear (Z : B) (f : X ⟶ Y) : (precomp Z f).Linear k where
  map_smul u r := LocallyLinear.whiskerLeft_smul f r u

instance postcompLinear (X : B) (f : Y ⟶ Z) : (postcomp X f).Linear k where
  map_smul u r := LocallyLinear.smul_whiskerRight r u f

/-- Horizontal composition restricts to a `k`-linear tensor on `EndMonoidal X`. -/
instance endLinear (X : B) : MonoidalLinear k (X ⟶ X) where
  whiskerLeft_smul f := LocallyLinear.whiskerLeft_smul f
  smul_whiskerRight r _ _ u f := LocallyLinear.smul_whiskerRight r u f

end CatLib.TwoCategory
