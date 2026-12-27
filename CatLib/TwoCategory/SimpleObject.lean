/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 09:02:29 +08:00
-/
module

public import CatLib.TwoCategory.Sums
public import Mathlib.CategoryTheory.Simple

/-! # Simple objects and finite simple decompositions

These conditions require zero 2-cells. Additivity and abelianness enter
theorems about constructing decompositions and recognizing simplicity.
-/

@[expose] public section
namespace CatLib.TwoCategory
open CategoryTheory
variable {B : Type*} [Bicategory B]

/-- Simplicity of an object means simplicity of its identity 1-cell. -/
abbrev SimpleObject [∀ X Y : B, Limits.HasZeroMorphisms (X ⟶ Y)] (X : B) : Prop :=
  Simple (𝟙 X)

/-- Each object is a finite direct sum of objects with simple identity 1-cell. -/
def HasSimpleDecompositions (B : Type*) [Bicategory B] [∀ X Y : B, Limits.HasZeroMorphisms (X ⟶ Y)] : Prop :=
  ∀ Y : B, ∃ (n : ℕ) (D : Fin n → B), (∀ i, SimpleObject (D i)) ∧ Nonempty (DirectSum D Y)

/-- A finite family meeting every equivalence class of simple objects. -/
def FiniteSimpleObjects (B : Type*) [Bicategory B] [∀ X Y : B, Limits.HasZeroMorphisms (X ⟶ Y)] : Prop :=
  ∃ (n : ℕ) (D : Fin n → B), (∀ i, SimpleObject (D i)) ∧
    ∀ Y : B, SimpleObject Y → ∃ i, Nonempty (Bicategory.Equivalence (D i) Y)

end CatLib.TwoCategory
