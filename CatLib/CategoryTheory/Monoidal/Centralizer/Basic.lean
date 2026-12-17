/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 23:59:22 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Simple

/-! # Centralizers in braided categories -/

@[expose] public section
open CategoryTheory MonoidalCategory

namespace CatLib
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- The double braiding on `X ⊗ Y` first moves `X` past `Y` and then back. -/
def doubleBraiding (X Y : C) : X ⊗ Y ≅ X ⊗ Y := β_ X Y ≪≫ β_ Y X

/-- Objects `X` and `Y` centralize each other when their double braiding is the identity. -/
def Centralizes (X Y : C) : Prop := (doubleBraiding X Y).hom = 𝟙 (X ⊗ Y)

/-- Centralization is symmetric in the objects `X` and `Y`. -/
theorem Centralizes.symm {X Y : C} (h : Centralizes X Y) : Centralizes Y X := by
  change (β_ Y X).hom ≫ (β_ X Y).hom = 𝟙 _
  change (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ at h
  apply (cancel_epi (β_ X Y).hom).mp
  simp [← Category.assoc, h]

/-- The centralizer of the full subcategory on `D` consists of the objects `X`
whose double braiding with each `Y` in `D` is trivial. -/
def braidedCentralizer (D : ObjectProperty C) : ObjectProperty C :=
  fun X ↦ ∀ Y, D Y → Centralizes X Y

/-- Two full subcategories `A` and `B` centralize each other exactly when either
lies in the centralizer of the other. -/
theorem le_braidedCentralizer_iff (A B : ObjectProperty C) :
    A ≤ braidedCentralizer B ↔ B ≤ braidedCentralizer A :=
  ⟨fun h Y hY X hX ↦ (h X hX Y hY).symm, fun h X hX Y hY ↦ (h Y hY X hX).symm⟩

/-- In a symmetric category the double braiding of every pair of objects is trivial. -/
theorem centralizes_of_symmetric {D : Type*} [Category* D] [MonoidalCategory D]
    [SymmetricCategory D] (X Y : D) : Centralizes X Y :=
  SymmetricCategory.symmetry X Y

variable (k : Type*) [Field k] [Preadditive C] [Linear k C]

/-- For two simple objects, projective centralization asks that their double
braiding act as a nonzero scalar. This formula also makes sense for any `X,Y`. -/
def HasScalarDoubleBraiding (X Y : C) : Prop :=
  ∃ t : kˣ, (doubleBraiding X Y).hom = (t : k) • 𝟙 (X ⊗ Y)

/-- In a fusion category, `X` and `Y` projectively centralize one another if
every pair of their simple constituents has scalar double braiding. A simple
constituent is detected by a monomorphism into the given semisimple object. -/
def ProjectivelyCentralizes (X Y : C) : Prop :=
  ∀ (S T : C) [Simple S] [Simple T] (i : S ⟶ X) (j : T ⟶ Y),
    Mono i → Mono j → HasScalarDoubleBraiding k S T

/-- The projective centralizer of the full subcategory on `D` consists of objects
projectively centralizing each of its members, constituent by constituent. -/
def projectiveCentralizer (D : ObjectProperty C) : ObjectProperty C :=
  fun X ↦ ∀ Y, D Y → ProjectivelyCentralizes k X Y

end CatLib
