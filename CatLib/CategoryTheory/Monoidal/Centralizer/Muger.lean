/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Monoidal.Centralizer.Tensor
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice

/-! # Transparent objects and triviality of the Müger center

Use the object property whose full subcategory is `MugerCenter C`. Triviality
can be stated even when the category has no chosen finite biproducts.
-/

@[expose] public section
namespace CatLib
open CategoryTheory CategoryTheory.Limits MonoidalCategory
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- An object of the Müger center centralizes every object. -/
abbrev mugerCenter (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] :
    ObjectProperty C := braidedCentralizer ⊤

theorem mugerCenter_iff {X : C} : mugerCenter C X ↔ ∀ Y : C, Centralizes X Y :=
  ⟨fun h Y => h Y trivial, fun h Y _ => h Y⟩

theorem mugerCenter_unit (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] :
    mugerCenter C (𝟙_ C) :=
  fun Y _ => Centralizes.unit_left Y

variable (C) in
/-- A braided monoidal category with zero morphisms has trivial Müger centre when each
transparent object is a direct sum of finitely many copies of the unit object: some
bicone on a finite constant family with value `𝟙_ C` is a biproduct and has a point
isomorphic to the object.

Convention: the number of copies may be zero, so a transparent zero object is allowed.

See more: muger-structure-modular-categories p.6 -/
def HasTrivialMugerCenter [HasZeroMorphisms C] : Prop :=
  ∀ X : C, mugerCenter C X →
    ∃ (n : ℕ) (b : Bicone (fun _ : Fin n => 𝟙_ C)), Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)

end CatLib
