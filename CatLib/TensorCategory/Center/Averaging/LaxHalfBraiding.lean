/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.HalfBraiding
/-
Half-braidings without invertibility, and their invertibility in the presence of left duals.
-/
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

@[expose] public section
/-!
# Lax half-braidings

A half-braiding on an object `X` of a monoidal category (Mathlib's `HalfBraiding`) is a family
of isomorphisms `X ⊗ U ≅ U ⊗ X`, natural and multiplicative in `U`.

* `HalfBraiding.β_unit_hom`: the component of a half-braiding at the unit object is the unit
  constraint `X ⊗ 𝟙 ≅ 𝟙 ⊗ X`.
* `LaxHalfBraiding X`: the same data with morphisms in place of isomorphisms, and triviality at
  the unit as an axiom.
* `LaxHalfBraiding.toHalfBraiding`: if every object has a left dual, every component of a lax
  half-braiding is invertible, the inverse of the component at `U` being built from the
  component at the left dual of `U`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A lax half-braiding on `X`: morphisms `X ⊗ U ⟶ U ⊗ X`, natural in `U`, multiplicative in
`U`, and trivial at the unit object; no invertibility is required. -/
structure LaxHalfBraiding (X : C) where
  /-- The family of morphisms `X ⊗ U ⟶ U ⊗ X`. -/
  β : ∀ U, X ⊗ U ⟶ U ⊗ X
  /-- The component at a tensor product is the composite of the components at the factors. -/
  monoidal : ∀ U U', β (U ⊗ U') =
      (α_ _ _ _).inv ≫ β U ▷ U' ≫ (α_ _ _ _).hom ≫ U ◁ β U' ≫ (α_ _ _ _).inv
  /-- The family is natural. -/
  naturality : ∀ {U U'} (f : U ⟶ U'), X ◁ f ≫ β U' = β U ≫ f ▷ X
  /-- The component at the unit object is the unit constraint. -/
  unit : β (𝟙_ C) = (ρ_ X).hom ≫ (λ_ X).inv

namespace LaxHalfBraiding

variable {X : C} (b : LaxHalfBraiding X)

/-- The candidate inverse of the component at `U` of a lax half-braiding, built from the
component at a left dual of `U`. -/
def inv (U : C) [HasLeftDual U] : U ⊗ X ⟶ X ⊗ U :=
  𝟙 _ ⊗≫ (U ⊗ X) ◁ η_ (ᘁU : C) U ⊗≫ U ◁ b.β (ᘁU : C) ▷ U ⊗≫ ε_ (ᘁU : C) U ▷ (X ⊗ U) ⊗≫ 𝟙 _

/-- Multiplicativity of a lax half-braiding, up to reassociation. -/
theorem monoidal' (U U' : C) :
    b.β U ▷ U' ⊗≫ U ◁ b.β U' = 𝟙 _ ⊗≫ b.β (U ⊗ U') ⊗≫ 𝟙 _ := by
  rw [b.monoidal]
  monoidal

/-- The candidate inverse is a right inverse. -/
theorem hom_inv_id (U : C) [HasLeftDual U] : b.β U ≫ b.inv U = 𝟙 _ := by
  dsimp only [inv]
  calc
    _ = 𝟙 _ ⊗≫ (b.β U ▷ 𝟙_ C ≫ (U ⊗ X) ◁ η_ (ᘁU : C) U) ⊗≫ U ◁ b.β (ᘁU : C) ▷ U ⊗≫
          ε_ (ᘁU : C) U ▷ (X ⊗ U) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ U) ◁ η_ (ᘁU : C) U ⊗≫ (b.β U ▷ (ᘁU : C) ⊗≫ U ◁ b.β (ᘁU : C)) ▷ U ⊗≫
          ε_ (ᘁU : C) U ▷ (X ⊗ U) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ U) ◁ η_ (ᘁU : C) U ⊗≫ (b.β (U ⊗ (ᘁU : C)) ≫ ε_ (ᘁU : C) U ▷ X) ▷ U ⊗≫ 𝟙 _ := by
      rw [b.monoidal']; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (U ◁ η_ (ᘁU : C) U ⊗≫ ε_ (ᘁU : C) U ▷ U) ⊗≫ 𝟙 _ := by
      rw [← b.naturality, b.unit]; monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- The candidate inverse is a left inverse. -/
theorem inv_hom_id (U : C) [HasLeftDual U] : b.inv U ≫ b.β U = 𝟙 _ := by
  dsimp only [inv]
  calc
    _ = 𝟙 _ ⊗≫ (U ⊗ X) ◁ η_ (ᘁU : C) U ⊗≫ U ◁ b.β (ᘁU : C) ▷ U ⊗≫
          (ε_ (ᘁU : C) U ▷ (X ⊗ U) ≫ 𝟙_ C ◁ b.β U) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (U ⊗ X) ◁ η_ (ᘁU : C) U ⊗≫ U ◁ (b.β (ᘁU : C) ▷ U ⊗≫ (ᘁU : C) ◁ b.β U) ⊗≫
          ε_ (ᘁU : C) U ▷ (U ⊗ X) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (X ◁ η_ (ᘁU : C) U ≫ b.β ((ᘁU : C) ⊗ U)) ⊗≫ ε_ (ᘁU : C) U ▷ (U ⊗ X) ⊗≫ 𝟙 _ := by
      rw [b.monoidal']; monoidal
    _ = 𝟙 _ ⊗≫ (U ◁ η_ (ᘁU : C) U ⊗≫ ε_ (ᘁU : C) U ▷ U) ▷ X ⊗≫ 𝟙 _ := by
      rw [b.naturality, b.unit]; monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- In a category with left duals, a lax half-braiding is a half-braiding. -/
def toHalfBraiding [LeftRigidCategory C] : HalfBraiding X where
  β U := ⟨b.β U, b.inv U, b.hom_inv_id U, b.inv_hom_id U⟩
  monoidal U U' := b.monoidal U U'
  naturality f := b.naturality f

end LaxHalfBraiding

end CategoryTheory
