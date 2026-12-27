/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Pseudofunctors on homotopy categories of bicategories.
-/
public import CatLib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import CatLib.TwoCategory.HomotopyOneCategory

@[expose] public section
/-! # Pseudofunctors on homotopy categories of bicategories -/

universe w v u

open CategoryTheory Bicategory

namespace StatementNotions.HomotopyOneCategory

variable {B : Type*} [Bicategory B] {B' : Type*} [Bicategory B'] (F : B ⥤ᵖ B')

/-- A pseudofunctor acts on classes of 1-morphisms. -/
def map : HomotopyOneCategory B ⥤ HomotopyOneCategory B' where
  obj a := ⟨F.obj a.as⟩
  map := Quotient.map F.map fun _ _ ⟨e⟩ => ⟨F.map₂Iso e⟩
  map_id a := Quotient.sound ⟨F.mapId a.as⟩
  map_comp := Quotient.ind fun f => Quotient.ind fun g => Quotient.sound ⟨F.mapComp f g⟩

/-- An equivalence becomes an isomorphism. -/
def isoOfEquivalence {a b : B} (e : a ≌ b) : (⟨a⟩ : HomotopyOneCategory B) ≅ ⟨b⟩ where
  hom := homMk e.hom
  inv := homMk e.inv
  hom_inv_id := Quotient.sound ⟨e.unit.symm⟩
  inv_hom_id := Quotient.sound ⟨e.counit⟩

end StatementNotions.HomotopyOneCategory
