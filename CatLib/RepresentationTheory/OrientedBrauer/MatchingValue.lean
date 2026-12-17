/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:28:01 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.Matching
public import CatLib.RepresentationTheory.OrientedBrauer.Symmetric
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-! # The canonical cup diagram of a matching

The output is a right-associated word ending in the tensor unit.
To add a matched pair, create the pair on the left, then move the
second strand past earlier endpoints to its specified position.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false

section Operations
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

/-- Cross the two leading strands. -/
def exchange (X Y Z : C) : X ⊗ Y ⊗ Z ⟶ Y ⊗ X ⊗ Z :=
  (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom

/-- Create two leading strands, with a prescribed cup. -/
def create {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) (Z : C) : Z ⟶ X ⊗ Y ⊗ Z :=
  (λ_ Z).inv ≫ f ▷ Z ≫ (α_ X Y Z).hom

/-- Remove two leading strands using a cap. -/
def contract {X Y : C} (f : X ⊗ Y ⟶ 𝟙_ C) (Z : C) : X ⊗ Y ⊗ Z ⟶ Z :=
  (α_ X Y Z).inv ≫ f ▷ Z ≫ (λ_ Z).hom

end Operations

universe u
variable {k : Type u} [CommRing k] (t : k) (σ : Option k)

/-- A form identifies the two colors. Without a form they are dual. -/
def dualColor (σ : Option k) (x : Bool) : Bool := if σ.isSome then x else !x

omit [CommRing k] in
@[simp] theorem dualColor_dualColor (x : Bool) :
    dualColor σ (dualColor σ x) = x := by cases σ <;> simp [dualColor]

/-- In the signed case always use the positive strand as representative. -/
def strand (x : Bool) : Word t σ :=
  if x || σ.isSome then positive t σ else negative t σ

/-- The chosen pairing for either orientation of a strand. -/
@[instance_reducible] def strandPair (x : Bool) :
    ExactPairing (strand t σ x) (strand t σ (dualColor σ x)) := by
  cases σ with
  | none =>
    cases x
    · exact exactPairing_swap (positive t none) (negative t none)
    · exact inferInstanceAs (ExactPairing (positive t none) (negative t none))
  | some s =>
    cases x <;> exact exactPairingCongrRight (X := positive t (some s))
      (formIso t (σ := some s) rfl)

/-- Tensor a row in order, ending in the unit. -/
def word : List Bool → Word t σ
  | [] => 𝟙_ _
  | x :: l => strand t σ x ⊗ word l

/-- Slide the leading strand to its assigned position. -/
def Insert.push {x : Bool} : ∀ {l m}, Insert x l m →
    (strand t σ x ⊗ word t σ l ⟶ word t σ m)
  | _, _, .here _ => 𝟙 _
  | _, _, .there y p => exchange (strand t σ x) (strand t σ y) _ ≫ strand t σ y ◁ p.push

/-- Create a pair, inserting the partner into the remaining row. -/
def fork (x : Bool) {l m} (p : Insert (dualColor σ x) l m) :
    word t σ l ⟶ word t σ (x :: m) :=
  create (strandPair t σ x).coevaluation' (word t σ l) ≫ strand t σ x ◁ p.push t σ

/-- The standard morphism associated to a matching of the boundary. -/
def Matching.value : ∀ {l}, Matching (dualColor σ) l → (𝟙_ (Word t σ) ⟶ word t σ l)
  | _, .nil => 𝟙 _
  | _, .pair x p a => a.value ≫ fork t σ x p

end CatLib.OrientedBrauer
