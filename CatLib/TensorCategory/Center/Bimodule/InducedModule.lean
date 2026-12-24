/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:26:00 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Generators
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Inducing a bimodule from the monoidal center

On `Z ⊗ A`, the right action is free. Moving the algebra through `Z`
with the inverse half-braiding gives the commuting left action.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleCenter
open CategoryTheory Category MonoidalCategory Limits
open Frobenius.Hochschild
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]

open MonObj
variable (A) (Z : Center C)

/-- The left action written using the right action. -/
def inducedLeft : A ⊗ (Z.1 ⊗ A) ⟶ Z.1 ⊗ A :=
  (α_ A Z.1 A).inv ≫ (Z.2.β A).inv ▷ A ≫ right A Z.1

/-- The same left action is free in the opposite coordinates. -/
@[reassoc] theorem inducedLeft_cross :
    inducedLeft A Z ≫ (Z.2.β A).hom =
      A ◁ (Z.2.β A).hom ≫ freeLeft A Z.1 := by
  rw [inducedLeft, right, assoc, assoc, assoc, Z.2.naturality, Z.2.monoidal_assoc,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
    id_comp, Iso.inv_hom_id_assoc]
  rfl

theorem inducedLeft_one : η[A] ▷ (Z.1 ⊗ A) ≫ inducedLeft A Z = (λ_ _).hom := by
  apply (cancel_mono (Z.2.β A).hom).mp
  rw [assoc, inducedLeft_cross, ← whisker_exchange_assoc, freeLeft_one, leftUnitor_naturality]

theorem inducedLeft_assoc :
    μ[A] ▷ (Z.1 ⊗ A) ≫ inducedLeft A Z =
      (α_ _ _ _).hom ≫ A ◁ inducedLeft A Z ≫ inducedLeft A Z := by
  apply (cancel_mono (Z.2.β A).hom).mp
  simp only [assoc, inducedLeft_cross, ← whiskerLeft_comp_assoc]
  rw [← whisker_exchange_assoc, freeLeft_assoc, whiskerLeft_comp, assoc,
    associator_naturality_right_assoc]

theorem inducedLeft_right :
    inducedLeft A Z ▷ A ≫ right A Z.1 =
      (α_ _ _ _).hom ≫ A ◁ right A Z.1 ≫ inducedLeft A Z := by
  rw [inducedLeft, comp_whiskerRight, comp_whiskerRight, assoc, assoc, ← right_assoc,
    ← reassoc_of% right_map]
  unfold right
  monoidal

theorem right_one (X : C) : (X ⊗ A) ◁ η[A] ≫ right A X = (ρ_ _).hom := by
  unfold right
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (A ◁ η[A] ≫ μ[A]) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [MonObj.mul_one]; monoidal

/-- Tensor a central object on the right with the algebra. -/
def inducedModule : Modules A where
  X := Z.1 ⊗ A
  actLeft := inducedLeft A Z
  one_actLeft := inducedLeft_one A Z
  left_assoc := inducedLeft_assoc A Z
  actRight := right A Z.1
  actRight_one := right_one A Z.1
  right_assoc := by
    change (Z.1 ⊗ A) ◁ μ[A] ≫ right A Z.1 =
      (α_ (Z.1 ⊗ A) A A).inv ≫ right A Z.1 ▷ A ≫ right A Z.1
    rw [← right_assoc A Z.1]
    unfold right
    rw [assoc, Iso.inv_hom_id_assoc]
  middle_assoc := inducedLeft_right A Z

/-- Generate the induced bimodule by the central object. -/
abbrev generator : Z.1 ⟶ (inducedModule A Z).X := insert A Z.1

@[reassoc] theorem generator_right :
    rightLift (inducedModule A Z) (generator A Z) = 𝟙 (Z.1 ⊗ A) :=
  insert_right A Z.1

@[reassoc] theorem generator_left :
    leftLift A (inducedModule A Z) (generator A Z) = (Z.2.β A).inv := by
  change A ◁ Frobenius.Hochschild.insert A Z.1 ≫ inducedLeft A Z = _
  rw [inducedLeft]
  calc
    _ = (Z.2.β A).inv ≫ Frobenius.Hochschild.insert A (Z.1 ⊗ A) ≫ right A Z.1 := by
      rw [← reassoc_of% insert_natural]
      unfold Frobenius.Hochschild.insert
      monoidal
    _ = _ := by rw [Frobenius.Hochschild.insert, assoc, right_one, Iso.inv_hom_id, comp_id]

end CatLib.BimoduleCenter
