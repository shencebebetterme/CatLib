/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:54:17 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.Symmetric
public import CatLib.CategoryTheory.Monoidal.KaroubiRigidity
public import CatLib.CategoryTheory.Linear.MatrixTensor
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.CategoryTheory.Idempotents.Biproducts

/-! # Rigidity of oriented tensor words and their completion -/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false
universe v
variable {k : Type v} [CommRing k] (t : k) (σ : Option k)

/-- Reverse the order of the strands and their orientations. -/
@[instance_reducible] def wordRightDual (a : Boundary) :
    HasRightDual (⟨a⟩ : Word t σ) :=
  match a with
  | .up =>
    { rightDual := negative t σ
      exact := inferInstanceAs (ExactPairing (positive t σ) (negative t σ)) }
  | .down => { rightDual := positive t σ, exact := exactPairing_swap (positive t σ) (negative t σ) }
  | .empty => inferInstanceAs (HasRightDual (𝟙_ (Word t σ)))
  | .tensor a b =>
    letI := wordRightDual a
    letI := wordRightDual b
    hasRightDualTensor (X := (⟨a⟩ : Word t σ)) (Y := (⟨b⟩ : Word t σ))

instance : RigidCategory (Word t σ) := by
  letI : RightRigidCategory (Word t σ) := { rightDual := fun w => wordRightDual t σ w.boundary }
  exact rigidCategoryOfRightRigidCategory

end CatLib.OrientedBrauer
