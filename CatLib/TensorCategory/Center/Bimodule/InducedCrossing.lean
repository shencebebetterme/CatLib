/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:27:08 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.InducedModule
public import CatLib.TensorCategory.Center.Bimodule.FreeProduct
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The crossing of an induced bimodule

Freeness on either side identifies both balanced tensor products
with ordinary tensors. In these coordinates the crossing is just
the given half-braiding at the underlying object.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleCenter
open CategoryTheory Category MonoidalCategory Limits
open Frobenius.Hochschild
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
  [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

variable (A) (Z : Center C)
local notation "P" => inducedModule A Z
local notation "i" => generator A Z
variable (M N : Modules A)

instance generator_right_iso : IsIso (rightLift (P) (i)) := by
  rw [generator_right]
  infer_instance

instance generator_left_iso : IsIso (leftLift A (P) (i)) := by
  rw [generator_left]
  infer_instance

@[reassoc] theorem front_left :
    A ◁ front (P) (i) N ≫ ((P) ⊗ N).actLeft =
      (α_ A Z.1 N.X).inv ≫ (Z.2.β A).inv ▷ N.X ≫ (α_ Z.1 A N.X).hom ≫
        Z.1 ◁ N.actLeft ≫ front (P) (i) N := by
  rw [← rightLift_q, generator_right, id_whiskerRight, id_comp, ← generator_left,
    leftLift, comp_whiskerRight, front, whiskerLeft_comp, assoc, left,
    associator_inv_naturality_middle_assoc, assoc]

@[reassoc] theorem back_right :
    back (P) (i) N ▷ A ≫ (N ⊗ (P)).actRight =
      (α_ N.X Z.1 A).hom ≫ N.X ◁ (Z.2.β A).hom ≫ (α_ N.X A Z.1).inv ≫
        N.actRight ▷ Z.1 ≫ back (P) (i) N := by
  rw [← leftLift_q, generator_left, ← whiskerLeft_comp_assoc, Iso.hom_inv_id,
    whiskerLeft_id, id_comp]
  have e : N.X ◁ rightLift (P) (i) ≫ q N (P) = q N (P) := by
    rw [generator_right, whiskerLeft_id, id_comp]
  conv_rhs => rw [← e]
  rw [back, comp_whiskerRight, assoc, rightAct, associator_naturality_middle_assoc,
    rightLift, whiskerLeft_comp, assoc]

/-- The crossing before checking the bimodule equations. -/
def crossingIso : ((P) ⊗ N).X ≅ (N ⊗ (P)).X :=
  (asIso (front (P) (i) N)).symm ≪≫ Z.2.β N.X ≪≫ asIso (back (P) (i) N)

@[reassoc] theorem front_crossing :
    front (P) (i) N ≫ (crossingIso A Z N).hom =
      (Z.2.β N.X).hom ≫ back (P) (i) N := by
  simp [crossingIso]

theorem crossing_left :
    ((P) ⊗ N).actLeft ≫ (crossingIso A Z N).hom =
      A ◁ (crossingIso A Z N).hom ≫ (N ⊗ (P)).actLeft := by
  apply (cancel_epi (A ◁ front (P) (i) N)).mp
  rw [front_left_assoc, front_crossing, Z.2.naturality_assoc, Z.2.monoidal_assoc,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
    id_comp, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, front_crossing,
    whiskerLeft_comp, assoc, back_left]

theorem crossing_right :
    ((P) ⊗ N).actRight ≫ (crossingIso A Z N).hom =
      (crossingIso A Z N).hom ▷ A ≫ (N ⊗ (P)).actRight := by
  apply (cancel_epi (front (P) (i) N ▷ A)).mp
  rw [front_right_assoc, front_crossing, Z.2.naturality_assoc, Z.2.monoidal_assoc,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, front_crossing,
    comp_whiskerRight, assoc, back_right]

def crossing : (P) ⊗ N ≅ N ⊗ (P) :=
  Bimod.isoOfIso (crossingIso A Z N) (crossing_left A Z N) (crossing_right A Z N)

@[reassoc] theorem on_generator :
    front (P) (i) N ≫ (crossing A Z N).hom.hom =
      (Z.2.β N.X).hom ≫ back (P) (i) N := front_crossing A Z N

end CatLib.BimoduleCenter
