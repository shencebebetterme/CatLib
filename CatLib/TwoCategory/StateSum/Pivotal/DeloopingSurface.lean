/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:21:03 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Coherent
public import CatLib.TwoCategory.StateSum.Pivotal.DeloopingCompatible
public import CatLib.TwoCategory.StateSum.Pivotal.Surface

/-! # Four surface closures on a braided delooping

The object of the delooping is its own dual, with identity cup and cap.
Tensoring on either side by that object is a pseudofunctor with a
nontrivial unitor. Cyclicity removes each unitor from inside the trace.
Thus the two closures at the source are the ordinary left trace, and
the two at the target are the ordinary right trace.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

namespace Planar
variable {B : Type*} [Bicategory B] {X Y : B} {f : X ⟶ Y} (P : Planar B)

/-- Inserting an identity strand before the coupon preserves the left trace. -/
theorem left_id_whiskerLeft (u : f ⟶ f) :
    (P.dual (𝟙 X ≫ f)).left (𝟙 X ◁ u) = (P.dual f).left u := by
  rw [id_whiskerLeft, P.cyclic_left, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Inserting an identity strand after the coupon preserves the left trace. -/
theorem left_whiskerRight_id (u : f ⟶ f) :
    (P.dual (f ≫ 𝟙 Y)).left (u ▷ 𝟙 Y) = (P.dual f).left u := by
  rw [whiskerRight_id, P.cyclic_left, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Inserting an identity strand before the coupon preserves the right trace. -/
theorem right_id_whiskerLeft (u : f ⟶ f) :
    (P.dual (𝟙 X ≫ f)).right (𝟙 X ◁ u) = (P.dual f).right u := by
  rw [id_whiskerLeft, P.cyclic_right, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Inserting an identity strand after the coupon preserves the right trace. -/
theorem right_whiskerRight_id (u : f ⟶ f) :
    (P.dual (f ≫ 𝟙 Y)).right (u ▷ 𝟙 Y) = (P.dual f).right u := by
  rw [whiskerRight_id, P.cyclic_right, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Planar

namespace DeloopingSurface
open Bicategory.Prod
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
local notation "S" => MonoidalSingleObj.star C

/-- The left restriction of the tensor pseudofunctor of the coherent delooping. -/
def leftTensor (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] :=
  (sectR (MonoidalSingleObj.star C) (MonoidalSingleObj C)).toPseudofunctor.comp
    (Gray.Braided.unitTensor C).tensor

/-- The right restriction of the tensor pseudofunctor of the coherent delooping. -/
def rightTensor (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] :=
  (sectL (MonoidalSingleObj C) (MonoidalSingleObj.star C)).toPseudofunctor.comp
    (Gray.Braided.unitTensor C).tensor

variable {f g : MonoidalSingleObj.star C ⟶ MonoidalSingleObj.star C}

open scoped MonoidalCategory in
theorem leftTensor_map₂ (u : f ⟶ g) : (leftTensor C).map₂ u = Bicategory.whiskerLeft (𝟙 S) u :=
  MonoidalCategory.id_tensorHom (𝟙_ C) (show (f : C) ⟶ (g : C) from u)

open scoped MonoidalCategory in
theorem rightTensor_map₂ (u : f ⟶ g) : (rightTensor C).map₂ u = Bicategory.whiskerRight u (𝟙 S) :=
  MonoidalCategory.tensorHom_id (show (f : C) ⟶ (g : C) from u) (𝟙_ C)

variable [RightRigidCategory C] (p : PivotalStructure C)

/-- Close at the source with the left tensor and the identity cup. -/
def front (u : f ⟶ f) : 𝟙 S ⟶ 𝟙 S :=
  close (deloop p) (leftTensor C) (𝟙 S) u

/-- Close at the source with the right tensor and the identity cup. -/
def back (u : f ⟶ f) : 𝟙 S ⟶ 𝟙 S :=
  close (deloop p) (rightTensor C) (𝟙 S) u

/-- Close at the target with the left tensor and the identity cap. -/
def frontCap (u : f ⟶ f) : 𝟙 S ⟶ 𝟙 S :=
  ((deloop p).dual ((leftTensor C).map f ≫ 𝟙 S)).right ((leftTensor C).map₂ u ▷ 𝟙 S)

/-- Close at the target with the right tensor and the identity cap. -/
def backCap (u : f ⟶ f) : 𝟙 S ⟶ 𝟙 S :=
  ((deloop p).dual ((rightTensor C).map f ≫ 𝟙 S)).right ((rightTensor C).map₂ u ▷ 𝟙 S)

theorem front_eq (u : f ⟶ f) : front p u = ((deloop p).dual f).left u := by
  unfold front close
  erw [(deloop p).left_id_whiskerLeft, leftTensor_map₂]
  exact (deloop p).left_id_whiskerLeft u

theorem back_eq (u : f ⟶ f) : back p u = ((deloop p).dual f).left u := by
  unfold back close
  erw [(deloop p).left_id_whiskerLeft, rightTensor_map₂]
  exact (deloop p).left_whiskerRight_id u

theorem frontCap_eq (u : f ⟶ f) : frontCap p u = ((deloop p).dual f).right u := by
  unfold frontCap
  erw [(deloop p).right_whiskerRight_id, leftTensor_map₂]
  exact (deloop p).right_id_whiskerLeft u

theorem backCap_eq (u : f ⟶ f) : backCap p u = ((deloop p).dual f).right u := by
  unfold backCap
  erw [(deloop p).right_whiskerRight_id, rightTensor_map₂]
  exact (deloop p).right_whiskerRight_id u

/-- Agreement for every coupon, in both orientations and at both cuts. -/
def FourClosures : Prop :=
  ∀ {f : S ⟶ S} (u : f ⟶ f),
    front p u = back p u ∧ front p u = frontCap p u ∧ front p u = backCap p u

/-- The full four-closure test on a braided delooping is exactly
trace sphericity of the original pivot. -/
theorem fourClosures_iff : FourClosures p ↔ p.IsTraceSpherical := by
  rw [← deloop_trace_iff]
  simp only [FourClosures, front_eq, back_eq, frontCap_eq, backCap_eq, true_and, and_self]

end DeloopingSurface
end CatLib.TwoCategory.StateSum
