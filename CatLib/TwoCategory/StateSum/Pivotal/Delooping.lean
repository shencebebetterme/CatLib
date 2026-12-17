/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:04:36 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Pairing
public import CatLib.TwoCategory.Single
public import CatLib.TensorCategory.Pivotal.SphericalTrace
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-! # Ordinary pivotal categories as planar examples

On the one-object bicategory, the common adjoint is the right dual.
The reverse adjunction is transported along the pivot. Its cup gives
the usual pivotal rotation. Both planar traces recover the corresponding
ordinary traces on the nose, with no strictification.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

section Rotation
open Bicategory
variable {B : Type*} [Bicategory B] {X Y : B} {f g : X ⟶ Y}

/-- A coupon can be recovered from its composite with the reverse cup. -/
theorem Ambi.cup_injective (a : Ambi f) (g : X ⟶ Y) :
    Function.Injective (fun u : f ⟶ g => a.back.unit ≫ a.star ◁ u) := by
  have e (u : f ⟶ g) : a.back.homEquiv₁.symm ((ρ_ f).hom ≫ u) =
      a.back.unit ≫ a.star ◁ u := by
    rw [Bicategory.Adjunction.homEquiv₁_symm_apply]
    bicategory
  intro u v h
  apply (cancel_epi (ρ_ f).hom).mp
  apply a.back.homEquiv₁.symm.injective
  rw [e, e]
  exact h

/-- Dinaturality of the reverse cup implies agreement of the two mates. -/
theorem Ambi.rotation_of_cup (a : Ambi f) (b : Ambi g) (u : f ⟶ g)
    (h : b.back.unit ≫ (Bicategory.conjugateEquiv b.out a.out u) ▷ g =
      a.back.unit ≫ a.star ◁ u) :
    Bicategory.conjugateEquiv a.back b.back (Bicategory.conjugateEquiv b.out a.out u) = u :=
  a.cup_injective g ((b.flip.cup a.flip _).symm.trans h)

end Rotation

open MonoidalCategory
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  (p : PivotalStructure C)
local notation "S" => MonoidalSingleObj.star C

/-- The reverse exact pairing is obtained by `p_X : X ≅ X**`. -/
def strand {A B : MonoidalSingleObj C} (X : A ⟶ B) : Ambi X where
  star := (X : C)ᘁ
  out := (singlePairing C A B X ((X : C)ᘁ)).symm inferInstance
  back := (singlePairing C B A ((X : C)ᘁ) X).symm (exactPairingCongrRight
    (show (X : C) ≅ (((X : C)ᘁ : C)ᘁ : C) from p.iso.app X))

theorem strand_mate {A B : MonoidalSingleObj C} {X Y : A ⟶ B} (u : X ⟶ Y) :
    Bicategory.conjugateEquiv (strand p Y).out (strand p X).out u =
      rightAdjointMate (X := (X : C)) (Y := (Y : C)) u := by
  rw [Bicategory.conjugateEquiv_apply']
  rfl

/-- Deloop any pivotal category to obtain concrete planar adjunctions. -/
def deloop : Planar (MonoidalSingleObj C) where
  dual := strand p
  rotation {A B X Y} u := by
    apply Ambi.rotation_of_cup
    rw [strand_mate]
    exact rotationCup_dinatural p (X := (X : C)) (X' := (Y : C)) u

/-- Closing the strand from the left computes the ordinary pivotal trace. -/
theorem deloop_left {X : C} (u : X ⟶ X) :
    ((deloop p).dual (X := S) (Y := S) X).left u = p.leftTrace u := by
  change η_ X (Xᘁ : C) ≫ u ▷ (Xᘁ : C) ≫ p.iso.hom.app X ▷ (Xᘁ : C) ≫ _ =
    η_ X (Xᘁ : C) ≫ (u ≫ p.iso.hom.app X) ▷ (Xᘁ : C) ≫ _
  rw [comp_whiskerRight, Category.assoc]

/-- Closing the same strand from the right computes the ordinary right trace. -/
theorem deloop_right {X : C} (u : X ⟶ X) :
    ((deloop p).dual (X := S) (Y := S) X).right u = p.rightTrace u := rfl

/-- Equality of the two planar traces on this delooping is exactly ordinary
trace sphericity. -/
theorem deloop_trace_iff :
    (∀ {f : S ⟶ S} (u : f ⟶ f),
      ((deloop p).dual f).left u = ((deloop p).dual f).right u) ↔ p.IsTraceSpherical := by
  refine ⟨fun h X u => ?_, fun h f u => ?_⟩
  · rw [← deloop_left, ← deloop_right]
    exact h u
  · exact (deloop_left p (X := (f : C)) u).trans
      ((h u).trans (deloop_right p (X := (f : C)) u).symm)

end CatLib.TwoCategory.StateSum
