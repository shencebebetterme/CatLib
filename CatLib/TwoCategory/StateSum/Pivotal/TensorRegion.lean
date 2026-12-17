/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:03:56 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.TraceTransfer

/-! # Tensor products of coupons on identity strands

Associativity on coupons comes from the equality of the two triple
pseudofunctors of a Gray monoid, including their identity comparisons.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] {X Y : B}
    {f : X ⟶ Y}

open scoped CategoryTheory.Prod
open Bicategory.Prod

theorem mapRegion_pair {A : Type*} [Bicategory A] (T U : A ⥤ᵖ B) {a : A} (z : 𝟙 a ⟶ 𝟙 a) :
    mapRegion (pair T U) z = mapRegion T z ×ₘ mapRegion U z := rfl

theorem mapRegion_fst {A : Type*} [Bicategory A] {a : A}
    (x : 𝟙 X ⟶ 𝟙 X) (z : 𝟙 a ⟶ 𝟙 a) :
    mapRegion (fst B A).toPseudofunctor (X := (X,a)) (x ×ₘ z) = x := by
  change 𝟙 _ ≫ x ≫ 𝟙 _ = x
  simp

theorem mapRegion_snd {A : Type*} [Bicategory A] {a : A}
    (x : 𝟙 X ⟶ 𝟙 X) (z : 𝟙 a ⟶ 𝟙 a) :
    mapRegion (snd B A).toPseudofunctor (X := (X,a)) (x ×ₘ z) = z := by
  change 𝟙 _ ≫ z ≫ 𝟙 _ = z
  simp

variable [Strict B] (G : MonoidStructure B)

/-- Tensor product on endomorphisms of identities. -/
def tensorRegion (x : 𝟙 X ⟶ 𝟙 X) (y : 𝟙 Y ⟶ 𝟙 Y) :
    𝟙 (G.obj X Y) ⟶ 𝟙 (G.obj X Y) :=
  mapRegion G.tensor (X := (X,Y)) (x ×ₘ y)

theorem tensorRegion_left (X : B) (z : 𝟙 Y ⟶ 𝟙 Y) :
    tensorRegion G (𝟙 (𝟙 X)) z = mapRegion (leftTensor G X) z := by
  unfold leftTensor tensorRegion
  rw [mapRegion_comp]
  have h : mapRegion (sectR X B).toPseudofunctor z = 𝟙 (𝟙 X) ×ₘ z := by
    change 𝟙 _ ≫ (𝟙 (𝟙 X) ×ₘ z) ≫ 𝟙 _ = _
    simp
  rw [h]

theorem tensorRegion_right (z : 𝟙 X ⟶ 𝟙 X) (Y : B) :
    tensorRegion G z (𝟙 (𝟙 Y)) = mapRegion (rightTensor G Y) z := by
  unfold rightTensor tensorRegion
  rw [mapRegion_comp]
  have h : mapRegion (sectL B Y).toPseudofunctor z = z ×ₘ 𝟙 (𝟙 Y) := by
    change 𝟙 _ ≫ (z ×ₘ 𝟙 (𝟙 Y)) ≫ 𝟙 _ = _
    simp
  rw [h]

theorem tensorRegion_id (X Y : B) :
    tensorRegion G (𝟙 (𝟙 X)) (𝟙 (𝟙 Y)) = 𝟙 (𝟙 (G.obj X Y)) := by
  rw [tensorRegion_left, mapRegion_id]
  rfl

namespace Compatible
variable {G} {P : Planar B} (c : Compatible P)
include c

/-- Reassociate the three coupons by transporting their boundary object. -/
theorem tensorRegion_assoc (G : MonoidStructure B) {Z : B}
    (x : 𝟙 X ⟶ 𝟙 X) (y : 𝟙 Y ⟶ 𝟙 Y) (z : 𝟙 Z ⟶ 𝟙 Z) :
    P.transfer (G.α X Y Z) (tensorRegion G (tensorRegion G x y) z) =
      tensorRegion G x (tensorRegion G y z) := by
  have h := c.transfer_mapRegion G.assoc (a := ((X,Y),Z)) ((x ×ₘ y) ×ₘ z)
  simp only [tensorLeft, tensorRight, mapRegion_comp, mapRegion_pair] at h
  erw [mapRegion_fst (X := (X,Y)) (x ×ₘ y) z, mapRegion_snd (X := (X,Y)) (x ×ₘ y) z,
    mapRegion_fst x y, mapRegion_snd x y] at h
  exact h

theorem leftRegion_unit (G : MonoidStructure B) (z : 𝟙 X ⟶ 𝟙 X) :
    P.transfer (eqToHom (G.left_obj X)) (mapRegion (leftTensor G G.unit) z) = z := by
  refine (c.transfer_mapRegion G.left z).trans ?_
  change 𝟙 _ ≫ z ≫ 𝟙 _ = z
  simp

theorem rightRegion_unit (G : MonoidStructure B) (z : 𝟙 X ⟶ 𝟙 X) :
    P.transfer (eqToHom (G.right_obj X)) (mapRegion (rightTensor G G.unit) z) = z := by
  refine (c.transfer_mapRegion G.right z).trans ?_
  change 𝟙 _ ≫ z ≫ 𝟙 _ = z
  simp

end Compatible
end CatLib.TwoCategory.StateSum
