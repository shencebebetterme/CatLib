/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:57:10 +08:00
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! # Adjoints and the monoidal category of loops

Conjugation of the identity 2-cell compares any two choices of adjoints.
The triangle identities are the two duality identities on an endomorphism
category, with the Mathlib convention that the right adjoint is the right dual.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory

variable {B : Type*} [Bicategory B] {X Y : B}

/-- All 1-cells have both adjoints, expressed using the two existing
Mathlib existence predicates for `l ⊣ f` and `f ⊣ r`. -/
class HasAdjoints (B : Type*) [Bicategory B] : Prop where
  isLeftAdjoint {X Y : B} (f : X ⟶ Y) : Bicategory.IsLeftAdjoint f
  isRightAdjoint {X Y : B} (f : X ⟶ Y) : Bicategory.IsRightAdjoint f

/-- The mate of `𝟙 f` is the canonical isomorphism between two right adjoints. -/
def rightAdjointIso {f : X ⟶ Y} {r s : Y ⟶ X} (a : Bicategory.Adjunction f r)
    (b : Bicategory.Adjunction f s) : r ≅ s :=
  conjugateIsoEquiv a b (Iso.refl f)

/-- Inverse conjugation of `𝟙 f` compares two left adjoints of `f`. -/
def leftAdjointIso {f : X ⟶ Y} {l m : Y ⟶ X} (a : Bicategory.Adjunction l f)
    (b : Bicategory.Adjunction m f) : l ≅ m :=
  (conjugateIsoEquiv b a).symm (Iso.refl f)

@[simp] theorem rightAdjointIso_refl {f : X ⟶ Y} {r : Y ⟶ X}
    (a : Bicategory.Adjunction f r) : rightAdjointIso a a = Iso.refl r :=
  Iso.ext (conjugateEquiv_id a)

/-- The canonical identifications compose, even when all three choices differ. -/
@[simp] theorem rightAdjointIso_trans {f : X ⟶ Y} {r s t : Y ⟶ X}
    (a : Bicategory.Adjunction f r) (b : Bicategory.Adjunction f s)
    (c : Bicategory.Adjunction f t) :
    rightAdjointIso a b ≪≫ rightAdjointIso b c = rightAdjointIso a c := by
  apply Iso.ext
  simpa only [Category.id_comp] using! (conjugateEquiv_comp a b c (𝟙 f) (𝟙 f))

/-- An adjunction of loops yields the pairing with cup `a.unit` and cap `a.counit`. -/
@[instance_reducible] def endPairing {f g : X ⟶ X} (a : Bicategory.Adjunction f g) :
    ExactPairing f g := by
  refine ⟨a.unit, a.counit, ?_, ?_⟩
  · have h := a.right_triangle
    simp [Bicategory.rightZigzag, bicategoricalComp] at h
    exact h
  · have h := a.left_triangle
    simp [Bicategory.leftZigzag, bicategoricalComp] at h
    exact h

/-- The triangle equations of an exact pairing give the adjunction `f ⊣ g`. -/
def adjunctionOfPairing (f g : X ⟶ X) [ExactPairing f g] : Bicategory.Adjunction f g := by
  refine ⟨η_ f g, ε_ f g, ?_, ?_⟩
  · simp [Bicategory.leftZigzag, bicategoricalComp]
    exact ExactPairing.evaluation_coevaluation f g
  · simp [Bicategory.rightZigzag, bicategoricalComp]
    exact ExactPairing.coevaluation_evaluation f g

/-- The two constructions preserve the cup and cap and are mutually inverse. -/
def adjunctionEquivPairing (f g : X ⟶ X) :
    Bicategory.Adjunction f g ≃ ExactPairing f g where
  toFun := endPairing
  invFun p := @adjunctionOfPairing _ _ X f g p
  left_inv _ := rfl
  right_inv _ := rfl

/-- Use the chosen right and left adjoints of each loop as the two duals. -/
@[instance_reducible] def endRigid [HasAdjoints B] (X : B) : RigidCategory (X ⟶ X) where
  toRightRigidCategory := {
    rightDual := fun f => by
      letI := HasAdjoints.isLeftAdjoint f
      exact {rightDual := Bicategory.rightAdjoint f
             exact := endPairing (Bicategory.Adjunction.ofIsLeftAdjoint f)} }
  toLeftRigidCategory := {
    leftDual := fun f => by
      letI := HasAdjoints.isRightAdjoint f
      exact {leftDual := Bicategory.leftAdjoint f
             exact := endPairing (Bicategory.Adjunction.ofIsRightAdjoint f)} }

end CatLib.TwoCategory
