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
namespace CategoryTheory.Bicategory

variable {B : Type*} [Bicategory B] {X Y Z : B}

/-- A 1-cell has both adjoints precisely when it is both a left adjoint
and a right adjoint. -/
def HasBothAdjoints (f : X ⟶ Y) : Prop := IsLeftAdjoint f ∧ IsRightAdjoint f

/-- Exhibit both adjoints by giving their units and counits. -/
theorem HasBothAdjoints.ofAdjunctions {f : X ⟶ Y} {l r : Y ⟶ X}
    (a : f ⊣ r) (b : l ⊣ f) : HasBothAdjoints f := ⟨.mk a, .mk b⟩

/-- A pseudofunctor sends a pair of adjoints to a pair of adjoints. -/
theorem HasBothAdjoints.map {D : Type*} [Bicategory D] {f : X ⟶ Y}
    (h : HasBothAdjoints f) (F : CategoryTheory.Pseudofunctor B D) :
    HasBothAdjoints (F.map f) := by
  obtain ⟨⟨⟨_, a⟩⟩, ⟨⟨_, b⟩⟩⟩ := h
  exact .ofAdjunctions (F.mapAdjunction a) (F.mapAdjunction b)

/-- Composition reverses the order of both adjoints. -/
theorem HasBothAdjoints.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : HasBothAdjoints f)
    (hg : HasBothAdjoints g) : HasBothAdjoints (f ≫ g) := by
  obtain ⟨⟨⟨_, a⟩⟩, ⟨⟨_, b⟩⟩⟩ := hf
  obtain ⟨⟨⟨_, c⟩⟩, ⟨⟨_, d⟩⟩⟩ := hg
  exact .ofAdjunctions (a.comp c) (d.comp b)

end CategoryTheory.Bicategory

namespace CatLib.TwoCategory
open CategoryTheory Bicategory

variable {B : Type*} [Bicategory B] {X Y : B}

/-- All 1-cells have both adjoints, expressed using the two existing
Mathlib existence predicates for `l ⊣ f` and `f ⊣ r`. -/
class HasAdjoints (B : Type*) [Bicategory B] : Prop where
  isLeftAdjoint {X Y : B} (f : X ⟶ Y) : Bicategory.IsLeftAdjoint f
  isRightAdjoint {X Y : B} (f : X ⟶ Y) : Bicategory.IsRightAdjoint f

/-- Specialize the global adjoint condition to a single 1-cell. -/
theorem HasAdjoints.both (h : HasAdjoints B) (f : X ⟶ Y) : HasBothAdjoints f :=
  ⟨h.isLeftAdjoint f, h.isRightAdjoint f⟩

/-- Assemble the global condition from local witnesses. -/
theorem HasAdjoints.of_forall (h : ∀ {X Y : B} (f : X ⟶ Y), HasBothAdjoints f) :
    HasAdjoints B where
  isLeftAdjoint f := (h f).1
  isRightAdjoint f := (h f).2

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
@[instance_reducible] def endRigidOfAdjoints (X : B)
    (h : ∀ f : X ⟶ X, HasBothAdjoints f) : RigidCategory (X ⟶ X) where
  toRightRigidCategory := {
    rightDual := fun f => by
      letI := (h f).1
      exact {rightDual := Bicategory.rightAdjoint f
             exact := endPairing (Bicategory.Adjunction.ofIsLeftAdjoint f)} }
  toLeftRigidCategory := {
    leftDual := fun f => by
      letI := (h f).2
      exact {leftDual := Bicategory.leftAdjoint f
             exact := endPairing (Bicategory.Adjunction.ofIsRightAdjoint f)} }

/-- In a bicategory with adjoints every endomorphism category is rigid. -/
@[instance_reducible] def endRigid [h : HasAdjoints B] (X : B) : RigidCategory (X ⟶ X) :=
  endRigidOfAdjoints X h.both

end CatLib.TwoCategory
