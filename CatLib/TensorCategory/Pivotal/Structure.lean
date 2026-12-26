/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! # Pivotal structures and quantum traces

Duals in this file are Mathlib right duals, written `Xᘁ`. The left
trace closes a map to the double dual. Closing a map in the opposite
direction computes the right trace using the *same* chosen duals.
Components determine a monoidal natural isomorphism to the double dual.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- EGNO's left quantum trace closes a morphism `a : X ⟶ X**` with the pairing.
Their starred dual (evaluation `X* ⊗ X ⟶ 𝟙`) is written `Xᘁ` in Mathlib. -/
def leftQuantumTrace {X : C} [HasRightDual X] [HasRightDual (HasRightDual.rightDual X)] (a : X ⟶ (HasRightDual.rightDual (HasRightDual.rightDual X))) :
    End (𝟙_ C) :=
  End.of (η_ X Xᘁ ≫ a ▷ Xᘁ ≫ ε_ Xᘁ (HasRightDual.rightDual (HasRightDual.rightDual X)))

/-- The right quantum trace uses the opposite choice of dual and closes `a` on the left. -/
def rightQuantumTrace {X : C} [HasLeftDual X] [HasLeftDual (ᘁX)] (a : X ⟶ ᘁ(ᘁX)) :
    End (𝟙_ C) :=
  End.of (η_ (ᘁX) X ≫ (ᘁX) ◁ a ≫ ε_ (ᘁ(ᘁX)) (ᘁX))

/-- Taking a single dual reverses an isomorphism. -/
def dualIso {X Y : C} [HasRightDual X] [HasRightDual Y] (e : X ≅ Y) : Yᘁ ≅ Xᘁ where
  hom := rightAdjointMate e.hom
  inv := rightAdjointMate e.inv
  hom_inv_id := by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]
  inv_hom_id := by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]

/-- Close a morphism from the double right dual. Unlike `rightQuantumTrace`,
this uses just the two chosen right duals. -/
def inverseQuantumTrace {X : C} [HasRightDual X] [HasRightDual (Xᘁ : C)]
    (a : ((Xᘁ : C)ᘁ : C) ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ a ≫ ε_ X (Xᘁ : C)

variable [RightRigidCategory C]

/-- Double application of the contravariant right mate yields an endofunctor on `C`. -/
def doubleDual (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] :
    C ⥤ C where
  obj X := (HasRightDual.rightDual (HasRightDual.rightDual X))
  map f := rightAdjointMate (rightAdjointMate f)
  map_id _ := by simp [rightAdjointMate_id]
  map_comp _ _ := by simp [comp_rightAdjointMate]

/-- Reversing tensor order twice gives the tensor comparison for the double dual. -/
def doubleDualTensor (X Y : C) :
    (doubleDual C).obj X ⊗ (doubleDual C).obj Y ≅ (doubleDual C).obj (X ⊗ Y) :=
  (rightDualTensorIso Yᘁ Xᘁ).symm ≪≫ dualIso (rightDualTensorIso X Y)

/-- A pivotal structure is a natural isomorphism to the double dual whose components
respect tensor product (4.7.7). For a natural isomorphism tensor compatibility also
implies unit compatibility, as in §2.4. -/
structure PivotalStructure (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] where
  /-- The component on each object and naturality in every morphism. -/
  iso : 𝟭 C ≅ doubleDual C
  /-- Tensor compatibility uses the canonical comparison of the two double duals. -/
  tensor : ∀ X Y, iso.hom.app (X ⊗ Y) =
    (iso.hom.app X ⊗ₘ iso.hom.app Y) ≫ (doubleDualTensor X Y).hom

/-- The pivotal dimension of `X` is the quantum trace of the pivotal isomorphism on `X`. -/
def PivotalStructure.dim (p : PivotalStructure C) (X : C) : End (𝟙_ C) :=
  leftQuantumTrace (p.iso.hom.app X)

/-- Sphericity in Definition 4.7.14 requires equality of the pivotal dimensions of an
object and its dual. -/
def PivotalStructure.IsSpherical (p : PivotalStructure C) : Prop :=
  ∀ X : C, p.dim X = p.dim Xᘁ

/-- Question 4.8.3, first part, for a given semisimple tensor category `C`. -/
def AdmitsPivotalStructure (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : Prop := Nonempty (PivotalStructure C)

/-- Question 4.8.3, second part, for a given semisimple tensor category `C`. -/
def AdmitsSphericalStructure (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : Prop := ∃ p : PivotalStructure C, p.IsSpherical

/-- Pivotal coevaluation for a counterclockwise rotation. -/
def rotationCup (p : PivotalStructure C) (X : C) : 𝟙_ C ⟶ (Xᘁ : C) ⊗ X :=
  η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ p.iso.inv.app X

/-- The trace of an endomorphism with the chosen pivot. -/
def pivotalEndTrace (p : PivotalStructure C) {A : C} (f : A ⟶ A) : 𝟙_ C ⟶ 𝟙_ C :=
  (leftQuantumTrace (f ≫ p.iso.hom.app A)).asHom

/-- The left pivotal trace closes the strand carrying the endomorphism using the pivot. -/
abbrev PivotalStructure.leftTrace (p : PivotalStructure C) {X : C} (f : X ⟶ X) :=
  pivotalEndTrace p f

/-- The right pivotal trace closes the same strand in the opposite direction. -/
def PivotalStructure.rightTrace (p : PivotalStructure C) {X : C} (f : X ⟶ X) :
    𝟙_ C ⟶ 𝟙_ C :=
  rotationCup p X ≫ (Xᘁ : C) ◁ f ≫ ε_ X (Xᘁ : C)

/-- A pivotal structure is trace-spherical if both closures agree on every endomorphism. -/
def PivotalStructure.IsTraceSpherical (p : PivotalStructure C) : Prop :=
  ∀ ⦃X : C⦄ (f : X ⟶ X), p.leftTrace f = p.rightTrace f

namespace PivotalStructure
set_option backward.isDefEq.respectTransparency false

/-- The right trace closes the inverse pivot followed by the endomorphism. -/
theorem rightTrace_eq_inverseQuantumTrace (p : PivotalStructure C) {X : C} (f : X ⟶ X) :
    p.rightTrace f = inverseQuantumTrace (p.iso.inv.app X ≫ f) := by
  rw [rightTrace, rotationCup, inverseQuantumTrace, whiskerLeft_comp, Category.assoc, Category.assoc]

/-- Construct a pivot by specifying its natural components. The tensor
law can be given after composing with the inverse comparison. -/
def ofComponents (j : ∀ X : C, X ≅ ((Xᘁ : C)ᘁ : C))
    (hn : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (j Y).hom = (j X).hom ≫ (fᘁ)ᘁ)
    (ht : ∀ X Y : C, (j (X ⊗ Y)).hom ≫ (doubleDualTensor X Y).inv =
      (j X).hom ⊗ₘ (j Y).hom) : PivotalStructure C where
  iso := NatIso.ofComponents j (fun f => hn f)
  tensor X Y := by
    apply (cancel_mono (doubleDualTensor X Y).inv).mp
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact ht X Y

/-- Tensor compatibility in the opposite orientation. -/
@[reassoc] theorem tensor_inv (p : PivotalStructure C) (X Y : C) :
    p.iso.hom.app (X ⊗ Y) ≫ (doubleDualTensor X Y).inv =
      p.iso.hom.app X ⊗ₘ p.iso.hom.app Y := by
  rw [p.tensor, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end PivotalStructure
end CatLib
