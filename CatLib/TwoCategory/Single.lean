/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:03:17 +08:00
-/
module

public import CatLib.TwoCategory.Semisimple
public import Mathlib.CategoryTheory.Bicategory.SingleObj

/-! # Delooping finite semisimple tensor categories

The unique object of Mathlib's `MonoidalSingleObj C` has `C` as its hom
category. Its 1-cells have adjoints exactly when `C` is rigid.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory

variable (C : Type*) [Category* C] [MonoidalCategory C]

/-- On the one-object bicategory the unit and counit of `f ⊣ g`
are the cup and cap of the exact pairing on `C`. -/
def singlePairing (X Y : MonoidalSingleObj C) (f g : C) :
    Bicategory.Adjunction (a := X) (b := Y) f g ≃ ExactPairing f g where
  toFun a := by
    refine ⟨a.unit, a.counit, ?_, ?_⟩
    · have h := a.right_triangle
      simp [Bicategory.rightZigzag, bicategoricalComp] at h
      exact h
    · have h := a.left_triangle
      simp [Bicategory.leftZigzag, bicategoricalComp] at h
      exact h
  invFun p := by
    refine ⟨p.coevaluation', p.evaluation', ?_, ?_⟩
    · simp [Bicategory.leftZigzag, bicategoricalComp]
      exact p.evaluation_coevaluation'
    · simp [Bicategory.rightZigzag, bicategoricalComp]
      exact p.coevaluation_evaluation'
  left_inv _ := rfl
  right_inv _ := rfl

instance singleHasAdjoints [RigidCategory C] : HasAdjoints (MonoidalSingleObj C) where
  isLeftAdjoint {X Y} f :=
    Bicategory.IsLeftAdjoint.mk ((singlePairing C X Y f ((f : C)ᘁ)).symm inferInstance)
  isRightAdjoint {X Y} f :=
    Bicategory.IsRightAdjoint.mk ((singlePairing C Y X (ᘁ(f : C)) f).symm inferInstance)

/-- Rigidity is detected by adjoints in the one-object bicategory. -/
theorem single_hasAdjoints_iff :
    HasAdjoints (MonoidalSingleObj C) ↔ Nonempty (RigidCategory C) := by
  let X := MonoidalSingleObj.star C
  refine ⟨fun h => ⟨?_⟩, fun ⟨_⟩ => inferInstance⟩
  exact {
    toRightRigidCategory := {
      rightDual := fun f => by
        let := h.isLeftAdjoint (X := X) (Y := X) f
        let a := Bicategory.Adjunction.ofIsLeftAdjoint (a := X) (b := X) f
        exact {rightDual := _, exact := singlePairing C X X f _ a} }
    toLeftRigidCategory := {
      leftDual := fun f => by
        let := h.isRightAdjoint (X := X) (Y := X) f
        let a := Bicategory.Adjunction.ofIsRightAdjoint (a := X) (b := X) f
        exact {leftDual := _, exact := singlePairing C X X _ f a} } }

variable [Abelian C] (k : Type*) [Field k] [Linear k C]

instance singleAbelian (X Y : MonoidalSingleObj C) : Abelian (X ⟶ Y) :=
  inferInstanceAs (Abelian C)

instance singleLinear (X Y : MonoidalSingleObj C) : Linear k (X ⟶ Y) :=
  inferInstanceAs (Linear k C)

variable [MonoidalPreadditive C]

instance singleLocallyLinear [MonoidalLinear k C] : LocallyLinear k (MonoidalSingleObj C) where
  whiskerLeft_add f _ _ u v := MonoidalPreadditive.whiskerLeft_add (X := (f : C)) u v
  add_whiskerRight u v f := MonoidalPreadditive.add_whiskerRight (X := (f : C)) u v
  whiskerLeft_smul f _ _ r u := MonoidalLinear.whiskerLeft_smul (f : C) r u
  smul_whiskerRight r u f := MonoidalLinear.smul_whiskerRight r u (f : C)

variable [RigidCategory C] [IsMultifusionCategory k C]

/-- A multifusion category gives a locally finite semisimple bicategory.
Its only hom category retains the original semisimple decompositions. -/
instance singleLocallyFinite : LocallyFiniteSemisimple k (MonoidalSingleObj C) where
  finite _ _ := inferInstanceAs (FiniteAbelianCategory k C)
  semisimple f := IsMultifusionCategory.semisimple (k := k) (f : C)

end CatLib.TwoCategory
