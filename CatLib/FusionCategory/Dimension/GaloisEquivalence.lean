/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:52:40 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.GaloisRibbon
public import CatLib.FusionCategory.Finiteness.BraidedClasses

/-! # Simultaneous conjugation of equivalences

Conjugating the scalar actions on both sides of a linear equivalence
preserves the underlying functor, its tensorator and its braiding and
twist comparisons.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]

/-- Scalar conjugation of a braided equivalence. -/
def LinearBraidedEquivalence.conjugateScalars (E : LinearBraidedEquivalence k C D)
    (σ : k ≃+* k) :
    letI := FusionCategory.conjugate (C := C) σ
    letI := FusionCategory.conjugate (C := D) σ
    LinearBraidedEquivalence k C D := by
  obtain ⟨F⟩ := E
  have h {X Y : C} (f : X ⟶ Y) (a : k) :
      F.functor.map (a • f) = a • F.functor.map f :=
    F.functor.map_smul _ _
  letI := FusionCategory.conjugate (C := C) σ
  letI := FusionCategory.conjugate (C := D) σ
  exact { equiv := F, braided := inferInstance, additive := inferInstance
          linear := ⟨fun f a => h f (σ.symm a)⟩ }

theorem RibbonStructure.EquivalentOver.conjugateScalars
    {r : RibbonStructure C} {s : RibbonStructure D} (h : r.EquivalentOver k s) (σ : k ≃+* k) :
    letI := FusionCategory.conjugate (C := C) σ
    letI := FusionCategory.conjugate (C := D) σ
    r.EquivalentOver k s := by
  obtain ⟨E,t⟩ := h
  exact ⟨E.conjugateScalars σ,t⟩

end CatLib
