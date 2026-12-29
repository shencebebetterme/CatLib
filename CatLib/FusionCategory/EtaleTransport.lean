/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:57:07 +08:00
-/
module

public import CatLib.FusionCategory.CondensableTransport
public import CatLib.FusionCategory.CondensableVacuum

/-! # Complete anisotropy under braided functors

Linear braided equivalences identify the two posets of connected étale algebras.
More generally, complete anisotropy restricts to full braided subcategories.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]

theorem LinearBraidedEquivalence.completelyAnisotropic_iff
    (E : LinearBraidedEquivalence k C D) :
    IsCompletelyAnisotropic k C ↔ IsCompletelyAnisotropic k D := by
  rw [completelyAnisotropic_iff_subsingleton, completelyAnisotropic_iff_subsingleton]
  exact E.condensableClasses.toEquiv.subsingleton_congr

theorem IsCompletelyAnisotropic.of_braided_equivalence (h : IsCompletelyAnisotropic k D)
    (e : TensorCategory.IsBraidedEquivalent k C D) : IsCompletelyAnisotropic k C := by
  obtain ⟨E⟩ := (TensorCategory.isBraidedEquivalent_iff_nonempty k C D).mp e
  exact E.completelyAnisotropic_iff.mpr h

theorem IsCompletelyAnisotropic.of_embedding [IsAlgClosed k] (h : IsCompletelyAnisotropic k D)
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] (ff : F.FullyFaithful) :
    IsCompletelyAnisotropic k C := by
  intro A m ha
  by_contra ne
  have d := two_le_fusionFPDim_of_nontrivial_algebra k A ha.not_isZero ne
  obtain ⟨e⟩ := h _ (ha.map F ff)
  have eq : fusionFPDim k (𝟙_ D) = fusionFPDim k (F.obj A) :=
    fusionFPDim_iso k ((Mon.forget D).mapIso e)
  rw [fusionFPDim_unit, fusionFPDim_map k F (fun V W => (Functor.Monoidal.μIso F V W).symm)
    (Functor.Monoidal.εIso F).symm] at eq
  linarith

end CatLib
