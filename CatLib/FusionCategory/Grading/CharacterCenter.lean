/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:19:31 +08:00
-/
module

public import CatLib.FusionCategory.Grading.GeneratedIndex
public import CatLib.FusionRing.Grading.PeripheralCharacters

/-! # The center of an object in its generated fusion subcategory -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option maxHeartbeats 800000
attribute [local instance] ClosedSimpleClasses.fusionCategory
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]
set_option backward.isDefEq.respectTransparency false
/-- Definition 4.5 in the regular matrix model of the fusion ring. -/
abbrev objectCharacterCenter (X : C) :=
  (fusionBasedRingData (C := C) k).characterCenter (fusionObjectClass k X)

/-- The value at the generator determines the entire character. -/
theorem IsTensorGenerator.center_equiv {X : C} [Simple X] (h : IsTensorGenerator X) :
    ∃ e : rootsOfUnity (tensorIndex k X) ℂ ≃ objectCharacterCenter k X,
      ∀ ξ, (e ξ).val (fusionObjectClass k X) = (ξ.val:ℂ) * (fusionFPDim k X : ℂ) := by
  let B := fusionBasedRingData (C := C) k
  have gen := (isTensorGenerator_iff_powerGenerates k X).mp h
  have eq : fusionObjectClass k X = B.basis (SimpleClass.of X) := by
    rw [← fusionObjectClass_iso k (SimpleClass.repOfIso X),fusionObjectClass_rep]
    rfl
  unfold tensorIndex objectCharacterCenter
  rw [fusionFPDim_eq_basedRing]
  rw [eq] at gen ⊢
  exact B.center_equiv_exists (fusionBasedRingData_isFusion k).2 _ gen

namespace powerClasses

variable (X : C) [Simple X] [Fintype (SimpleClass (powerClasses k X).Category)]

/-- Corollary 4.7 with the ambient index and characters of C(X).
The root set has exactly ind(X) elements, including the identity once. -/
theorem center_equiv :
    ∃ e : rootsOfUnity (tensorIndex k X) ℂ ≃ objectCharacterCenter k (generator k X),
      ∀ ξ, (e ξ).val (fusionObjectClass k (generator k X)) =
        (ξ.val:ℂ) * (fusionFPDim k X : ℂ) := by
  have eq : tensorIndex k X = tensorIndex k (generator k X) :=
    (powerClasses k X).tensorIndex_obj (generator k X)
  have d : fusionFPDim k X = fusionFPDim k (generator k X) :=
    fusionFPDim_map k (powerClasses k X).property.ι (fun _ _ => Iso.refl _) (Iso.refl _) (generator k X)
  rw [eq,d]
  exact (generates k X).center_equiv k

theorem card_center : Nat.card (objectCharacterCenter k (generator k X)) = tensorIndex k X := by
  obtain ⟨e,_⟩ := center_equiv k X
  let := NeZero.mk (show tensorIndex k X ≠ 0 by
    rw [index_eq_universalCard]
    let := fusionUniversalGradingGroup_finite k (powerClasses k X).Category
    exact Nat.card_pos.ne')
  exact (Nat.card_congr e.symm).trans (Complex.card_rootsOfUnity _)

end powerClasses
end CatLib
