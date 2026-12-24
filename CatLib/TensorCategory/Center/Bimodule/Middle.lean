/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:21:59 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.RecoveredProduct
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Criteria for cancelling the middle unit insertion

Tensor preservation of monomorphisms suffices, as does a splitting of
the unit. For a braided base we move the tensor factor across the whole
insertion and use only faithful flatness on the left.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleCenter
open CategoryTheory Category MonoidalCategory Limits
open Frobenius.Hochschild
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]

open MonObj
variable (A)

/-- The algebra unit stays monic between arbitrary outside factors. -/
def MiddleMono : Prop := ∀ X Y : C, Mono (X ◁ insertLeft A Y)

theorem middle_of_split (r : A ⟶ 𝟙_ C) (h : η[A] ≫ r = 𝟙 (𝟙_ C)) :
    MiddleMono A := by
  intro X Y
  let p := r ▷ Y ≫ (λ_ Y).hom
  have e : insertLeft A Y ≫ p = 𝟙 Y := by
    rw [insertLeft, assoc, ← comp_whiskerRight_assoc, h, id_whiskerRight, id_comp, Iso.inv_hom_id]
  exact ⟨fun f g eq => by simpa only [assoc, ← whiskerLeft_comp, e,
    whiskerLeft_id, comp_id] using eq =≫ X ◁ p⟩

variable [HasEqualizers C] [PreservesLimitsOfShape WalkingParallelPair (tensorLeft A)]
    [(tensorLeft A).ReflectsIsomorphisms]

theorem middle_of_preserves [∀ X : C, (tensorLeft X).PreservesMonomorphisms] :
    MiddleMono A := by
  intro X Y
  exact (tensorLeft X).map_mono (insertLeft A Y)

theorem middle_of_braided [BraidedCategory C] : MiddleMono A := by
  intro X Y
  have : Mono (insertLeft A Y ▷ X) := by
    have e : Mono (insertLeft A Y ▷ X ≫ (α_ A Y X).hom) := by
      rw [insert_tensor]
      infer_instance
    exact mono_of_mono _ (α_ A Y X).hom
  have e : Mono (X ◁ insertLeft A Y ≫ (β_ X (A ⊗ Y)).hom) := by
    rw [BraidedCategory.braiding_naturality_right]
    infer_instance
  exact mono_of_mono _ (β_ X (A ⊗ Y)).hom

end CatLib.BimoduleCenter
