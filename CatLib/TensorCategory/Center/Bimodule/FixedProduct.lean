/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:17:31 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Purity
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Tensoring the coinvariant equalizer on the left

The inverse canonical map splits the equalizer after adjoining the
algebra on the right. Reflecting this splitting after tensoring on the
left recovers the universal property for an arbitrary left tensor.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleCenter
open CategoryTheory Category MonoidalCategory Limits
open Frobenius.Hochschild
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
  [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

variable (P : Center (Modules A))

theorem insert_canonical :
    insertLeft A P.1.X ▷ A ≫ (α_ A P.1.X A).hom ≫ A ◁ P.1.actRight =
      P.1.actRight ≫ insertLeft A P.1.X := by
  rw [← insertLeft_natural]
  unfold insertLeft
  monoidal

@[reassoc] theorem canonical_fixed [HasEqualizers C] :
    inclusion P ▷ A ≫ canonical P =
      rightLift P.1 (inclusion P) ≫ insertLeft A P.1.X := by
  rw [canonical, ← comp_whiskerRight_assoc, invariant, comp_whiskerRight, assoc,
    insert_canonical, rightLift, assoc]

variable [HasEqualizers C] [PreservesLimitsOfShape WalkingParallelPair (tensorLeft A)]
    [(tensorLeft A).ReflectsIsomorphisms]

/-- Right tensoring makes the coinvariant equalizer split. The two
retractions use the action and the inverse of the canonical map. -/
def split_fixed :
    IsSplitEqualizer (insertLeft A P.1.X ▷ A) (coaction P ▷ A) (inclusion P ▷ A) where
  leftRetraction := P.1.actRight ≫ inv (rightLift P.1 (inclusion P))
  rightRetraction := (α_ A P.1.X A).hom ≫ A ◁ P.1.actRight ≫ inv (canonical P)
  condition := by rw [← comp_whiskerRight, ← comp_whiskerRight, invariant]
  ι_leftRetraction := by
    rw [← assoc]
    exact IsIso.hom_inv_id (rightLift P.1 (inclusion P))
  bottom_rightRetraction := by
    simpa only [canonical, assoc] using IsIso.hom_inv_id (canonical P)
  top_rightRetraction := by
    apply (cancel_mono (canonical P)).mp
    rw [assoc, assoc, assoc, IsIso.inv_hom_id, comp_id, insert_canonical,
      assoc, assoc, canonical_fixed, IsIso.inv_hom_id_assoc]

variable (X : C)
variable [PreservesLimitsOfShape WalkingParallelPair (tensorRight A)]
    [(tensorRight A).ReflectsIsomorphisms]

omit [PreservesLimitsOfShape WalkingParallelPair (tensorLeft A)] [(tensorLeft A).ReflectsIsomorphisms]
  [PreservesLimitsOfShape WalkingParallelPair (tensorRight A)] [(tensorRight A).ReflectsIsomorphisms] in
theorem fixed_condition :
    X ◁ inclusion P ≫ X ◁ insertLeft A P.1.X =
      X ◁ inclusion P ≫ X ◁ coaction P := by
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, invariant]

/-- Left tensoring by an arbitrary object preserves the fixed object. -/
def fixedEqualizer :
    IsLimit (Fork.ofι (X ◁ inclusion P) (fixed_condition P X)) := by
  let : ReflectsLimitsOfShape WalkingParallelPair (tensorRight A) :=
    reflectsLimitsOfShape_of_reflectsIsomorphisms
  exact isLimitOfIsLimitForkMap (tensorRight A) _ (split_whisker X (split_fixed P)).isEqualizer

instance fixed_mono : Mono (X ◁ inclusion P) :=
  ⟨fun _ _ h => Fork.IsLimit.hom_ext (fixedEqualizer P X) h⟩

end CatLib.BimoduleCenter
