/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:17:01 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Coinvariants
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Left descent of the unit and absolute splittings on the right

We use faithful flatness only at the two algebra tensors. In particular
the other objects that act on an equalizer need not be flat.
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

variable (A) (X : C)

theorem pure_condition :
    insertLeft A X ≫ A ◁ insertLeft A X =
      insertLeft A X ≫ insertLeft A (A ⊗ X) :=
  insertLeft_natural A _

def split_unit :
    IsSplitEqualizer (A ◁ A ◁ insertLeft A X) (A ◁ insertLeft A (A ⊗ X))
      (A ◁ insertLeft A X) where
  leftRetraction := freeLeft A X
  rightRetraction := freeLeft A (A ⊗ X)
  condition := by rw [← whiskerLeft_comp, pure_condition, whiskerLeft_comp]
  ι_leftRetraction := freeLeft_insert A X
  bottom_rightRetraction := freeLeft_insert A _
  top_rightRetraction := by
    rw [freeLeft, freeLeft, associator_inv_naturality_right_assoc, whisker_exchange, assoc]

section
variable [HasEqualizers C] [PreservesLimitsOfShape WalkingParallelPair (tensorLeft A)]
    [(tensorLeft A).ReflectsIsomorphisms]

/-- Faithfully flat left tensoring makes `X → A ⊗ X` an equalizer
of the two unit insertions. -/
def unitEqualizer : IsLimit (Fork.ofι (insertLeft A X) (pure_condition A X)) := by
  let : ReflectsLimitsOfShape WalkingParallelPair (tensorLeft A) :=
    reflectsLimitsOfShape_of_reflectsIsomorphisms
  exact isLimitOfIsLimitForkMap (tensorLeft A) _ (split_unit A X).isEqualizer

instance unit_mono : Mono (insertLeft A X) :=
  ⟨fun _ _ e => Fork.IsLimit.hom_ext (unitEqualizer A X) e⟩

end

variable {A} {U V W : C} {f g : U ⟶ V} {i : W ⟶ U}

/-- The splitting on the right remains a splitting after tensoring on
the left. This uses only functoriality and the associator. -/
def split_whisker (s : IsSplitEqualizer (f ▷ A) (g ▷ A) (i ▷ A)) :
    IsSplitEqualizer ((X ◁ f) ▷ A) ((X ◁ g) ▷ A) ((X ◁ i) ▷ A) where
  leftRetraction := (α_ X U A).hom ≫ X ◁ s.leftRetraction ≫ (α_ X W A).inv
  rightRetraction := (α_ X V A).hom ≫ X ◁ s.rightRetraction ≫ (α_ X U A).inv
  condition := by
    apply (cancel_mono (α_ X V A).hom).mp
    rw [assoc, assoc, associator_naturality_middle, associator_naturality_middle_assoc,
      ← whiskerLeft_comp, s.condition, whiskerLeft_comp,
      associator_naturality_middle, associator_naturality_middle_assoc]
  ι_leftRetraction := by
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
      s.ι_leftRetraction, whiskerLeft_id, id_comp, Iso.hom_inv_id]
  bottom_rightRetraction := by
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
      s.bottom_rightRetraction, whiskerLeft_id, id_comp, Iso.hom_inv_id]
  top_rightRetraction := by
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
      s.top_rightRetraction, whiskerLeft_comp, assoc, assoc, assoc,
      ← associator_inv_naturality_middle]

end CatLib.BimoduleCenter
