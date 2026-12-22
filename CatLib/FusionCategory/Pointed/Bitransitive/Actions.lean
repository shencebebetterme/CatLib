/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:00:10 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Bitransitive.Axes
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple

/-! # Evaluating the commuting graded translations on a module category -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory MonoidalOpposite GradedVec SubgroupDatum
open scoped Classical
universe u
variable {k G H Γ : Type u} [Field k] [Group G] [Group H] [Group Γ]
attribute [local instance] FusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
local notation "T" => Untwisted k Γ
local notation "U" => Untwisted k H
local notation "V" => Untwisted k G
local notation "W" => (Untwisted k Γ)ᴹᵒᵖ
local notation "L" => homogeneousLine _ (trivialTwist k G)
local notation "D" => homogeneousLine _ (trivialTwist k Γ)

namespace Axes
open MonoidalLeftAction MonoidalRightAction
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] endofunctorMonoidalCategory monoidalOppositeRightAction
variable {l : G →* Γ} {r : H →* Γ} (A : Axes k l r) {M : Type*} [Category* M]
    [MonoidalLeftAction (Untwisted k Γ) M]
local notation "J" => MonoidalRightAction.curriedAction (W) M

variable (M) in
@[instance_reducible] def leftAction : MonoidalLeftAction (V) M :=
  CommutingTranslations.leftAction (A.left ⋙ J)

variable (M) in
@[instance_reducible] def rightAction : MonoidalRightAction (U) M :=
  CommutingTranslations.rightAction (A.right ⋙ J)

variable (M) in
@[instance_reducible] def bimodule :
    letI := A.leftAction M
    letI := A.rightAction M
    BimoduleCategory (V) (U) M :=
  (A.cross.map (J)).bimodule

abbrev first : V ⥤ T := mopFunctor (V) ⋙ A.left ⋙ unmopFunctor (T)
abbrev second : (U)ᴹᵒᵖ ⥤ T := unmopFunctor (U) ⋙ A.right ⋙ unmopFunctor (T)

def flipIso (X : V) (Y : U) : A.first.obj X ⊗ A.second.obj (mop Y) ≅
    A.second.obj (mop Y) ⊗ A.first.obj X :=
  (A.cross.swap (mop X) Y).unmop

/-- In the commuting square, first undo the action associator, flip the two
homogeneous factors, and then apply the action associator in the other order. -/
theorem lineator (X : V) (Y : U) (m : M) :
    letI := A.leftAction M
    letI := A.rightAction M
    letI := A.bimodule M
    Functor.LaxLeftLinear.μₗ (MonoidalRightAction.actionRight M Y) X m =
      (αₗ (A.first.obj X) (A.second.obj (mop Y)) m).inv ≫
        (A.flipIso X Y).hom ⊵ₗ m ≫ (αₗ (A.second.obj (mop Y)) (A.first.obj X) m).hom :=
  rfl

attribute [local instance] monoidalOppositeLeftAction
variable [Finite G]
  [Abelian M] [Linear k M] [LinearModuleCategory (Untwisted k Γ) M k]

variable (M) in
theorem leftLinear :
    letI := A.leftAction M
    LinearModuleCategory (V) M k := by
  let := A.leftAction M
  let (X : V) := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
  let (m : M) : (MonoidalLeftAction.actionRight (T) m).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact {
    additive_left X := inferInstanceAs (MonoidalLeftAction.actionLeft M (A.first.obj X)).Additive
    linear_left X := inferInstanceAs ((MonoidalLeftAction.actionLeft M (A.first.obj X)).Linear k)
    linear_right m := inferInstanceAs ((A.first ⋙ MonoidalLeftAction.actionRight (T) m).Linear k)
    leftExact_right m := (exact_of_all_projective (A.first ⋙ MonoidalLeftAction.actionRight (T) m)).1
    rightExact_right m := (exact_of_all_projective (A.first ⋙ MonoidalLeftAction.actionRight (T) m)).2 }

variable [Finite H]
omit [Finite G] in
variable (M) in
theorem rightLinear :
    letI := A.rightAction M
    LinearModuleCategory (U)ᴹᵒᵖ M k := by
  let := A.rightAction M
  let (X : (U)ᴹᵒᵖ) := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
  let (m : M) : (MonoidalLeftAction.actionRight (T) m).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact {
    additive_left X := inferInstanceAs (MonoidalLeftAction.actionLeft M (A.second.obj X)).Additive
    linear_left X := inferInstanceAs ((MonoidalLeftAction.actionLeft M (A.second.obj X)).Linear k)
    linear_right m := inferInstanceAs ((A.second ⋙ MonoidalLeftAction.actionRight (T) m).Linear k)
    leftExact_right m := (exact_of_all_projective (A.second ⋙ MonoidalLeftAction.actionRight (T) m)).1
    rightExact_right m := (exact_of_all_projective (A.second ⋙ MonoidalLeftAction.actionRight (T) m)).2 }

end Axes
end CatLib.TwistedGradedVec
