/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:38:19 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Quotient
public import CatLib.FusionCategory.Frobenius.BimoduleExact
public import CatLib.CategoryTheory.Monoidal.LinearDescent
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Linear structure of the native bimodule category

Use `open scoped CatLib.BimoduleCenter` for the additive and linear
structure computed on carriers. The lax tensorators of the forgetful
functor are the balancing projections, so they detect bilinearity.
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

attribute [scoped instance] bimodPreadditive bimod_forget_additive
attribute [local instance] bimod_forget_faithful
variable [Preadditive C] [MonoidalPreadditive C]

section
variable (k : Type*) [CommSemiring k] [Linear k C] [MonoidalLinear k C] (M N : Mon C)
local notation "U" => Bimod.forget M (B := N)

/-- Scalar multiplication on the carrier preserves the two intertwining equations. -/
@[instance_reducible] def homModule (X Y : Bimod M N) : Module k (X ⟶ Y) := by
  letI : SMul k (X ⟶ Y) := ⟨fun r f => {
    hom := r • f.hom
    left_act_hom := by rw [Linear.comp_smul, f.left_act_hom, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp]
    right_act_hom := by rw [Linear.comp_smul, f.right_act_hom, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp] }⟩
  exact Function.Injective.module k ((U).mapAddHom (X := X) (Y := Y))
    (fun _ _ h => Bimod.hom_ext _ _ h) fun _ _ => rfl

scoped instance linear : Linear k (Bimod M N) where
  homModule := homModule k M N
  smul_comp _ _ _ r f g := Bimod.hom_ext _ _ (Linear.smul_comp _ _ _ r f.hom g.hom)
  comp_smul _ _ _ f r g := Bimod.hom_ext _ _ (Linear.comp_smul _ _ _ f.hom r g.hom)

scoped instance forgetLinear : (U).Linear k where map_smul := by intros; rfl

end

variable (A)
local notation "U" => Bimod.forget (Mon.mk A) (B := Mon.mk A)

local instance (M N : Modules A) : Epi (Functor.LaxMonoidal.μ (U) M N) :=
  inferInstanceAs (Epi (q M N))

scoped instance monoidalPreadditive : MonoidalPreadditive (Modules A) :=
  monoidalPreadditiveOfEpiTensorators (U)

scoped instance monoidalLinear (k : Type*) [CommSemiring k] [Linear k C]
    [MonoidalLinear k C] : MonoidalLinear k (Modules A) :=
  monoidalLinearOfEpiTensorators (U) k

end CatLib.BimoduleCenter
