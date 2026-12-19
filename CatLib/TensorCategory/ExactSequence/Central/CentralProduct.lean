/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:07:39 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.CentralStrength

/-! # The central tensorator and the relative product over the induced algebra -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalEM
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Limits TensorFunctor
universe v
variable {C D : Type*} [Category.{v} C] [Category.{v} D] [MonoidalCategory C] [MonoidalCategory D]
set_option maxHeartbeats 600000

variable {F : C ⥤ D} {R : D ⥤ C} (a : F ⊣ R) [F.Monoidal] [R.LaxMonoidal] [a.IsMonoidal]
attribute [local instance] MonoidalKleisli.ofAdjunction
local notation "T" => a.toMonad
local notation "K" => Monad.comparison a
local notation "M" => Mon.X (inducedUnitAlgebra a)
local notation "P" => rightModuleMonad (M)
variable [ProjectionFormula a]
attribute [local instance] centralMonad central_monoidal central_strength
open Functor.OplaxMonoidal Functor.Monoidal
set_option quotPrecheck false
local notation "s" => (centralIso a).hom
local notation "c" => (TensorFunctor.centralUnit a).half
set_option backward.isDefEq.respectTransparency false

variable (X Y : C)

theorem right_canonical :
    rs a X Y = ((α_ X (M) Y).hom ≫ X ◁ ((c).β Y).hom) ≫ (α_ X Y (M)).inv := by
  let : IsIso (ls a X Y) := by rw [left_canonical]; infer_instance
  rw [← left_canonical,← exchange_canonical]
  change _ = (rs a X Y ≫ inv (ls a X Y)) ≫ ls a X Y
  rw [assoc,IsIso.inv_hom_id,comp_id]

/-- The lax tensor map moves the inner copy of the algebra across Y
and multiplies the two copies. -/
theorem central_tensor :
    μ (P).toFunctor X Y =
      (α_ (X ⊗ (M)) Y (M)).inv ≫
      (((α_ X (M) Y).hom ≫ X ◁ ((c).β Y).hom) ≫ (α_ X Y (M)).inv) ▷ (M) ≫
      (α_ (X ⊗ Y) (M) (M)).hom ≫ (X ⊗ Y) ◁ MonObj.mul (X := (M)) := by
  rw [← tensor_factor (P) X Y]
  change ls a ((P).obj X) Y ≫ (P).map (rs a X Y) ≫ (P).μ.app _ = _
  rw [left_canonical,right_canonical]
  rfl

variable [HasReflexiveCoequalizers C] [Polyad.TensorExact C]
attribute [local instance] exact_monad
open scoped TensorFunctor

/-- The universal bilinear quotient is the ordinary relative product over
the induced central algebra, using its own multiplication and crossing. -/
theorem relative_product (A B : RightModules (M)) :
    ReflexiveQuotient (A.a ▷ B.A)
      ((α_ A.A (M) B.A).hom ≫ A.A ◁ CentralMonObj.leftAction (RightModules.action B))
      (q A B) := by
  have h := balanced A B
  erw [exchange_canonical a,assoc,← whiskerLeft_comp] at h
  exact h

end CatLib.MonoidalEM
