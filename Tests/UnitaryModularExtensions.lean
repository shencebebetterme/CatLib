/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:39:21 +08:00
-/
import CatLib.FusionCategory.ModularExtension.Minimal.UnitaryCount

/-! The marked sixteen-fold count is independent of both universe levels. -/

open CategoryTheory CatLib CatLib.TensorCategory
universe u v w z

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B]

example {D : Type w} [Category.{z} D] [Preadditive D] [Linear ℂ D]
    [MonoidalCategory D] [BraidedCategory D] (e : LinearBraidedEquivalence ℂ D B)
    (U : ModularExtension B) (V : ModularExtension D) :
    Mext.precompEquiv e U.cls = V.cls ↔ LinearBraidedEquivalence.Over ℂ (e.equiv.functor ⋙ U.ι) V.ι :=
  Mext.precomp_apply_eq_iff e U V

variable [AdmitsFusion ℂ B] [DaggerCategory B] [DaggerLinear B] [IsUnitaryBraidedFusion B]

example (h : IsSlightlyDegenerate ℂ B) : Nat.card (Mext B) = 16 :=
  card_mext_eq_sixteen_of_isSlightlyDegenerate h

example [RightRigidCategory B] (θ : 𝟭 B ≅ 𝟭 B) (h : IsSuperModular B θ) :
    Nat.card (Mext B) = 16 :=
  card_mext_eq_sixteen θ h
