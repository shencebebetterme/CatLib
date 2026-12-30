/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:39:21 +08:00
-/
import CatLib.FusionCategory.ModularExtension.Minimal.UnitaryCount

/-! Marked extensions and their Hilbert lifts in independent universes. -/

open CategoryTheory CatLib CatLib.TensorCategory CatLib.GradedHilbert
universe u v w z

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B]

example {D : Type w} [Category.{z} D] [Preadditive D] [Linear ℂ D]
    [MonoidalCategory D] [BraidedCategory D] (e : LinearBraidedEquivalence ℂ D B)
    (U : ModularExtension B) (V : ModularExtension D) :
    Mext.precompEquiv e U.cls = V.cls ↔ LinearBraidedEquivalence.Over ℂ (e.equiv.functor ⋙ U.ι) V.ι :=
  Mext.precomp_apply_eq_iff e U V

example {D : Type w} [Category.{z} D] [Preadditive D] [Linear ℂ D]
    [MonoidalCategory D] [BraidedCategory D] (e : LinearBraidedEquivalence ℂ D B)
    (x : Mext B) :
    Mext.forget (Mext.precompEquiv e x) = MinimalMext.precompEquiv e (Mext.forget x) :=
  Mext.forget_precomp e x

example {D : Type w} [Category.{z} D] [Preadditive D] [Linear ℂ D]
    [MonoidalCategory D] [BraidedCategory D] (e : LinearBraidedEquivalence ℂ D B)
    (x : MinimalMext B) :
    (∃! y : Mext D, Mext.forget y = MinimalMext.precompEquiv e x) ↔ x.IsUnitarizable :=
  (Mext.existsUnique_iff _).trans (MinimalMext.isUnitarizable_precomp e x)

variable [AdmitsFusion ℂ B]

example {D : Type w} [Category.{z} D] [Preadditive D] [Linear ℂ D]
    [MonoidalCategory D] [BraidedCategory D] {i : B ⥤ D} [i.Braided]
    (m : IsMinimalExtension i) (s : IsSlightlyDegenerate ℂ B) :
    (∃ U : ModularExtension B, LinearBraidedEquivalence.Over ℂ i U.ι) ↔
      Nonempty (UnitaryModel B) :=
  m.exists_modularExtension_iff.trans (m.unitaryModel_iff s)

example (s : IsSlightlyDegenerate ℂ B) :
    Function.Bijective (Mext.forget (B := B)) ↔ Nonempty (Mext B) :=
  (Mext.forget_bijective_iff s).trans (Mext.nonempty_iff s).symm

variable [DaggerCategory B] [DaggerLinear B]

example [IsUnitaryFusion B] (h : IsSlightlyDegenerate ℂ B) : Nat.card (Mext B) = 16 :=
  card_mext_eq_sixteen_of_isSlightlyDegenerate h

example [IsUnitaryBraidedFusion B] [RightRigidCategory B] (θ : 𝟭 B ≅ 𝟭 B) (h : IsSuperModular B θ) :
    Nat.card (Mext B) = 16 :=
  card_mext_eq_sixteen θ h
