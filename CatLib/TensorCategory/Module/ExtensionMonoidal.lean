/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:13:20 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExtensionLift

/-! # Tensor coherence for extension of module endofunctors -/

@[expose] public section
noncomputable section
namespace CatLib.ExtensionLift
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] endofunctorMonoidalCategory
open Functor.LaxLeftLinear Functor.LeftLinear
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {A B M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} M] [Category.{v} N]
    [MonoidalCategory A] [MonoidalCategory B]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [MonoidalLeftAction A M] [MonoidalLeftAction B N]
    (i : A ⥤ B) [i.Monoidal]

variable (I : letI := RestrictAction.action i N; RightExactModuleFunctor A M N k)
local notation "D" => DualModuleCategory A M k
local notation "E" => DualModuleCategory B N k
set_option quotPrecheck false
local notation "J" => (letI := RestrictAction.action i N; I.obj.toFunctor)
variable [(orbit i I).IsEquivalence]
local notation "R" => orbit i I
local notation "L" => lift i I
local notation "v₀" => atSlice i I
local notation "μ₀" => mul i I
local notation "ε₀" => unit i I
local notation "P" => fun X : DualModuleCategory A M k => ((L).obj X).unmop.obj.toFunctor

/-- The extension of endofunctors is strong monoidal. -/
instance monoidal : (L).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := ε₀
    μIso := μ₀
    μIso_hom_natural_left := by
      intro X Y f Z
      apply hom_ext i I
      intro m
      apply (cancel_mono (v₀ (Y ⊗ Z) m).hom).mp
      change (((L).map f).unmop.hom.hom.app (((P) Z).obj ((J).obj m)) ≫
        (μ₀ Y Z).hom.unmop.hom.hom.app ((J).obj m)) ≫ _ =
        ((μ₀ X Z).hom.unmop.hom.hom.app ((J).obj m) ≫
          ((L).map (f ▷ Z)).unmop.hom.hom.app ((J).obj m)) ≫ _
      rw [Category.assoc,Category.assoc,mul_app,natural,← Category.assoc,
        ← ((L).map f).unmop.hom.hom.naturality (v₀ Z m).hom,Category.assoc,
        natural,← Category.assoc,← Category.assoc,mul_app]
      rfl
    μIso_hom_natural_right := by
      intro X Y Z f
      apply hom_ext i I
      intro m
      apply (cancel_mono (v₀ (Z ⊗ Y) m).hom).mp
      change ((((P) Z).map (((L).map f).unmop.hom.hom.app ((J).obj m))) ≫
        (μ₀ Z Y).hom.unmop.hom.hom.app ((J).obj m)) ≫ _ =
        ((μ₀ Z X).hom.unmop.hom.hom.app ((J).obj m) ≫
          ((L).map (Z ◁ f)).unmop.hom.hom.app ((J).obj m)) ≫ _
      rw [Category.assoc,Category.assoc,mul_app,natural,← Category.assoc,
        ← CategoryTheory.Functor.map_comp,natural,CategoryTheory.Functor.map_comp,
        Category.assoc,natural_obj,← Category.assoc,← Category.assoc,mul_app]
      rfl
    associativity := by
      intro X Y Z
      apply hom_ext i I
      intro m
      apply (cancel_mono (v₀ (X ⊗ Y ⊗ Z) m).hom).mp
      change ((μ₀ X Y).hom.unmop.hom.hom.app (((P) Z).obj ((J).obj m)) ≫
        (μ₀ (X ⊗ Y) Z).hom.unmop.hom.hom.app ((J).obj m) ≫
          ((L).map (α_ X Y Z).hom).unmop.hom.hom.app ((J).obj m)) ≫ _ =
        (𝟙 _ ≫ ((P) X).map ((μ₀ Y Z).hom.unmop.hom.hom.app ((J).obj m)) ≫
          (μ₀ X (Y ⊗ Z)).hom.unmop.hom.hom.app ((J).obj m)) ≫ _
      simp only [Category.assoc,Category.id_comp,natural,mul_app]
      change _ ≫ _ ≫ (v₀ ((X ⊗ Y) ⊗ Z) m).hom ≫ (J).map (𝟙 _) = _
      rw [CategoryTheory.Functor.map_id,Category.comp_id,mul_app,← Category.assoc,
        ← (μ₀ X Y).hom.unmop.hom.hom.naturality (v₀ Z m).hom,Category.assoc,
        mul_app]
      conv_rhs => rw [← Category.assoc,← CategoryTheory.Functor.map_comp,mul_app,
        CategoryTheory.Functor.map_comp,Category.assoc]
      rfl
    left_unitality := by
      intro X
      apply hom_ext i I
      intro m
      apply (cancel_mono (v₀ X m).hom).mp
      change 𝟙 _ ≫ (v₀ X m).hom =
        ((ε₀).hom.unmop.hom.hom.app (((P) X).obj ((J).obj m)) ≫
        (μ₀ (𝟙_ (D)) X).hom.unmop.hom.hom.app ((J).obj m) ≫
          ((L).map (λ_ X).hom).unmop.hom.hom.app ((J).obj m)) ≫ _
      rw [Category.id_comp,Category.assoc,Category.assoc,natural]
      change _ = _ ≫ _ ≫ _ ≫ (J).map (𝟙 _)
      rw [CategoryTheory.Functor.map_id,Category.comp_id,mul_app,← Category.assoc,
        ← (ε₀).hom.unmop.hom.hom.naturality (v₀ X m).hom,Category.assoc,unit_app]
      erw [Category.comp_id]
      rfl
    right_unitality := by
      intro X
      apply hom_ext i I
      intro m
      apply (cancel_mono (v₀ X m).hom).mp
      change 𝟙 _ ≫ (v₀ X m).hom =
        (((P) X).map ((ε₀).hom.unmop.hom.hom.app ((J).obj m)) ≫
        (μ₀ X (𝟙_ (D))).hom.unmop.hom.hom.app ((J).obj m) ≫
          ((L).map (ρ_ X).hom).unmop.hom.hom.app ((J).obj m)) ≫ _
      rw [Category.id_comp,Category.assoc,Category.assoc,natural]
      change _ = _ ≫ _ ≫ _ ≫ (J).map (𝟙 _)
      rw [CategoryTheory.Functor.map_id,Category.comp_id,mul_app,← Category.assoc,
        ← CategoryTheory.Functor.map_comp,unit_app]
      erw [CategoryTheory.Functor.map_id,Category.id_comp]
      rfl }

end CatLib.ExtensionLift
