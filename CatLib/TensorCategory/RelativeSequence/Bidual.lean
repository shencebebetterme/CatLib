/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:27:30 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Duality

/-! # Involutivity on the common module category -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace RelativeSequence
open MonoidalOpposite DualModuleCategory Functor.LaxMonoidal
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
attribute [local instance] endofunctorMonoidalCategory

variable (k : Type*) [Field k] {A B : Type*} [Category* A] [Category* B]
  [MonoidalCategory A] [RigidCategory A] [MonoidalCategory B] (F : A ⥤ B) [F.Monoidal]
  (W : Type*) [Category* W] [Abelian W] [Linear k W] [MonoidalLeftAction B W]
  [∀ X : B, (actionLeft W X).Linear k]

/-- Restrict along F, then dualize the restriction. After the canonical
bidual comparison the resulting action on W is the original F-action.
This applies to both arrows, including a nonrigid target of F. -/
def recover :
    letI := RestrictAction.action F W
    letI (X : A) : (actionLeft W X).Linear k :=
      inferInstanceAs ((actionLeft W (F.obj X)).Linear k)
    letI := RestrictAction.action (dualTensorFunctor k F W) W
    doubleDualAction k A W ⋙ dualTensorFunctor k (dualTensorFunctor k F W) W ⋙
      toEnd k (DualModuleCategory B W k) W ≅ F ⋙ curriedActionMop B W := by
  letI := RestrictAction.action F W
  letI (X : A) : (actionLeft W X).Linear k :=
    inferInstanceAs ((actionLeft W (F.obj X)).Linear k)
  letI := RestrictAction.action (dualTensorFunctor k F W) W
  exact Iso.refl _

theorem recover_monoidal :
    letI := RestrictAction.action F W
    letI (X : A) : (actionLeft W X).Linear k :=
      inferInstanceAs ((actionLeft W (F.obj X)).Linear k)
    letI := RestrictAction.action (dualTensorFunctor k F W) W
    (recover k F W).hom.IsMonoidal := by
  let := RestrictAction.action F W
  let (X : A) : (actionLeft W X).Linear k :=
    inferInstanceAs ((actionLeft W (F.obj X)).Linear k)
  let := RestrictAction.action (dualTensorFunctor k F W) W
  constructor
  · apply Quiver.Hom.unmop_inj
    ext w
    change ((𝟙 _ ≫ 𝟙 _) ≫ (λₗ[A] w).inv) ≫ 𝟙 _ = (λₗ[B] w).inv ≫ ε F ⊵ₗ w
    simp only [Category.id_comp,Category.comp_id]
    rfl
  · intro X Y
    simp only [show (recover k F W).hom = 𝟙 _ from rfl, NatTrans.id_app,
      id_tensorHom_id,Category.comp_id,Category.id_comp]
    apply Quiver.Hom.unmop_inj
    ext w
    change (𝟙 _ ≫ 𝟙 _) ≫ (αₗ X Y w).inv =
      (αₗ (F.obj X) (F.obj Y) w).inv ≫ μ F X Y ⊵ₗ w
    simp only [Category.id_comp]
    rfl

/-- Recovery also respects the lineator against every original
module endofunctor. -/
theorem recover_lineator (X : A) (P : DualModuleCategory B W k) (w : W) :
    letI := RestrictAction.action F W
    letI (X : A) : (actionLeft W X).Linear k :=
      inferInstanceAs ((actionLeft W (F.obj X)).Linear k)
    let H := dualTensorFunctor k (dualTensorFunctor k F W) W
    let J := (H.obj ((doubleDualAction k A W).obj X)).unmop.obj
    letI := RestrictAction.action (dualTensorFunctor k F W) W
    μₗ J.toFunctor P w = δₗ P.unmop.obj.toFunctor (F.obj X) w := by
  let := RestrictAction.action F W
  let R := RestrictAction.restrict F P.unmop.obj
  change δₗ R.toFunctor X w = _
  apply (cancel_epi (μₗ P.unmop.obj.toFunctor (F.obj X) w)).mp
  rw [Functor.LeftLinear.μₗ_comp_δₗ]
  exact Functor.LeftLinear.μₗ_comp_δₗ R.toFunctor X w

end RelativeSequence
end CatLib
