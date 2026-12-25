/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:59:24 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.CentralComponents
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Uniqueness on the iterated components

The input maps of GHS (3.17) with one or two letters detect equality.
In particular, (3.19) determines the multiplication even before
imposing any monad laws.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
namespace Inputs

variable {C : Type u} {D : Type*} [Category.{v} C] [Category.{w} D] [MonoidalCategory D]
  {F : C ⥤ D} {n : ℕ} {P P' R R' Q : D}
variable [MonoidalCategory C] [F.Monoidal] (p : HopfDouble.Relative F)
open HopfDouble.Relative Functor.OplaxMonoidal

variable [RightRigidCategory D] {V W : D}

omit [MonoidalCategory C] [F.Monoidal] in
theorem injection_ext {f g : (p V).obj ⟶ Q}
    (h : ∀ X, injection p V X ≫ f = injection p V X ≫ g) : f = g := by
  apply (p V).hom_ext
  intro X
  apply (tensorLeftHomEquiv _ (F.obj X) (F.obj X)ᘁ _).symm.injective
  erw [mate_post, mate_post]
  exact h X

omit [MonoidalCategory C] [F.Monoidal] in
theorem injection_tensor_ext {f g : (p V).obj ⊗ W ⟶ Q}
    (h : ∀ X, injection p V X ▷ W ≫ f = injection p V X ▷ W ≫ g) : f = g := by
  apply (tensorRightHomEquiv _ W (Wᘁ) Q).injective
  apply injection_ext
  intro X
  apply (tensorRightHomEquiv _ W (Wᘁ) Q).symm.injective
  rw [tensorRightHomEquiv_symm_naturality, tensorRightHomEquiv_symm_naturality,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, h]

/-- The joint injection into the second iterate. -/
def joint (V : D) (X Y : C) :
    (F.obj X ⊗ F.obj Y)ᘁ ⊗ ((V ⊗ F.obj X) ⊗ F.obj Y) ⟶ (p (p V).obj).obj :=
  separate (F.obj X) (F.obj Y) ((V ⊗ F.obj X) ⊗ F.obj Y) ≫
    (F.obj Y)ᘁ ◁ ((α_ (F.obj X)ᘁ (V ⊗ F.obj X) (F.obj Y)).inv ≫
      injection p V X ▷ F.obj Y) ≫ injection p (p V).obj Y

omit [MonoidalCategory C] [F.Monoidal] in
theorem joint_ext {f g : (p (p V).obj).obj ⟶ Q}
    (h : ∀ X Y, joint p V X Y ≫ f = joint p V X Y ≫ g) : f = g := by
  apply (p (p V).obj).hom_ext
  intro Y
  apply injection_tensor_ext
  intro X
  apply (tensorLeftHomEquiv _ (F.obj Y) (F.obj Y)ᘁ _).symm.injective
  erw [tensorLeftHomEquiv_symm_naturality, mate_post,
    tensorLeftHomEquiv_symm_naturality, mate_post]
  have e := h X Y
  simp only [joint, separate, assoc, whiskerLeft_comp] at e
  simp only [cancel_epi] at e
  exact e

variable [LeftRigidCategory C]
local notation "T" => Adjunction.toMonad (HopfDouble.Relative.adjunction p)

theorem joint_mul (V : D) (X Y : C) :
    joint p V X Y ≫ (T).μ.app V =
      (δ F X Y)ᘁ ▷ _ ≫ (F.obj (X ⊗ Y))ᘁ ◁ r F V X Y ≫ injection p V (X ⊗ Y) := by
  rw [joint, assoc, assoc]
  exact multiplication_formula p V X Y

theorem unique_multiplication (V : D) :
    ∃! m : (p (p V).obj).obj ⟶ (p V).obj, ∀ X Y,
      joint p V X Y ≫ m =
        (δ F X Y)ᘁ ▷ _ ≫ (F.obj (X ⊗ Y))ᘁ ◁ r F V X Y ≫ injection p V (X ⊗ Y) := by
  refine ⟨(T).μ.app V, joint_mul p V, ?_⟩
  intro m hm
  exact joint_ext p (fun X Y => (hm X Y).trans (joint_mul p V X Y).symm)

end Inputs
end CatLib.DavydovYetter.Bar
