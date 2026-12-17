/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:00:37 +08:00
-/
module

public import CatLib.TwoCategory.Morita.Restriction

/-! # Eilenberg–Watts for modifications of module 2-functors

Restrict a pseudofunctor out of `ModCat k A` to its regular object and
the monoidal family of right translations. Restriction is fully faithful
on modifications, even when the target is an arbitrary bicategory.

Compare Décoppet, *The Morita Theory of Fusion 2-Categories*, Theorem
5.1.2. We use left modules, so the action on the image is on the right.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Morita
open CategoryTheory Bicategory Pseudofunctor StrongTrans
universe w v u
variable (k : Type w) [Field k] (A : Type u) [Category.{v} A] [MultifusionCategory k A]
    {D : Type*} [Bicategory D]

/-- The regular-object comparison sends a pseudofunctor `F` to the action
on `F(A)` obtained by applying `F` to the regular right translations. -/
def evaluation (D : Type*) [Bicategory D] :
    (ModCat.{v,u} k A ⥤ᵖ D) ⥤ᵖ (MonoidalSingleObj A ⥤ᵖ D) :=
  restrict (ModCat.embedding k A) D

@[simp] theorem evaluation_obj (F : ModCat.{v,u} k A ⥤ᵖ D) :
    ((evaluation k A D).obj F).obj (MonoidalSingleObj.star A) =
      F.obj (ModCat.regular k A) := rfl

/-- Right translation really acts by the represented module endofunctor. -/
theorem evaluation_map (F : ModCat.{v,u} k A ⥤ᵖ D) (X : A) :
    ((evaluation k A D).obj F).map (X := MonoidalSingleObj.star A)
      (Y := MonoidalSingleObj.star A) X =
        F.map ((ModCat.regularEnd k A).functor.obj X) := rfl

variable [IsAlgClosed k] [CharZero k]

/-- Every modification of the restrictions extends uniquely. -/
def evaluationFullyFaithful (F H : ModCat.{v,u} k A ⥤ᵖ D) :
    ((evaluation k A D).mapFunctor F H).FullyFaithful := by
  letI : Subsingleton (MonoidalSingleObj A) := inferInstanceAs (Subsingleton Unit)
  exact restrictionFullyFaithful (ModCat.embedding k A) (MonoidalSingleObj.star A)
    (ModCat.regular_condenses k A) F H

/-- Evaluation is a bijection on the actual modification types. -/
def evaluationEquiv {F H : ModCat.{v,u} k A ⥤ᵖ D} (η θ : F ⟶ H) :
    (η ⟶ θ) ≃ ((evaluation k A D).map η ⟶ (evaluation k A D).map θ) :=
  (evaluationFullyFaithful k A F H).homEquiv

/-- Equality on the single regular component detects equality of modifications. -/
theorem regular_ext {F H : ModCat.{v,u} k A ⥤ᵖ D} {η θ : F ⟶ H} {m n : η ⟶ θ}
    (e : m.as.app (ModCat.regular k A) = n.as.app (ModCat.regular k A)) : m = n :=
  modification_ext (ModCat.regular_condenses k A) e

/-- An equivariant isomorphism between the two restrictions lifts to
an isomorphism of the original transformations. -/
def liftIso {F H : ModCat.{v,u} k A ⥤ᵖ D} {η θ : F ⟶ H}
    (e : (evaluation k A D).map η ≅ (evaluation k A D).map θ) : η ≅ θ :=
  (evaluationFullyFaithful k A F H).preimageIso e

end CatLib.TwoCategory.Morita
