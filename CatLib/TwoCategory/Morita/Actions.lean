/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:57:45 +08:00
-/
module

public import CatLib.TwoCategory.Morita.Evaluation
public import CatLib.TwoCategory.Gray.End
public import CatLib.TensorCategory.Module.BimoduleFunctors
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-! # A commuting right action from a pseudofunctor out of a delooping

With left modules, a pseudofunctor `Mod(A) ⥤ᵖ Mod(C)` evaluates to a
`(C,A)`-bimodule. The action on the right is literal evaluation of the
images of the right translations of the regular module.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Morita
open CategoryTheory Bicategory Pseudofunctor StrongTrans
universe w v u t d e
variable {k : Type w} [Field k] {A : Type t} [Category.{v} A] [MonoidalCategory A]
    {C : Type e} [Category.{d} C] [Abelian C] [Linear k C] [MonoidalCategory C]

/-- Weak right actions in the bicategory of left `C`-modules. -/
abbrev Actions (k : Type w) [Field k] (C : Type e) [Category.{d} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] (A : Type t) [Category.{v} A] [MonoidalCategory A] :=
  MonoidalSingleObj A ⥤ᵖ ModCat.{d,u} k C

namespace Actions
set_option backward.isDefEq.respectTransparency false
attribute [local instance] endofunctorMonoidalCategory
local notation "pt" => MonoidalSingleObj.star A
variable (P : Actions.{w,v,u,t,d,e} k C A)

/-- The object carrying the left action. -/
abbrev base : ModCat.{d,u} k C := P.obj pt

/-- Forget right exactness on the endomorphisms of a module category. -/
def underlying (M : ModCat.{d,u} k C) : EndMonoidal M ⥤ ModuleFunctor C M M :=
  (rightExactModuleFunctor C M M k).ι

instance (M : ModCat.{d,u} k C) : (underlying M).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := fun f Y => by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl
    μIso_hom_natural_right := fun X f => by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl
    associativity := fun X Y Z => by
      simp only [Iso.refl_hom, MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
        Category.comp_id, Category.id_comp]
      rfl
    left_unitality := fun _ => by
      simp only [Iso.refl_hom, MonoidalCategory.id_whiskerRight, Category.id_comp]
      rfl
    right_unitality := fun _ => by
      simp only [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      rfl }

section
variable {D : Type*} [Bicategory D] (F : MonoidalSingleObj A ⥤ᵖ D)

/-- Read the monoidal action from a pseudofunctor on the delooping.
Its tensorator is the inverse of the compositor. -/
def loop : A ⥤ EndMonoidal (F.obj pt) := F.mapFunctor pt pt

instance : (loop F).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := (F.mapId (MonoidalSingleObj.star A)).symm
  μIso := fun f g => (F.mapComp f g).symm
  μIso_hom_natural_left := fun {f g} η h => by
    unfold loop
    dsimp only [PrelaxFunctor.mapFunctor, Iso.symm_hom]
    erw [F.map₂_whisker_right, Iso.inv_hom_id_assoc]
    rfl
  μIso_hom_natural_right := fun {f g} h η => by
    unfold loop
    dsimp only [PrelaxFunctor.mapFunctor, Iso.symm_hom]
    erw [F.map₂_whisker_left, Iso.inv_hom_id_assoc]
    rfl
  associativity := fun f g h => by
    unfold loop
    dsimp only [PrelaxFunctor.mapFunctor, Iso.symm_hom]
    erw [F.map₂_associator, Iso.inv_hom_id_assoc, ← Category.assoc, ← comp_whiskerRight,
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    rfl
  left_unitality := fun f => by
    unfold loop
    dsimp only [PrelaxFunctor.mapFunctor, Iso.symm_hom]
    erw [F.map₂_left_unitor, Iso.inv_hom_id_assoc, ← Category.assoc, ← comp_whiskerRight,
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    rfl
  right_unitality := fun f => by
    unfold loop
    dsimp only [PrelaxFunctor.mapFunctor, Iso.symm_hom]
    erw [F.map₂_right_unitor, Iso.inv_hom_id_assoc, ← Category.assoc, ← whiskerLeft_comp,
      Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
    rfl }

end

/-- The right translation by `a` is the left module endofunctor `P(a)`. -/
def translations : A ⥤ ModuleFunctor C P.base P.base :=
  loop P ⋙ underlying P.base

instance : P.translations.Monoidal := by
  unfold translations
  infer_instance

/-- The commuting right action given by right translations. -/
@[instance_reducible] def rightAction : MonoidalCategory.MonoidalRightAction A P.base :=
  BimoduleCategory.rightAction P.translations

/-- The comparison interchanging the left and right actions comes from
the module functor structure on each translation. -/
@[instance_reducible] def bimodule :
    letI := P.rightAction
    BimoduleCategory C A P.base :=
  BimoduleCategory.ofTranslations P.translations

end Actions

section
variable (k : Type w) [Field k] (B : Type u) [Category.{v} B] [MultifusionCategory k B]
    {D : Type*} [Bicategory D] (F : ModCat.{v,u} k B ⥤ᵖ D)

/-- The tensor functor of right translations on the image of the regular object. -/
def rightTranslations : B ⥤ EndMonoidal (F.obj (ModCat.regular k B)) :=
  Actions.loop ((evaluation k B D).obj F)

instance : (rightTranslations k B F).Monoidal :=
  inferInstanceAs (Actions.loop ((evaluation k B D).obj F)).Monoidal

/-- For a biequivalence the image of the regular module realizes the
source tensor category as its endomorphism category in the target. -/
instance [h : IsBiequivalence F] : (rightTranslations k B F).IsEquivalence := by
  let := h.onHom (ModCat.regular k B) (ModCat.regular k B)
  exact inferInstanceAs ((ModCat.regularEnd k B).functor ⋙
    F.mapFunctor (ModCat.regular k B) (ModCat.regular k B)).IsEquivalence

/-- The tensor equivalence witnessing the Morita implication. -/
def tensorEquivalence [IsBiequivalence F] :
    B ≌ EndMonoidal (F.obj (ModCat.regular k B)) :=
  (rightTranslations k B F).asEquivalence

instance [IsBiequivalence F] : (tensorEquivalence k B F).functor.Monoidal :=
  inferInstanceAs (rightTranslations k B F).Monoidal

/-- The same image generates the whole target by 2-condensations. -/
theorem generates [IsAlgClosed k] [CharZero k] [h : IsBiequivalence F] :
    Generates (F.obj (ModCat.regular k B)) :=
  ((ModCat.condensationEmbedding k B).comp
    (CondensationEmbedding.ofBiequivalence ⟨F, h⟩)).generates

open MonoidalCategory MonoidalRightAction
variable {E : Type e} [Category.{d} E] [Abelian E] [Linear k E] [MonoidalCategory E]
    (H : ModCat.{v,u} k B ⥤ᵖ ModCat.{d,t} k E)

/-- Evaluation in the bicategory of left `E`-modules gives a commuting
right `B`-action, with all mixed coherence equations. -/
abbrev imageAction : Actions.{w,v,t,u,d,e} k E B :=
  (evaluation k B (ModCat.{d,t} k E)).obj H

/-- Compute that action on an object of the image of the regular module. -/
theorem imageAction_obj (m : (imageAction k B H).base) (b : B) :
    letI := (imageAction k B H).rightAction
    m ⊙ᵣ b = (H.map ((ModCat.regularEnd k B).functor.obj b)).obj.toFunctor.obj m := rfl
end
end CatLib.TwoCategory.Morita
