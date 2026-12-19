/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:43:20 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaTransport
public import CatLib.TensorCategory.Module.DualCenterTensor
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility
public import CatLib.CategoryTheory.Monoidal.Isomorphic

/-! # Central translations under a module equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N] (T : ModuleEquivalence C M N)
local notation "U" => T.inverse.toModuleFunctor
local notation "F" => T.toModuleFunctor
local notation "W" => CategoryTheory.Equivalence.functor (congr T T)
local notation "E" => T.toFunctor.asEquivalence

/-- The comparison uses the inverse counit followed by the lineator of T. -/
def conjugateTranslation (Z : Center C) :
    centralTranslation (M := N) Z ≅ (W).obj (centralTranslation Z) :=
  (cancelSource (U) (F) T.counitIso (centralTranslation Z)).symm ≪≫
    (precompose (U) N).mapIso (centralTranslationCrossing Z (F)) ≪≫
    (compAssoc (U) (centralTranslation Z) (F)).symm

theorem conjugateTranslation_app (Z : Center C) (n : N) :
    (conjugateTranslation T Z).hom.hom.app n =
      Z.1 ⊴ₗ (E).counitIso.inv.app n ≫ μₗ T.toFunctor Z.1 ((E).inverse.obj n) := by
  simp only [conjugateTranslation,Iso.trans_hom,Iso.symm_hom,comp_app,cancelSource_inv_app]
  change _ ≫ μₗ T.toFunctor Z.1 ((E).inverse.obj n) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

private theorem triangle (e : M ≌ N) (t : M) :
    e.counitIso.inv.app (e.functor.obj t) ≫ e.functor.map (e.unitIso.inv.app t) = 𝟙 _ := by
  simp

theorem conjugateTranslation_tensor (Z Y : Center C) (n : N) :
    let R := (E).inverse.obj n
    let P := T.toFunctor.obj (Y.1 ⊙ₗ R)
    (αₗ Z.1 Y.1 n).inv ≫ (conjugateTranslation T (Z ⊗ Y)).hom.hom.app n =
      Z.1 ⊴ₗ (conjugateTranslation T Y).hom.hom.app n ≫
      (conjugateTranslation T Z).hom.hom.app P ≫
      T.toFunctor.map (Z.1 ⊴ₗ (E).unitIso.inv.app (Y.1 ⊙ₗ R)) ≫
      T.toFunctor.map (αₗ Z.1 Y.1 R).inv := by
  dsimp only
  simp only [conjugateTranslation_app,Center.tensor_fst,actionHomRight_comp,Category.assoc]
  rw [← μₗ_naturality_right_assoc,← actionHomRight_comp_assoc Z.1 ((E).counitIso.inv.app _),
    show (E).counitIso.inv.app (T.toFunctor.obj (Y.1 ⊙ₗ (E).inverse.obj n)) ≫
      T.toFunctor.map ((E).unitIso.inv.app (Y.1 ⊙ₗ (E).inverse.obj n)) = 𝟙 _ from triangle (E) _,
    actionHomRight_id,Category.id_comp]
  dsimp only [Functor.id_obj]
  rw [μₗ_associativity_inv]
  have w := actionAssocIso_inv_naturality (𝟙 Z.1) (𝟙 Y.1) ((E).counitIso.inv.app n)
  simp only [id_actionHom,id_tensorHom_id] at w
  erw [← Category.assoc,← Category.assoc (Z.1 ⊴ₗ _),w]
  rfl

open DualModuleCategory
variable (k : Type*) [Field k] [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [∀ X : C, (actionLeft M X).Linear k] [∀ X : C, (actionLeft N X).Linear k]
    [∀ X : C, PreservesFiniteColimits (actionLeft M X)]
    [∀ X : C, PreservesFiniteColimits (actionLeft N X)] [T.toFunctor.Linear k]
local notation "J" => centerAction C M k ⋙ Center.forget (DualModuleCategory C M k)
local notation "L" => centerAction C N k ⋙ Center.forget (DualModuleCategory C N k)
local notation "B" => CategoryTheory.Equivalence.functor (ModuleEquivalence.dualEquivalence k T)

/-- Conjugating the central action is monoidally isomorphic to the central
action on the new module category. -/
theorem conjugate_action : MonoidallyIsomorphic (L) ((J) ⋙ B) := by
  let i : (L) ≅ (J) ⋙ B := NatIso.ofComponents
    (fun Z => (ObjectProperty.isoMk _ (conjugateTranslation T Z)).mop) (by
      intro Z Y f
      apply Quiver.Hom.unmop_inj
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext n
      change f.f ⊵ₗ n ≫ (conjugateTranslation T Y).hom.hom.app n =
        (conjugateTranslation T Z).hom.hom.app n ≫ T.toFunctor.map (f.f ⊵ₗ (E).inverse.obj n)
      rw [conjugateTranslation_app,conjugateTranslation_app,Category.assoc,
        ← μₗ_naturality_left,← action_exchange_assoc]
      rfl)
  refine ⟨i,isMonoidal_of_tensor i.hom ?_⟩
  intro Z Y
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext n
  let R := (E).inverse.obj n
  let P := T.toFunctor.obj (Y.1 ⊙ₗ R)
  change (𝟙 _ ≫ (αₗ Z.1 Y.1 n).inv) ≫ (conjugateTranslation T (Z ⊗ Y)).hom.hom.app n =
    (Z.1 ⊴ₗ (conjugateTranslation T Y).hom.hom.app n ≫ (conjugateTranslation T Z).hom.hom.app P) ≫
    (conjugationTensorIso T (centralTranslation Y) (centralTranslation Z)).hom.hom.app n ≫
      T.toFunctor.map (𝟙 _ ≫ (αₗ Z.1 Y.1 R).inv)
  rw [Category.id_comp,Category.id_comp,Category.assoc,conjugationTensorIso_app]
  exact conjugateTranslation_tensor T Z Y n

end CatLib.ModuleFunctor
