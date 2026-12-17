/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:00:03 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Rep.Delooping
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-! # Intertwiners and modifications after delooping

The lineator supplies the inverse naturality comparison of the
pseudonatural transformation. Modifications are exactly module
transformations, as can be tested at the unique object.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed.WeakAction
open CategoryTheory Pseudofunctor StrongTrans MonoidalCategory MonoidalOpposite
open Functor.OplaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u v t
variable {k : Type u} [Field k] {A : Type t} [Category.{v} A] [MonoidalCategory A]
    {M N : WeakAction k A} (F : M ⟶ N)
local notation "U" => F.obj.toFunctor
local notation "pt" => MonoidalSingleObj.star Aᴹᵒᵖ

/-- Every intertwiner defines a strong transformation of pseudofunctors. -/
def strong : M.deloop ⟶ N.deloop where
  app _ := underlying F
  naturality f := (intertwine F (unmop f)).symm
  naturality_naturality η := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    exact funext (δₗ_naturality_left (U) η.unmop)
  naturality_id _ := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    refine funext fun (m : M) => ?_
    change δₗ (U) (𝟙_ A) m ≫ (λₗ[A] ((U).obj m)).hom = (U).map (λₗ[A] m).hom ≫ 𝟙 _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, δₗ_unitality_hom]
  naturality_comp f g := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    refine funext fun (m : M) => ?_
    let a := unmop g
    let b := unmop f
    change δₗ (U) (a ⊗ b) m ≫ (αₗ a b ((U).obj m)).hom =
      (U).map (αₗ a b m).hom ≫ 𝟙 _ ≫ δₗ (U) a (b ⊙ₗ m) ≫ 𝟙 _ ≫ a ⊴ₗ δₗ (U) b m ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp, Category.comp_id, δₗ_associativity]

variable (M N)

/-- The functor from intertwiners and their morphisms to strong
transformations and modifications. -/
def onIntertwiners : (M ⟶ N) ⥤ (M.deloop ⟶ N.deloop) where
  obj F := strong F
  map {F G} t := ⟨{
    app _ := ObjectProperty.homMk t.hom.hom
    naturality f := by
      change _ ≫ (intertwine G (unmop f)).inv = (intertwine F (unmop f)).inv ≫ _
      rw [Iso.comp_inv_eq, Category.assoc, eq_comm, Iso.inv_comp_eq]
      symm
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      exact funext (modification t (unmop f)) }⟩
  map_id _ := by apply StrongTrans.homCategory.ext; intro; rfl
  map_comp _ _ := by apply StrongTrans.homCategory.ext; intro; rfl

instance : (onIntertwiners M N).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (congrArg (fun t => (t.as.app pt).hom) h))

instance : (onIntertwiners M N).Full where
  map_surjective {F G} t := by
    let η : F.obj.toFunctor ⟶ G.obj.toFunctor := (t.as.app pt).hom
    have comm : IsModuleNatTrans A η := by
      intro a m
      have e := t.as.naturality (a := pt) (b := pt) (mop a)
      change _ ≫ (intertwine G a).inv = (intertwine F a).inv ≫ _ at e
      rw [Iso.comp_inv_eq, Category.assoc, eq_comm, Iso.inv_comp_eq] at e
      exact congrArg (fun i => i.hom.app m) e.symm
    refine ⟨ObjectProperty.homMk ⟨η, comm⟩, ?_⟩
    apply StrongTrans.homCategory.ext
    intro x
    cases x
    rfl

end CatLib.TwoCategory.Pointed.WeakAction
