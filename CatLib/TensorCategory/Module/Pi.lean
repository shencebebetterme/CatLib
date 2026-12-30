/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:26:17 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Pi
public import CatLib.TensorCategory.Module.ModuleFunctors

/-! # Products of module categories

The action and both lineators of a product functor are defined on each
coordinate. The index type can be empty or infinite.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C I : Type*} [Category* C] [MonoidalCategory C]
    {M N : I → Type*} [∀ i, Category (M i)] [∀ i, Category (N i)]
    [∀ i, MonoidalLeftAction C (M i)] [∀ i, MonoidalLeftAction C (N i)]

instance piAction : MonoidalLeftAction C (∀ i, M i) where
  actionObj X m i := X ⊙ₗ m i
  actionHomLeft f m i := f ⊵ₗ m i
  actionHomRight X _ _ f i := X ⊴ₗ f i
  actionHom f g i := f ⊙ₗₘ g i
  actionAssocIso X Y m := CategoryTheory.Pi.isoMk fun i => αₗ X Y (m i)
  actionUnitIso m := CategoryTheory.Pi.isoMk fun i => λₗ[C] (m i)
  actionHom_def f g := funext fun i => actionHom_def f (g i)
  actionHomRight_id X m := funext fun i => actionHomRight_id X (m i)
  id_actionHomLeft X m := funext fun i => id_actionHomLeft X (m i)
  actionHom_comp f g h l := funext fun i => actionHom_comp f g (h i) (l i)
  actionAssocIso_hom_naturality f g h :=
    funext fun i => actionAssocIso_hom_naturality f g (h i)
  actionUnitIso_hom_naturality f :=
    funext fun i => actionUnitIso_hom_naturality (C := C) (f i)
  whiskerLeft_actionHomLeft X _ _ f m := funext fun i => whiskerLeft_actionHomLeft X f (m i)
  whiskerRight_actionHomLeft X f m := funext fun i => whiskerRight_actionHomLeft X f (m i)
  associator_actionHom X Y Z m := funext fun i => associator_actionHom X Y Z (m i)
  leftUnitor_actionHom X m := funext fun i => leftUnitor_actionHom X (m i)
  rightUnitor_actionHom X m := funext fun i => rightUnitor_actionHom X (m i)

instance piLeftLinear (F : ∀ i, M i ⥤ N i) [∀ i, (F i).LeftLinear C] :
    (Functor.pi F).LeftLinear C where
  μₗ X m i := μₗ (F i) X (m i)
  μₗ_naturality_left f m := funext fun i => μₗ_naturality_left (F i) f (m i)
  μₗ_naturality_right X _ _ f := funext fun i => μₗ_naturality_right (F i) X (f i)
  μₗ_associativity X Y m := funext fun i => μₗ_associativity (F i) X Y (m i)
  μₗ_unitality m := funext fun i => μₗ_unitality (C := C) (F i) (m i)
  δₗ X m i := δₗ (F i) X (m i)
  δₗ_naturality_left f m := funext fun i => δₗ_naturality_left (F i) f (m i)
  δₗ_naturality_right X _ _ f := funext fun i => δₗ_naturality_right (F i) X (f i)
  δₗ_associativity X Y m := funext fun i => δₗ_associativity (F i) X Y (m i)
  δₗ_unitality_inv m := funext fun i => δₗ_unitality_inv (C := C) (F i) (m i)
  μₗ_comp_δₗ X m := funext fun i => μₗ_comp_δₗ (F i) X (m i)
  δₗ_comp_μₗ X m := funext fun i => δₗ_comp_μₗ (F i) X (m i)

/-- The product of a family of module functors. -/
def ModuleFunctor.pi (F : ∀ i, ModuleFunctor C (M i) (N i)) :
    ModuleFunctor C (∀ i, M i) (∀ i, N i) where
  toFunctor := Functor.pi fun i => (F i).toFunctor

/-- Replace each coordinate of the product by a module-equivalent category. -/
def ModuleEquivalence.piCongr (e : ∀ i, ModuleEquivalence C (M i) (N i)) :
    ModuleEquivalence C (∀ i, M i) (∀ i, N i) where
  toModuleFunctor := ModuleFunctor.pi fun i => (e i).toModuleFunctor
  isEquivalence := inferInstanceAs (Functor.pi fun i => (e i).toFunctor).IsEquivalence

end CatLib
