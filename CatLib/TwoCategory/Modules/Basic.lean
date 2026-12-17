/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:11:16 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Basic
public import CatLib.TensorCategory.Module.MoritaCoherence

/-! # The bicategory of finite semisimple module categories

For a linear monoidal category `C`, the objects of `ModCat k C` are
finite semisimple categories with a linear left action of `C`. The hom
category is CatLib's `RightExactModuleFunctor C M N k`. Every additive
linear module functor between these categories is right exact, and the
2-cells are precisely the module natural transformations.

We use the associators and unitors for module composition. Coherence
follows by forgetting to functors. See EGNO §§7.2, 7.11 and Douglas and
Reutter, *Fusion 2-categories and a state-sum invariant for 4-manifolds*,
§1.4.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Limits MonoidalCategory
universe v u w t

/-- A finite semisimple left module category over `C` is a 2-vector
space `M` equipped with a linear action `(X, m) ↦ X ⊙ₗ m`. -/
structure ModCat (k : Type w) [Field k] (C : Type t) [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] extends TwoVect.{v,u} k where
  [action : MonoidalLeftAction C carrier]
  [linearAction : LinearModuleCategory C carrier k]

namespace ModCat
variable {k : Type w} [Field k] {C : Type t} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C]

instance : CoeSort (ModCat.{v,u} k C) (Type u) := ⟨fun M => M.carrier⟩
attribute [instance] action linearAction

/-- Bundle a given action `C × M ⥤ M` on a finite semisimple category. -/
def of (k : Type w) [Field k] (C : Type t) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] (M : Type u) [Category.{v} M]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    (ss : ∀ m : M, IsFiniteSemisimple m) : ModCat.{v,u} k C where
  carrier := M
  semisimple := ss

instance : Quiver (ModCat.{v,u} k C) where
  Hom M N := RightExactModuleFunctor C M N k

variable {M N P : ModCat.{v,u} k C}

/-- An additive linear module functor gives a 1-cell `M ⟶ N` because
all objects of `M` are projective. -/
def homOf (F : ModuleFunctor C M N) [F.toFunctor.Additive] [F.toFunctor.Linear k] :
    M ⟶ N := by
  let (x : M) := projective_of_semisimple M.semisimple x
  exact ⟨F, (exact_of_all_projective F.toFunctor).2, inferInstance⟩

/-- The bicategory of modules with composition `F ≫ G` given by
`F.obj.comp G.obj` and whiskering by precomposition and postcomposition. -/
instance bicategory : Bicategory.{max v u, max v u t} (ModCat.{v,u} k C) where
  id M := 𝟙_ (RightExactModuleFunctor C M M k)
  comp {M _ _} F G := (RightExactModuleFunctor.postcompose M G).obj F
  homCategory M N := inferInstanceAs (Category (RightExactModuleFunctor C M N k))
  whiskerLeft {_ _ P} F _ _ η := (RightExactModuleFunctor.precompose P F).map η
  whiskerRight {M _ _} {_ _} η G := (RightExactModuleFunctor.postcompose M G).map η
  associator := RightExactModuleFunctor.compAssoc
  leftUnitor := RightExactModuleFunctor.idComp
  rightUnitor := RightExactModuleFunctor.compId
  whiskerLeft_id {_ _ P} F G := (RightExactModuleFunctor.precompose P F).map_id G
  whiskerLeft_comp {_ _ P} F _ _ _ η θ := (RightExactModuleFunctor.precompose P F).map_comp η θ
  id_whiskerLeft η := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (show η.hom.hom = 𝟙 _ ≫ η.hom.hom ≫ 𝟙 _ by simp))
  comp_whiskerLeft F G _ _ η := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (show Functor.whiskerLeft (F.obj.toFunctor ⋙ G.obj.toFunctor) η.hom.hom = 𝟙 _ ≫
      Functor.whiskerLeft (F.obj.toFunctor ⋙ G.obj.toFunctor) η.hom.hom ≫ 𝟙 _ by simp))
  id_whiskerRight {M _ _} F G := (RightExactModuleFunctor.postcompose M G).map_id F
  comp_whiskerRight {M _ _} {_ _ _} η θ G := (RightExactModuleFunctor.postcompose M G).map_comp η θ
  whiskerRight_id η := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (show η.hom.hom = 𝟙 _ ≫ η.hom.hom ≫ 𝟙 _ by simp))
  whiskerRight_comp η G H := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (show Functor.whiskerRight η.hom.hom (G.obj.toFunctor ⋙ H.obj.toFunctor) = 𝟙 _ ≫
      Functor.whiskerRight η.hom.hom (G.obj.toFunctor ⋙ H.obj.toFunctor) ≫ 𝟙 _ by simp))
  whisker_assoc F _ _ η H := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (Functor.whiskerRight_left F.obj.toFunctor η.hom.hom H.obj.toFunctor))
  whisker_exchange η θ := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (Functor.whiskerLeft_comp_whiskerRight η.hom.hom θ.hom.hom))
  pentagon F G H K := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (Functor.pentagon F.obj.toFunctor G.obj.toFunctor H.obj.toFunctor K.obj.toFunctor))
  triangle F G := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (Functor.triangle F.obj.toFunctor G.obj.toFunctor))

section
open Bicategory

@[simp] theorem id_obj (M : ModCat.{v,u} k C) :
    (𝟙 M : M ⟶ M).obj = ModuleFunctor.id C M := rfl

@[simp] theorem comp_obj (F : M ⟶ N) (G : N ⟶ P) :
    (F ≫ G).obj = F.obj.comp G.obj := rfl

@[simp] theorem whiskerLeft_hom (F : M ⟶ N) {G H : N ⟶ P} (η : G ⟶ H) :
    (F ◁ η).hom = ModuleFunctor.whiskerLeft F.obj η.hom := rfl

@[simp] theorem whiskerRight_hom {F G : M ⟶ N} (η : F ⟶ G) (H : N ⟶ P) :
    (η ▷ H).hom = ModuleFunctor.whiskerRight η.hom H.obj := rfl

end

instance additive (F : M ⟶ N) : F.obj.toFunctor.Additive :=
  rightExactFunctor_le_additiveFunctor M N _ F.property.1

instance functorLinear (F : M ⟶ N) : F.obj.toFunctor.Linear k := F.property.2

instance homPreadditive (M N : ModCat.{v,u} k C) : Preadditive (M ⟶ N) :=
  inferInstanceAs (Preadditive (RightExactModuleFunctor C M N k))

instance homLinear (M N : ModCat.{v,u} k C) : Linear k (M ⟶ N) :=
  inferInstanceAs (Linear k (RightExactModuleFunctor C M N k))

/-- Forgetting the module structure gives a faithful functor on each hom
category, taking `η : F ⟶ G` to `η.hom.hom`. -/
def forget (M N : ModCat.{v,u} k C) : (M ⟶ N) ⥤ (M.toTwoVect ⟶ N.toTwoVect) where
  obj F := ⟨F.obj.toFunctor, F.property⟩
  map η := ObjectProperty.homMk η.hom.hom

instance (M N : ModCat.{v,u} k C) : (forget M N).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext (congrArg (·.hom) h))

instance (M N : ModCat.{v,u} k C) : (forget M N).Additive where map_add := by intros; rfl
instance (M N : ModCat.{v,u} k C) : (forget M N).Linear k where map_smul := by intros; rfl

/-- The components `η.hom.hom.app i.rep` on simple representatives
determine a module natural transformation. -/
theorem cell_ext {F G : M ⟶ N} {η θ : F ⟶ G}
    (h : ∀ i : SimpleClass M, η.hom.hom.app i.rep = θ.hom.hom.app i.rep) : η = θ :=
  (forget M N).map_injective (TwoVect.cell_ext h)

/-- The space `F ⟶ G` is a subspace of the ordinary transformation space. -/
instance finite_cells (F G : M ⟶ N) : Module.Finite k (F ⟶ G) :=
  Module.Finite.of_injective ((forget M N).mapLinearMap k (X := F) (Y := G))
    (forget M N).map_injective

/-- Both `η ↦ F ◁ η` and `η ↦ η ▷ F` are linear on module transformations. -/
instance locallyLinear : LocallyLinear k (ModCat.{v,u} k C) where
  whiskerLeft_add _ _ _ _ _ := rfl
  add_whiskerRight η θ F := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext m
    exact F.obj.toFunctor.map_add (f := η.hom.hom.app m) (g := θ.hom.hom.app m)
  whiskerLeft_smul _ _ _ _ _ := rfl
  smul_whiskerRight r η F := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext m
    exact F.obj.toFunctor.map_smul r (η.hom.hom.app m)

end ModCat
end CatLib.TwoCategory
