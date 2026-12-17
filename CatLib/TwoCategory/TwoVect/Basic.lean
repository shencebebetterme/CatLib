/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:55:35 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.RightExactFunctorSums
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple
public import CatLib.CategoryTheory.Semisimple.FiniteNaturalMaps
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing
public import CatLib.TwoCategory.Linear
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-! # The strict bicategory of finite semisimple linear categories

Use the full subcategory of right exact linear functors for each hom
category. Semisimplicity makes every additive linear functor exact.
Consequently all additive linear functors occur and every natural
transformation is a 2-cell.

See Douglas and Reutter, *Fusion 2-categories and a state-sum invariant
for 4-manifolds*, §1.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Limits
universe v u w

/-- A 2-vector space over `k` is a finite linear abelian category in
which every object is a finite biproduct of simple objects. -/
structure TwoVect (k : Type w) [Field k] where
  carrier : Type u
  [category : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear k carrier]
  [finite : FiniteAbelianCategory k carrier]
  semisimple (X : carrier) : IsFiniteSemisimple X

namespace TwoVect
variable {k : Type w} [Field k]
instance : CoeSort (TwoVect.{v,u} k) (Type u) := ⟨carrier⟩
attribute [instance] category abelian linear finite

/-- Bundle a finite semisimple category without changing its linear structure. -/
def of (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [FiniteAbelianCategory k C] (ss : ∀ X : C, IsFiniteSemisimple X) :
    TwoVect.{v,u} k where
  carrier := C
  semisimple := ss

/-- The underlying linear category of a multifusion category. -/
def ofMultifusion (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [MultifusionCategory k C] : TwoVect.{v,u} k :=
  of k C (IsMultifusionCategory.semisimple k)

instance : Quiver (TwoVect.{v,u} k) where
  Hom X Y := RightExactLinearFunctor k X Y

variable {X Y Z : TwoVect.{v,u} k}

/-- An additive linear functor defines a 1-cell. Exactness follows by
splitting short exact sequences in the source. -/
def homOf (F : X ⥤ Y) [F.Additive] [F.Linear k] : X ⟶ Y := by
  let (x : X) := projective_of_semisimple X.semisimple x
  exact ⟨F,(exact_of_all_projective F).2,inferInstance⟩

@[simp] theorem homOf_obj (F : X ⥤ Y) [F.Additive] [F.Linear k] :
    (homOf F).obj = F := rfl

/-- Objects compose by the usual functor composite `F ⋙ G`. The unitors
and associator lift their natural isomorphisms in the functor category. -/
instance bicategory : Bicategory.{max v u,max v u} (TwoVect.{v,u} k) where
  id X := ⟨𝟭 X, inferInstanceAs (PreservesFiniteColimits (𝟭 X)), inferInstance⟩
  comp F G := ⟨F.obj ⋙ G.obj, rightExactLinear_comp k _ (F := F.obj) (G := G.obj)
    F.property G.property⟩
  homCategory X Y := inferInstanceAs (Category (RightExactLinearFunctor k X Y))
  whiskerLeft F _ _ η := ObjectProperty.homMk (Functor.whiskerLeft F.obj η.hom)
  whiskerRight η H := ObjectProperty.homMk (Functor.whiskerRight η.hom H.obj)
  associator F G H := ObjectProperty.isoMk _ (Functor.associator F.obj G.obj H.obj)
  leftUnitor F := ObjectProperty.isoMk _ (Functor.leftUnitor F.obj)
  rightUnitor F := ObjectProperty.isoMk _ (Functor.rightUnitor F.obj)
  id_whiskerLeft η := ObjectProperty.hom_ext _
    (show η.hom = 𝟙 _ ≫ η.hom ≫ 𝟙 _ by simp)
  comp_whiskerLeft F G _ _ η := ObjectProperty.hom_ext _
    (show Functor.whiskerLeft (F.obj ⋙ G.obj) η.hom = 𝟙 _ ≫
      Functor.whiskerLeft (F.obj ⋙ G.obj) η.hom ≫ 𝟙 _ by simp)
  id_whiskerRight F G := ObjectProperty.hom_ext _ (Functor.whiskerRight_id' G.obj)
  comp_whiskerRight η θ H := ObjectProperty.hom_ext _
    (Functor.whiskerRight_comp η.hom θ.hom H.obj)
  whiskerRight_id η := ObjectProperty.hom_ext _
    (show η.hom = 𝟙 _ ≫ η.hom ≫ 𝟙 _ by simp)
  whiskerRight_comp η G H := ObjectProperty.hom_ext _
    (show Functor.whiskerRight η.hom (G.obj ⋙ H.obj) = 𝟙 _ ≫
      Functor.whiskerRight η.hom (G.obj ⋙ H.obj) ≫ 𝟙 _ by simp)
  whisker_assoc F _ _ η H := ObjectProperty.hom_ext _
    (Functor.whiskerRight_left F.obj η.hom H.obj)
  whisker_exchange η θ := ObjectProperty.hom_ext _
    (Functor.whiskerLeft_comp_whiskerRight η.hom θ.hom)
  pentagon F G H K := ObjectProperty.hom_ext _ (Functor.pentagon F.obj G.obj H.obj K.obj)
  triangle F G := ObjectProperty.hom_ext _ (Functor.triangle F.obj G.obj)

instance strict : Bicategory.Strict (TwoVect.{v,u} k) where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

open scoped Bicategory

instance homPreadditive (X Y : TwoVect.{v,u} k) : Preadditive (X ⟶ Y) :=
  inferInstanceAs (Preadditive (RightExactLinearFunctor k X Y))

instance homLinear (X Y : TwoVect.{v,u} k) : Linear k (X ⟶ Y) :=
  inferInstanceAs (Linear k (RightExactLinearFunctor k X Y))

@[simp] theorem id_obj (X : TwoVect.{v,u} k) : (𝟙 X : X ⟶ X).obj = 𝟭 X := rfl

@[simp] theorem comp_obj (F : X ⟶ Y) (G : Y ⟶ Z) : (F ≫ G).obj = F.obj ⋙ G.obj := rfl

@[simp] theorem whiskerLeft_hom (F : X ⟶ Y) {G H : Y ⟶ Z} (η : G ⟶ H) :
    (F ◁ η).hom = Functor.whiskerLeft F.obj η.hom := rfl

@[simp] theorem whiskerRight_hom {F G : X ⟶ Y} (η : F ⟶ G) (H : Y ⟶ Z) :
    (η ▷ H).hom = Functor.whiskerRight η.hom H.obj := rfl

/-- The two sides of a 2-cell are additive functors. -/
instance additive (F : X ⟶ Y) : F.obj.Additive :=
  rightExactFunctor_le_additiveFunctor X Y _ F.property.1

instance functorLinear (F : X ⟶ Y) : F.obj.Linear k := F.property.2

/-- A natural transformation gives a 2-cell with the same components. -/
def cell {F G : X ⟶ Y} (η : F.obj ⟶ G.obj) : F ⟶ G := ObjectProperty.homMk η

@[simp] theorem cell_hom {F G : X ⟶ Y} (η : F.obj ⟶ G.obj) : (cell η).hom = η := rfl

/-- Check equality of 2-cells using only components at simple representatives. -/
theorem cell_ext {F G : X ⟶ Y} {η θ : F ⟶ G}
    (h : ∀ i : SimpleClass X, η.hom.app i.rep = θ.hom.app i.rep) : η = θ :=
  ObjectProperty.hom_ext _ (Semisimple.additive_natTrans_ext X.semisimple F.obj G.obj h)

/-- Each natural transformation space is finite-dimensional, detected by
its restrictions to finitely many simple representatives. -/
instance finite_cells (F G : X ⟶ Y) : Module.Finite k (F ⟶ G) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := X)
  let := Semisimple.finite_natural_maps X.semisimple F.obj G.obj k
  let L : (F ⟶ G) →ₗ[k] (F.obj ⟶ G.obj) :=
    (rightExactLinear k X Y).ι.mapLinearMap k
  exact Module.Finite.of_injective L (rightExactLinear k X Y).ι.map_injective

/-- Precomposition evaluates a component at `F.obj X`. Postcomposition
uses the linear map `F.map` on each component. -/
instance locallyLinear : LocallyLinear k (TwoVect.{v,u} k) where
  whiskerLeft_add _ _ _ _ _ := rfl
  add_whiskerRight η θ F := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext A
    exact F.obj.map_add (f := η.hom.app A) (g := θ.hom.app A)
  whiskerLeft_smul _ _ _ _ _ := rfl
  smul_whiskerRight r η F := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext A
    exact F.obj.map_smul r (η.hom.app A)

end TwoVect
end CatLib.TwoCategory
