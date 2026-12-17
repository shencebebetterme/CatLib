/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:43:46 +08:00
-/
module

public import CatLib.TensorCategory.Module.Conjugation
public import CatLib.TensorCategory.Module.DualRigidity
public import Mathlib.CategoryTheory.Adjunction.Whiskering

/-! # Composition and adjunctions of right-exact module functors

Composition is defined on the full right-exact subcategories of EGNO §7.11.
The unit and counit of a module adjunction lift the two ordinary whiskering
adjunctions to these subcategories.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightExactModuleFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C M N P : Type*} [Category* C] [MonoidalCategory C]
  [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
  [Category* P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]

variable (P) in
/-- Precomposition, on right-exact linear module functors. -/
def precompose (F : RightExactModuleFunctor C M N k) :
    RightExactModuleFunctor C N P k ⥤ RightExactModuleFunctor C M P k :=
  (rightExactModuleFunctor C M P k).lift
    ((rightExactModuleFunctor C N P k).ι ⋙ ModuleFunctor.precompose F.obj P)
    fun G => rightExactLinear_comp k P F.property G.property

variable (P) in
/-- Postcomposition, on right-exact linear module functors. -/
def postcompose (F : RightExactModuleFunctor C M N k) :
    RightExactModuleFunctor C P M k ⥤ RightExactModuleFunctor C P N k :=
  (rightExactModuleFunctor C P N k).lift
    ((rightExactModuleFunctor C P M k).ι ⋙ ModuleFunctor.postcompose F.obj P)
    fun G => rightExactLinear_comp k N G.property F.property

variable (k C M N P) in
/-- The composition bifunctor in book order, outer functor first. -/
def composition :
    RightExactModuleFunctor C N P k ⥤
      RightExactModuleFunctor C M N k ⥤ RightExactModuleFunctor C M P k where
  obj := postcompose M
  map {F G} a :=
    { app H := (precompose P H).map a
      naturality {H I} b := by
        apply ObjectProperty.hom_ext
        apply ModuleFunctor.Hom.ext
        ext m
        exact a.hom.hom.naturality (b.hom.hom.app m) }
  map_id F := by apply NatTrans.ext; funext H; exact (precompose P H).map_id F
  map_comp a b := by apply NatTrans.ext; funext H; exact (precompose P H).map_comp a b

/-- A module adjunction consists of an adjunction on underlying categories
whose two lineators are mates under that adjunction. -/
structure AdjunctionData (F : RightExactModuleFunctor C M N k)
    (G : RightExactModuleFunctor C N M k) where
  adj : F.obj.toFunctor ⊣ G.obj.toFunctor
  mate (X : C) (n : N) :
    F.obj.toFunctor.map (μₗ G.obj.toFunctor X n) ≫ adj.counit.app (X ⊙ₗ n) =
      δₗ F.obj.toFunctor X (G.obj.toFunctor.obj n) ≫ X ⊴ₗ adj.counit.app n

namespace AdjunctionData
variable {F : RightExactModuleFunctor C M N k} {G : RightExactModuleFunctor C N M k}
  (d : AdjunctionData F G) (P)

open ModuleFunctor ModuleAdjunction

/-- Postcomposition by a left adjoint is left adjoint to postcomposition
by the corresponding right adjoint. -/
def postcomposeAdjunction : postcompose P F ⊣ postcompose P G where
  unit :=
    { app H := ObjectProperty.homMk ((compId H.obj).inv ≫
        whiskerLeft H.obj (moduleUnit d.adj d.mate) ≫ (compAssoc H.obj F.obj G.obj).inv)
      naturality {_ _} f := ObjectProperty.hom_ext _ (Hom.ext
        ((d.adj.whiskerRight P).unit.naturality f.hom.hom)) }
  counit :=
    { app H := ObjectProperty.homMk ((compAssoc H.obj G.obj F.obj).hom ≫
        whiskerLeft H.obj (moduleCounit d.adj d.mate) ≫ (compId H.obj).hom)
      naturality {_ _} f := ObjectProperty.hom_ext _ (Hom.ext
        ((d.adj.whiskerRight P).counit.naturality f.hom.hom)) }
  left_triangle_components H := ObjectProperty.hom_ext _ (Hom.ext
    ((d.adj.whiskerRight P).left_triangle_components H.obj.toFunctor))
  right_triangle_components H := ObjectProperty.hom_ext _ (Hom.ext
    ((d.adj.whiskerRight P).right_triangle_components H.obj.toFunctor))

/-- Precomposition reverses the two sides of a module adjunction. -/
def precomposeAdjunction : precompose P G ⊣ precompose P F where
  unit :=
    { app H := ObjectProperty.homMk ((idComp H.obj).inv ≫
        whiskerRight (moduleUnit d.adj d.mate) H.obj ≫ (compAssoc F.obj G.obj H.obj).hom)
      naturality {_ _} f := ObjectProperty.hom_ext _ (Hom.ext
        ((d.adj.whiskerLeft P).unit.naturality f.hom.hom)) }
  counit :=
    { app H := ObjectProperty.homMk ((compAssoc G.obj F.obj H.obj).inv ≫
        whiskerRight (moduleCounit d.adj d.mate) H.obj ≫ (idComp H.obj).hom)
      naturality {_ _} f := ObjectProperty.hom_ext _ (Hom.ext
        ((d.adj.whiskerLeft P).counit.naturality f.hom.hom)) }
  left_triangle_components H := ObjectProperty.hom_ext _ (Hom.ext
    ((d.adj.whiskerLeft P).left_triangle_components H.obj.toFunctor))
  right_triangle_components H := ObjectProperty.hom_ext _ (Hom.ext
    ((d.adj.whiskerLeft P).right_triangle_components H.obj.toFunctor))

end AdjunctionData
end CatLib.RightExactModuleFunctor
