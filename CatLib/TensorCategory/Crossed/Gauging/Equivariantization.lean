/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:58:17 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Gauging.Crossed
public import CatLib.TensorCategory.Crossed.Gauging.Marked
public import CatLib.TensorCategory.Equivariantization.RepNaturality
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-! # Gauging as a pseudofunctor

The square over Rep(G) is the canonical comparison of copowers of the
unit. Its naturality gives the image of 2-cells and its compatibility
with composition gives the pseudofunctorial comparison maps.

See quantum-topology R670 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.Gauging

open CategoryTheory Bicategory EquivariantObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2048

universe v w u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
  [Fintype G] [NeZero (Fintype.card G : k)]
  {X Y Z : Crossed.{v,w} k G}

namespace Crossed

/-- Equivariantization of a crossed tensor functor, with its marking. -/
def gaugedHom (F : X ⟶ Y) : X.gauged ⟶ Y.gauged := by
  let := X.crossing.gauging
  let := Y.crossing.gauging
  let := F.gaugingBraided
  exact { toFunctor := mapFunctor F.toModuleFunctor
          braided := F.gaugingBraided
          additive := inferInstanceAs (mapFunctor F.toModuleFunctor).Additive
          linear := inferInstanceAs (Functor.Linear k (mapFunctor F.toModuleFunctor))
          square := RegularRep.comparison F.toModuleFunctor k F.lineator
          monoidal := RegularRep.comparison_monoidal F.toModuleFunctor k F.lineator }

/-- On 2-cells we keep the components on the underlying objects. -/
def gaugedCell {F H : X ⟶ Y} (a : F ⟶ H) : gaugedHom F ⟶ gaugedHom H :=
  ⟨mapTransformation a.map,
    mapTransformation_monoidal F.toModuleFunctor F.lineator H.lineator a.map,
    RegularRep.comparison_transformation F.toModuleFunctor k F.lineator H.lineator a.map⟩

/-- Unit constraint of equivariantization. -/
def gaugedId (X : Crossed.{v,w} k G) : gaugedHom (𝟙 X) ≅ 𝟙 X.gauged :=
  Marked.isoMk (mapIdIso G X.carrier) (mapIdIso_monoidal G X.carrier)
    (RegularRep.comparison_id X.carrier k)

/-- Composition constraint of equivariantization. -/
def gaugedComp (F : X ⟶ Y) (H : Y ⟶ Z) :
    gaugedHom (F ≫ H) ≅ gaugedHom F ≫ gaugedHom H :=
  Marked.isoMk (mapCompIso F.toModuleFunctor H.toModuleFunctor)
    (mapCompIso_monoidal _ _ F.lineator H.lineator)
    (fun V => by
      erw [Marked.Hom.comp_square]
      exact RegularRep.comparison_comp F.toModuleFunctor k F.lineator H.toModuleFunctor H.lineator V)

end Crossed

open Crossed
variable (k G)

/-- Gauging, on categories, tensor functors and monoidal transformations. -/
def gauging : Crossed.{v,w} k G ⥤ᵖ Marked.{v,w} k G where
  obj := Crossed.gauged
  map := gaugedHom
  map₂ := gaugedCell
  mapId := gaugedId
  mapComp := gaugedComp
  map₂_id _ := Marked.Cell.ext (NatTrans.ext (funext fun _ => EquivariantObject.Hom.ext rfl))
  map₂_comp _ _ := Marked.Cell.ext (NatTrans.ext (funext fun _ => EquivariantObject.Hom.ext rfl))
  map₂_whisker_left F _ _ a := Marked.Cell.ext (NatTrans.ext (funext fun W => EquivariantObject.Hom.ext
    (show a.map.hom.app (F.toFunctor.obj W.obj) = 𝟙 _ ≫
      a.map.hom.app (F.toFunctor.obj W.obj) ≫ 𝟙 _ by simp)))
  map₂_whisker_right a F := Marked.Cell.ext (NatTrans.ext (funext fun W => EquivariantObject.Hom.ext
    (show F.toFunctor.map (a.map.hom.app W.obj) = 𝟙 _ ≫
      F.toFunctor.map (a.map.hom.app W.obj) ≫ 𝟙 _ by simp)))
  map₂_associator F H K := Marked.Cell.ext (NatTrans.ext (funext fun W => EquivariantObject.Hom.ext
    (show 𝟙 _ = 𝟙 _ ≫ K.toFunctor.map (𝟙 (H.toFunctor.obj (F.toFunctor.obj W.obj))) ≫
      𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ by simp)))
  map₂_left_unitor F := Marked.Cell.ext (NatTrans.ext (funext fun W => EquivariantObject.Hom.ext
    (show 𝟙 _ = 𝟙 _ ≫ F.toFunctor.map (𝟙 W.obj) ≫ 𝟙 _ by simp)))
  map₂_right_unitor F := Marked.Cell.ext (NatTrans.ext (funext fun W => EquivariantObject.Hom.ext
    (show 𝟙 (F.toFunctor.obj W.obj) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ by simp)))

end CatLib.Gauging
