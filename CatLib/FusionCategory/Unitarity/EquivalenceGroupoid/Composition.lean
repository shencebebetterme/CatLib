/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:10:36 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.EquivalenceGroupoid.Cells
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-! # Composition of linear tensor functors and their comparisons -/
@[expose] public section
noncomputable section
namespace CatLib.Unitary.EquivalenceGroupoid
open CategoryTheory
universe v u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {b d : Bool} {k : Arrows}


instance : Quiver (Obj.{v,u} b d k) where
  Hom := Arrow

instance bicategory : Bicategory.{max v u,max v u} (Obj.{v,u} b d k) where
  id := Arrow.id
  comp := Arrow.comp
  homCategory X Y := inferInstanceAs (Category (Arrow X Y))
  whiskerLeft F _ _ η := ⟨Functor.isoWhiskerLeft F.obj η.iso,
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft F.obj η.iso.hom))⟩
  whiskerRight η H := ⟨Functor.isoWhiskerRight η.iso H.obj,
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight η.iso.hom H.obj))⟩
  associator F G H := cellIso (Functor.associator F.obj G.obj H.obj)
  leftUnitor F := cellIso (Functor.leftUnitor F.obj)
  rightUnitor F := cellIso (Functor.rightUnitor F.obj)
  id_whiskerLeft η := Cell.ext
    (show η.iso.hom = 𝟙 _ ≫ η.iso.hom ≫ 𝟙 _ by simp)
  comp_whiskerLeft F G _ _ η := Cell.ext
    (show Functor.whiskerLeft (F.obj ⋙ G.obj) η.iso.hom = 𝟙 _ ≫
      Functor.whiskerLeft (F.obj ⋙ G.obj) η.iso.hom ≫ 𝟙 _ by simp)
  id_whiskerRight F G := Cell.ext (Functor.whiskerRight_id' G.obj)
  comp_whiskerRight η θ H := Cell.ext
    (Functor.whiskerRight_comp η.iso.hom θ.iso.hom H.obj)
  whiskerRight_id η := Cell.ext
    (show η.iso.hom = 𝟙 _ ≫ η.iso.hom ≫ 𝟙 _ by simp)
  whiskerRight_comp η G H := Cell.ext
    (show Functor.whiskerRight η.iso.hom (G.obj ⋙ H.obj) = 𝟙 _ ≫
      Functor.whiskerRight η.iso.hom (G.obj ⋙ H.obj) ≫ 𝟙 _ by simp)
  whisker_assoc F _ _ η H := Cell.ext
    (Functor.whiskerRight_left F.obj η.iso.hom H.obj)
  whisker_exchange η θ := Cell.ext
    (Functor.whiskerLeft_comp_whiskerRight η.iso.hom θ.iso.hom)
  pentagon F G H K := Cell.ext (Functor.pentagon F.obj G.obj H.obj K.obj)
  triangle F G := Cell.ext (Functor.triangle F.obj G.obj)

end CatLib.Unitary.EquivalenceGroupoid
