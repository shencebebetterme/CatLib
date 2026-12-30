/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:02:40 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.ModuleFunctorCategory
public import CatLib.TwoCategory.Modules.Basic

/-! # The bicategory of finite semisimple unitary module categories

The objects carry chosen C*-structures and dagger actions. A 1-cell
preserves dagger and has unitary lineators. The 2-cells are all module
natural transformations. The forgetful functors on hom categories
reflect the bicategory equations from the algebraic module bicategory.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory MonoidalCategory Unitary.Modules
universe v u t
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

/-- A finite semisimple module category with a choice of compatible adjoints. -/
structure UnitaryModCat (C : Type t) [Category.{v} C] [UFC C] where
  base : ModCat.{v,u} ℂ C
  [cstar : CStarCategory base]
  [action : DaggerAction C base]

namespace UnitaryModCat
attribute [instance] cstar action
variable {C : Type t} [Category.{v} C] [UFC C]

abbrev Hom (M N : UnitaryModCat.{v,u} C) := (unitaryFunctor C M.base N.base).FullSubcategory

/-- No alteration of the underlying functors or transformations is involved. -/
abbrev forgetHom (M N : UnitaryModCat.{v,u} C) : Hom M N ⥤ (M.base ⟶ N.base) :=
  (rightExactEquivalence C M.base.semisimple N.base.semisimple).functor

variable {M N : UnitaryModCat.{v,u} C}
abbrev down (F : Hom M N) := (forgetHom M N).obj F
abbrev image {F G : Hom M N} (a : F ⟶ G) := (forgetHom M N).map a

theorem cell_ext {F G : Hom M N} {a b : F ⟶ G} (h : image a = image b) : a = b :=
  (forgetHom M N).map_injective h

instance : Quiver (UnitaryModCat.{v,u} C) := ⟨Hom⟩

/-- Composition and both whiskerings are those of the underlying module functors. -/
instance bicategory : Bicategory.{max u v, max u v t} (UnitaryModCat.{v,u} C) where
  id M := ⟨ModuleFunctor.id C M.base,unitary_id⟩
  comp F G := ⟨F.obj.comp G.obj,unitary_comp F.property G.property⟩
  homCategory M N := inferInstanceAs (Category (Hom M N))
  whiskerLeft F _ _ a := ObjectProperty.homMk (ModuleFunctor.whiskerLeft F.obj a.hom)
  whiskerRight a G := ObjectProperty.homMk (ModuleFunctor.whiskerRight a.hom G.obj)
  associator F G H := ObjectProperty.isoMk _ (ModuleFunctor.compAssoc F.obj G.obj H.obj)
  leftUnitor F := ObjectProperty.isoMk _ (ModuleFunctor.idComp F.obj)
  rightUnitor F := ObjectProperty.isoMk _ (ModuleFunctor.compId F.obj)
  whiskerLeft_id F G := cell_ext (Bicategory.whiskerLeft_id (down F) (down G))
  whiskerLeft_comp F _ _ _ a b :=
    cell_ext (Bicategory.whiskerLeft_comp (down F) (image a) (image b))
  id_whiskerLeft a := cell_ext (Bicategory.id_whiskerLeft (image a))
  comp_whiskerLeft F G _ _ a :=
    cell_ext (Bicategory.comp_whiskerLeft (down F) (down G) (image a))
  id_whiskerRight F G := cell_ext (Bicategory.id_whiskerRight (down F) (down G))
  comp_whiskerRight a b F :=
    cell_ext (Bicategory.comp_whiskerRight (image a) (image b) (down F))
  whiskerRight_id a := cell_ext (Bicategory.whiskerRight_id (image a))
  whiskerRight_comp a G H :=
    cell_ext (Bicategory.whiskerRight_comp (image a) (down G) (down H))
  whisker_assoc F _ _ a H := cell_ext (Bicategory.whisker_assoc (down F) (image a) (down H))
  whisker_exchange a b := cell_ext (Bicategory.whisker_exchange (image a) (image b))
  pentagon F G H I := cell_ext (Bicategory.pentagon (down F) (down G) (down H) (down I))
  triangle F G := cell_ext (Bicategory.triangle (down F) (down G))

end UnitaryModCat
end CatLib.TwoCategory
