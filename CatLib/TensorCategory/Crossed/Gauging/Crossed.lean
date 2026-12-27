/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:50:29 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.EquivalenceOperations
public import CatLib.TensorCategory.Module.Conjugation
public import Mathlib.CategoryTheory.Bicategory.Basic

/-! # The bicategory of braided crossed fusion categories

An arrow is an equivariant linear tensor functor preserving degrees and
crossings. A 2-cell is a module transformation that is monoidal. The
lineators, their composition and both whiskerings use the module category
over the discrete monoidal category of the group.

See Drinfeld–Gelaki–Nikshych–Ostrik, *On braided fusion categories I*,
and quantum-topology R670 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.Gauging.Crossed
open CategoryTheory CrossedBraiding

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

universe v w u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
  {X Y Z U : Crossed.{v,w} k G}

instance : Quiver (Crossed.{v,w} k G) where
  Hom X Y := CrossedFunctor X.crossing Y.crossing

/-- An equivariant monoidal natural transformation. -/
structure Cell (F H : X ⟶ Y) where
  map : F.toModuleFunctor ⟶ H.toModuleFunctor
  monoidal : map.hom.IsMonoidal

attribute [instance] Cell.monoidal

variable {F H K : X ⟶ Y}

omit [Finite G] in
@[ext] theorem Cell.ext {a b : Cell F H} (h : a.map.hom = b.map.hom) : a = b := by
  have e := ModuleFunctor.Hom.ext h
  cases a
  cases b
  congr

instance homCategory (X Y : Crossed.{v,w} k G) : Category (X ⟶ Y) where
  Hom := Cell
  id F := ⟨𝟙 _, inferInstanceAs (NatTrans.IsMonoidal (𝟙 F.toFunctor))⟩
  comp a b := ⟨a.map ≫ b.map,
    inferInstanceAs (NatTrans.IsMonoidal (a.map.hom ≫ b.map.hom))⟩
  id_comp a := Cell.ext (Category.id_comp a.map.hom)
  comp_id a := Cell.ext (Category.comp_id a.map.hom)
  assoc a b c := Cell.ext (Category.assoc a.map.hom b.map.hom c.map.hom)

/-- An isomorphism of module functors whose forward map is monoidal. -/
def isoMk (i : F.toModuleFunctor ≅ H.toModuleFunctor) (h : i.hom.hom.IsMonoidal) :
    F ≅ H where
  hom := ⟨i.hom,h⟩
  inv := ⟨i.inv, by
    let j : F.toFunctor ≅ H.toFunctor := ModuleFunctor.forget.mapIso i
    have : j.hom.IsMonoidal := h
    exact inferInstanceAs j.inv.IsMonoidal⟩
  hom_inv_id := Cell.ext (congrArg ModuleFunctor.Hom.hom i.hom_inv_id)
  inv_hom_id := Cell.ext (congrArg ModuleFunctor.Hom.hom i.inv_hom_id)

/-- Forget the tensor structure but retain the equivariant functor. -/
def forget (X Y : Crossed.{v,w} k G) :
    (X ⟶ Y) ⥤ ModuleFunctor (Discrete G) X.carrier Y.carrier where
  obj F := F.toModuleFunctor
  map a := a.map

instance : (forget X Y).Faithful where
  map_injective h := Cell.ext (congrArg ModuleFunctor.Hom.hom h)

def pre (F : X ⟶ Y) {H K : Y ⟶ Z} (a : H ⟶ K) :
    Cell (F.comp H) (F.comp K) :=
  ⟨ModuleFunctor.whiskerLeft F.toModuleFunctor a.map,
    inferInstanceAs (Functor.whiskerLeft F.toFunctor a.map.hom).IsMonoidal⟩

def post (a : F ⟶ H) (K : Y ⟶ Z) : Cell (F.comp K) (H.comp K) :=
  ⟨ModuleFunctor.whiskerRight a.map K.toModuleFunctor,
    inferInstanceAs (Functor.whiskerRight a.map.hom K.toFunctor).IsMonoidal⟩

instance : Bicategory (Crossed.{v,w} k G) where
  id X := CrossedFunctor.id X.crossing
  comp := CrossedFunctor.comp
  homCategory := homCategory
  whiskerLeft F _ _ a := pre F a
  whiskerRight a K := post a K
  associator F H K :=
    isoMk (ModuleFunctor.compAssoc F.toModuleFunctor H.toModuleFunctor K.toModuleFunctor)
      (inferInstanceAs (Functor.associator F.toFunctor H.toFunctor K.toFunctor).hom.IsMonoidal)
  leftUnitor F := isoMk (ModuleFunctor.idComp F.toModuleFunctor)
    (inferInstanceAs F.toFunctor.leftUnitor.hom.IsMonoidal)
  rightUnitor F := isoMk (ModuleFunctor.compId F.toModuleFunctor)
    (inferInstanceAs F.toFunctor.rightUnitor.hom.IsMonoidal)
  whiskerLeft_id _ _ := Cell.ext rfl
  whiskerLeft_comp _ _ _ _ _ _ := Cell.ext rfl
  id_whiskerLeft a := Cell.ext (show a.map.hom = 𝟙 _ ≫ a.map.hom ≫ 𝟙 _ by simp)
  comp_whiskerLeft F H _ _ a := Cell.ext (show
    Functor.whiskerLeft (F.toFunctor ⋙ H.toFunctor) a.map.hom = 𝟙 _ ≫
      Functor.whiskerLeft (F.toFunctor ⋙ H.toFunctor) a.map.hom ≫ 𝟙 _ by simp)
  id_whiskerRight F H := Cell.ext (Functor.whiskerRight_id H.toFunctor)
  comp_whiskerRight a b H := Cell.ext (Functor.whiskerRight_comp a.map.hom b.map.hom H.toFunctor)
  whiskerRight_id a := Cell.ext (show a.map.hom = 𝟙 _ ≫ a.map.hom ≫ 𝟙 _ by simp)
  whiskerRight_comp a H K := Cell.ext (show
    Functor.whiskerRight a.map.hom (H.toFunctor ⋙ K.toFunctor) = 𝟙 _ ≫
      Functor.whiskerRight a.map.hom (H.toFunctor ⋙ K.toFunctor) ≫ 𝟙 _ by simp)
  whisker_assoc F _ _ a H := Cell.ext (Functor.whiskerRight_left F.toFunctor a.map.hom H.toFunctor)
  whisker_exchange a b := Cell.ext (Functor.whiskerLeft_comp_whiskerRight a.map.hom b.map.hom)
  pentagon F H K L := Cell.ext (Functor.pentagon F.toFunctor H.toFunctor K.toFunctor L.toFunctor)
  triangle F H := Cell.ext (Functor.triangle F.toFunctor H.toFunctor)

end CatLib.Gauging.Crossed
