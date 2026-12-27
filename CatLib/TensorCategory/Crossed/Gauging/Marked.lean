/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:55:58 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.GaugingClasses
public import Mathlib.CategoryTheory.Bicategory.Basic

/-! # The bicategory of braided fusion categories over Rep(G)

The marking is part of an arrow and defines a compatibility condition
on its transformations. We take all linear braided tensor functors with
such a comparison, including those that are not equivalences.

See Drinfeld–Gelaki–Nikshych–Ostrik, *On braided fusion categories I*,
and quantum-topology R670 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.Gauging.Marked

open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

universe v w u
variable {k G : Type u} [Field k] [Group G]
  {X Y Z U : Marked.{v,w} k G}

/-- A linear braided tensor functor with a monoidal identification over Rep(G). -/
structure Hom (X Y : Marked.{v,w} k G) where
  toFunctor : X.carrier ⥤ Y.carrier
  [braided : toFunctor.Braided]
  [additive : toFunctor.Additive]
  [linear : toFunctor.Linear k]
  square : Y.inclusion ≅ X.inclusion ⋙ toFunctor
  [monoidal : square.hom.IsMonoidal]

attribute [instance] Hom.braided Hom.additive Hom.linear Hom.monoidal

instance : Quiver (Marked.{v,w} k G) where
  Hom := Hom

def Hom.id (X : Marked.{v,w} k G) : Hom X X where
  toFunctor := 𝟭 _
  square := X.inclusion.rightUnitor.symm
  monoidal := inferInstanceAs X.inclusion.rightUnitor.inv.IsMonoidal

def Hom.comp (F : X ⟶ Y) (H : Y ⟶ Z) : Hom X Z where
  toFunctor := F.toFunctor ⋙ H.toFunctor
  square := H.square ≪≫ Functor.isoWhiskerRight F.square H.toFunctor ≪≫
    Functor.associator X.inclusion F.toFunctor H.toFunctor
  monoidal := by
    simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom]
    infer_instance

@[simp] theorem Hom.comp_square (F : X ⟶ Y) (H : Y ⟶ Z) (V : FDRep k G) :
    (F.comp H).square.hom.app V =
      H.square.hom.app V ≫ H.toFunctor.map (F.square.hom.app V) := by
  simp [Hom.comp]

/-- A monoidal transformation whose triangle over Rep(G) commutes. -/
structure Cell (F H : X ⟶ Y) where
  hom : F.toFunctor ⟶ H.toFunctor
  monoidal : hom.IsMonoidal
  comm (V : FDRep k G) : F.square.hom.app V ≫ hom.app (X.inclusion.obj V) = H.square.hom.app V

attribute [instance] Cell.monoidal
attribute [reassoc] Cell.comm

variable {F H K : X ⟶ Y}

@[ext] theorem Cell.ext {a b : Cell F H} (h : a.hom = b.hom) : a = b := by
  cases a
  cases b
  congr

instance homCategory (X Y : Marked.{v,w} k G) : Category (X ⟶ Y) where
  Hom := Cell
  id F := ⟨𝟙 _, inferInstance, fun _ => Category.comp_id _⟩
  comp a b := ⟨a.hom ≫ b.hom, inferInstance, fun V => by
    rw [NatTrans.comp_app, ← Category.assoc, a.comm, b.comm]⟩
  id_comp a := Cell.ext (Category.id_comp a.hom)
  comp_id a := Cell.ext (Category.comp_id a.hom)
  assoc a b c := Cell.ext (Category.assoc a.hom b.hom c.hom)

/-- The inverse of a monoidal isomorphism over Rep(G) is over Rep(G). -/
def isoMk (i : F.toFunctor ≅ H.toFunctor) (h : i.hom.IsMonoidal)
    (c : ∀ V, F.square.hom.app V ≫ i.hom.app (X.inclusion.obj V) = H.square.hom.app V) :
    F ≅ H where
  hom := ⟨i.hom,h,c⟩
  inv := ⟨i.inv, inferInstance, fun V => by erw [← c V, Category.assoc, Iso.hom_inv_id_app,
    Category.comp_id]⟩
  hom_inv_id := Cell.ext i.hom_inv_id
  inv_hom_id := Cell.ext i.inv_hom_id

/-- Forget the marking of an arrow. -/
def forget (X Y : Marked.{v,w} k G) : (X ⟶ Y) ⥤ (X.carrier ⥤ Y.carrier) where
  obj F := F.toFunctor
  map a := a.hom

instance : (forget X Y).Faithful where
  map_injective h := Cell.ext h

def pre (F : X ⟶ Y) {H K : Y ⟶ Z} (a : H ⟶ K) :
    Cell (F.comp H) (F.comp K) :=
  ⟨Functor.whiskerLeft F.toFunctor a.hom, inferInstance, fun V => by
    erw [Hom.comp_square, Hom.comp_square, Functor.whiskerLeft_app, Category.assoc,
      a.hom.naturality, a.comm_assoc]⟩

def post (a : F ⟶ H) (K : Y ⟶ Z) : Cell (F.comp K) (H.comp K) :=
  ⟨Functor.whiskerRight a.hom K.toFunctor, inferInstance, fun V => by
    erw [Hom.comp_square, Hom.comp_square, Functor.whiskerRight_app, Category.assoc,
      ← K.toFunctor.map_comp, a.comm]⟩

instance : Bicategory (Marked.{v,w} k G) where
  id X := Hom.id X
  comp := Hom.comp
  homCategory := homCategory
  whiskerLeft F _ _ a := pre F a
  whiskerRight a K := post a K
  associator F H K :=
    isoMk (Functor.associator F.toFunctor H.toFunctor K.toFunctor)
      (by infer_instance) (fun V => by
        erw [Functor.associator_hom_app, Category.comp_id]
        simp only [Hom.comp_square, Functor.map_comp, Category.assoc]
        rfl)
  leftUnitor F := isoMk F.toFunctor.leftUnitor
    (by infer_instance) (fun V => by simp [Hom.id]; exact Category.comp_id _)
  rightUnitor F := isoMk F.toFunctor.rightUnitor
    (by infer_instance) (fun V => by simp [Hom.id]; exact Category.comp_id _)
  whiskerLeft_id _ _ := Cell.ext rfl
  whiskerLeft_comp _ _ _ _ _ _ := Cell.ext rfl
  id_whiskerLeft a := Cell.ext (show a.hom = 𝟙 _ ≫ a.hom ≫ 𝟙 _ by simp)
  comp_whiskerLeft F H _ _ a := Cell.ext (show
    Functor.whiskerLeft (F.toFunctor ⋙ H.toFunctor) a.hom = 𝟙 _ ≫
      Functor.whiskerLeft (F.toFunctor ⋙ H.toFunctor) a.hom ≫ 𝟙 _ by simp)
  id_whiskerRight F H := Cell.ext (Functor.whiskerRight_id H.toFunctor)
  comp_whiskerRight a b H := Cell.ext (Functor.whiskerRight_comp a.hom b.hom H.toFunctor)
  whiskerRight_id a := Cell.ext (show a.hom = 𝟙 _ ≫ a.hom ≫ 𝟙 _ by simp)
  whiskerRight_comp a H K := Cell.ext (show
    Functor.whiskerRight a.hom (H.toFunctor ⋙ K.toFunctor) = 𝟙 _ ≫
      Functor.whiskerRight a.hom (H.toFunctor ⋙ K.toFunctor) ≫ 𝟙 _ by simp)
  whisker_assoc F _ _ a H := Cell.ext (Functor.whiskerRight_left F.toFunctor a.hom H.toFunctor)
  whisker_exchange a b := Cell.ext (Functor.whiskerLeft_comp_whiskerRight a.hom b.hom)
  pentagon F H K L := Cell.ext (Functor.pentagon F.toFunctor H.toFunctor K.toFunctor L.toFunctor)
  triangle F H := Cell.ext (Functor.triangle F.toFunctor H.toFunctor)


/-- Agreement with the relation used for equivalence classes. -/
theorem equivalent_iff [IsAlgClosed k] : X.Equivalent Y ↔ ∃ F : X ⟶ Y, F.toFunctor.IsEquivalence := by
  constructor
  · rintro ⟨F, e, br, lin, i, h⟩
    exact ⟨{ toFunctor := F, additive := Functor.additive_of_preserves_binary_products F, square := i }, e⟩
  · rintro ⟨F, e⟩
    exact ⟨F.toFunctor, e, F.braided, F.linear, F.square, F.monoidal⟩

end CatLib.Gauging.Marked
