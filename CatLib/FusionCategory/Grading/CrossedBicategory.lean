/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:00:07 +08:00
-/
module

public import CatLib.FusionCategory.Grading.GradedTensorMaps
public import CatLib.FusionCategory.Grading.Strong
public import CatLib.FusionCategory.Grading.BalancedClassification
public import CatLib.TwoCategory.Biequivalence

/-! # The bicategory of strongly graded fusion categories -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory
set_option maxHeartbeats 1400000
universe u
variable (k G : Type u) [Field k] [IsAlgClosed k] [Group G]
set_option backward.isDefEq.respectTransparency false

structure CrossedCategory where
  carrier : Type (u+1)
  [cat : Category.{u} carrier]
  [fusion : FusionCategory k carrier]
  [simples : Fintype (SimpleClass carrier)]
  grading : FusionGrading k carrier G
  strong : grading.IsStrong

namespace CrossedCategory
open FusionGrading
attribute [instance] cat fusion simples
variable {k G} {A B C D : CrossedCategory k G}

instance : Quiver (CrossedCategory k G) where
  Hom A B := A.grading.GradedMaps B.grading

def identity (A : CrossedCategory k G) : A ⟶ A where
  functor := 𝟭 _
  preserves _ _ := id

def compose (F : A ⟶ B) (H : B ⟶ C) : A ⟶ C where
  functor := F.functor ⋙ H.functor
  preserves X g h := H.preserves _ g (F.preserves X g h)

def pre (F : A ⟶ B) {H K : B ⟶ C} (a : Cell H K) : Cell (compose F H) (compose F K) where
  iso := Functor.isoWhiskerLeft F.functor a.iso
  compatible := inferInstanceAs (Functor.whiskerLeft F.functor a.iso.hom).IsMonoidal

def post {F H : A ⟶ B} (a : Cell F H) (K : B ⟶ C) : Cell (compose F K) (compose H K) where
  iso := Functor.isoWhiskerRight a.iso K.functor
  compatible := inferInstanceAs (Functor.whiskerRight a.iso.hom K.functor).IsMonoidal

abbrev isoCell {F H : A ⟶ B} (i : F.functor ≅ H.functor) [i.hom.IsMonoidal] :
    (show A.grading.GradedMaps B.grading from F) ≅ H where
  hom := (⟨i⟩ : Cell F H)
  inv := ({ iso := i.symm, compatible := inferInstanceAs i.inv.IsMonoidal } : Cell H F)
  hom_inv_id := Cell.ext (Iso.ext i.hom_inv_id)
  inv_hom_id := Cell.ext (Iso.ext i.inv_hom_id)

theorem ext {F H : A ⟶ B} {a b : Cell F H} (e : a.iso.hom = b.iso.hom) : a = b :=
  Cell.ext (Iso.ext e)

instance : Bicategory (CrossedCategory k G) where
  id := identity
  comp := compose
  homCategory A B := inferInstanceAs (Category (A.grading.GradedMaps B.grading))
  whiskerLeft F _ _ a := pre F a
  whiskerRight a K := post a K
  associator F H K := isoCell (Functor.associator F.functor H.functor K.functor)
  leftUnitor F := isoCell F.functor.leftUnitor
  rightUnitor F := isoCell F.functor.rightUnitor
  whiskerLeft_id _ _ := ext rfl
  whiskerLeft_comp _ _ _ _ _ _ := ext rfl
  id_whiskerLeft a := ext (show a.iso.hom = 𝟙 _ ≫ a.iso.hom ≫ 𝟙 _ by simp)
  comp_whiskerLeft F H _ _ a := ext (show
    Functor.whiskerLeft (F.functor ⋙ H.functor) a.iso.hom = 𝟙 _ ≫
      Functor.whiskerLeft (F.functor ⋙ H.functor) a.iso.hom ≫ 𝟙 _ by simp)
  id_whiskerRight F H := ext (Functor.whiskerRight_id H.functor)
  comp_whiskerRight a b H := ext (Functor.whiskerRight_comp a.iso.hom b.iso.hom H.functor)
  whiskerRight_id a := ext (show a.iso.hom = 𝟙 _ ≫ a.iso.hom ≫ 𝟙 _ by simp)
  whiskerRight_comp a H K := ext (show
    Functor.whiskerRight a.iso.hom (H.functor ⋙ K.functor) = 𝟙 _ ≫
      Functor.whiskerRight a.iso.hom (H.functor ⋙ K.functor) ≫ 𝟙 _ by simp)
  whisker_assoc F _ _ a H := ext (Functor.whiskerRight_left F.functor a.iso.hom H.functor)
  whisker_exchange a b := ext (Functor.whiskerLeft_comp_whiskerRight a.iso.hom b.iso.hom)
  pentagon F H K L := ext (Functor.pentagon F.functor H.functor K.functor L.functor)
  triangle F H := ext (Functor.triangle F.functor H.functor)

def forward (e : A.grading.GradedEquivalence B.grading) : A ⟶ B where
  functor := e.equiv.functor
  preserves X g := e.preserves g X

/-- A graded linear tensor equivalence is an equivalence in the bicategory. -/
def ofGraded (e : A.grading.GradedEquivalence B.grading) : Bicategory.Equivalence A B := by
  let := e.equiv.inverseMonoidal
  exact Bicategory.Equivalence.mkOfAdjointifyCounit (f := forward e) (g := forward e.symm)
    (isoCell e.equiv.unitIso) (isoCell e.equiv.counitIso)

end CrossedCategory

end CatLib.FusionGrading
