/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:00:07 +08:00
-/
module

public import CatLib.FusionCategory.Grading.GradedTensorMaps
public import CatLib.CategoryTheory.Semisimple.SchurGenerators
public import CatLib.TwoCategory.Biequivalence

/-! # The bicategory of crossed abelian tensor categories -/

@[expose] public section
noncomputable section
namespace CatLib.LinearGrading
open CategoryTheory
set_option maxHeartbeats 1400000
universe u
variable (k G : Type u) [Field k] [Group G]
set_option backward.isDefEq.respectTransparency false

open Limits MonoidalCategory

/-- Galindo's tensor category assumptions beyond the bilinear abelian structure. -/
structure TensorAxioms (k C : Type*) [Field k] [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] : Prop where
  scalars : Function.Bijective (algebraMap k (End (𝟙_ C)))
  left (X : C) : PreservesFiniteLimits (tensorLeft X) ∧ PreservesFiniteColimits (tensorLeft X)
  right (X : C) : PreservesFiniteLimits (tensorRight X) ∧ PreservesFiniteColimits (tensorRight X)

section
variable {k G} {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] [Abelian C] [Abelian D]
    [Linear k C] [Linear k D] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalPreadditive C] [MonoidalPreadditive D] [MonoidalLinear k C] [MonoidalLinear k D]
    {γ : LinearGrading k C G} {δ : LinearGrading k D G}

def GradedEquivalence.symm (e : γ.GradedEquivalence δ) : δ.GradedEquivalence γ where
  equiv := e.equiv.symm
  additive := by
    let := preservesBinaryBiproducts_of_preservesBinaryCoproducts e.equiv.inverse
    exact e.equiv.inverse.additive_of_preservesBinaryBiproducts
  linear := inferInstanceAs (e.equiv.inverse.Linear k)
  monoidal := e.equiv.inverseMonoidal
  preserves g Y h := (e.component_iff g _).mp
    ((δ.component g).prop_of_iso (e.equiv.counitIso.app Y).symm h)

theorem neutral_axioms (γ : LinearGrading k C G) (a : TensorAxioms k C) :
    TensorAxioms k (γ.Component 1) := by
  let J := (γ.component 1).ι
  have : PreservesFiniteLimits J := by
    have := (γ.component 1).preservesKernels_ι
    exact Functor.preservesFiniteLimits_of_preservesKernels _
  have : PreservesFiniteColimits J := γ.grading.inclusion_exact 1
  refine ⟨(bijective_algebraMap_end_map_iff k J (Functor.FullyFaithful.ofFullyFaithful _)
    (𝟙_ (γ.Component 1))).mp a.scalars,?_,?_⟩
  · intro X
    obtain ⟨b,c⟩ := a.left X.obj
    have : PreservesFiniteLimits (tensorLeft X ⋙ J) :=
      inferInstanceAs (PreservesFiniteLimits (J ⋙ tensorLeft X.obj))
    have : PreservesFiniteColimits (tensorLeft X ⋙ J) :=
      inferInstanceAs (PreservesFiniteColimits (J ⋙ tensorLeft X.obj))
    exact ⟨preservesFiniteLimits_of_reflects_of_preserves _ J,
      preservesFiniteColimits_of_reflects_of_preserves _ J⟩
  · intro X
    obtain ⟨b,c⟩ := a.right X.obj
    have : PreservesFiniteLimits (tensorRight X ⋙ J) :=
      inferInstanceAs (PreservesFiniteLimits (J ⋙ tensorRight X.obj))
    have : PreservesFiniteColimits (tensorRight X ⋙ J) :=
      inferInstanceAs (PreservesFiniteColimits (J ⋙ tensorRight X.obj))
    exact ⟨preservesFiniteLimits_of_reflects_of_preserves _ J,
      preservesFiniteColimits_of_reflects_of_preserves _ J⟩
end

structure CrossedCategory where
  carrier : Type (u+1)
  [cat : Category.{u} carrier]
  [ab : Abelian carrier]
  [linear : Linear k carrier]
  [mon : MonoidalCategory carrier]
  [add : MonoidalPreadditive carrier]
  [bilinear : MonoidalLinear k carrier]
  axioms : TensorAxioms k carrier
  grading : LinearGrading k carrier G
  strong : grading.IsStrong

namespace CrossedCategory
open LinearGrading
attribute [instance] cat ab linear mon add bilinear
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

end CatLib.LinearGrading
