/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:41:26 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneStageLift

/-! # Directed unions of Deligne tensor products (EGNO 1.11.2)

The stagewise universal properties imply the universal property for the
union, without requiring projectives in any of the ambient categories.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

universe v u
variable {k : Type*} [Field k]
    {C D P : Type*} [Category* C] [Category* D] [Category* P]
    [Abelian C] [Abelian D] [Abelian P] [Linear k C] [Linear k D] [Linear k P]
    {I : Type*} [SemilatticeSup I] [OrderBot I]

namespace DeligneStages
variable {T : RightExactBilinearFunctor k C D P} (U : DeligneStages T I)

variable {E : Type u} [Category.{v} E] [Abelian E] [Linear k E]
    (h : ∀ i, (deligneRestriction k E (U.tensor i)).IsEquivalence)

section Extension

variable (F : RightExactBilinearFunctor k C D E)
include h

/-- Compare the global lift on exterior products with F at one stage. -/
def localIso (i : I) :
    (U.restrictPair i T).obj ⋙ (U.glueData h F).glue ≅ (U.restrictPair i F).obj :=
  Functor.isoWhiskerLeft (U.tensor i).obj ((U.glueData h F).comparison i) ≪≫ U.stageIso h F i

lemma localIso_hom_eq {i j : I} (r : i ≤ j)
    (Z : (U.left i).FullSubcategory × (U.right i).FullSubcategory) :
    (U.localIso h F i).hom.app Z = (U.localIso h F j).hom.app ((U.inclusionPair r).obj Z) := by
  let W := (U.inclusionPair r).obj Z
  let S := U.glueData h F
  let X := (U.tensor i).obj.obj Z
  change (S.compare i X).hom ≫ (U.stageIso h F i).hom.app Z =
    (S.compare j ⟨X.obj,S.mono r _ X.property⟩).hom ≫ (U.stageIso h F j).hom.app W
  rw [← S.compare_step r X, Category.assoc]
  exact congrArg ((S.compare i X).hom ≫ ·) (U.transition_app h F r Z).symm

/-- Compare the global lift on all exterior products with the original bifunctor. -/
def glueIso : T.obj ⋙ (U.glueData h F).glue ≅ F.obj := by
  choose s hs using U.left_cover
  choose t ht using U.right_cover
  let stage (Z : C × D) := s Z.1 ⊔ t Z.2
  let pair (Z : C × D) :
      (U.left (stage Z)).FullSubcategory × (U.right (stage Z)).FullSubcategory :=
    (⟨Z.1,U.left_mono le_sup_left _ (hs Z.1)⟩, ⟨Z.2,U.right_mono le_sup_right _ (ht Z.2)⟩)
  refine NatIso.ofComponents (fun Z => (U.localIso h F (stage Z)).app (pair Z)) ?_
  intro X Y f
  let i := stage X ⊔ stage Y
  let x : stage X ≤ i := le_sup_left
  let y : stage Y ≤ i := le_sup_right
  let X' := (U.inclusionPair x).obj (pair X)
  let Y' := (U.inclusionPair y).obj (pair Y)
  let g : X' ⟶ Y' := (ObjectProperty.homMk f.1, ObjectProperty.homMk f.2)
  change _ ≫ (U.localIso h F (stage Y)).hom.app (pair Y) =
    (U.localIso h F (stage X)).hom.app (pair X) ≫ _
  rw [U.localIso_hom_eq h F x, U.localIso_hom_eq h F y]
  exact (U.localIso h F i).hom.naturality g

end Extension

include h in
theorem restriction_essSurj : (deligneRestriction k E T).EssSurj where
  mem_essImage F :=
    ⟨⟨(U.glueData h F).glue, U.glue_rightExact h F⟩, ⟨ObjectProperty.isoMk _ (U.glueIso h F)⟩⟩

include h in
theorem restriction_isEquivalence : (deligneRestriction k E T).IsEquivalence where
  faithful := U.restriction_faithful h
  full := U.restriction_full h
  essSurj := U.restriction_essSurj h

/-- A compatible directed family of Deligne tensor products exhibits the
ambient category P as the Deligne tensor product of C and D. -/
def deligne (localUniversal : ∀ (E : Type u) [Category.{v} E] [Abelian E] [Linear k E]
    (i : I), (deligneRestriction k E (U.tensor i)).IsEquivalence) :
    DeligneTensorProduct.{v,u} k C D P where
  tensor := T
  universal A _ _ _ := U.restriction_isEquivalence (localUniversal A)

end DeligneStages
end CatLib
