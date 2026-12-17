/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:35:39 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneSquare
public import Mathlib.CategoryTheory.Abelian.Transfer

/-! # Deligne products of essential images

The essential image of a fully faithful right exact functor inherits the
abelian structure of its source, and the inclusion is right exact. A square
of three such embeddings therefore transports a Deligne product to the
three essential images. We use this at each finite subcoalgebra stage.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneImage
open CategoryTheory Limits Functor
set_option backward.isDefEq.respectTransparency false

universe v u
variable {A C : Type*} [Category* A] [Category* C] [Abelian A] [Abelian C]
    (F : A ⥤ C) [F.Full] [F.Faithful]

/-- Fully faithful functors identify the source with its essential image. -/
def equiv : A ≌ F.EssImageSubcategory := F.toEssImage.asEquivalence

/-- Transport the abelian structure, retaining the inherited preadditive structure. -/
@[instance_reducible] def abelian : Abelian F.EssImageSubcategory := by
  let : HasFiniteProducts F.EssImageSubcategory :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (equiv F).inverse⟩
  exact abelianOfEquivalence (equiv F).inverse

omit [Abelian A] [Abelian C] in
/-- The inclusion of a right exact full image preserves finite colimits. -/
theorem preserves [PreservesFiniteColimits F] : PreservesFiniteColimits F.essImage.ι := by
  let e := equiv F
  have : PreservesFiniteColimits (e.functor ⋙ F.essImage.ι) :=
    preservesFiniteColimits_of_natIso F.toEssImageCompι.symm
  exact preservesFiniteColimits_of_natIso
    ((Functor.associator e.inverse e.functor F.essImage.ι).symm ≪≫
      isoWhiskerRight e.counitIso F.essImage.ι ≪≫ F.essImage.ι.leftUnitor)

variable {k : Type*} [Field k] [Linear k A] [Linear k C]

instance equiv_linear [F.Linear k] : (equiv F).functor.Linear k where
  map_smul f r := ObjectProperty.hom_ext _ (F.map_smul r f)

variable {B D P Q : Type*} [Category* B] [Category* D] [Category* P] [Category* Q]
    [Abelian B] [Abelian D] [Abelian P] [Abelian Q]
    [Linear k B] [Linear k D] [Linear k P] [Linear k Q]
    (G : B ⥤ D) (H : P ⥤ Q) [G.Full] [G.Faithful] [H.Full] [H.Faithful]
    [F.Linear k] [G.Linear k] [H.Linear k]

attribute [local instance] abelian

/-- Test the square in the ambient category. Faithfulness of the inclusion
lets us recover its commutativity within the full subcategory. -/
def ofAmbientSquare (T : DeligneTensorProduct.{v,u} k A B P)
    (S : RightExactBilinearFunctor k F.EssImageSubcategory G.EssImageSubcategory
      H.EssImageSubcategory)
    (iso : (equiv F).functor.prod (equiv G).functor ⋙ S.obj ⋙ H.essImage.ι ≅ T.tensor.obj ⋙ H) :
    DeligneTensorProduct.{v,u} k F.EssImageSubcategory G.EssImageSubcategory
      H.EssImageSubcategory := by
  refine T.ofSquare (equiv F) (equiv G) (equiv H) S ?_
  refine NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (iso.app X)) ?_
  intro X Y f
  exact ObjectProperty.hom_ext _ (iso.hom.naturality f)

end CatLib.DeligneImage
