/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 11:28:25 +08:00
-/
module

public import CatLib.FusionCategory.BraidedEmbedding

/-! # Restricting a linear braided equivalence

A braided embedding is equivalent to its full image. Restricting both
source and target along corresponding full monoidal subcategories then
gives an equivalence whose underlying functor is the original functor
on each object and each morphism.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

namespace LinearBraidedEmbedding
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]

/-- A braided tensor embedding is a linear braided equivalence onto any
full monoidal subcategory whose objects are precisely its essential image. -/
def equivToImage (j : LinearBraidedEmbedding k C D) (P : ObjectProperty D) [P.IsMonoidal]
    (h : ∀ W, P W ↔ j.F.essImage W) : LinearBraidedEquivalence k C P.FullSubcategory := by
  let m := fun V => (h _).mpr (j.F.obj_mem_essImage V)
  let f := j.restrict P m
  exact { equiv := P.liftEquivalence j.F m j.ff (fun Y => (h Y).mp)
          braided := f.braided, additive := f.additive, linear := f.linear }

/-- Corestriction recovers the original embedding after the inclusion. -/
def restrictIso (j : LinearBraidedEmbedding k C D) (P : ObjectProperty D) [P.IsMonoidal]
    (h : ∀ X, P (j.F.obj X)) : (j.restrict P h).F ⋙ P.ι ≅ j.F := Iso.refl _

instance restrictIso_monoidal (j : LinearBraidedEmbedding k C D) (P : ObjectProperty D)
    [P.IsMonoidal] (h : ∀ X, P (j.F.obj X)) :
    (j.restrictIso P h).hom.IsMonoidal := by
  refine ⟨?_,fun X Y => ?_⟩
  · change (𝟙 _ ≫ ε j.F) ≫ 𝟙 _ = ε j.F
    simp
  · change (𝟙 _ ≫ μ j.F X Y) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ j.F X Y
    simp

/-- The monoidal lift along the full image. -/
def imageIso (j : LinearBraidedEmbedding k C D) (P : ObjectProperty D) [P.IsMonoidal]
    (h : ∀ W, P W ↔ j.F.essImage W) :
    (j.equivToImage P h).equiv.functor ⋙ P.ι ≅ j.F :=
  j.restrictIso P (fun V => (h _).mpr (j.F.obj_mem_essImage V))

instance imageIso_monoidal (j : LinearBraidedEmbedding k C D) (P : ObjectProperty D)
    [P.IsMonoidal] (h : ∀ W, P W ↔ j.F.essImage W) :
    (j.imageIso P h).hom.IsMonoidal :=
  j.restrictIso_monoidal P (fun V => (h _).mpr (j.F.obj_mem_essImage V))

variable {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]
  [Preadditive B] [Linear k B] (i : LinearBraidedEmbedding k B D)
  [i.F.essImage.IsMonoidal] (j : LinearBraidedEmbedding k C D)
  (h : ∀ X, i.F.essImage (j.F.obj X))

/-- Factor a braided embedding through another one whose image contains it.
There are no assumptions of semisimplicity or rigidity. -/
def factorThrough : LinearBraidedEmbedding k C B :=
  let e := i.equivToImage i.F.essImage (fun _ => Iff.rfl)
  (j.restrict i.F.essImage h).trans { F := e.symm.equiv.functor, ff := e.symm.equiv.fullyFaithfulFunctor }

/-- The composite of the factor with the given embedding recovers the original functor. -/
def factorThroughIso : (i.factorThrough j h).F ⋙ i.F ≅ j.F :=
  let e := i.equivToImage i.F.essImage (fun _ => Iff.rfl)
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft (j.restrict i.F.essImage h).F e.equiv.counitIso)
    i.F.essImage.ι

set_option synthInstance.maxSize 4096 in
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
/-- The comparison is a monoidal natural isomorphism. -/
instance factorThroughIso_monoidal : (i.factorThroughIso j h).hom.IsMonoidal := by
  let P := i.F.essImage
  let e := i.equivToImage P (fun _ => Iff.rfl)
  let f := j.restrict P h
  let := e.equiv.inverseMonoidal
  let : e.equiv.counitIso.hom.IsMonoidal := inferInstanceAs e.equiv.counit.IsMonoidal
  let w := Functor.isoWhiskerRight (Functor.isoWhiskerLeft f.F e.equiv.counitIso) P.ι
  let u := (Functor.isoWhiskerLeft (f.F ⋙ e.equiv.inverse) (i.imageIso P (fun _ => Iff.rfl))).symm ≪≫
    (Functor.associator f.F e.equiv.inverse (e.equiv.functor ⋙ P.ι)) ≪≫
    Functor.isoWhiskerLeft f.F (Functor.associator e.equiv.inverse e.equiv.functor P.ι).symm ≪≫
    (Functor.associator f.F (e.equiv.inverse ⋙ e.equiv.functor) P.ι).symm ≪≫ w ≪≫
    Functor.isoWhiskerRight f.F.rightUnitor P.ι ≪≫ j.restrictIso P h
  have hu : u.hom.IsMonoidal := by
    dsimp only [u,w,Iso.trans_hom,Iso.symm_hom,Functor.isoWhiskerLeft_inv,
      Functor.isoWhiskerLeft_hom,Functor.isoWhiskerRight_hom]
    infer_instance
  have eq : (i.factorThroughIso j h).hom = u.hom := by
    ext X
    simp [u,w,e,f,P,factorThroughIso,imageIso,restrictIso]
    exact (Category.id_comp _).symm
  rw [eq]
  exact hu

end LinearBraidedEmbedding

namespace LinearBraidedEquivalence
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]

variable (e : LinearBraidedEquivalence k C D)
  (S : ObjectProperty C) (T : ObjectProperty D)
  [S.IsMonoidal] [T.IsMonoidal] [T.IsClosedUnderIsomorphisms]
  (h : ∀ X, T (e.equiv.functor.obj X) ↔ S X)

/-- Restrict along arbitrary corresponding full monoidal subcategories.
Only the target property needs to be closed under isomorphism. -/
def restrictTo : LinearBraidedEquivalence k S.FullSubcategory T.FullSubcategory := by
  let j : LinearBraidedEmbedding k S.FullSubcategory D := {
    F := S.ι ⋙ e.equiv.functor
    ff := S.fullyFaithfulι.comp e.equiv.fullyFaithfulFunctor }
  apply j.equivToImage T
  intro Y
  constructor
  · intro hy
    let c := e.equiv.counitIso.app Y
    exact ⟨⟨e.equiv.inverse.obj Y,(h _).mp (T.prop_of_iso c.symm hy)⟩,⟨c⟩⟩
  · rintro ⟨X,⟨i⟩⟩
    exact T.prop_of_iso i ((h X.obj).mpr X.property)

@[simp] theorem restrictTo_obj (X : S.FullSubcategory) :
    ((e.restrictTo S T h).equiv.functor.obj X).obj = e.equiv.functor.obj X.obj := rfl

/-- Compatibility with both full inclusions. -/
def restrictToIso :
    (e.restrictTo S T h).equiv.functor ⋙ T.ι ≅ S.ι ⋙ e.equiv.functor := Iso.refl _

instance restrictToIso_monoidal : (e.restrictToIso S T h).hom.IsMonoidal := by
  let j : LinearBraidedEmbedding k S.FullSubcategory D := {
    F := S.ι ⋙ e.equiv.functor
    ff := S.fullyFaithfulι.comp e.equiv.fullyFaithfulFunctor }
  exact j.restrictIso_monoidal T (fun X => (h _).mpr X.property)

end LinearBraidedEquivalence
end CatLib
