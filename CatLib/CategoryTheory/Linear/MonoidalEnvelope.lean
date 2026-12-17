/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:42:48 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MatrixFunctor
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Strong tensor functors out of the additive envelope

The matrix extension of `F : C ⥤ D` followed by biproducts in `D` is `Mat_.lift F`.
Its restriction to singletons is monoidally isomorphic to `F`. This allows tensor
equivalences to be checked on a family of additive generators closed under tensor.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdditiveEnvelope
open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe v
variable {C D : Type (v+1)} [Category.{v} C] [Category.{v} D] [Preadditive C]
    [Preadditive D] [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive C]
    [MonoidalPreadditive D] (F : C ⥤ D) [F.Additive] [F.Monoidal]

/-- The square of singleton embeddings and the entrywise functor commutes. -/
def singletonSquare : Mat_.embedding C ⋙ F.mapMat_ ≅ F ⋙ Mat_.embedding D :=
  Iso.refl _

instance : (singletonSquare F).hom.IsMonoidal where
  unit := by
    rw [show (singletonSquare F).hom.app _ = 𝟙 _ from rfl, Category.comp_id]
    rw [comp_ε, comp_ε]
    change ε F.mapMat_ ≫ F.mapMat_.map (𝟙 _) = 𝟙 _ ≫ (Mat_.embedding D).map (ε F)
    erw [F.mapMat_.map_id, Category.comp_id,Category.id_comp]
    funext ⟨⟩ ⟨⟩
    exact reindexMap_apply (M := 𝟙_ (Mat_ D)) (N := F.mapMat_.obj (𝟙_ (Mat_ C)))
      (Equiv.refl PUnit) (fun _ => ε F) _
  tensor X Y := by
    change μ (Mat_.embedding C ⋙ F.mapMat_) X Y ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ (F ⋙ Mat_.embedding D) X Y
    rw [Category.comp_id,id_tensorHom_id,Category.id_comp,comp_μ,comp_μ]
    funext ⟨⟨⟩,⟨⟩⟩ ⟨⟩
    let : Unique (F.mapMat_.obj ((Mat_.embedding C).obj X ⊗ (Mat_.embedding C).obj Y)).ι :=
      ⟨⟨(PUnit.unit,PUnit.unit)⟩,fun _ => rfl⟩
    let : Unique ((Mat_.embedding D).obj (F.obj X ⊗ F.obj Y)).ι := inferInstanceAs (Unique PUnit)
    rw [Mat_.comp_apply, Mat_.comp_apply, Fintype.sum_unique, Fintype.sum_unique]
    have h := reindexMap_apply (M := F.mapMat_.obj ((Mat_.embedding C).obj X) ⊗
        F.mapMat_.obj ((Mat_.embedding C).obj Y))
      (N := F.mapMat_.obj ((Mat_.embedding C).obj X ⊗ (Mat_.embedding C).obj Y))
      (Equiv.refl (PUnit × PUnit)) (fun _ => μ F X Y) (PUnit.unit,PUnit.unit)
    exact (congrArg (· ≫ F.map (𝟙 (X ⊗ Y))) h).trans
      (by rw [F.map_id, Category.comp_id]; exact (Category.id_comp _).symm)

variable [HasFiniteBiproducts D]

/-- The monoidal structure on the sum functor is adjoint to the singleton inclusion. -/
@[instance_reducible] def sumMonoidal (D : Type (v+1)) [Category.{v} D] [Preadditive D]
    [MonoidalCategory D] [MonoidalPreadditive D] [HasFiniteBiproducts D] :
    (Mat_.lift (𝟭 D)).Monoidal := by
  let e : D ≌ Mat_ D := (Mat_.equivalenceSelfOfHasFiniteBiproducts D).symm
  exact @Equivalence.inverseMonoidal _ _ _ _ _ _ e (inferInstance : (Mat_.embedding D).Monoidal)

/-- Finite sums extend tensor functors, distributing tensor over summands. -/
@[instance_reducible] def liftMonoidal : (Mat_.lift F).Monoidal := by
  letI := sumMonoidal D
  exact inferInstanceAs (F.mapMat_ ⋙ Mat_.lift (𝟭 D)).Monoidal

/-- The biproduct of a singleton is canonically the given object.
Using the unit of the monoidal equivalence makes the unit and tensor squares explicit. -/
def singletonSum (D : Type (v+1)) [Category.{v} D] [Preadditive D]
    [MonoidalCategory D] [MonoidalPreadditive D] [HasFiniteBiproducts D] :
    Mat_.embedding D ⋙ Mat_.lift (𝟭 D) ≅ 𝟭 D :=
  (Mat_.equivalenceSelfOfHasFiniteBiproducts D).symm.unitIso.symm

theorem singletonSum_monoidal : letI := sumMonoidal D
    (singletonSum D).hom.IsMonoidal := by
  let e := (Mat_.equivalenceSelfOfHasFiniteBiproducts D).symm
  let : e.functor.Monoidal := (inferInstance : (Mat_.embedding D).Monoidal)
  let := e.inverseMonoidal
  exact (inferInstance : e.unitIso.inv.IsMonoidal)

/-- Restricting the extension to singleton families recovers the input functor. -/
def singletonLiftIso : Mat_.embedding C ⋙ Mat_.lift F ≅ F :=
  (Functor.associator (Mat_.embedding C) F.mapMat_ (Mat_.lift (𝟭 D))).symm ≪≫
    Functor.isoWhiskerRight (singletonSquare F) (Mat_.lift (𝟭 D)) ≪≫
    Functor.associator F (Mat_.embedding D) (Mat_.lift (𝟭 D)) ≪≫
    Functor.isoWhiskerLeft F (singletonSum D) ≪≫ F.rightUnitor

theorem singletonLiftIso_monoidal : letI := liftMonoidal F
    (singletonLiftIso F).hom.IsMonoidal := by
  let := sumMonoidal D
  let : (singletonSum D).hom.IsMonoidal := singletonSum_monoidal
  exact (inferInstance : NatTrans.IsMonoidal
    ((Functor.associator (Mat_.embedding C) F.mapMat_ (Mat_.lift (𝟭 D))).inv ≫
      Functor.whiskerRight (singletonSquare F).hom (Mat_.lift (𝟭 D)) ≫
      (Functor.associator F (Mat_.embedding D) (Mat_.lift (𝟭 D))).hom ≫
      Functor.whiskerLeft F (singletonSum D).hom ≫ F.rightUnitor.hom))

end CatLib.AdditiveEnvelope
