/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:48:06 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Graded.Basic

/-! # Tensoring linear functors and natural transformations

The Deligne universal property extends a pair of transformations from
exterior products. The counit of the hom equivalence computes this
extension. We also compare tensor products of identities and composites.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory Functor
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
  (X Y A B : TwoVect.{u,u+1} k)

/-- Before extending through the source Deligne product, compose both
input functors with the exterior tensor of the target categories. -/
def exteriorHomFunctor :
    (X ⟶ A) × (Y ⟶ B) ⥤ RightExactBilinearFunctor k X Y (tensor A B) :=
  (rightExactBilinear k X Y (tensor A B)).lift
    (((rightExactLinear k X A).ι.prod (rightExactLinear k Y B).ι) ⋙
      prodFunctor ⋙ (whiskeringRight _ _ _).obj (deligne A B).tensor.obj)
    (fun F => ((deligne A B).tensor.precompose F.1 F.2).property)

/-- The Deligne product as a functor on pairs of hom categories. -/
def tensorFunctor :
    (X ⟶ A) × (Y ⟶ B) ⥤ (tensor X Y ⟶ tensor A B) :=
  exteriorHomFunctor X Y A B ⋙ (tensorHomEquivalence X Y (tensor A B)).inverse

variable {X Y A B} {P Q : TwoVect.{u,u+1} k}

@[simp] theorem tensorFunctor_obj (F : X ⟶ A) (H : Y ⟶ B) :
    (tensorFunctor X Y A B).obj (F, H) = tensorHom F H := rfl

/-- The transformation on pure tensors is the exterior tensor of the
two components, after applying the standard comparison isomorphisms. -/
theorem tensorFunctor_naturality {F F' : X ⟶ A} {H H' : Y ⟶ B}
    (a : F ⟶ F') (b : H ⟶ H') :
    Functor.whiskerLeft (deligne X Y).tensor.obj
      ((tensorFunctor X Y A B).map (a ×ₘ b)).hom ≫ (tensorHomIso F' H').hom =
    (tensorHomIso F H).hom ≫
      Functor.whiskerRight (NatTrans.prod a.hom b.hom) (deligne A B).tensor.obj := by
  let E := tensorHomEquivalence X Y (tensor A B)
  exact congrArg (fun t => t.hom)
    (E.counitIso.hom.naturality ((exteriorHomFunctor X Y A B).map (a ×ₘ b)))

/-- The tensor of identity functors is canonically isomorphic to the identity. -/
def tensorIdentity (X Y : TwoVect.{u,u+1} k) :
    tensorHom (𝟙 X) (𝟙 Y) ≅ 𝟙 (tensor X Y) :=
  ObjectProperty.isoMk _ ((deligne X Y).isoOfRestriction _ _
    (tensorHomIso (𝟙 X) (𝟙 Y)))

/-- The comparison of the tensor of composites and the composite of
tensors is induced by their common value on exterior products. -/
def tensorComposite (F : X ⟶ A) (H : Y ⟶ B) (F' : A ⟶ P) (H' : B ⟶ Q) :
    tensorHom F H ≫ tensorHom F' H' ≅ tensorHom (F ≫ F') (H ≫ H') :=
  ObjectProperty.isoMk _ ((deligne X Y).isoOfRestriction _ _
    ((Functor.associator (deligne X Y).tensor.obj (tensorHom F H).obj
      (tensorHom F' H').obj).symm ≪≫
      isoWhiskerRight (tensorHomIso F H) _ ≪≫ Functor.associator _ _ _ ≪≫
      isoWhiskerLeft _ (tensorHomIso F' H') ≪≫ (Functor.associator _ _ _).symm ≪≫
      (tensorHomIso (F ≫ F') (H ≫ H')).symm))

end CatLib.TwoCategory.TwoVect
