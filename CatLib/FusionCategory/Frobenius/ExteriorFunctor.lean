/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:52:59 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneFunctor
public import CatLib.CategoryTheory.Monoidal.DeligneMonoidalDescent
public import CatLib.CategoryTheory.Monoidal.ReverseFunctor
public import CatLib.FusionCategory.Frobenius.ExteriorSums

/-! # Strong monoidal descent for the pair of functors in §6 -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ExteriorFunctor
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Limits
open scoped NNReal CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.reverseTensor Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] {C D E R : Type 1}
    [Category.{0} C] [Category.{0} D] [Category.{0} E] [Category.{0} R]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E] [FusionCategory k R]
    (S : DeligneTensorProduct.{0,1} k D Dᴹᵒᵖ R)
    (T : DeligneTensorProduct.{0,1} k C Cᴹᵒᵖ E)
    (F : D ⥤ C) [F.Linear k] [PreservesFiniteColimits F]

def right (k : Type) [Field k] {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [FusionCategory k C] [FusionCategory k D] (F : D ⥤ C) [F.Linear k]
    [PreservesFiniteColimits F] : RightExactLinearFunctor k Dᴹᵒᵖ Cᴹᵒᵖ := by
  let : (unmopFunctor D).IsEquivalence := inferInstanceAs (unmopEquiv D).functor.IsEquivalence
  let : (mopFunctor C).IsEquivalence := inferInstanceAs (mopEquiv C).functor.IsEquivalence
  exact ⟨reversedFunctor F, show PreservesFiniteColimits (reversedFunctor F) by
      unfold reversedFunctor
      infer_instance,
    by unfold reversedFunctor; infer_instance⟩

def functor : R ⥤ E :=
  (S.mapFunctors T ⟨F,‹PreservesFiniteColimits F›,inferInstance⟩ (right k F)).obj

instance linear : (functor S T F).Linear k :=
  (S.mapFunctors T ⟨F,‹PreservesFiniteColimits F›,inferInstance⟩ (right k F)).property.2

instance rex : PreservesFiniteColimits (functor S T F) :=
  (S.mapFunctors T ⟨F,‹PreservesFiniteColimits F›,inferInstance⟩ (right k F)).property.1

instance additive : (functor S T F).Additive :=
  Functor.additive_of_preservesBinaryBiproducts _

def compare : S.tensor.obj ⋙ functor S T F ≅ F.prod (reversedFunctor F) ⋙ T.tensor.obj :=
  S.mapFunctorsIso T ⟨F,‹PreservesFiniteColimits F›,inferInstance⟩ (right k F)

variable [S.tensor.obj.Monoidal] [T.tensor.obj.Monoidal] [F.Monoidal]

instance monoidal : (functor S T F).Monoidal :=
  S.monoidalOfExterior _ _ (compare S T F)

instance compare_monoidal : (compare S T F).hom.IsMonoidal :=
  S.monoidalOfExterior_isMonoidal _ _ (compare S T F)

end CatLib.Frobenius.ExteriorFunctor
