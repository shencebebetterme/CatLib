/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:59:34 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExteriorLinearity
public import CatLib.TensorCategory.RelativeSequence.RegularDualOrbit

/-! # Recovering exterior translations from the unit slice -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M]
    [Abelian N] [Linear k N]
    [MonoidalLeftAction A M]
    [MonoidalLeftAction B N]
    {i : A ⥤ B} [i.Monoidal]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}

open MixedRankOne.ExteriorAction

/-- Given right translations on N, agreement with the exterior product
on the unit slice suffices. All A-lineators on the other slices and
their compatibility with translations are consequences. -/
theorem exterior_of_slice (P : C ⥤ ModuleFunctor B N N) [P.Monoidal]
    (j : letI := RestrictAction.action i N; (slice T).LeftLinear A)
    (u : P ⋙ ModuleFunctor.forget ⋙ (Functor.whiskeringLeft M N N).obj (slice T) ≅
      Functor.curry.obj T.tensor.obj) :
    ExteriorTranslations i T := by
  let := RestrictAction.action i N
  let J : ModuleFunctor A M N := { toFunctor := slice T, linear := j }
  let R := RestrictAction.restriction i N N
  let Q := P ⋙ R ⋙ ModuleFunctor.precompose J N
  let e : Q ⋙ ModuleFunctor.forget ≅ Functor.curry.obj T.tensor.obj := u
  refine ⟨ofIso Q e,P,⟨inferInstance⟩,?_,?_⟩
  · intro m
    exact ⟨Functor.isoWhiskerRight u ((CategoryTheory.evaluation M N).obj m)⟩
  · intro x Y
    let h := (ModuleFunctor.postcompose (R.obj (P.obj Y)) M).mapIso (familyIso Q e x).symm
    let a := RestrictAction.compIso i (P.obj x) (P.obj Y) ≪≫
      R.mapIso (Functor.Monoidal.μIso P x Y)
    exact ⟨h ≪≫ ModuleFunctor.compAssoc J _ _ ≪≫
      (ModuleFunctor.precompose J N).mapIso a ≪≫ familyIso Q e (x ⊗ Y)⟩

end CatLib.RelativeSequence
