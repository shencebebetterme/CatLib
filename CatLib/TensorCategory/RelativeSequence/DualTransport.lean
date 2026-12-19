/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:24:28 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.DualEvaluation
public import CatLib.TensorCategory.Module.MoritaTransport

/-! # Transport of dual models along module equivalences -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.DualModel
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    {M : Type*} [Category.{v} M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] (d : DualModel k C M D)

variable {N : Type*} [Category.{v} N] [Abelian N] [Linear k N]
    [MonoidalLeftAction C N] [LinearModuleCategory C N k] (S : ModuleEquivalence C M N)

omit [Linear k M] [LinearModuleCategory C M k] [Linear k N] [LinearModuleCategory C N k] in
include S in
/-- Equivariant equivalences preserve transitivity. -/
theorem move_transitive (t : TransitiveAction C M) : TransitiveAction C N := by
  let F := S.toFunctor
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  intro x hx y
  let u := F.objObjPreimageIso x
  let v := F.objObjPreimageIso y
  have hn : ¬ IsZero (F.objPreimage x) := fun z => hx ((F.map_isZero z).of_iso u.symm)
  obtain ⟨X,m,i,p,mi,ep⟩ := t _ hn (F.objPreimage y)
  exact ⟨X,_,F.map i ≫ (Functor.LeftLinear.μₗIso S.toFunctor X _).inv ≫
    (actionLeft N X).map u.hom,F.map p ≫ v.hom,inferInstance,inferInstance⟩

/-- Transport a model by conjugating its endofunctors. -/
def move : DualModel k C N D := by
  let := d.linear
  let := d.monoidal
  let := d.additive
  let := ModuleFunctor.linearOfAction k S.toModuleFunctor
  let (X : C) : (actionLeft M X).Additive := Functor.additive_of_preserves_binary_products _
  let (X : C) : (actionLeft N X).Additive := Functor.additive_of_preserves_binary_products _
  let e := d.equiv.trans (S.dualEquivalence k)
  exact ⟨e,inferInstanceAs (d.equiv.functor ⋙ (S.dualEquivalence k).functor).Monoidal,
    Functor.additive_of_preserves_binary_products _,(inferInstance :
      (d.equiv.functor ⋙ (S.dualEquivalence k).functor).Linear k)⟩

/-- Evaluation in the new model intertwines with the given equivalence. -/
def moveIso (X : D) :
    letI := d.evalAction
    letI := (d.move S).evalAction
    S.toFunctor ⋙ actionLeft N X ≅ actionLeft M X ⋙ S.toFunctor := by
  let := d.evalAction
  let := (d.move S).evalAction
  exact Functor.isoWhiskerRight S.toFunctor.asEquivalence.unitIso.symm
    (actionLeft M X ⋙ S.toFunctor)

end CatLib.RelativeSequence.DualModel
