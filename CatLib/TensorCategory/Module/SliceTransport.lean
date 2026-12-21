/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 10:13:48 +08:00
-/
module

public import CatLib.TensorCategory.Module.SliceConjugation

/-! # Identification of a transported lift -/

@[expose] public section
noncomputable section
namespace CatLib.SliceAction
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction
open Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4800
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
universe v
variable {k : Type*} [Field k] {A B M H : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} M] [Category* H]
    [MonoidalCategory A] [MonoidalCategory B]
    [Abelian M] [Linear k M] [Abelian H] [Linear k H]
    [MonoidalLeftAction A M] [MonoidalLeftAction B H]
    (i : A ⥤ B) [i.Monoidal]
local notation "D" => DualModuleCategory A M k
variable (F : DualModuleCategory A M k ⥤ DualModuleCategory B H k) [F.Monoidal]
    (J : letI := RestrictAction.action i H; ModuleFunctor A M H)
local notation "R" => RestrictAction.restrict i
local notation "U" => (letI := RestrictAction.action i H; J.toFunctor)

variable {i F J} (s : SliceAction i F J)
    {N : Type*} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction B N]
    (T : ModuleEquivalence B N H) [T.inverse.toFunctor.Linear k]

    (I : letI := RestrictAction.action i N; RightExactModuleFunctor A M N k)
    [(ExtensionLift.orbit i I).IsEquivalence]
    (p : letI := RestrictAction.action i N
         letI := RestrictAction.action i H
         I.obj.comp (RestrictAction.restrict i T.toModuleFunctor) ≅ J)

include p s in
/-- Transport along a marked equivalence gives the canonical lift
on a generating model. -/
theorem lift_along :
    ∃ z : F ⋙ (T.inverse.dualEquivalence k).functor ≅ ExtensionLift.lift i I,
      z.hom.IsMonoidal := by
  let := RestrictAction.action i N
  let := RestrictAction.action i H
  let e : ((R) T.toModuleFunctor).comp ((R) T.inverse.toModuleFunctor) ≅ ModuleFunctor.id A N :=
    RestrictAction.compIso i T.toModuleFunctor T.inverse.toModuleFunctor ≪≫
    (RestrictAction.restriction i N N).mapIso T.unitIso.symm ≪≫
    (rightExactModuleFunctor A N N k).ι.mapIso (RestrictAction.restrictionUnitIso i N k).symm
  let v := (ModuleFunctor.cancelTarget _ _ e I.obj).symm ≪≫
    (ModuleFunctor.postcompose ((R) T.inverse.toModuleFunctor) M).mapIso p
  let r := (s.transport T.inverse).changeSlice v
  obtain ⟨z,m,_⟩ := identifies_lift i I _ r
  exact ⟨z,m⟩

end CatLib.SliceAction
