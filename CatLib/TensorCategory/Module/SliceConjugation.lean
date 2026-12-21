/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 10:09:29 +08:00
-/
module

public import CatLib.TensorCategory.Module.SliceAction

/-! # Transport of actions on a slice -/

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
    [Category.{v} A] [Category* B] [Category.{v} M] [Category* H]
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
    {N : Type*} [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction B N]
    (T : ModuleEquivalence B H N) [T.toFunctor.Linear k]
local notation "V" => T.toModuleFunctor
local notation "W" => T.inverse.toModuleFunctor
local notation "E" => T.toFunctor.asEquivalence
local notation "G" => F ⋙ (T.dualEquivalence k).functor
local notation "K" => J.comp ((R) (V))
open ModuleFunctor

/-- The transported comparison first cancels the inserted inverse equivalence. -/
def transportIso (X : D) :
    letI := RestrictAction.action i H
    letI := RestrictAction.action i N
    (K).comp ((R) (((G).obj X).unmop.obj)) ≅ X.unmop.obj.comp (K) := by
  let := RestrictAction.action i H
  let := RestrictAction.action i N
  let L := (F.obj X).unmop.obj
  let a := (compAssoc (V) ((W).comp L) (V)).symm ≪≫
    (postcompose (V) H).mapIso (cancelSource (V) (W) T.unitIso.symm L)
  let b := RestrictAction.compIso i (V) (((W).comp L).comp (V)) ≪≫
    (RestrictAction.restriction i H N).mapIso a ≪≫ (RestrictAction.compIso i L (V)).symm
  exact compAssoc J _ _ ≪≫ (precompose J N).mapIso b ≪≫ (compAssoc J _ _).symm ≪≫
    (postcompose ((R) (V)) M).mapIso (s.iso X) ≪≫ compAssoc X.unmop.obj J _

theorem transportIso_app (X : D) (m : M) :
    letI := RestrictAction.action i H
    letI := RestrictAction.action i N
    (s.transportIso T X).hom.hom.app m =
      T.toFunctor.map ((F.obj X).unmop.obj.toFunctor.map ((E).unitIso.inv.app ((U).obj m)) ≫
        (s.iso X).hom.hom.app m) := by
  let := RestrictAction.action i H
  let := RestrictAction.action i N
  let L := (F.obj X).unmop.obj
  change 𝟙 _ ≫ (𝟙 _ ≫ (𝟙 _ ≫ T.toFunctor.map
    ((cancelSource (V) (W) T.unitIso.symm L).hom.hom.app ((U).obj m))) ≫ 𝟙 _) ≫
      𝟙 _ ≫ T.toFunctor.map ((s.iso X).hom.hom.app m) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id, cancelSource_hom_app,CategoryTheory.Functor.map_comp]
  rfl

local notation "η" => (E).unitIso.inv
local notation "P" => T.toFunctor
local notation "L" => fun X => (F.obj X).unmop.obj.toFunctor

/-- Transport the coherent slice action by conjugating the endofunctors. -/
def transport :
    letI := RestrictAction.action i H
    letI := RestrictAction.action i N
    SliceAction i (G) (K) := by
  let := RestrictAction.action i H
  let := RestrictAction.action i N
  refine { iso := s.transportIso T, natural := ?_, unit := ?_, tensor := ?_ }
  · intro X Y f m
    rw [transportIso_app,transportIso_app]
    let u := (U).obj m
    change (P).map ((F.map f).unmop.hom.hom.app ((E).inverse.obj ((P).obj u))) ≫ _ =
      _ ≫ (P).map ((U).map (f.unmop.hom.hom.app m))
    rw [← (P).map_comp,← (P).map_comp,← (F.map f).unmop.hom.hom.naturality_assoc]
    erw [s.natural,Category.assoc]
  · intro m
    rw [transportIso_app]
    let u := (U).obj m
    change ((conjugationUnitIso T).hom.hom.app ((P).obj u) ≫
      (P).map ((ε F).unmop.hom.hom.app ((E).inverse.obj ((P).obj u)))) ≫ _ = _
    rw [conjugationUnitIso_app,Category.assoc,← (P).map_comp,← (ε F).unmop.hom.hom.naturality_assoc]
    erw [s.unit,Category.comp_id]
    let e := T.toFunctor.asEquivalence
    change e.counitIso.inv.app (e.functor.obj u) ≫ e.functor.map (e.unitIso.inv.app u) = 𝟙 _
    simp
  · intro X Y m
    rw [transportIso_app,transportIso_app,transportIso_app]
    let u := (U).obj m
    let a := ((L) Y).map ((η).app u) ≫ (s.iso Y).hom.hom.app m
    change ((conjugationTensorIso T (F.obj Y).unmop.obj (F.obj X).unmop.obj).hom.hom.app ((P).obj u) ≫
      (P).map ((μ F X Y).unmop.hom.hom.app ((E).inverse.obj ((P).obj u)))) ≫ _ =
      (P).map (((L) X).map ((E).inverse.map ((P).map a))) ≫ _
    rw [conjugationTensorIso_app,Category.assoc,← (P).map_comp,← (μ F X Y).unmop.hom.hom.naturality_assoc]
    erw [s.tensor,← (P).map_comp,← (P).map_comp]
    apply congrArg (P).map
    change ((L) X).map ((η).app _) ≫ ((L) X).map (((L) Y).map ((η).app u)) ≫ _ = _
    rw [← Category.assoc,← ((L) X).map_comp, ← Category.assoc,← ((L) X).map_comp,
      ← Category.assoc,← ((L) X).map_comp]
    exact congrArg (fun f => ((L) X).map f ≫ (s.iso X).hom.hom.app (Y.unmop.obj.toFunctor.obj m))
      ((Category.assoc _ _ _).trans ((η).naturality a).symm)

section
variable {B' N' : Type*} [Category.{v} B'] [Category.{v} N']
    [MonoidalCategory B'] [Abelian N'] [Linear k N'] [MonoidalLeftAction B' N']
    (j : A ⥤ B') [j.Monoidal]
    (I : letI := RestrictAction.action j N'; RightExactModuleFunctor A M N' k)
    [(ExtensionLift.orbit j I).IsEquivalence]
    (L' : DualModuleCategory A M k ⥤ DualModuleCategory B' N' k) [L'.Monoidal]

/-- A coherent action on a generating slice identifies the tensor functor
with the canonical lift, including the comparison on the slice. -/
theorem identifies_lift (r : letI := RestrictAction.action j N'; SliceAction j L' I.obj) :
    letI := RestrictAction.action j N'
    ∃ e : L' ≅ ExtensionLift.lift j I, e.hom.IsMonoidal ∧
      ∀ X m, (e.hom.app X).unmop.hom.hom.app (I.obj.toFunctor.obj m) ≫
        (ExtensionLift.atSlice j I X m).hom = (r.iso X).hom.hom.app m := by
  let := RestrictAction.action j N'
  exact ExtensionLift.unique j I L' (fun X => ModuleFunctor.forget.mapIso (r.iso X))
    (fun X => (r.iso X).hom.comm) (fun g m => r.natural g m) r.unit r.tensor
end

end CatLib.SliceAction
