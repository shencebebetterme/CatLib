/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:15:33 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaLineator
public import CatLib.TensorCategory.Module.MoritaTransport

/-! # Transport of a Morita witness preserves its bimodule category -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaDualEquivalence
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option maxHeartbeats 1600000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
section
variable {C M N : Type*} [Category* C] [Category* M] [Category* N]
    [MonoidalCategory C] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    (T : ModuleEquivalence C M N)
local notation "U" => T.inverse.toModuleFunctor
local notation "A" => T.toModuleFunctor
local notation "W" => CategoryTheory.Equivalence.functor (ModuleFunctor.congr T T)
local notation "J" => T.toFunctor.asEquivalence.unitIso.inv
open ModuleFunctor

def transportIso (G : ModuleFunctor C M M) :
    (A).comp ((W).obj G) ≅ G.comp (A) :=
  (compAssoc (A) ((U).comp G) (A)).symm ≪≫
    (postcompose (A) M).mapIso (cancelSource (A) (U) T.unitIso.symm G)

theorem transportIso_app (G : ModuleFunctor C M M) (m : M) :
    (transportIso T G).hom.hom.app m =
      T.toFunctor.map (G.toFunctor.map ((J).app m)) := by
  change 𝟙 _ ≫ T.toFunctor.map ((cancelSource (A) (U) T.unitIso.symm G).hom.hom.app m) = _
  rw [Category.id_comp,cancelSource_hom_app]
  rfl

theorem transportTensor (G H L : ModuleFunctor C M M) (f : G.comp H ⟶ L) (m : M) :
    ((conjugationTensorIso T G H).hom.hom.app (T.toFunctor.obj m) ≫
        ((W).map f).hom.app (T.toFunctor.obj m)) ≫ (transportIso T L).hom.hom.app m =
      ((W).obj H).toFunctor.map ((transportIso T G).hom.hom.app m) ≫
        (transportIso T H).hom.hom.app (G.toFunctor.obj m) ≫ T.toFunctor.map (f.hom.app m) := by
  simp only [transportIso_app,conjugationTensorIso_app,conjugation_map_app,Category.assoc]
  let E := T.toFunctor.asEquivalence
  let g := G.toFunctor.map ((J).app m)
  change T.toFunctor.map (H.toFunctor.map ((J).app _)) ≫ _ ≫ _ =
    T.toFunctor.map (H.toFunctor.map ((E.functor ⋙ E.inverse).map g)) ≫ _ ≫ _
  simp only [← T.toFunctor.map_comp]
  erw [← f.hom.naturality,← Category.assoc,← Category.assoc,← H.toFunctor.map_comp,
    ← H.toFunctor.map_comp,(J).naturality g]
  rfl

end

variable {k : Type*} [Field k]
    {C D M N : Type*} [Category* C] [Category* D] [Category* M] [Category* N]
    [Abelian C] [Abelian D] [Abelian M] [Abelian N]
    [Linear k C] [Linear k D] [Linear k M] [Linear k N]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    (e : MoritaDualEquivalence (C := C) (D := D) k M)
local notation "R" => e.equiv.functor
variable (T : ModuleEquivalence C M N) [T.toFunctor.Linear k]
    [∀ X : C, (actionLeft M X).Additive] [∀ X : C, (actionLeft N X).Additive]
    [∀ X : C, (actionLeft M X).Linear k] [∀ X : C, (actionLeft N X).Linear k]
local notation "A" => T.toModuleFunctor

def transportComparison : Comparison e (e.transport T) (A) where
  iso X := transportIso T ((R).obj X).unmop.obj
  natural {X Y} f m := by
    let g := ((R).map f).unmop.hom.hom
    change T.toFunctor.map (g.app _) ≫ (transportIso T _).hom.hom.app m =
      (transportIso T _).hom.hom.app m ≫ T.toFunctor.map (g.app m)
    erw [transportIso_app,transportIso_app,← T.toFunctor.map_comp,← T.toFunctor.map_comp,
      g.naturality]
    rfl
  tensor X Y m := transportTensor T ((R).obj Y).unmop.obj ((R).obj X).unmop.obj
    ((R).obj (X ⊗ Y)).unmop.obj (μ (R) X Y).unmop.hom m

end CatLib.MoritaDualEquivalence
