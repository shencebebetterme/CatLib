/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:43:37 +08:00
-/
module

public import CatLib.FusionCategory.ModuleCoinduction.Gram
public import CatLib.TwoCategory.Modules.Relative.FlipFunctor
public import CatLib.FusionCategory.ReverseTensor
import CatLib.TensorCategory.Module.Conjugation

/-! # Pairing coinduced functors from either side

For a pair of bimodule categories, compute the three pairings between
functors coinduced on the left and on the right. The mixed pairing is
the dimension of the space of ordinary natural transformations.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleCoinduction
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction MonoidalRightAction BimoduleFlip
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  MonoidalRightAction.monoidalOppositeRightAction

local instance reverseJoint (D : Type*) [Category* D] [FusionCategory ℂ D] :
    FusionCategory ℂ Dᴹᵒᵖ := FusionCategory.reverseTensor (C := D) (k := ℂ)

variable (C D : Type*) [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]
  [Fintype (SimpleClass C)] [Fintype (SimpleClass Dᴹᵒᵖ)]
  {M N : Type*} [Category* M] [Category* N] [Abelian M] [Abelian N] [Linear ℂ M] [Linear ℂ N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [LinearModuleCategory C M ℂ] [LinearModuleCategory C N ℂ]
  [MonoidalRightAction D M] [MonoidalRightAction D N]
  [bM : BimoduleCategory C D M] [bN : BimoduleCategory C D N]
  [LinearModuleCategory Dᴹᵒᵖ M ℂ] [LinearModuleCategory Dᴹᵒᵖ N ℂ]
  [∀ Y : D, (MonoidalRightAction.actionRight N Y).Additive]
  [∀ Y : D, (MonoidalRightAction.actionRight N Y).Linear ℂ]
  [Finite (SimpleClass M)] [∀ n n' : N, Module.Finite ℂ (n ⟶ n')]

local instance jointAdd (X : Cᴹᵒᵖ) : (MonoidalRightAction.actionRight N X).Additive :=
  inferInstanceAs (actionLeft N X.unmop).Additive
local instance jointLin (X : Cᴹᵒᵖ) : (MonoidalRightAction.actionRight N X).Linear ℂ :=
  inferInstanceAs ((actionLeft N X.unmop).Linear ℂ)
local instance twiceAdd (X : Cᴹᵒᵖᴹᵒᵖ) : (actionLeft N X).Additive :=
  inferInstanceAs (actionLeft N X.unmop.unmop).Additive
local instance twiceLin (X : Cᴹᵒᵖᴹᵒᵖ) : (actionLeft N X).Linear ℂ :=
  inferInstanceAs ((actionLeft N X.unmop.unmop).Linear ℂ)

variable (L : ModuleFunctor C M N) [L.toFunctor.Additive] [L.toFunctor.Linear ℂ]

local instance twiceSourceAdd : L.mopMop.toFunctor.Additive := inferInstanceAs L.toFunctor.Additive
local instance twiceSourceLin : L.mopMop.toFunctor.Linear ℂ := inferInstanceAs (L.toFunctor.Linear ℂ)

/-- Coinduction on the right by reversing both tensor orders. -/
def biCoindRight : BimoduleFunctor C D M N :=
  (biCoind Dᴹᵒᵖ Cᴹᵒᵖ L.mopMop).unflip

/-- Forgetting the right lineator is left adjoint to right coinduction. -/
def rightHomEquiv (T : BimoduleFunctor C D M N) :
    (T ⟶ biCoindRight C D L) ≃ₗ[ℂ] (T.toModuleFunctor ⟶ L) :=
  BimoduleFunctor.flipHom ℂ T _ ≪≫ₗ biHomEquiv Dᴹᵒᵖ Cᴹᵒᵖ L.mopMop T.flip ≪≫ₗ
    (ModuleFunctor.mopMopHom ℂ T.toModuleFunctor L).symm

variable (swapR : ∀ X Y : ModuleFunctor Dᴹᵒᵖ M N,
    Module.finrank ℂ (X ⟶ Y) = Module.finrank ℂ (Y ⟶ X))
  (swapL : ∀ X Y : ModuleFunctor C M N,
    Module.finrank ℂ (X ⟶ Y) = Module.finrank ℂ (Y ⟶ X))
  (F : ModuleFunctor Dᴹᵒᵖ M N) [F.toFunctor.Additive] [F.toFunctor.Linear ℂ]
  (sm : ∀ m : M, IsFiniteSemisimple m)

omit [Finite (SimpleClass M)] [∀ n n' : N, Module.Finite ℂ (n ⟶ n')] in
include swapR in
theorem mixed_gram :
    Module.finrank ℂ (biCoindRight C D L ⟶ biCoind C D F) =
      Module.finrank ℂ (F.toFunctor ⟶ L.toFunctor) := by
  refine (biHomEquiv C D F _).finrank_eq.trans ((swapR _ _).trans ?_)
  exact (homEquiv Dᴹᵒᵖ L.toFunctor F).finrank_eq

omit [Fintype (SimpleClass Dᴹᵒᵖ)] [LinearModuleCategory Dᴹᵒᵖ M ℂ] in
include swapR sm in
theorem left_gram {ι : Type*} [Fintype ι] (e : ι ≃ SimpleClass C)
    (G : ModuleFunctor Dᴹᵒᵖ M N) [G.toFunctor.Additive] [G.toFunctor.Linear ℂ] :
    Module.finrank ℂ (biCoind C D F ⟶ biCoind C D G) =
    ∑ i, Module.finrank ℂ (G.comp (bN.flip.rightTranslations.obj (mop (e i).rep)) ⟶
      (bM.flip.rightTranslations.obj (mop (e i).rep)).comp F) := by
  refine (biHomEquiv C D G _).finrank_eq.trans ((swapR _ _).trans ?_)
  rw [gram C D F G sm, ← e.sum_comp]

omit [Fintype (SimpleClass C)] [LinearModuleCategory C M ℂ] in
include swapL sm in
theorem right_gram {ι : Type*} [Fintype ι] (e : ι ≃ SimpleClass D)
    (K : ModuleFunctor C M N) [K.toFunctor.Additive] [K.toFunctor.Linear ℂ] :
    Module.finrank ℂ (biCoindRight C D L ⟶ biCoindRight C D K) =
    ∑ i, Module.finrank ℂ (K.comp (bN.rightTranslations.obj (e i).rep) ⟶
      (bM.rightTranslations.obj (e i).rep).comp L) := by
  refine (rightHomEquiv C D K _).finrank_eq.trans ((swapL _ _).trans ?_)
  refine (ModuleFunctor.mopMopHom ℂ K (biCoindRight C D L).toModuleFunctor).finrank_eq.trans ?_
  refine (gram Dᴹᵒᵖ Cᴹᵒᵖ L.mopMop K.mopMop sm).trans ?_
  let p := e.trans (SimpleClass.equivOfEquivalence (mopEquiv D))
  rw [← p.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  let a : (p i).rep ≅ mop (e i).rep := SimpleClass.mapRepIso (mopEquiv D).functor (e i)
  let x := (ModuleFunctor.precompose K.mopMop N).mapIso
    (bN.flip.flip.rightTranslations.mapIso a.mop)
  let y := (ModuleFunctor.postcompose L.mopMop M).mapIso
    (bM.flip.flip.rightTranslations.mapIso a.mop)
  refine (Linear.homCongr ℂ x y).finrank_eq.trans ?_
  exact (ModuleFunctor.mopMopHom ℂ (K.comp (bN.rightTranslations.obj (e i).rep))
    ((bM.rightTranslations.obj (e i).rep).comp L)).finrank_eq.symm

end CatLib.ModuleCoinduction
