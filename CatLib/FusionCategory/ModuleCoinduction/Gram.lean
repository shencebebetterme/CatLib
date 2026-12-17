/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:36:32 +08:00
-/
module

public import CatLib.FusionCategory.ModuleCoinduction.Bilinear
public import CatLib.CategoryTheory.Semisimple.FiniteNaturalMaps

/-! # Computing the Gram matrix of coinduced bimodule functors

Evaluation on each simple acting object identifies maps to a coinduced
object with a family of maps between translates. Right linearity can be
tested separately on each component.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleCoinduction
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  MonoidalRightAction.monoidalOppositeRightAction

variable (C D : Type*) [Category* C] [Category* D] [FusionCategory ℂ C] [MonoidalCategory D] [RigidCategory D]
  [Fintype (SimpleClass C)]
  {M N : Type*} [Category* M] [Category* N] [Abelian M] [Abelian N] [Linear ℂ M] [Linear ℂ N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [LinearModuleCategory C M ℂ] [LinearModuleCategory C N ℂ]
  [MonoidalRightAction D M] [MonoidalRightAction D N]
  [bM : BimoduleCategory C D M] [bN : BimoduleCategory C D N]
  (F : ModuleFunctor Dᴹᵒᵖ M N) [F.toFunctor.Additive] [F.toFunctor.Linear ℂ]

local notation "U" => F.toFunctor
local notation "R" => MonoidalRightAction.actionRight
local notation "A" => obj C F.toFunctor
local notation "V" => ev C F.toFunctor


variable (G : ModuleFunctor Dᴹᵒᵖ M N)
local notation "W" => G.toFunctor


attribute [local instance] additive_action

omit [RigidCategory D] bM bN in
theorem ext_simple {m : M} {n : N} {f g : n ⟶ A m}
    (h : ∀ i : SimpleClass C, i.rep ⊴ₗ f ≫ V m i.rep = i.rep ⊴ₗ g ≫ V m i.rep) : f = g := by
  apply (equiv C U m n).injective
  apply (FusionCenter.natTransSimpleEquiv ℂ (actionRight C n) (actionRight C m ⋙ U)).injective
  funext i
  change (equiv C U m n f).app i.rep = (equiv C U m n g).app i.rep
  rw [app,app,h]

omit [RigidCategory D] in
/-- Testing the right module equation via evaluation at a simple object. -/
theorem eval_comm (Y : D) (m : M) (f : (W).obj m ⟶ A m)
    (g : (W).obj (m ⊙ᵣ Y) ⟶ A (m ⊙ᵣ Y)) (X : C) :
    (X ⊴ₗ (μₗ W (mop Y) m ≫ g) ≫ V (m ⊙ᵣ Y) X =
      X ⊴ₗ (f ⊵ᵣ Y ≫ right C D F Y m) ≫ V (m ⊙ᵣ Y) X) ↔
    ((δₗ (R N Y) X ((W).obj m) ≫ X ⊴ₗ μₗ W (mop Y) m) ≫ (X ⊴ₗ g ≫ V (m ⊙ᵣ Y) X) =
      (X ⊴ₗ f ≫ V m X) ⊵ᵣ Y ≫ μₗ U (mop Y) (X ⊙ₗ m) ≫ (U).map (δₗ (R M Y) X m)) := by
  symm
  rw [← cancel_epi (μₗ (R N Y) X ((W).obj m))]
  simp only [Category.assoc,μₗ_comp_δₗ_assoc,MonoidalRightAction.comp_actionHomLeft,
    actionHomRight_comp,right_ev]
  erw [μₗ_naturality_right_assoc (R N Y) X f]
  rfl

def evaluate (t : G ⟶ (biCoind C D F).asRight) : (∀ i : SimpleClass C,
      G.comp (bN.flip.rightTranslations.obj (mop i.rep)) ⟶
        (bM.flip.rightTranslations.obj (mop i.rep)).comp F) :=
  fun i => {
    hom := {
      app := fun m => i.rep ⊴ₗ t.hom.app m ≫ V m i.rep
      naturality := by
        intro m n f
        change i.rep ⊴ₗ (W).map f ≫ i.rep ⊴ₗ t.hom.app n ≫ V n i.rep =
          (i.rep ⊴ₗ t.hom.app m ≫ V m i.rep) ≫ (U).map (i.rep ⊴ₗ f)
        rw [← actionHomRight_comp_assoc,t.hom.naturality,actionHomRight_comp,Category.assoc]
        erw [map_ev' C U f i.rep,Category.assoc] }
    comm := by
      intro Y m
      apply (eval_comm C D F G Y.unmop m (t.hom.app m) (t.hom.app (m ⊙ᵣ Y.unmop)) i.rep).mp
      erw [t.comm Y m]
      rfl }

def assembleApp (t : (∀ i : SimpleClass C,
      G.comp (bN.flip.rightTranslations.obj (mop i.rep)) ⟶
        (bM.flip.rightTranslations.obj (mop i.rep)).comp F)) (m : M) : (W).obj m ⟶ A m :=
  (equiv C U m _).symm
    ((FusionCenter.natTransSimpleEquiv ℂ (actionRight C ((W).obj m))
      (actionRight C m ⋙ U)).symm (fun i => (t i).hom.app m))

omit [RigidCategory D] in
@[reassoc] theorem assemble_ev (t : (∀ i : SimpleClass C,
      G.comp (bN.flip.rightTranslations.obj (mop i.rep)) ⟶
        (bM.flip.rightTranslations.obj (mop i.rep)).comp F)) (m : M) (i : SimpleClass C) :
    i.rep ⊴ₗ assembleApp C D F G t m ≫ V m i.rep = (t i).hom.app m := by
  rw [← app,assembleApp,Equiv.apply_symm_apply]
  exact congrFun ((FusionCenter.natTransSimpleEquiv ℂ (actionRight C ((W).obj m))
      (actionRight C m ⋙ U)).apply_symm_apply (fun j => (t j).hom.app m)) i

def assemble (t : (∀ i : SimpleClass C,
      G.comp (bN.flip.rightTranslations.obj (mop i.rep)) ⟶
        (bM.flip.rightTranslations.obj (mop i.rep)).comp F)) : G ⟶ (biCoind C D F).asRight where
  hom := {
    app := assembleApp C D F G t
    naturality := by
      intro m n f
      apply ext_simple C D F
      intro i
      change i.rep ⊴ₗ ((W).map f ≫ assembleApp C D F G t n) ≫ V n i.rep =
        i.rep ⊴ₗ (assembleApp C D F G t m ≫ map C U f) ≫ V n i.rep
      rw [actionHomRight_comp,Category.assoc,assemble_ev,
        actionHomRight_comp,Category.assoc,map_ev',assemble_ev_assoc]
      exact (t i).hom.naturality f }
  comm := by
    intro Y m
    apply ext_simple C D F
    intro i
    apply (eval_comm C D F G Y.unmop m (assembleApp C D F G t m)
      (assembleApp C D F G t (m ⊙ᵣ Y.unmop)) i.rep).mpr
    rw [assemble_ev,assemble_ev]
    exact (t i).comm Y m


variable [∀ Y : D, (R N Y).Additive] [∀ Y : D, (R N Y).Linear ℂ]
attribute [local instance] rightAdditive rightLinearAction

/-- The adjunction for the underlying family of right-equivariant maps. -/
def gramEquiv : (G ⟶ (biCoind C D F).asRight) ≃ₗ[ℂ] (∀ i : SimpleClass C,
      G.comp (bN.flip.rightTranslations.obj (mop i.rep)) ⟶
        (bM.flip.rightTranslations.obj (mop i.rep)).comp F) where
  toFun := evaluate C D F G
  invFun := assemble C D F G
  left_inv t := by
    apply ModuleFunctor.Hom.ext
    ext m
    apply ext_simple C D F
    intro i
    exact assemble_ev C D F G (evaluate C D F G t) m i
  right_inv t := by
    funext i
    apply ModuleFunctor.Hom.ext
    ext m
    exact assemble_ev C D F G t m i
  map_add' t s := by
    funext i
    apply ModuleFunctor.Hom.ext
    ext m
    change (actionLeft N i.rep).map (t.hom.app m + s.hom.app m) ≫ V m i.rep = _
    rw [Functor.map_add,Preadditive.add_comp]
    rfl
  map_smul' a t := by
    funext i
    apply ModuleFunctor.Hom.ext
    ext m
    change (actionLeft N i.rep).map (a • t.hom.app m) ≫ V m i.rep = _
    rw [Functor.map_smul,Linear.smul_comp]
    rfl

variable [Finite (SimpleClass M)] [∀ n n' : N, Module.Finite ℂ (n ⟶ n')]

/-- Entrywise Gram formula for right module functors. -/
theorem gram [G.toFunctor.Additive] (sm : ∀ m : M, IsFiniteSemisimple m) :
    Module.finrank ℂ (G ⟶ (biCoind C D F).asRight) = ∑ i : SimpleClass C,
      Module.finrank ℂ (G.comp (bN.flip.rightTranslations.obj (mop i.rep)) ⟶
        (bM.flip.rightTranslations.obj (mop i.rep)).comp F) := by
  let hf (i : SimpleClass C) :
      Module.Finite ℂ (G.comp (bN.flip.rightTranslations.obj (mop i.rep)) ⟶
        (bM.flip.rightTranslations.obj (mop i.rep)).comp F) := by
    let H := G.comp (bN.flip.rightTranslations.obj (mop i.rep))
    let K := (bM.flip.rightTranslations.obj (mop i.rep)).comp F
    let : H.toFunctor.Additive := inferInstanceAs (G.toFunctor ⋙ actionLeft N i.rep).Additive
    let : Module.Finite ℂ (ModuleFunctor.forget.obj H ⟶ ModuleFunctor.forget.obj K) :=
      Semisimple.finite_natural_maps sm H.toFunctor K.toFunctor ℂ
    exact Module.Finite.of_injective (ModuleFunctor.forget.mapLinearMap ℂ (X := H) (Y := K))
      ModuleFunctor.forget.map_injective
  rw [(gramEquiv C D F G).finrank_eq,Module.finrank_pi_fintype]

end CatLib.ModuleCoinduction
