/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:07:55 +08:00
-/
module

public import CatLib.TensorCategory.Module.RestrictAction
public import CatLib.TensorCategory.Module.PrecompositionAction

/-! # Intertwining the precomposition actions in EGNO 7.12.16 -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C E : Type*} [Category* C] [Category* E]
    [MonoidalCategory C] [MonoidalCategory E] (e : C ⥤ E) [e.Monoidal]
    {M X : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [Category* X] [Abelian X] [Linear k X] [MonoidalLeftAction E X]

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "T" => (DualModuleCategory E X k)ᴹᵒᵖ

variable (K : (DualModuleCategory C M k)ᴹᵒᵖ ⥤ (DualModuleCategory E X k)ᴹᵒᵖ) [K.Monoidal]
    (J : letI := RestrictAction.action e X; ModuleFunctor C M X)

/-- The module functor J intertwines the two actions by endofunctors.
The comparisons are C-module transformations. Their coherence equations
are tested at each object of M. -/
structure MoritaIntertwiner where
  iso (a : D) :
    letI := RestrictAction.action e X
    a.unmop.unmop.obj.comp J ≅
      J.comp (RestrictAction.restrict e (K.obj a).unmop.unmop.obj)
  natural {a b : D} (f : a ⟶ b) (m : M) :
    letI := RestrictAction.action e X
    J.toFunctor.map (f.unmop.unmop.hom.hom.app m) ≫ (iso b).hom.hom.app m =
      (iso a).hom.hom.app m ≫ (K.map f).unmop.unmop.hom.hom.app (J.toFunctor.obj m)
  assoc (a b : D) (m : M) :
    letI := RestrictAction.action e X
    (iso (a ⊗ b)).hom.hom.app m ≫ (δ K a b).unmop.unmop.hom.hom.app (J.toFunctor.obj m) =
      (iso b).hom.hom.app (a.unmop.unmop.obj.toFunctor.obj m) ≫
        (K.obj b).unmop.unmop.obj.toFunctor.map ((iso a).hom.hom.app m)
  unit (m : M) :
    letI := RestrictAction.action e X
    (iso (𝟙_ D)).hom.hom.app m ≫ (η K).unmop.unmop.hom.hom.app (J.toFunctor.obj m) =
      𝟙 (J.toFunctor.obj m)

end CatLib
