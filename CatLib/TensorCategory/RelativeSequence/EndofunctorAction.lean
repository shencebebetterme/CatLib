/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:00:44 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.SliceTranslations
public import CatLib.TensorCategory.Module.RestrictionMonoidal
public import CatLib.TensorCategory.Module.DoubleDualAction

/-! # From a tensor functor to endofunctors to exterior translations -/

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
open MonoidalOpposite DualModuleCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M]
    [Abelian N] [Linear k N]
    [MonoidalLeftAction A M]
    [MonoidalLeftAction Cᴹᵒᵖ N] [∀ X : Cᴹᵒᵖ, (actionLeft N X).Linear k]
    {i : A ⥤ B} [i.Monoidal]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}

local notation "D" => DualModuleCategory Cᴹᵒᵖ N k
variable (F : B ⥤ DualModuleCategory Cᴹᵒᵖ N k) [F.Monoidal]

/-- The natural right C-action on the product is recognized on the
unit slice, with both variables natural. -/
abbrev regularSlice (T : DeligneTensorProduct.{v,max (v+1) l} k C M N) :=
  mopFunctor C ⋙ curriedAction Cᴹᵒᵖ N ⋙ (Functor.whiskeringLeft M N N).obj (slice T)

/-- The centralizer of the evaluation action contains the original
translations. Restrict those along F. -/
def endTranslations :
    letI := RestrictAction.action F N
    C ⥤ ModuleFunctor B N N := by
  letI := RestrictAction.action F N
  exact unreversedFunctor (doubleDualAction k Cᴹᵒᵖ N) ⋙ RestrictAction.restrictionExact F N N k ⋙
    (rightExactModuleFunctor B N N k).ι

instance endTranslations_monoidal : (endTranslations F).Monoidal := by
  unfold endTranslations
  infer_instance

theorem exterior_of_endofunctors
    (r : regularSlice T ≅ Functor.curry.obj T.tensor.obj)
    (j : letI := RestrictAction.action F N
         letI := RestrictAction.action i N
         (slice T).LeftLinear A) :
    letI := RestrictAction.action F N
    ExteriorTranslations i T := by
  let := RestrictAction.action F N
  exact exterior_of_slice (endTranslations F) j r

end CatLib.RelativeSequence
