/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:56:04 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Module.Basic
public import CatLib.TwoCategory.Modules.Presentation
public import CatLib.TensorCategory.Module.ActionLineator

/-! # Module equivalence after extension and restriction

The Deligne counit identifies the restricted action on a lifted module
with the original one. Its inverse is monoidal by transport. Evaluating
this monoidal isomorphism at `m` supplies the structure isomorphism of
the identity functor between the two module categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.InternalModule
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
    {A : TwoVect.{u,u+1} k} [MonoidalCategory A.carrier]
    (N : ModCat.{u,u+1} k A.carrier)

/-- Identity on objects and arrows, from the recovered action to the original one. -/
def comparison : (internalize N).external.carrier ⥤ N.carrier := 𝟭 N.carrier

/-- Extension and restriction recover `N` up to a module equivalence whose
underlying functor is the identity. -/
def comparisonEquivalence :
    ModuleEquivalence A.carrier (internalize N).external.carrier N.carrier := by
  exact @ModuleEquivalence.mk A.carrier N.carrier N.carrier _ _ _ _ (internalize N).action N.action
    (@ModuleFunctor.mk A.carrier _ _ N.carrier N.carrier _ _ (internalize N).action N.action (𝟭 N.carrier)
      (IdentityLineator.ofTransport N.action (comparisonIso N)))
    (inferInstanceAs (𝟭 N.carrier).IsEquivalence)

/-- The action 1-cell produced by the Deligne extension represents `N` in `ModCat`. -/
def externalInternalize : Bicategory.Equivalence (internalize N).external N :=
  ModCat.ofModuleEquivalence (comparisonEquivalence N)

end CatLib.TwoCategory.TwoVect.InternalModule
