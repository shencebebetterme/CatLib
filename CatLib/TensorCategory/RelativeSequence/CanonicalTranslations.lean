/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:11:23 +08:00
-/
module

public import CatLib.TensorCategory.Module.EndofunctorRestriction
public import CatLib.TensorCategory.RelativeSequence.ExteriorAction

/-! # External translations from the endofunctor model of the target -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ExteriorRight
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open DeligneTensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {C M : Type*} {N : Type (max (v+1) l)}
    [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)

open MonoidalOpposite

theorem additive : letI := rightAction T
    ∀ X : Cᴹᵒᵖ, (actionLeft N X).Additive :=
  fun X => rightExactFunctor_le_additiveFunctor _ _ _ (rex T X.unmop).1

variable {A B : Type*} [Category.{v} A] [Category.{v} B]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B]
    [MonoidalLeftAction A M] [LocallyFinite k N] (i : A ⥤ B) [i.Monoidal]

/-- In the model by endofunctors commuting with the regular translations,
the A-module comparison on the unit slice suffices. Both the linear module
structure and the coherent translations needed for regular duality follow. -/
theorem canonical :
    letI := rightAction T
    letI := additive T
    letI := linear T
    ∀ (F : B ⥤ DualModuleCategory Cᴹᵒᵖ N k) [F.Monoidal] [F.Linear k] [PreservesFiniteColimits F],
    letI := RestrictAction.action F N
    (letI := RestrictAction.action i N
     (slice T).LeftLinear A) →
      LinearModuleCategory B N k ∧ ExteriorTranslations i T := by
  let := rightAction T
  let := additive T
  let := linear T
  intro F _ _ _
  let := RestrictAction.action F N
  intro j
  exact ⟨RestrictAction.linear_of_endofunctors F,exterior_of_endofunctors F (sliceIso T) j⟩

end CatLib.RelativeSequence.ExteriorRight
