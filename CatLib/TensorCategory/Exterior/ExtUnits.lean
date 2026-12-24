/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:09:58 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.EvaluationUnits
public import CatLib.TensorCategory.Exterior.Reduction
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The tensor product formula when the internal Hom is a sum of units
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Abelian
open scoped TensorProduct
universe w

namespace LinearEvaluation
variable {D : Type*} [Category* D] [Abelian D]
  (k : Type*) [CommRing k] [Linear k D] [HasExt.{w} D] (L : D) (i : ℕ)

theorem ext_additive : (linearExtFunctorObj k L i).Additive where
  map_add {_ _ f g} := by
    ext x
    change x.comp (Ext.mk₀ (f+g)) (add_zero i) = x.comp (Ext.mk₀ f) (add_zero i) +
      x.comp (Ext.mk₀ g) (add_zero i)
    rw [Ext.mk₀_add, Ext.comp_add]

attribute [local instance] ext_additive

theorem ext_linear : (linearExtFunctorObj k L i).Linear k where
  map_smul f r := by
    ext x
    change x.comp (Ext.mk₀ (r • f)) (add_zero i) = r • x.comp (Ext.mk₀ f) (add_zero i)
    rw [Ext.mk₀_smul, Ext.comp_smul]

end LinearEvaluation

namespace LeftActionModules.Braided
variable {C : Type*} [Category* C] [MonoidalCategory C] [Abelian C]
  [MonoidalPreadditive C] (A : C) [MonObj A]
attribute [local instance] rightAction
variable (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]
  (L K : LeftActionModules C A) (i : ℕ)

attribute [local instance] Abelian.hasFiniteBiproducts LinearEvaluation.ext_additive
  LinearEvaluation.ext_linear

theorem act_additive : (MonoidalRightAction.actionLeft C K).Additive where
  map_add {_ _ f g} := Monad.Algebra.Hom.ext
    ((tensorLeft K.A).map_add (f := f) (g := g))

attribute [local instance] act_additive

theorem act_linear : (MonoidalRightAction.actionLeft C K).Linear k where
  map_smul f r := Monad.Algebra.Hom.ext ((tensorLeft K.A).map_smul r f)

attribute [local instance] act_linear

variable [RigidCategory C] [HasExt.{w} (LeftActionModules C A)]

/-- Pull a coefficient which is a finite sum of units out of Ext. -/
def extUnits {H : C} (s : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (t : IsSumOfTensorUnits H) :
    Ext.{w} L (K ⊙ᵣ H) i ≃ₗ[k] Ext.{w} L K i ⊗[k] (𝟙_ C ⟶ H) :=
  let G := linearExtFunctorObj k L i
  let F := MonoidalRightAction.actionLeft C K ⋙ G
  (LinearEvaluation.units k F s t).symm.trans
    (TensorProduct.congr (G.mapIso (ρᵣ[C] K)).toLinearEquiv (LinearEquiv.refl _ _))

end LeftActionModules.Braided

end CatLib
