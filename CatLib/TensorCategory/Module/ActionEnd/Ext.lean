/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:29:16 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.SecondAdjoint
public import CatLib.TensorCategory.Module.ActionEnd.Trace
public import CatLib.CategoryTheory.Homological.ExtAdjunction

/-! # Ext and the action adjunctions -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe v
variable (k : Type v) [Field k] (C M : Type*) [Category.{v} C] [Category.{v} M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M] [IsAlgClosed k]
    (ex : IsExactModuleAction C M)
local notation "R" => RightExactLinearFunctor k M M
local notation "A" => action k C M
local notation "U" => right k C M

open Abelian
attribute [local instance] ProjectiveEvaluation.abelian
universe w z

section
variable {B : Type*} [Category* B] [Abelian B] [Linear k B] [HasExt.{w} B]

abbrev extSource {X Y Z : B} (i : X ≅ Y) (n : ℕ) :
    Ext.{w} X Z n ≃ₗ[k] Ext.{w} Y Z n := Ext.congrSource k i n

abbrev extTarget {X Y Z : B} (i : Y ≅ Z) (n : ℕ) :
    Ext.{w} X Y n ≃ₗ[k] Ext.{w} X Z n := Ext.congrTarget k i n

end

variable [HasExt.{w} C] [HasExt.{z} (RightExactLinearFunctor k M M)]

/-- Theorem 7.3, given by the Ext adjunction (natural for Yoneda products). -/
def extAction (ex : IsExactModuleAction C M) (X : C) (F : R) (n : ℕ) :
    Ext.{w} X ((U).obj F) n ≃ₗ[k] Ext.{z} ((A).obj X) F n := by
  let := (adj k C M).isLeftAdjoint
  let := (adj k C M).isRightAdjoint
  let := action_preserves_limits k C M
  let := right_colimits k C M ex
  exact ((adj k C M).extLinearEquiv k).symm

/-- The second adjunction, before identifying its target by Nakayama duality. -/
def extRight (F : R) (X : C) (n : ℕ) :
    Ext.{w} ((U).obj F) X n ≃ₗ[k] Ext.{z} F ((second k C M ex).obj X) n := by
  let := (adj k C M).isRightAdjoint
  let := right_colimits k C M ex
  obtain ⟨_,_⟩ := second_exact k C M ex
  exact (secondAdj k C M ex).extLinearEquiv k

def actionUnit : identity k C M ≅ (A).obj (𝟙_ C) :=
  Functor.Monoidal.εIso A

/-- Corollary 7.5, equation (7.3) with Hochschild cohomology as in Definition 7.1. -/
def hochschildCohomology (ex : IsExactModuleAction C M) (n : ℕ) :
    Ext.{z} (identity k C M) (identity k C M) n ≃ₗ[k]
      Ext.{w} (𝟙_ C) ((U).obj (identity k C M)) n :=
  (extSource k (actionUnit k C M) n).trans (extAction k C M ex _ _ n).symm

end CatLib.ActionEnd
