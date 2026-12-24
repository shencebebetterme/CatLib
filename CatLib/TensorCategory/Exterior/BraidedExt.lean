/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:03:52 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.Induction
public import CatLib.TensorCategory.Exterior.Reduction
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Relative Ext of exterior modules over the braided tensor product

These formulas use precisely restriction along the inclusion of
the second algebra. They require no projectivity of the objects
in the internal Hom and no semisimplicity in Proposition 3.10.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open BraidedCategory MonObj
namespace LeftActionModules.Braided
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {A B : C} [MonObj A] [MonObj B] {M N : LeftActionModules C B} {X Y Z : C}
variable [Abelian C] [MonoidalPreadditive C] [RigidCategory C]
variable (A B)
local notation "T" => leftActionMonad C (A ⊗ B)
local notation "S" => leftActionMonad C B
local notation "R" => leftActionMonad (LeftActionModules C B) A
local notation "j" => Adjunction.comp (Monad.adj S) (Monad.adj R)
attribute [local instance] rightAction
variable (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]
  {W W' : LeftActionModules C B} {H : C} (h : ModuleInternalHom C W W' H)
  (L K : LeftActionModules C A) (i : ℕ)
open Bar

/-- FGS Proposition 3.10. -/
def productExt :
    relativeExt (adjunction A B) ((product A B).obj (L,W)) k ((product A B).obj (K,W')) i ≃ₗ[k]
      relativeExt (leftActionMonad C A).adj L k (K ⊙ᵣ H) i :=
  (changePair (R).adj (pair A B) (forgetPair A B) k ((exteriorAt A W).obj L)
    ((exteriorAt A W').obj K) i).trans (exteriorExtEquiv k h L K i)

universe w

/-- FGS Corollary 3.12(1). -/
def productOrdinary [HasExt.{w} (LeftActionModules C A)]
    (ss : ∀ V : C, IsFiniteSemisimple V) :
    relativeExt (adjunction A B) ((product A B).obj (L,W)) k ((product A B).obj (K,W')) i ≃ₗ[k]
      Abelian.Ext.{w} L (K ⊙ᵣ H) i :=
  (productExt A B k h L K i).trans (ordinaryExtEquiv (leftActionMonad C A).adj k _ _ _ ss)

/-- The reduction for a module with unit internal endomorphism object. -/
def productUnit (u : ModuleInternalHom C W W (𝟙_ C)) :
    relativeExt (adjunction A B) ((product A B).obj (L,W)) k ((product A B).obj (K,W)) i ≃ₗ[k]
      relativeExt (leftActionMonad C A).adj L k K i :=
  (changePair (R).adj (pair A B) (forgetPair A B) k ((exteriorAt A W).obj L)
    ((exteriorAt A W).obj K) i).trans (exteriorUnit k L K i u)

end LeftActionModules.Braided

end CatLib
