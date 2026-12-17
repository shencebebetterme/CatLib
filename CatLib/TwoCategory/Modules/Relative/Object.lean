/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:24:48 +08:00
-/
module

public import CatLib.FusionCategory.Morita.RightTranslations
public import CatLib.FusionCategory.SemisimpleRelativeDeligne
public import CatLib.TwoCategory.TwoVect.Bimodule.Relative

/-! # The finite semisimple category of a balanced product

Represent a right module by left modules over a separable algebra.
The corresponding category of algebra modules in the second factor
represents balanced functors, including their transformations, without
raising either universe.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits TwoCategory
attribute [local instance] linearModule
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C D E : Type (u+1)} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D)
    (N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E)

/-- A finite semisimple model for the product of the underlying modules. -/
structure BalancedProduct where
  space : TwoVect.{u,u+1} k
  model : RelativeDeligneTensorProduct.{u,u+1} (C := D) (M := M.carrier)
    (N := N.carrier) (P := space.carrier) k

/-- Relative products of finite semisimple bimodule categories exist in
the original universes. -/
theorem nonempty_balancedProduct : Nonempty (M.BalancedProduct N) := by
  let (d : D) : PreservesFiniteColimits (actionLeft N.carrier d) := (N.leftBy d).1
  let (m : M.carrier) : (MonoidalRightAction.actionLeft D m).Additive :=
    rightExactFunctor_le_additiveFunctor _ _ _ (M.rightAt m).1
  let (m : M.carrier) : (MonoidalRightAction.actionLeft D m).Linear k := (M.rightAt m).2
  let (d : D) : (MonoidalRightAction.actionRight M.carrier d).Linear k := (M.rightBy d).2
  obtain ⟨A, _, fin, ss, ⟨T⟩⟩ := RelativeDeligneTensorProduct.exists_finiteSemisimpleProduct
    (C := D) k M.semisimple N.semisimple
  exact ⟨⟨TwoVect.of k _ ss, T⟩⟩

/-- Fix a model once for each pair. -/
def balancedProduct : M.BalancedProduct N := (M.nonempty_balancedProduct N).some

end CatLib.FiniteSemisimpleBimoduleCategory
