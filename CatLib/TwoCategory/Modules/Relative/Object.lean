/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:24:48 +08:00
-/
module

public import CatLib.FusionCategory.Morita.RightTranslations
public import CatLib.FusionCategory.SemisimpleRelativeDeligne
public import CatLib.TwoCategory.TwoVect.Bimodule.Relative

public import CatLib.TensorCategory.Module.FiniteBimoduleCategory
public import CatLib.TensorCategory.Module.RelativeDeligneCover

/-! # Finite categories of balanced products

Represent the right and left modules by categories of modules over
internal algebras. The corresponding category of internal bimodules
represents balanced functors, including their transformations. For
semisimple factors in characteristic zero the same model is semisimple.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits TwoCategory
attribute [local instance] monoidalOppositeLeftAction FiniteMultitensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
universe u z

namespace FiniteBimoduleCategory
variable {k : Type*} [Field k]
    {C D E : Type z} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    (M : FiniteBimoduleCategory.{max u z,u} k C D)
    (N : FiniteBimoduleCategory.{max u z,u} k D E)

/-- A model of the balanced product with its finite abelian structure. -/
structure BalancedProduct where
  carrier : Type (max u z)
  [category : Category.{u} carrier]
  [abelian : Abelian carrier]
  [linear : Linear k carrier]
  [finiteAbelian : FiniteAbelianCategory k carrier]
  model : RelativeDeligneTensorProduct.{u,max u z} (C := D) (M := M.carrier)
    (N := N.carrier) (P := carrier) k

attribute [instance] BalancedProduct.category BalancedProduct.abelian BalancedProduct.linear
  BalancedProduct.finiteAbelian

/-- The ordinary finite abelian model by internal bimodules. -/
theorem nonempty_balancedProduct : Nonempty (M.BalancedProduct N) := by
  obtain ⟨A, B, fin, ⟨T⟩⟩ := RelativeDeligneTensorProduct.exists_finite_bimoduleModel.{u,z,max u z,max u z,u,max u z}
    (C := D) (M := M.carrier) (N := N.carrier) k
  exact ⟨{ carrier := LeftActionModules (RightModules B.X) A.X, model := T }⟩

/-- Fix one finite model for a pair of bimodules. -/
def balancedProduct : M.BalancedProduct N := (M.nonempty_balancedProduct N).some

end FiniteBimoduleCategory

namespace FiniteSemisimpleBimoduleCategory
attribute [local instance] linearModule
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D E : Type z} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [MultifusionCategory k C] [MultifusionCategory k D] [MultifusionCategory k E]
    (M : FiniteSemisimpleBimoduleCategory.{max u z,u} k C D)
    (N : FiniteSemisimpleBimoduleCategory.{max u z,u} k D E)

/-- Forget semisimplicity while keeping the two commuting actions. -/
def toFinite : FiniteBimoduleCategory k C D :=
  .ofRightExact k C D M.carrier M.leftAt M.rightAt M.leftBy M.rightBy

/-- A finite semisimple model for the product of the underlying modules. -/
structure BalancedProduct where
  space : TwoVect.{u,max u z} k
  model : RelativeDeligneTensorProduct.{u,max u z} (C := D) (M := M.carrier)
    (N := N.carrier) (P := space.carrier) k

/-- The chosen finite model is semisimple when both factors are.
In particular the two choices of model have the same underlying functor. -/
def balancedProduct : M.BalancedProduct N := by
  let (m : M.carrier) : (MonoidalRightAction.actionLeft D m).Additive :=
    rightExactFunctor_le_additiveFunctor _ _ _ (M.rightAt m).1
  let (m : M.carrier) : (MonoidalRightAction.actionLeft D m).Linear k := (M.rightAt m).2
  let S := M.toFinite.balancedProduct N.toFinite
  let T : RelativeDeligneTensorProduct.{u,max u z} (C := D) (M := M.carrier)
      (N := N.carrier) (P := S.carrier) k := S.model
  have ss := (T.finiteSemisimple k M.semisimple N.semisimple).2
  exact ⟨TwoVect.of k _ ss, T⟩

/-- Relative products of finite semisimple bimodule categories exist in
the original universes. -/
theorem nonempty_balancedProduct : Nonempty (M.BalancedProduct N) :=
  ⟨M.balancedProduct N⟩

/-- View the semisimple model as a finite balanced product. -/
def BalancedProduct.toFinite {M : FiniteSemisimpleBimoduleCategory.{max u z,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{max u z,u} k D E} (S : M.BalancedProduct N) :
    M.toFinite.BalancedProduct N.toFinite where
  carrier := S.space.carrier
  model := S.model

end FiniteSemisimpleBimoduleCategory
end CatLib
