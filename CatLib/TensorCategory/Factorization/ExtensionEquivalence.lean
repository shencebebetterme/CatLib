/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-20 00:04:42 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.RecoverDiagram

/-! # Extension classes and exact factorizations with fixed dual endpoints -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.Extension
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open scoped MonoidalRightAction
open Functor.LeftLinear Functor.LaxLeftLinear
open RelativeSequence.ExteriorRight
attribute [local instance] reverseAbelian
set_option backward.isDefEq.respectTransparency false
open ExteriorRight
variable {k : Type v} [Field k] {A C M : Type*} {N : Type (v+1)}
    [Category.{v} A] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [s : MonoidalLeftAction A M]
    {T : DeligneTensorProduct.{v,v+1} k C M N}

variable [LinearModuleCategory A M k]
    {Q D : Type*} [Category.{v} Q] [Category.{v} D]
    [FiniteTensorCategory k Q] [FiniteTensorCategory k D]
    (a : DualModel k A M Q) (d : DualModel k D D C)
    [IsAlgClosed k] (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m)

open FiniteFactorization
set_option quotPrecheck false
local notation "ea" => ModuleWeight.exact k ta
local notation "a'" => a.transpose (ea) nz

variable (T) in
/-- A marked extension with kernel module M is classified by an exact
factorization with the two fixed dual endpoints. The inverse uses M
again with the dual evaluation action. -/
def factorizationEquiv : ExtensionClasses A T ≃ ExFac k D Q where
  toFun := alpha T a (partner d) ta nz
  invFun := reverseClasses T a d ta nz
  left_inv := reverse_alpha a d ta nz
  right_inv := by
    let := a.evalAction
    let := a.evalLinear (ea)
    have inj : Function.Injective (reverseClasses T a d ta nz) :=
      betaAt_injective d T (a') (a.evalTransitive ta) nz (a.transpose_action nz (ea))
    exact fun Z => inj (reverse_alpha a d ta nz _)

end CatLib.RelativeSequence.Extension
