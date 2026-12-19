/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-20 00:04:44 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ExtensionEquivalence
public import CatLib.TensorCategory.Factorization.OppositeEndpoint

/-! # Morita transport of extension classes through a common dual -/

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
    {Q : Type*} [Category.{v} Q]
    [FiniteTensorCategory k Q]
    (a : DualModel k A M Q)
    [IsAlgClosed k] (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m)

open FiniteFactorization

attribute [local instance] FiniteTensorCategory.reverseTensor
variable {B L : Type*} {W : Type (v+1)}
    [Category.{v} B] [Category.{v} L] [Category.{v} W] [FiniteTensorCategory k B]
    [Abelian L] [Linear k L] [FiniteAbelianCategory k L]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    [MonoidalLeftAction B L] [LinearModuleCategory B L k]
    (b : DualModel k B L Q) (tb : TransitiveAction B L) (nl : ∃ l : L, ¬ IsZero l)

variable (T) in
/-- Morita transport through the common dual Q. In factorization
coordinates the map retains the entire marked diagram. -/
def commonDual (U : DeligneTensorProduct.{v,v+1} k C L W) :
    ExtensionClasses A T ≃ ExtensionClasses B U :=
  (factorizationEquiv T a (DualModel.oppositeEndpoint k C) ta nz).trans
    (factorizationEquiv U b (DualModel.oppositeEndpoint k C) tb nl).symm

variable (T) in
/-- Etingof–Gelaki 4.2(ii). Replace the kernel by the tensor reverse
of its module dual with the regular module. -/
def regularKernel (U : DeligneTensorProduct.{v,v+1} k C Qᴹᵒᵖ W) :
    ExtensionClasses A T ≃ ExtensionClasses Qᴹᵒᵖ U := by
  let := RingCategory.simpleUnit (C := Qᴹᵒᵖ) k
  exact commonDual T a ta nz (DualModel.oppositeEndpoint k Q)
    (regular_transitive k) ⟨𝟙_ Qᴹᵒᵖ,Simple.not_isZero _⟩ U

end CatLib.RelativeSequence.Extension
