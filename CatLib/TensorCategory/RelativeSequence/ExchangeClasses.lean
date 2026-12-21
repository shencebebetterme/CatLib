/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 09:36:28 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ReverseTensorClasses
public import CatLib.TensorCategory.RelativeSequence.MoritaClasses

/-! # Exchanging the endpoints in factorization coordinates -/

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
    (T : DeligneTensorProduct.{v,v+1} k C M N)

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
    (b : DualModel k B L C) (tb : TransitiveAction B L) (nl : ∃ l : L, ¬ IsZero l)

variable (S : DeligneTensorProduct.{v,v+1} k Q L W)

/-- Exchange the kernel and quotient duals, using the marked factorization
as coordinates. The module L need not be regular. -/
def exchange : ExtensionClasses A T ≃ ExtensionClasses B S :=
  (factorizationEquiv T a (DualModel.oppositeEndpoint k C) ta nz).trans
    (swapTensorEquiv.trans
      (factorizationEquiv S b (DualModel.oppositeEndpoint k Q) tb nl).symm)

theorem exchange_factorization (X : ExtensionClasses A T) :
    factorizationEquiv S b (DualModel.oppositeEndpoint k Q) tb nl
        (exchange T a ta nz b tb nl S X) =
      swapTensorEquiv (factorizationEquiv T a (DualModel.oppositeEndpoint k C) ta nz X) :=
  (factorizationEquiv S b (DualModel.oppositeEndpoint k Q) tb nl).apply_symm_apply _

theorem exchange_symm :
    (exchange T a ta nz b tb nl S).symm = exchange S b tb nl a ta nz T := rfl

theorem exchange_twice (X : ExtensionClasses A T) :
    exchange S b tb nl a ta nz T (exchange T a ta nz b tb nl S X) = X :=
  (exchange T a ta nz b tb nl S).symm_apply_apply X

/-- Two exchanges through an arbitrary intermediate module give exactly
the map through the common dual. -/
theorem exchange_trans {D P : Type*} {Z : Type (v+1)}
    [Category.{v} D] [Category.{v} P] [Category.{v} Z] [FiniteTensorCategory k D]
    [Abelian P] [Linear k P] [FiniteAbelianCategory k P]
    [Abelian Z] [Linear k Z] [FiniteAbelianCategory k Z]
    [MonoidalLeftAction D P] [LinearModuleCategory D P k]
    (d : DualModel k D P Q) (td : TransitiveAction D P) (np : ∃ p : P, ¬ IsZero p)
    (V : DeligneTensorProduct.{v,v+1} k C P Z) :
    (exchange T a ta nz b tb nl S).trans (exchange S b tb nl d td np V) =
      commonDual T a ta nz d td np V := by
  apply Equiv.ext
  intro X
  apply (factorizationEquiv V d (DualModel.oppositeEndpoint k C) td np).injective
  rw [Equiv.trans_apply, exchange_factorization, exchange_factorization, commonDual_apply]
  exact swapTensorEquiv.symm_apply_apply _

section
variable {D : Type*} [Category.{v} D] [FiniteTensorCategory k D]
    (c : DualModel k B L D)

/-- In §4.2 the auxiliary module L is initially given over the
quotient B. Its evaluation action supplies the new kernel module. -/
def exchangeAt (U : DeligneTensorProduct.{v,v+1} k B M N) :
    letI := c.evalAction
    ExtensionClasses A U ≃ ExtensionClasses D S := by
  let := c.evalAction
  let := c.evalLinear (ModuleWeight.exact k tb)
  exact exchange U a ta nz (c.transpose (ModuleWeight.exact k tb) nl)
    (c.evalTransitive tb) nl S

end

end CatLib.RelativeSequence.Extension
