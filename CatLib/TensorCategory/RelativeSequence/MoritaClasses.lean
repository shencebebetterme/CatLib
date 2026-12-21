/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-20 00:08:27 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.CommonDual
public import CatLib.TensorCategory.RelativeSequence.MoritaDual

/-! # Morita invariance for corresponding kernel modules -/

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
open DualModuleCategory
variable {k : Type v} [Field k] [IsAlgClosed k] {A B R M L : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} R]
    [Category.{v} M] [Category.{v} L]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B]
    [Abelian R] [Linear k R] [FiniteAbelianCategory k R]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian L] [Linear k L] [FiniteAbelianCategory k L]
    [MonoidalLeftAction A R] [LinearModuleCategory A R k]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B L] [LinearModuleCategory B L k]
    (e : MoritaDualEquivalence (C := A) (D := B) k R)
    (ex : IsExactModuleAction A R) (nr : ∃ r : R, ¬ IsZero r)
    (ta : TransitiveAction A M) (tb : TransitiveAction B L)
    (nm : ∃ m : M, ¬ IsZero m) (nl : ∃ l : L, ¬ IsZero l)
    {C : Type*} {W Y : Type (v+1)}
    [Category.{v} C] [Category.{v} W] [Category.{v} Y] [FiniteTensorCategory k C]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    [Abelian Y] [Linear k Y] [FiniteAbelianCategory k Y]
    (T : DeligneTensorProduct.{v,v+1} k C M W)
    (U : DeligneTensorProduct.{v,v+1} k C L Y)


attribute [local instance] FiniteTensorCategory.reverseTensor
open DualModel

/-- Etingof–Gelaki 4.2(i), for a corresponding pair of module
categories under the given weak Morita equivalence. -/
def morita_classes (h : DualModel.Sends (M := M) (L := L) e) :
    ExtensionClasses A T ≃ ExtensionClasses B U := by
  let q := DualModel.exists_evaluation (ModuleWeight.exact k tb) (tb.indecomposable k) nl
  let Q := q.choose
  let : Category.{v} Q := q.choose_spec.choose
  let : FiniteTensorCategory k Q := q.choose_spec.choose_spec.choose
  let b : DualModel k B L Q := q.choose_spec.choose_spec.choose_spec.choose
  let a := common_witness e ex nr (ModuleWeight.exact k ta) h (DualModel.witness b)
  exact commonDual T (ofWitness a) ta nm (ofWitness (DualModel.witness b)) tb nl U


variable {Q : Type*} [Category.{v} Q] [FiniteTensorCategory k Q]
    (a : DualModel k A M Q) (b : DualModel k B L Q)

/-- A change of kernel through Q preserves the marked factorization. -/
theorem commonDual_apply (X : ExtensionClasses A T) :
    factorizationEquiv U b (oppositeEndpoint k C) tb nl
        (commonDual T a ta nm b tb nl U X) =
      factorizationEquiv T a (oppositeEndpoint k C) ta nm X :=
  (factorizationEquiv U b (oppositeEndpoint k C) tb nl).apply_symm_apply _

theorem commonDual_refl :
    commonDual T a ta nm a ta nm T = Equiv.refl _ := by
  apply Equiv.ext
  intro X
  exact (factorizationEquiv T a (oppositeEndpoint k C) ta nm).symm_apply_apply X

/-- For compatible identifications with Q, transport is transitive,
even with independently chosen Deligne products. -/
theorem commonDual_trans {D P : Type*} {Z : Type (v+1)}
    [Category.{v} D] [Category.{v} P] [Category.{v} Z] [FiniteTensorCategory k D]
    [Abelian P] [Linear k P] [FiniteAbelianCategory k P]
    [Abelian Z] [Linear k Z] [FiniteAbelianCategory k Z]
    [MonoidalLeftAction D P] [LinearModuleCategory D P k]
    (d : DualModel k D P Q) (td : TransitiveAction D P) (np : ∃ p : P, ¬ IsZero p)
    (V : DeligneTensorProduct.{v,v+1} k C P Z) :
    (commonDual T a ta nm b tb nl U).trans (commonDual U b tb nl d td np V) =
      commonDual T a ta nm d td np V := by
  apply Equiv.ext
  intro X
  apply (factorizationEquiv V d (oppositeEndpoint k C) td np).injective
  rw [Equiv.trans_apply, commonDual_apply, commonDual_apply, commonDual_apply]

end CatLib.RelativeSequence.Extension
