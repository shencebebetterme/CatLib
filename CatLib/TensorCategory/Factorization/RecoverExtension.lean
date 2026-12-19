/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:51:15 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ReverseAtAction
public import CatLib.TensorCategory.RelativeSequence.TransposeLift
public import CatLib.TensorCategory.RelativeSequence.TransposeRestriction
public import CatLib.TensorCategory.RelativeSequence.PrescribedRight
public import CatLib.TensorCategory.Factorization.RegularCancellation
public import CatLib.TensorCategory.Factorization.ForwardClasses
public import CatLib.TensorCategory.Module.MarkSquare
public import CatLib.TensorCategory.Module.LiftedLineator

/-! # Recovering a marked extension from its forward factorization -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.Extension
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 750000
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
    (X : Extension A T) (Z : FiniteFactorization.Diagram k D Q)
    [IsAlgClosed k] (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m)

open FiniteFactorization
set_option quotPrecheck false
local notation "I" => markedSlice (i := X.inclusion) (T := T) X.marking
local notation "R" => ExtensionLift.orbit X.inclusion (I)
local notation "L" => ExtensionLift.lift X.inclusion (I)
local notation "V" => ModuleFunctor.regularDualEquivalence k C
local notation "ea" => ModuleWeight.exact k ta
local notation "J" => slice T
local notation "K" => firstFactor d ⋙ Z.second
local notation "a'" => a.transpose (ea) nz

open IdentityLineator
/-- The forward factorization, with its induced action by evaluation,
presents the original extension when the kernel model is transposed. -/
theorem IsForward.recover (h : X.IsForward a (partner d) Z) :
    letI := a.evalAction
    letI := a.evalLinear (ea)
    ∃ x : Induced Z d T, x.RepresentsAt (a') X := by
  let := rightAction T
  let := additive T
  let := ExteriorRight.linear T
  let := X.linear
  let := RestrictAction.action X.quotient N
  let := RestrictAction.linear_of_endofunctors X.quotient
  let := a.monoidal
  let := (partner d).monoidal
  let : (V).inverse.Monoidal := (V).inverseMonoidal
  obtain ⟨b,r,e,t,em,tm⟩ := h
  let := b.monoidal
  have tb := X.transitive ta
  have eb := ModuleWeight.exact k tb
  have nb : ∃ n : N, ¬ IsZero n := by
    obtain ⟨m,hm⟩ := nz
    exact ⟨_,slice_nonzero (T := T) hm⟩
  obtain ⟨p,pm⟩ := (partner_square d Z.second b.equiv.functor (doubleDualAction k Cᴹᵒᵖ N)
    (dualTensorFunctor k X.quotient N)).mp ⟨t,tm⟩
  let := a.evalAction
  let := b.evalAction
  let := a.evalLinear (ea)
  let := b.evalLinear eb
  obtain ⟨y,hy⟩ := MarkedTriangle.square a.equiv.functor b.equiv.functor
    Z.first (L) e (J) (ExtensionLift.dualLinear X.inclusion (I))
  obtain ⟨z,hz⟩ := right_of_square X.quotient b (K) p
  let x : Induced Z d T := {
    action := b.evalAction
    linear := b.evalLinear eb
    transitive := b.evalTransitive tb
    marking := y
    pair := pair_of_right T (RestrictAction.action (K) N) z
    right := z }
  have w := ExtensionLift.interchange_of_lift a b X.inclusion Z.first (J)
    X.marking y (T.tensor.property.2 _) (o := r) e hy
  let := (a').monoidal
  let := (b.transpose eb nb).monoidal
  obtain ⟨i,im,hi⟩ := ExtensionLift.transpose_lift a b (ea) eb nz nb X.inclusion Z.first
    (J) X.marking y (T.tensor.property.2 _) w x.orbit
  obtain ⟨f,fm,hf⟩ := transpose_pull X.quotient b (K) p eb nb z hz
  refine ⟨x,b.transpose eb nb,i,f,im,fm,?_⟩
  intro c m
  apply heq_of_eq
  rw [hf]
  refine (Category.id_comp _).trans ?_
  exact hi c m


variable (T) in
/-- Reverse the factorization with the bidual kernel model. -/
def reverseClasses : ExFac k D Q → ExtensionClasses A T := by
  letI := a.evalAction
  letI := a.evalLinear (ea)
  exact betaAt (a') d T (a.evalTransitive ta) nz (a.transpose_action nz (ea))

/-- The reverse construction after forward factorization is the
identity on the original marked extension classes. -/
theorem reverse_alpha :
    Function.LeftInverse (reverseClasses T a d ta nz) (alpha T a (partner d) ta nz) := by
  intro S
  induction S using Quot.ind with
  | _ Y =>
    obtain ⟨W,h⟩ := exists_forward a (partner d) Y ta nz
    rw [alpha_eq a (partner d) Y ta nz h]
    let := a.evalAction
    let := a.evalLinear (ea)
    obtain ⟨x,hx⟩ := IsForward.recover a d Y W ta nz h
    exact Induced.RepresentsAt.beta_eq (a') x hx (a.evalTransitive ta) nz
      (a.transpose_action nz (ea))

end CatLib.RelativeSequence.Extension
