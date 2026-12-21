/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 09:46:50 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.MixedPair
public import CatLib.TensorCategory.Factorization.ForwardDiagram

/-! # The balanced family on a marked extension -/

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
set_option backward.isDefEq.respectTransparency false
open ExteriorRight
variable {k : Type v} [Field k] {A C M : Type*} {N : Type (v+1)}
    [Category.{v} A] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M]
    {T : DeligneTensorProduct.{v,v+1} k C M N}

variable [LinearModuleCategory A M k]
    {Q : Type*} [Category.{v} Q]
    [FiniteTensorCategory k Q]
    (a : DualModel k A M Q)
    (X : Extension A T)

open FiniteFactorization
set_option quotPrecheck false
local notation "I" => markedSlice (i := X.inclusion) (T := T) X.marking
local notation "R" => ExtensionLift.orbit X.inclusion (I)
local notation "K" => ExtensionLift.lift X.inclusion (I)
variable [IsAlgClosed k] {L W U : Type (v+1)}
    [Category.{v} L] [Category.{v} W] [Category.{v} U]
    [Abelian L] [Linear k L] [FiniteAbelianCategory k L]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
    [MonoidalLeftAction C L] [LinearModuleCategory C L k]
    (V : DeligneTensorProduct.{v,v+1} k L M W)
    (S : DeligneTensorProduct.{v,v+1} k Q L U)

local notation "P" => base T V
local notation "H" => RightExactModuleFunctor X.middle N W k
local notation "G" => (P).balancedFamily X.quotient
local notation "Z" => (P).tensor.obj.toFunctor


/-- In the dual sequence, Q ⊠ L is also the category of B-module
functors from C ⊠ M to L ⊠ M. The exterior pair (q,l) is the balanced
functor at l precomposed with the lift of q. -/
theorem balanced_pair (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m) :
    letI := rightAction T
    letI := regularRight T
    letI := additive T
    letI := ExteriorRight.linear T
    letI := X.linear
    letI := RestrictAction.action X.quotient N
    letI := RestrictAction.linear_of_endofunctors X.quotient
    letI := (P).firstAction X.quotient
    letI := base_linear T V X.quotient
    letI := X.slice_equivalence ta nz
    ∃ e : U ≌ H, e.functor.Linear k ∧ Nonempty
      (S.tensor.obj ⋙ e.functor ≅ ExtensionLift.pair (a.equiv.functor ⋙ (K)) (G)) := by
  let := rightAction T
  let := regularRight T
  let := additive T
  let := ExteriorRight.linear T
  let := X.linear
  let := RestrictAction.action X.quotient N
  let := RestrictAction.linear_of_endofunctors X.quotient
  let := (P).firstAction X.quotient
  let := base_linear T V X.quotient
  let := X.slice_equivalence ta nz
  have ext := (canonical T X.inclusion X.quotient X.marking).2.extends_action
  have h := (ext.normal_iff nz).mp X.exact.2
  have r := marked_restriction h (X.transitive ta) nz X.marking W
  refine mixedPair X.inclusion (I) a V S (ModuleWeight.exact k ta) (G) r ?_
  let := RestrictAction.action X.inclusion W
  refine NatIso.ofComponents (fun l => NatIso.ofComponents
    (fun m => (unitBase T V).app (l,m)) ?_) ?_
  · rename_i l
    intro m n f
    exact (unitBase T V).hom.naturality (𝟙 l ×ₘ f)
  · intro x y f
    ext m
    have u := (unitBase T V).hom.naturality (f ×ₘ 𝟙 m)
    change (Z).map ((slice T).map (𝟙 m) ×ₘ f) ≫ _ = _ at u
    rw [CategoryTheory.Functor.map_id] at u
    exact u

end CatLib.RelativeSequence.Extension
