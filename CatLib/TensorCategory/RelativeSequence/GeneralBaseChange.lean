/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:02:00 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.BaseExterior
public import CatLib.TensorCategory.RelativeSequence.ExteriorModel

/-! # General base change of an exact sequence from its defining functor -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type v} [Field k] [IsAlgClosed k] {A B C M : Type*} {N : Type (v+1)}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (T : DeligneTensorProduct.{v,v+1} k C M N)
variable {L W : Type (v+1)} [Category.{v} L] [Category.{v} W]
    [Abelian L] [Linear k L] [Abelian W] [Linear k W]
    [MonoidalLeftAction C L] [LinearModuleCategory C L k]
    (V : DeligneTensorProduct.{v,v+1} k L M W)
    [FiniteAbelianCategory k L] [FiniteAbelianCategory k W]
open ExteriorRight

/-- The induced B-action on L ⊠ M is exact and indecomposable.
The same action provides the exterior comparison for dual restriction. -/
theorem general_base_change (m0 : ∃ m : M, ¬ IsZero m)
    (el : IsExactModuleAction C L) (il : IsIndecomposableModuleCategory k C L) :
    letI := rightAction T
    letI := additive T
    letI := linear T
    ∀ (F : B ⥤ DualModuleCategory Cᴹᵒᵖ N k) [F.Monoidal] [F.Linear k] [PreservesFiniteColimits F],
    letI := RestrictAction.action F N
    letI := RestrictAction.linear_of_endofunctors F
    ∀ (ker : ∀ X, i.essImage X ↔ kernel B T X),
    letI := kernelAction i T ker
    letI := kernelLinear i T ker
    letI := regularRight T
    letI := (base T V).firstAction F
    letI := base_linear T V F
    IsExactModuleAction A M → IsIndecomposableModuleCategory k A M →
    IsDominant F → (∀ X : B, NormalAt T X) →
    BaseChange B T V ∧ TransitiveAction B W ∧ IsExactModuleAction B W ∧
      IsIndecomposableModuleCategory k B W ∧
      (letI := RestrictAction.action i W; Nonempty (MixedRankOne.ExteriorAction A V)) := by
  let := rightAction T
  let := additive T
  let := linear T
  intro F _ _ _
  let := RestrictAction.action F N
  let := RestrictAction.linear_of_endofunctors F
  intro ker
  let := kernelAction i T ker
  let := kernelLinear i T ker
  let := regularRight T
  let := (base T V).firstAction F
  let := base_linear T V F
  intro ex ind dom nor
  obtain ⟨h,_⟩ := of_kernel i T m0 F ker ex ind dom nor
  have g := baseChange T V F
  have t := g.transitive h.1 (ind.transitive k ex) (il.transitive k el)
  exact ⟨g,t,ModuleWeight.exact k t,t.indecomposable k,
    ⟨baseExterior T V i F (kernelSlice i T ker)⟩⟩

end CatLib.RelativeSequence
