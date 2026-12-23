/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 22:33:44 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.MixedModel

/-! # Mixed module factorization with a specified Morita equivalent kernel -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.DualModel
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open scoped MonoidalRightAction
open Functor.LeftLinear Functor.LaxLeftLinear

open RelativeSequence Functor.OplaxLeftLinear Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteTensorCategory.reverseTensor
variable {k : Type v} [Field k] {B N W Z : Type*}
    [Category.{v} B] [Category.{v} N] [Category.{v} W] [Category.{v} Z]
    [FiniteTensorCategory k B] [FiniteTensorCategory k Z]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    [MonoidalLeftAction B W] [LinearModuleCategory B W k]
    (b : MoritaDualEquivalence (C:=B) (D:=Z) k N)
local notation "D₀" => (DualModuleCategory B N k)ᴹᵒᵖ
local notation "H" => RightExactModuleFunctor B N W k
local notation "F" => b.reverseEquivalence.functor

variable {Q : Type*} [Category.{v} Q] [FiniteTensorCategory k Q]

variable {U : Type*} [Category.{v} U] [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
attribute [local instance] RightExactModuleFunctor.abelian


open FiniteFactorization

theorem factors_of_model [IsAlgClosed k] {K : Type*} [Category.{v} K] [FiniteTensorCategory k K]
    [MonoidalLeftAction K U] [LinearModuleCategory K U k] (d : DualModel k K U Q)
    (tr : TransitiveAction K U) (nz : ∃ u : U, ¬ IsZero u) :
    Factors k K U Q := by
  refine ⟨inferInstance,d,?_⟩
  intro C V _ _ _ _ _ _ T X
  let c := TensorExactSequence.Ordinary.rightModel k C
  obtain ⟨Y,h⟩ := Extension.exists_forward d c X tr nz
  exact ⟨Y,h,(Extension.IsForward.partners d X tr Y h).2⟩

/-- Precomposition by a fixed kernel Z on any concrete model of
the mixed module functors. The dual at W is fixed before the extension. -/
theorem fixed_kernel [IsAlgClosed k] (a : DualModel k B W Q)
    (e : (H) ≌ U) [e.functor.Linear k] (en : IsExactModuleAction B N)
    (nn : ∃ n : N, ¬ IsZero n) (ew : IsExactModuleAction B W) :
    letI := RightExactModuleFunctor.abelian k B N W
    letI := RestrictAction.action (F) (H)
    letI := LinearAction.along Z e.symm
    ∃ lin : LinearModuleCategory Z U k,
      letI := lin
      IsExactModuleAction Z U ∧ IsIndecomposableModuleCategory k Z U ∧
      (∃ x : U, ¬ IsZero x) ∧ Factors k Z U Q := by
  let d := reverseFiniteMultitensorOfExact k en
  let : Abelian (D₀) := d.abelian
  let : Linear k (D₀) := d.linear
  let := RightExactModuleFunctor.abelian k B N W
  let := RestrictAction.action (F) (H)
  let := LinearAction.along Z e.symm
  obtain ⟨lin,tr,nz,⟨v⟩⟩ := precomposition_transport (F) (witness a) e en nn ew
  let i := (mopMopEquivalence Q).symm
  let : i.functor.Monoidal := (mopMopEquivalence Q).inverseMonoidal
  let : i.functor.Linear k := { map_smul _ _ := rfl }
  let : i.functor.Additive := Functor.additive_of_preserves_binary_products _
  let y : DualModel k Z U Q :=
    ⟨i.trans v.equiv, inferInstanceAs (i.functor ⋙ v.equiv.functor).Monoidal,
      inferInstanceAs (i.functor ⋙ v.equiv.functor).Additive,
      inferInstanceAs ((i.functor ⋙ v.equiv.functor).Linear k)⟩
  exact ⟨lin,ModuleWeight.exact k tr,tr.indecomposable k,nz,factors_of_model y tr nz⟩

end CatLib.RelativeSequence.DualModel
