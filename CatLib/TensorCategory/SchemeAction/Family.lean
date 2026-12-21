/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:53:03 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Diagonal
public import CatLib.TensorCategory.ExactSequence.Centrality.Scheme.Regular
public import CatLib.TensorCategory.ExactSequence.Monadicity
public import CatLib.CategoryTheory.Monoidal.Bimonad.Fibre.Hopf

/-! # The regular-object presentation of a group scheme action -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace SchemeAction
open Bimonad.Induced Functor.OplaxMonoidal
variable {k : Type u} [Field k] {D : Type*} [Category* D] [TensorCategory k D]
  (T : Monad D) [IsBimonad T]
local notation "K" => T.obj (𝟙_ D)
local notation "U" => 𝟙_ D
local notation "F" => T.toFunctor
open scoped TensorProduct
variable {H : Type u} [Ring H] [HopfAlgebra k H]

/-- An exact family over Spec H in coregular coordinates. The counit
identifies its value on the tensor unit with the dual of H. Composition,
identity and tensor comparison maps exhibit three universal families. -/
structure Family (k : Type u) [Field k] (H : Type u) [Ring H] [HopfAlgebra k H]
    {D : Type*} [Category* D] [TensorCategory k D] (T : Monad D) [IsBimonad T]
    extends Functions k H T where
  finite : FiniteDimensional k H
  comm : IsMulCommutative H
  additive : T.toFunctor.Additive
  linear : T.toFunctor.Linear k
  lex : PreservesFiniteLimits T.toFunctor
  rex : PreservesFiniteColimits T.toFunctor
  trivial : IsSumOfTensorUnits (T.obj (𝟙_ D))
  dual : Function.Bijective (toFunctions.trace T)
  composition : toFunctions.Coinduced
  section_one : toFunctions.UnitFiber
  diagonal : toFunctions.Diagonal

theorem Family.cocommutative (s : Family k H T) : Bimonad.Cocommutative T :=
  s.toFunctions.cocommutative s.dual.surjective

open Bimonad
variable [T.toFunctor.Faithful] [PreservesFiniteLimits T.toFunctor]

include k in
theorem limits (b : Functions k H T)
    (t : IsSumOfTensorUnits (T.obj (𝟙_ D))) (s : Function.Bijective (b.trace T))
    (hopf : LeftFusionInvertible T) : b.Coinduced ∧ b.UnitFiber ∧ b.Diagonal := by
  let : (F).ReflectsIsomorphisms := ⟨fun f _ => by
    have : Mono f := (F).mono_of_mono_map inferInstance
    have : Epi f := (F).epi_of_epi_map inferInstance
    exact isIso_of_mono_of_epi f⟩
  have h : PreservesCoreflexive (F) := fun _ _ => by infer_instance
  have l : ∀ X : D, PreservesCoreflexive (tensorLeft X) := by
    intro X A B f g _
    let := (tensorLeftAdjunction X Xᘁ).isRightAdjoint
    infer_instance
  have a := unit_limit T h
  have c := b.coinduced t s hopf
  exact ⟨c,b.unitFiber c a,b.diagonal t s.surjective (middle_of_fusion T hopf h l a)⟩

end SchemeAction
end CatLib