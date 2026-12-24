/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:28:01 +08:00
-/
module

public import CatLib.HopfAlgebra.Smash.Regular

/-! # The smash product as a subalgebra of endomorphisms
-/

@[expose] public section
noncomputable section
namespace CatLib.SmashProductPresentation
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
open FiniteModuleRep MonObj
open scoped ModuleCat
local notation "C" => FiniteModuleRep k H
variable (A : FiniteModuleRep k H) [MonObj A]
variable [FiniteDimensional k H]
local notation "L" => regular k H
local notation "T" => leftActionMonad (C) A
local notation "P" => CategoryTheory.Functor.obj (Monad.free (T)) (L)
local notation "e₀" => ModuleCat.Hom.hom (FiniteModuleRep.Hom.hom η[A]) (1 : k)
local notation "X" => A.V ⊗[k] H

open Coalgebra

theorem operators_mul (a b : A.V) (h t : H) (r : Coalgebra.Repr k h (H × H)) :
    operators A (a ⊗ₜ[k] h) * operators A (b ⊗ₜ[k] t) =
      operators A (∑ i ∈ r.index, μ[A].hom.hom (a ⊗ₜ[k] A.ρ (r.left i) b) ⊗ₜ[k] (r.right i * t)) := by
  rw [operators_tmul, operators_tmul, _root_.mul_assoc, ← _root_.mul_assoc ((P).A.ρ h),
    act_cross (P) h b r, Finset.sum_mul, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [operators_tmul, act_mul, map_mul, _root_.mul_assoc, _root_.mul_assoc]

theorem operators_mul_mem (x y : X) :
    operators A x * operators A y ∈ LinearMap.range (operators A) := by
  induction x with
  | add a b ha hb => rw [map_add, add_mul]; exact Submodule.add_mem _ ha hb
  | tmul a h =>
    induction y with
    | add b c hb hc => rw [map_add, mul_add]; exact Submodule.add_mem _ hb hc
    | tmul b t =>
      rw [operators_mul A a b h t (ℛ k h)]
      exact LinearMap.mem_range_self _ _

/-- The algebra `A # H`, in its faithful representation on `A ⊗ H`. -/
def smash : Subalgebra k (Module.End k (P).A.V) :=
  let V := LinearMap.range (operators A)
  have one : 1 ∈ V := ⟨(e₀) ⊗ₜ[k] (1 : H), by
    rw [operators_tmul, act_one, map_one, _root_.one_mul]⟩
  { carrier := V
    zero_mem' := V.zero_mem
    add_mem' := V.add_mem
    one_mem' := one
    mul_mem' := by
      rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact operators_mul_mem A x y
    algebraMap_mem' := fun c => by simpa [Algebra.smul_def] using V.smul_mem c one }

local notation "D" => smash A

/-- The canonical smash product has the tensor space as normal form,
including over fields that do not split `H`. -/
def canonical : SmashProductPresentation A (D) where
  left := (act (P)).codRestrict (D).toSubmodule (fun a =>
    ⟨a ⊗ₜ[k] (1 : H), by rw [operators_tmul, map_one, _root_.mul_one]⟩)
  right := (P).A.ρ.codRestrict (D) (fun h =>
    ⟨(e₀) ⊗ₜ[k] h, by rw [operators_tmul, act_one, _root_.one_mul]⟩)
  left_one := Subtype.ext (act_one (P))
  left_mul a b := Subtype.ext (act_mul (P) a b)
  cross h a _ r := by
    apply (show Function.Injective (D).val from Subtype.val_injective)
    rw [map_sum]
    exact act_cross (P) h a r
  normal := LinearEquiv.ofInjective (operators A) (operators_injective A)
  normal_tmul a h := rfl

theorem finite_smash : FiniteDimensional k (D) :=
  Module.Finite.equiv (canonical A).normal

end CatLib.SmashProductPresentation
