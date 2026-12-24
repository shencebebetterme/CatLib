/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:18:26 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.PowerAlgebra

/-! # The Cartier differential for scalar coefficients (FGS (66))

The rightmost copy of the ground field is the degree-zero tensor
power. The recurrence splits off the first coproduct in the alternating sum.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H]

open FiniteModuleRep Coalgebra WithConv QuantumDouble HopfAlgebra
open scoped RingTheory.LinearMap
open HopfDouble
open scoped CatLib.FiniteVectorSpaces

open YetterDrinfeld
local notation "M" => ModuleCat.of k k
local notation "B" => powerAlgebra k H
local notation "e₀" => powerCoordinates k H
local notation "c₁" => TensorProduct.mk k H k (1 : H)
local notation "B₀" => fun m => ModuleCat.of k (B m)
local notation "Y₀" => fun m => tensorPower H m (M)

/-- Insert the coproduct with alternating signs, followed by insertion
of the unit at the right, starting at the first slot with sign `+`. -/
def powerTail : (n : ℕ) → B n →ₗ[k] B (n+1)
  | 0 => c₁
  | n+1 => (show B (n+1) →ₗ[k] B (n+2) from splitFirst H (B₀ n)) -
      (show B (n+1) →ₗ[k] B (n+2) from (powerTail n).lTensor H)

/-- The initial unit has positive sign, the initial coproduct negative. -/
def powerDelta (n : ℕ) : B n →ₗ[k] B (n+1) :=
  (show B n →ₗ[k] B (n+1) from TensorProduct.mk k H (B n) (1 : H)) - powerTail k H n

variable (n : ℕ)

theorem powerDelta_zero : powerDelta k H 0 = 0 := by
  change powerTail k H 0 - powerTail k H 0 = _
  rw [sub_self]

theorem powerTail_tmul (h : H) (x : B n) {ι : Type*} (r : Repr k h ι) :
    powerTail k H (n+1) (h ⊗ₜ[k] x) =
      (∑ i ∈ r.index, (show B (n+2) from r.left i ⊗ₜ[k] (r.right i ⊗ₜ[k] x))) -
        (show B (n+2) from h ⊗ₜ[k] powerTail k H n x) := by
  rw [powerTail, LinearMap.sub_apply]
  apply congrArg₂ (fun a b : B (n+2) => a - b)
  · change splitFirst H (B₀ n) (h ⊗ₜ[k] x) = _
    rw [splitFirst, LinearMap.comp_apply, LinearMap.rTensor_tmul, ← r.eq,
      TensorProduct.sum_tmul, map_sum]
    rfl
  · rfl

theorem powerTail_apply (x : Y₀ n) :
    powerTail k H n (e₀ n x) =
      e₀ (n+1) (cartierTail H (M) (c₁) n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change H ⊗[k] (Y₀ n) at x
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul h x =>
      rw [powerTail, LinearMap.sub_apply, cartierTail_succ, map_sub]
      congr 1
      · exact (splitFirst_natural H (W := Y₀ n) (W' := B₀ n) (e₀ n).toLinearMap
          (h ⊗ₜ[k] x)).symm
      · exact congrArg (fun z : B (n+1) => h ⊗ₜ[k] z) (ih x)

/-- Evaluate the coefficient differential on the scalar generator. -/
theorem powerDelta_apply (p : M →ₗ[k] Y₀ n) :
    powerDelta k H n (e₀ n (p (1 : k))) =
      e₀ (n+1) (cartier H (M) (M) (c₁) (c₁) n p (1 : k)) := by
  rw [powerDelta, LinearMap.sub_apply, powerTail_apply, cartier, LinearMap.sub_apply, map_sub]
  rfl

end CatLib.DavydovYetter.Hopf
