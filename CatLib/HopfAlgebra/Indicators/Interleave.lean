/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:47:50 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.Power

/-! # Interleaving two coproducts in a Sweedler power -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator
open Coalgebra WithConv HopfAlgebra
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
local notation "T₂" => H ⊗[k] H
local notation "Δ" => Bialgebra.comulAlgHom k H

variable (k H) in
def first : WithConv (H ⊗[k] H →ₗ[k] H) :=
  toConv ((TensorProduct.rid k H).toLinearMap.comp ((Coalgebra.counit (R := k)).lTensor H))

variable (k H) in
def second : WithConv (H ⊗[k] H →ₗ[k] H) :=
  toConv ((TensorProduct.lid k H).toLinearMap.comp ((Coalgebra.counit (R := k)).rTensor H))

local notation "L" => first k H
local notation "RR" => second k H
variable {a b : H} {ι κ : Type*} (r : Coalgebra.Repr k a ι) (s : Coalgebra.Repr k b κ)

theorem first_apply : (L).ofConv (a ⊗ₜ[k] b) = counit (R := k) b • a := rfl
theorem second_apply : (RR).ofConv (a ⊗ₜ[k] b) = counit (R := k) a • b := rfl

theorem first_mul (p : WithConv (H ⊗[k] H →ₗ[k] H)) (b : H) :
    ((L) * p).ofConv (a ⊗ₜ[k] b) =
      ∑ i ∈ r.index, r.left i * p.ofConv (r.right i ⊗ₜ[k] b) := by
  rw [(r.tmul (ℛ k b)).convMul_apply]
  simp only [Repr.tmul_index, Finset.sum_product, Repr.tmul_left, Repr.tmul_right,
    first_apply, smul_mul_assoc, ← mul_smul_comm, ← Finset.mul_sum,
    ← map_smul, ← map_sum, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum,
    sum_counit_smul]

theorem mul_second (p : WithConv (H ⊗[k] H →ₗ[k] H)) (a : H) :
    (p * (RR)).ofConv (a ⊗ₜ[k] b) =
      ∑ i ∈ s.index, p.ofConv (a ⊗ₜ[k] s.left i) * s.right i := by
  let t := ℛ k a
  have h : ∑ j ∈ t.index, counit (R := k) (t.right j) • t.left j = a := by
    simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
      congrArg (TensorProduct.rid k H) (sum_tmul_counit_eq t)
  rw [(t.tmul s).convMul_apply]
  simp only [Repr.tmul_index, Finset.sum_product, Repr.tmul_left, Repr.tmul_right,
    second_apply]
  rw [Finset.sum_comm]
  simp only [mul_smul_comm, ← smul_mul_assoc, ← Finset.sum_mul, ← map_smul,
    ← map_sum, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul, h]

theorem first_second (a b : H) :
    ((L) * (RR)).ofConv (a ⊗ₜ[k] b) = a * b := by
  rw [first_mul (ℛ k a)]
  have h := congrArg (fun z => TensorProduct.rid k H z * b) (sum_tmul_counit_eq (ℛ k a))
  simpa only [map_sum, TensorProduct.rid_tmul, one_smul, Finset.sum_mul,
    smul_mul_assoc, second_apply, mul_smul_comm] using h

theorem second_first (a b : H) :
    ((RR) * (L)).ofConv (a ⊗ₜ[k] b) = b * a := by
  let t := ℛ k b
  have h : ∑ j ∈ t.index, counit (R := k) (t.right j) • t.left j = b := by
    simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
      congrArg (TensorProduct.rid k H) (sum_tmul_counit_eq t)
  rw [((ℛ k a).tmul t).convMul_apply]
  simp only [Repr.tmul_index, Finset.sum_product, Repr.tmul_left, Repr.tmul_right,
    second_apply, first_apply]
  have swap (c d : k) (x y : H) : c • x * d • y = d • x * c • y := by
    rw [smul_mul_assoc,mul_smul_comm,smul_comm,← mul_smul_comm,← smul_mul_assoc]
  simp only [swap _ (counit (R := k) (t.right _)), ← Finset.sum_mul, h, ← Finset.mul_sum,
    sum_counit_smul]

theorem interleave_forward (n : ℕ) (a b : H) :
    (((L) * (RR)) ^ (n+1)).ofConv (a ⊗ₜ[k] b) = power k H (n+1) (a*b) := by
  induction n generalizing a b with
  | zero => rw [pow_one,first_second,power_one]; rfl
  | succ n ih =>
    rw [pow_succ _ (n+1),((ℛ k a).tmul (ℛ k b)).convMul_apply,
      power_succ _ _ _ ((ℛ k a).mul (ℛ k b))]
    simp only [Repr.tmul_index, Repr.tmul_left, Repr.tmul_right, Repr.mul_index,
      Repr.mul_left, Repr.mul_right, ih, first_second]

theorem interleave_backward (n : ℕ) (a b : H) :
    (((RR) * (L)) ^ (n+1)).ofConv (a ⊗ₜ[k] b) = power k H (n+1) (b*a) := by
  induction n generalizing a b with
  | zero => rw [pow_one,second_first,power_one]; rfl
  | succ n ih =>
    rw [pow_succ _ (n+1),((ℛ k a).tmul (ℛ k b)).convMul_apply,
      power_succ _ _ _ ((ℛ k b).mul (ℛ k a))]
    simp only [Repr.tmul_index, Repr.tmul_left, Repr.tmul_right, Repr.mul_index,
      Repr.mul_left, Repr.mul_right, ih, second_first, Finset.sum_product]
    rw [Finset.sum_comm]

theorem interleave (n : ℕ) :
    power k H (n+2) (a*b) = ∑ i ∈ r.index, ∑ j ∈ s.index,
      r.left i * (power k H (n+1) (s.left j * r.right i) * s.right j) := by
  have h : ∀ m : ℕ, ((L) * (RR)) ^ (m+1) = (L) * (((RR) * (L)) ^ m * (RR)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ _ (m+1),ih,pow_succ]; simp only [mul_assoc]
  rw [← interleave_forward,h,first_mul r]
  simp only [mul_second s,interleave_backward,Finset.mul_sum]

end CatLib.HopfIndicator
