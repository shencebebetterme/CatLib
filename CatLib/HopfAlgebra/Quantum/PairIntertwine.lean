/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:54:44 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.PairTwist
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! # Convolution and twisting for commuting Hopf images

After decomposing the two coproducts by convolution, the middle
two maps change places by the defining R-matrix identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open HopfAlgebra Coalgebra Module
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
local notation "B" => H ⊗[k] H
open TensorLeg TensorProduct
variable {K : Type*} [Ring K] [Bialgebra k K]
  (i j : H →ₐc[k] K) (q : QuasitriangularStructure k H)
local notation "M" => Algebra.TensorProduct.map i.toAlgHom j.toAlgHom
local notation "δ₀" => Bialgebra.comulAlgHom k K
open WithConv
local notation "J" => pairTwist i j q
local notation "l" => (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] K)
local notation "r" => (Algebra.TensorProduct.includeRight : K →ₐ[k] K ⊗[k] K)
local notation "L" => AlgHom.convPostcomp (l) (C := H)
local notation "R₁" => AlgHom.convPostcomp (r) (C := H)
local notation "I₁" => toConv i.toCoalgHom.toLinearMap
local notation "I₂" => toConv j.toCoalgHom.toLinearMap
local notation "D₀" => AlgHom.convPostcomp (δ₀) (C := H)

theorem pair_conv (x : H) : (L (I₁) * R₁ (I₂)) x = (M) (comul (R := k) x) := by
  let s := ℛ k x
  rw [s.convMul_apply, ← s.eq, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  change (i (s.left n) ⊗ₜ[k] (1 : K)) * (1 ⊗ₜ[k] j (s.right n)) =
    i (s.left n) ⊗ₜ[k] j (s.right n)
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

theorem pair_op_conv (x : H) :
    (R₁ (I₂) * L (I₁)) x = (M) (Algebra.TensorProduct.comm k H H (comul (R := k) x)) := by
  let s := ℛ k x
  rw [s.convMul_apply, ← s.eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  change ((1 : K) ⊗ₜ[k] j (s.left n)) * (i (s.right n) ⊗ₜ[k] 1) =
    i (s.right n) ⊗ₜ[k] j (s.left n)
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

theorem pair_self : D₀ (I₁) = L (I₁) * R₁ (I₁) := by
  refine WithConv.ext (LinearMap.ext fun x => ?_)
  rw [pair_conv]
  exact (CoalgHomClass.map_comp_comul_apply i x).symm

theorem pair_middle (x : H) :
    (J).val * (L (I₁) * R₁ (I₂)) x = (R₁ (I₂) * L (I₁)) x * (J).val := by
  rw [pair_conv, pair_op_conv, pairTwist_val, ← map_mul, ← map_mul]
  exact congrArg (M) (q.R_mul_delta x)

theorem intertwine_conv {f g u v : WithConv (H →ₗ[k] K ⊗[k] K)} {z : K ⊗[k] K}
    (h : ∀ x, z * f x = g x * z) (d : ∀ x, z * u x = v x * z) (x : H) :
    z * (f * u) x = (g * v) x * z := by
  let s := ℛ k x
  rw [s.convMul_apply, s.convMul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, h, mul_assoc, d, mul_assoc]

variable (hc : ∀ x y, Commute (i x) (j y))
include hc

theorem pair_outer_left (x : H) :
    (J).val * L (I₂) x = L (I₂) x * (J).val := by
  rw [pairTwist_val]
  generalize q.R.val = t
  induction t with
  | tmul a b =>
    change (i a ⊗ₜ[k] j b) * (j x ⊗ₜ[k] 1) = (j x ⊗ₜ[k] 1) * (i a ⊗ₜ[k] j b)
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, (hc a x).eq]
  | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]

theorem pair_outer_right (x : H) :
    (J).val * R₁ (I₁) x = R₁ (I₁) x * (J).val := by
  rw [pairTwist_val]
  generalize q.R.val = t
  induction t with
  | tmul a b =>
    change (i a ⊗ₜ[k] j b) * (1 ⊗ₜ[k] i x) = (1 ⊗ₜ[k] i x) * (i a ⊗ₜ[k] j b)
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, (hc x b).eq]
  | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]

theorem pair_intertwine (x : H) :
    (J).val * (L (I₂ * I₁) * R₁ (I₂ * I₁)) x =
      D₀ (I₂ * I₁) x * (J).val := by
  rw [map_mul, map_mul, map_mul, pair_self, pair_self,
    mul_assoc, ← mul_assoc (L (I₁)), mul_assoc (L (I₂)) (R₁ (I₂)), ← mul_assoc (R₁ (I₂))]
  exact intertwine_conv (pair_outer_left i j q hc)
    (intertwine_conv (pair_middle i j q) (pair_outer_right i j q hc)) x

/-- The algebra map obtained by multiplying the two commuting images
along the coproduct is compatible with the twisted coproduct. -/
theorem pair_comul (f : H →ₗ[k] K) (hf : toConv f = I₂ * I₁) (x : H) :
    TensorProduct.map f f (comul (R := k) x) =
      ((J)⁻¹).val * comul (R := k) (f x) * (J).val := by
  have h := pair_intertwine i j q hc x
  rw [← hf] at h
  have e : (L (toConv f) * R₁ (toConv f)) x =
      TensorProduct.map f f (comul (R := k) x) := by
    let s := ℛ k x
    rw [s.convMul_apply, ← s.eq, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    change (f (s.left n) ⊗ₜ[k] (1 : K)) * (1 ⊗ₜ[k] f (s.right n)) =
      f (s.left n) ⊗ₜ[k] f (s.right n)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [e] at h
  rw [mul_assoc]
  change _ = ((J)⁻¹).val * (D₀ (toConv f) x * (J).val)
  rw [← h, ← mul_assoc, Units.inv_mul, one_mul]

end CatLib.QuasitriangularStructure
