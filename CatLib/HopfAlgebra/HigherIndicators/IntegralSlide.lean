/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:13:41 +08:00
-/
module

public import CatLib.HopfAlgebra.HigherIndicators.CyclicCoproduct
public import CatLib.HopfAlgebra.HigherIndicators.Winding

/-! # Sliding an action between one leg and the remaining legs of the integral -/

@[expose] public section
noncomputable section
namespace CatLib.HigherIndicator
open Sweedler WithConv Module Coalgebra HopfAlgebra PiTensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H] [CharZero k] [IsSemisimpleRing H]
local notation "I₀" => integral k H
local notation "S" => antipode k (A := H)
variable (n : ℕ)
local notation "P" => delta k (n+1) (I₀)
local notation "A" => slot k H (0 : Fin (n+1))
local notation "B" => tailDelta k (H := H) n
local notation "T" => Tensor k H (n+1)

theorem integral_cocomm : Cocomm k (I₀) := by
  have sep (x y : H) (h : ∀ f : Dual k H, f x = f y) : x = y :=
    (Module.evalEquiv k H).injective (LinearMap.ext h)
  unfold Cocomm
  apply FiniteDual.tensor_ext (fun f : Dual k H => f) (fun f : Dual k H => f) sep sep
  intro f g
  have rot (t : H ⊗[k] H) :
      FiniteDual.pair f g (TensorProduct.comm k H H t) = FiniteDual.pair g f t := by
    induction t with
    | tmul x y => rw [TensorProduct.comm_tmul, FiniteDual.pair_tmul, FiniteDual.pair_tmul,
        mul_comm]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  rw [rot, QuantumDouble.pair_comul k H (toConv g) (toConv f),
    QuantumDouble.pair_comul k H (toConv f) (toConv g)]
  exact cyclic k H _ _

variable {H}

omit [FiniteDimensional k H] [CharZero k] in
theorem slide_left (x : H) : (A) ((S) x) * (P) = (B).ofConv x * (P) := by
  let a := toConv (A).toLinearMap
  let u := toConv ((A).toLinearMap.comp (S))
  have hu : u * a = 1 := by
    apply WithConv.ext
    have h := LinearMap.algHom_comp_convMul_distrib (A)
      (toConv (S)) (toConv LinearMap.id)
    rw [LinearMap.antipode_mul_id, LinearMap.algHom_comp_convOne] at h
    exact h.symm
  have e (y : H) : (a * (B)).ofConv y * (P) =
      (1 : WithConv (H →ₗ[k] (T))).ofConv y * (P) := by
    rw [← delta_cons, LinearMap.convOne_apply]
    rw [← coproduct_apply, ← coproduct_apply, ← map_mul, integral_mem k H y,
      map_smul, ← Algebra.smul_def]
    rfl
  change u.ofConv x * (P) = _
  have w : u * (a * (B)) = (B) := by rw [← mul_assoc, hu, one_mul]
  conv_rhs => lhs; rw [← w]
  conv_lhs => rw [← mul_one u]
  rw [(ℛ k x).convMul_apply, (ℛ k x).convMul_apply, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, mul_assoc, e]

theorem slide_right (x : H) : (P) * (A) ((S) x) = (P) * (B).ofConv x := by
  let a := toConv (A).toLinearMap
  let u := toConv ((A).toLinearMap.comp (S))
  have hu : a * u = 1 := by
    apply WithConv.ext
    have h := LinearMap.algHom_comp_convMul_distrib (A)
      (toConv LinearMap.id) (toConv (S))
    rw [LinearMap.id_mul_antipode, LinearMap.algHom_comp_convOne] at h
    exact h.symm
  have e (y : H) : (P) * ((B) * a).ofConv y =
      (P) * (1 : WithConv (H →ₗ[k] (T))).ofConv y := by
    rw [← shift_cons]
    conv_lhs => lhs; rw [← (integral_cocomm k H).rotate]
    rw [← map_mul, ← coproduct_apply, ← coproduct_apply, ← map_mul, integral_mul,
      map_smul, map_smul, coproduct_apply, (integral_cocomm k H).rotate,
      LinearMap.convOne_apply, ← Algebra.commutes, ← Algebra.smul_def]
    rfl
  change (P) * u.ofConv x = _
  have w : ((B) * a) * u = (B) := by rw [mul_assoc, hu, mul_one]
  conv_rhs => rhs; rw [← w]
  conv_lhs => rw [← one_mul u]
  rw [(ℛ k x).convMul_apply, (ℛ k x).convMul_apply, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← mul_assoc, e]

end CatLib.HigherIndicator
