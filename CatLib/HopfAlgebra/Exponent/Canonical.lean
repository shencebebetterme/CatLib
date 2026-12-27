/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:02:37 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Drinfeld

/-! # Products of shifted universal R-matrices -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

def square (k A : Type*) [Field k] [Ring A] [HopfAlgebra k A] : A →ₐ[k] A :=
  AlgHom.ofLinearMap (antipode k ∘ₗ antipode k) (by simp)
    (fun x y => by simp [antipode_mul_antidistrib])

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] dualCopHopfAlgebra
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
local notation "q" => quasitriangular k H
local notation "U" => Units.val (QuasitriangularStructure.drinfeldUnit (q))
local notation "T" => Units.val (canonical k H)

def onLeft : H ⊗[k] D →ₐ[k] H ⊗[k] D :=
  Algebra.TensorProduct.map (shift k H) (AlgHom.id k _)

def onRight : H ⊗[k] D →ₐ[k] H ⊗[k] D :=
  Algebra.TensorProduct.map (AlgHom.id k _) (square k D)

theorem switch (t : H ⊗[k] D) :
    onLeft k H (onRight k H t) = onRight k H (onLeft k H t) := by
  induction t with
  | tmul x p => simp [onLeft, onRight]
  | add t w ht hw => rw [map_add, map_add, ht, hw, map_add, map_add]

theorem shift_eval (t : H ⊗[k] D) (x : H) :
    eval k H x (onRight k H t) = eval k H (shift k H x) t := by
  induction t with
  | add t w ht hw => rw [map_add, map_add, ht, hw, map_add]
  | tmul a p =>
    rw [onRight, Algebra.TensorProduct.map_tmul, eval_tmul, eval_tmul]
    change (dualCopAntipode k H (dualCopAntipode k H p)).ofConv x • a = _
    rw [dualCopAntipode_apply, dualCopAntipode_apply, shift_apply]

theorem shift_canonical : onLeft k H (T) = onRight k H (T) := by
  apply QuantumDouble.ext k H
  intro x
  rw [shift_eval, eval_canonical]
  exact (eval_map_left k H (shift k H).toLinearMap (T) x).trans
    (congrArg (shift k H) (eval_canonical k H x))

theorem switch_power (n : ℕ) :
    onLeft k H (tensorPower k H n) = onRight k H (tensorPower k H n) := by
  induction n with
  | zero => rw [tensorPower_zero]; exact (onLeft k H).map_one'.trans (onRight k H).map_one'.symm
  | succ n ih =>
    have e : tensorPower k H (n+1) = (T) * onLeft k H (tensorPower k H n) :=
      tensorPower_succ k H n
    rw [e, map_mul, map_mul, shift_canonical, ← switch, ← ih]

def embed : H ⊗[k] D →ₐ[k] B ⊗[k] B :=
  Algebra.TensorProduct.map (ofAlgebra k H) (ofDual k H)

theorem embed_injective : Function.Injective (embed k H) := by
  have e (z : H ⊗[k] D) : LinearMap.mul' k (B) (embed k H z) = ordered k H z := by
    induction z with
    | tmul x p => rw [ordered_eq_mul, embed, Algebra.TensorProduct.map_tmul]; rfl
    | add t w ht hw => rw [map_add, map_add, ht, hw, map_add]
  intro t w h
  apply (ordered_bijective k H).1
  rw [← e, ← e, h]

def shiftR : B ⊗[k] B →ₐ[k] B ⊗[k] B :=
  Algebra.TensorProduct.map (AlgHom.id k _) (square k (B))

theorem embed_right (z : H ⊗[k] D) :
    embed k H (onRight k H z) = shiftR k H (embed k H z) := by
  induction z with
  | add t w ht hw => rw [map_add, map_add, ht, hw, map_add, map_add]
  | tmul x p =>
    simp only [embed, onRight, shiftR, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    change _ = _ ⊗ₜ[k] antipode k (antipode k (ofDual k H p))
    rw [antipode_ofDual, antipode_ofDual]
    rfl

/-- R (id ⊗ S²)(R) ⋯ (id ⊗ S²ⁿ⁻²)(R). -/
def rProduct : ℕ → B ⊗[k] B
  | 0 => 1
  | n+1 => (universalR k H).val * shiftR k H (rProduct n)

theorem embed_power (n : ℕ) : embed k H (tensorPower k H n) = rProduct k H n := by
  induction n with
  | zero => rw [tensorPower_zero, rProduct]; exact (embed k H).map_one'
  | succ n ih =>
    have e : tensorPower k H (n+1) = (T) * onLeft k H (tensorPower k H n) :=
      tensorPower_succ k H n
    rw [e, map_mul, switch_power, embed_right, ih, rProduct]
    rfl

/-- Theorem 2.5(1). -/
theorem rProduct_iff (n : ℕ) : rProduct k H n = 1 ↔ exponent k H ∣ n := by
  rw [← embed_power, ← show embed k H 1 = 1 from (embed k H).map_one', (embed_injective k H).eq_iff, tensorPower_iff, dvd_iff]

end CatLib.HopfExponent
