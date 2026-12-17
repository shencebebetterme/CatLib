/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:18:28 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.AdjointPower
public import CatLib.HopfAlgebra.Quantum.SingleEdgeAdjoint
import Mathlib.Tactic.Module

/-! # Adjacent root brackets for a double edge

Write `x` for the long root generator and `y` for the short one.
The two Serre relations imply a scalar commutation law for the
intermediate bracket and the highest bracket. We need both orientations
of this law when changing a simple system by a reflection.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.DoubleEdge
open MulOpposite
set_option backward.isDefEq.respectTransparency false
variable {k R : Type} [Field k] [Ring R] [Algebra k R]

private theorem commute_aux (p w : k) (x y a b : R) (hp : p*w = 1)
    (ha : a = y*x - w • (x*y)) (hb : b = y*a - a*y)
    (h₁ : a*x = p • (x*a)) (h₂ : y*b = p • (b*y)) :
    a*b = w • (b*a) := by
  have hw : w*p = 1 := (mul_comm _ _).trans hp
  have hxy : x*y = p • (y*x-a) := by rw [ha, sub_sub_cancel, smul_smul, hp, one_smul]
  have hxa : x*a = w • (a*x) := by rw [h₁, smul_smul, hw, one_smul]
  have hxb : x*b = b*x + (1-p) • (a*a) := by
    rw [hb, mul_sub, ← mul_assoc x y, hxy, smul_mul_assoc, sub_mul, mul_assoc y x,
      hxa, mul_smul_comm, ← mul_assoc x a, hxa, smul_mul_assoc, mul_assoc a x, hxy,
      mul_smul_comm, smul_smul, hw, one_smul, smul_sub, smul_smul, hp, one_smul,
      sub_mul, mul_assoc, mul_assoc, mul_sub]
    module
  have hsq : y*(a*a) - (a*a)*y = b*a+a*b := by
    rw [hb, sub_mul, mul_sub, mul_assoc, mul_assoc, mul_assoc]
    abel
  have e : a*b = p • (b*a) + (1-p) • (y*(a*a) - (a*a)*y) := by
    calc
      _ = (y*x - w • (x*y))*b := by rw [← ha]
      _ = p • (b*(y*x - w • (x*y))) + (1-p) • (y*(a*a) - (a*a)*y) := by
        rw [sub_mul, mul_assoc y, hxb, mul_add, ← mul_assoc y b, h₂, smul_mul_assoc,
          smul_mul_assoc, mul_assoc x y, h₂, mul_smul_comm, mul_smul_comm, smul_smul, hw, one_smul,
          ← mul_assoc x b, hxb, add_mul, smul_mul_assoc, mul_sub,
          mul_smul_comm, smul_sub p, smul_smul, hp, one_smul, mul_assoc b, mul_assoc b]
        module
      _ = _ := by rw [← ha]
  rw [hsq, smul_add, ← add_assoc, ← add_smul, add_sub_cancel, one_smul] at e
  have h : p • (a*b) = b*a := by
    calc
      _ = a*b - (1-p) • (a*b) := by module
      _ = _ := sub_eq_of_eq_add e
  rw [← h, smul_smul, hw, one_smul]

variable (q p : kˣ) (x y : R)

/-- The first of the two non-simple root brackets. -/
def mid := bracket (weight q (-2)) y x

/-- The second bracket, before dividing by the quantum integer `[2]`. -/
def top := y * mid q x y - mid q x y * y

theorem top_eq : adString q (-2) y x 2 = top q x y := by
  rw [adString_succ, adString_succ, adString_zero, Nat.cast_one, Nat.cast_zero,
    mul_zero, add_zero, show -2+2*1 = (0 : ℤ) by decide, weight_zero]
  simp only [bracket, one_smul, top, mid]

theorem commute (hp : weight p 1 = weight q 2)
    (hx : serre p 1 x y = 0) (hy : serre q 2 y x = 0) :
    mid q x y * top q x y = weight q (-2) • (top q x y * mid q x y) := by
  have e := SingleEdge.right p⁻¹ y x ((serre_inv p x y 1).trans hx)
  have ew : weight p (-1) = weight q (-2) := by
    apply mul_left_cancel₀ (show weight p 1 ≠ 0 from Units.ne_zero _)
    rw [← weight_add, hp, ← weight_add, add_neg_cancel, add_neg_cancel, weight_zero, weight_zero]
  rw [weight_inv, weight_inv, neg_neg, ew, hp] at e
  have h : y * top q x y = weight q 2 • (top q x y * y) := by
    rw [serre, adString_succ, Nat.cast_ofNat,
      show -2+2*2 = (2 : ℤ) by decide, top_eq] at hy
    exact sub_eq_zero.mp hy
  exact commute_aux (weight q 2) _ x y _ _ (by rw [← weight_add, add_neg_cancel, weight_zero])
    rfl rfl e h

theorem reverse_top : unop (adString q⁻¹ (-2) (op y) (op x) 2) =
    weight q 2 • top q x y := by
  rw [top_eq, top, top, mid, mid, bracket, bracket, weight_inv, neg_neg]
  simp only [unop_sub, unop_mul, unop_smul, unop_op, mul_sub, sub_mul, smul_mul_assoc,
    mul_smul_comm, smul_sub, smul_smul, ← weight_add, add_neg_cancel, weight_zero, one_smul]
  abel

end CatLib.QuantumGroup.DoubleEdge
