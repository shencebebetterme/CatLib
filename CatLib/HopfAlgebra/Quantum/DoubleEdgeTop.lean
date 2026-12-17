/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:21:57 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DoubleEdgeTransform

/-! # Transformed Serre bounds for both double-edge orientations -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.DoubleEdge
open MulOpposite
set_option backward.isDefEq.respectTransparency false
variable {k R : Type} [Field k] [Ring R] [Algebra k R] (q p : kˣ) (x y B H : R)

/-- The normalized top bracket over the generic field. -/
def root (m : ℕ) : R :=
  (quantumFactorial q m)⁻¹ • adString q⁻¹ (-(m : ℤ)) x y m

private theorem finish {m : ℕ} (u : R)
    (he : adString p⁻¹ (-(m : ℤ)) x y m = u)
    (hc : x*u = weight p (-(m : ℤ)) • (u*x)) :
    serre p m x y = 0 := by
  rw [← serre_inv, serre, adString_succ, he, weight_inv,
    show -(-(m : ℤ)+2*m) = -m by omega]
  exact sub_eq_zero.mpr hc

private theorem long_root (hp : weight q 1 = weight p 2) :
    bracket (weight q 1) x y = -weight p 2 • mid p x y := by
  rw [mid, bracket, bracket, hp, smul_sub, smul_smul, neg_mul, ← weight_add,
    add_neg_cancel, weight_zero, neg_smul, neg_smul, one_smul]
  abel

theorem long (h : Action q x y B H 1) (hp : weight q 1 = weight p 2)
    (hs : serre q 1 x y = 0) (hs' : serre p 2 y x = 0)
    (h₁ : quantumInteger k q 1 = 1) :
    serre p 2 (root q x y 1) B = 0 ∧
    adString p⁻¹ (-2) (root q x y 1) B 2 =
      weight q 2 • unop (adString p⁻¹ (-2) (op y) (op x) 2) := by
  have er : root q x y 1 = bracket (weight q 1) x y := by
    rw [root, quantumFactorial_succ, quantumFactorial_zero, one_mul, adString_succ,
      adString_zero, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, weight_inv, neg_neg,
      h₁, inv_one, one_smul]
  have e : adString p⁻¹ (-2) (root q x y 1) B 2 =
      weight q 2 • unop (adString p⁻¹ (-2) (op y) (op x) 2) := by
    have eh := first q x y B H h
    rw [Nat.cast_one, show (2 : ℤ)-1 = 1 by decide, h₁, mul_one] at eh
    rw [er, adString_succ, adString_succ, adString_zero, Nat.cast_zero, Nat.cast_one,
      mul_zero, add_zero, weight_inv p (-2), neg_neg, ← hp, eh,
      show -2+2*1 = (0 : ℤ) by decide, weight_zero, bracket, one_smul, mul_smul_comm,
      smul_mul_assoc, ← smul_sub, long_root q p x y hp, reverse_top, top,
      smul_mul_assoc, mul_smul_comm, neg_smul, neg_smul, neg_sub_neg, ← smul_sub]
  refine ⟨finish p _ _ _ (m := 2) (by simpa using e) ?_, e⟩
  rw [er, long_root q p x y hp, reverse_top, smul_mul_assoc, mul_smul_comm,
    mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, commute p q x y hp hs hs',
    Nat.cast_ofNat]
  simp only [smul_smul]
  congr 1
  ring

theorem short (h : Action q x y B H 2) (hp : weight p 1 = weight q 2)
    (hs : serre q 2 x y = 0) (hs' : serre p 1 y x = 0)
    (h₁ : quantumInteger k q 1 = 1) (hn : quantumFactorial q 2 ≠ 0) :
    serre p 1 (root q x y 2) B = 0 ∧
    adString p⁻¹ (-1) (root q x y 2) B 1 =
      weight q 2 • unop (adString p⁻¹ (-1) (op y) (op x) 1) := by
  have er : root q x y 2 = (quantumFactorial q 2)⁻¹ • top q⁻¹ y x := by
    rw [root, Nat.cast_ofNat, top_eq]
  have em : unop (adString p⁻¹ (-1) (op y) (op x) 1) = mid q⁻¹ y x := by
    rw [adString_succ, adString_zero, Nat.cast_zero, mul_zero, add_zero, mid,
      weight_inv, weight_inv, neg_neg, neg_neg, hp, bracket, unop_sub, unop_mul, unop_smul,
      unop_mul, unop_op, unop_op, bracket]
  have e : adString p⁻¹ (-1) (root q x y 2) B 1 =
      weight q 2 • unop (adString p⁻¹ (-1) (op y) (op x) 1) := by
    rw [er, em, adString_succ, adString_zero, Nat.cast_zero, mul_zero, add_zero,
      weight_inv, neg_neg, hp, top, mid, weight_inv, neg_neg, bracket,
      smul_mul_assoc, mul_smul_comm, smul_comm (weight q 2), ← smul_sub,
      ← bracket, second q x y B H h]
    have he : quantumFactorial q 2 = quantumInteger k q 2 := by
      rw [quantumFactorial_succ, quantumFactorial_succ, quantumFactorial_zero,
        show ((0+1 : ℕ) : ℤ) = 1 by rfl, h₁, one_mul, one_mul]
      rfl
    rw [← he, mul_smul, smul_comm _ (weight q 2), inv_smul_smul₀ hn]
  have h' : weight p⁻¹ 1 = weight q⁻¹ 2 := by
    rw [weight_inv, weight_inv]
    apply mul_left_cancel₀ (show weight p 1 ≠ 0 from Units.ne_zero _)
    rw [← weight_add, hp, ← weight_add, add_neg_cancel, add_neg_cancel, weight_zero, weight_zero]
  have hc := commute q⁻¹ p⁻¹ y x h' ((serre_inv p _ _ 1).trans hs')
    ((serre_inv q _ _ 2).trans hs)
  rw [weight_inv, neg_neg, ← hp] at hc
  refine ⟨finish p _ _ _ (m := 1) (by simpa using e) ?_, e⟩
  rw [er, em, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, hc,
    smul_comm _ (weight p 1), smul_comm (weight q 2) (weight p 1), Nat.cast_one,
    smul_smul (weight p (-1)), ← weight_add, neg_add_cancel, weight_zero, one_smul, smul_comm]

end CatLib.QuantumGroup.DoubleEdge
