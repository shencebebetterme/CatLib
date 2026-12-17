/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:33:58 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TripleEdgeMiddle
public import CatLib.HopfAlgebra.Quantum.TripleEdgeTorus

/-! # Cross commutation and the lowering direction of the reflected Serre relations -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.Edge
set_option backward.isDefEq.respectTransparency false

section
variable {k R : Type} [Field k] [Ring R] [Algebra k R] (q : kˣ) (x y h : R)

private theorem cross (m : ℕ) (hx : h*x = weight q 2 • (x*h))
    (hy : h*y = weight q (-m) • (y*h)) (hs : serre q m x y = 0) :
    -(h*x) * DoubleEdge.root q x y m = DoubleEdge.root q x y m * -(h*x) := by
  have e := string_weight q hx hy q⁻¹ (-(m : ℤ)) m
  have he := (serre_inv q x y m).trans hs
  rw [serre, adString_succ, bracket, sub_eq_zero, weight_inv] at he
  rw [DoubleEdge.root, neg_mul, mul_neg, mul_smul_comm, smul_mul_assoc,
    mul_assoc, he, mul_smul_comm, ← mul_assoc h, e, smul_mul_assoc, smul_smul (weight q _),
    ← weight_add, neg_add_cancel, weight_zero, one_smul, mul_assoc]

theorem scale_serre (m : ℕ) (u v : k) (hs : serre q m x y = 0) :
    serre q m (u • x) (v • y) = 0 := by
  rw [serre, adString_smul, ← serre, hs, smul_zero]

theorem lower_step (a : ℤ) (c : k) (u : R) (n : ℕ)
    (he : bracket (weight q (-a)) y x = c • u)
    (hn : adString q (a+2) x u n = 0) : adString q a x y (n+1) = 0 := by
  have e : bracket (weight q a) x y = -weight q a • (c • u) := by
    rw [← he, bracket, bracket, neg_smul, smul_sub, smul_smul, ← weight_add,
      add_neg_cancel, weight_zero, one_smul, neg_sub]
  have step (t : ℕ) : adString q a x y (t+1) =
      adString q (a+2) x (bracket (weight q a) x y) t := by
    induction t with
    | zero => simp [adString_succ]
    | succ t ih =>
      rw [adString_succ, ih, adString_succ]
      push_cast
      rw [show a+2*((t : ℤ)+1) = a+2+2*t by ring]
  rw [step, e, smul_smul, ← one_smul k x, adString_smul, hn, smul_zero]

theorem lower_end (a : ℕ) (he : y*x = weight q (-a) • (x*y)) :
    adString q a x y 1 = 0 := by
  rw [adString_succ, adString_zero, Nat.cast_zero, mul_zero, add_zero, bracket,
    he, smul_smul, ← weight_add, add_neg_cancel, weight_zero, one_smul, sub_self]

end

variable {k ι : Type} [Field k] (D : Datum k ι) (s : Half) {i j : ι}
local notation "q" => (Datum.param (generic D) i)
local notation "a" => D.mult i j
local notation "x" => root D (opposite s) i
local notation "y" => root D (opposite s) j
local notation "h" => toral D s i

theorem self_off_comm (hij : i ≠ j) :
    selfImage D s i * offImage D (opposite s) i j =
      offImage D (opposite s) i j * selfImage D s i := by
  have hy : h*y = weight q (-a) • (y*h) := by
    rw [D.neg_mult hij]
    cases s with
    | pos => rw [toral, opposite, root, Kinv_mul_F]; rfl
    | neg => rw [toral, opposite, root, K_mul_E]; rfl
  have he := cross q x y h a (toral_opposite D s i) hy (relation D (opposite s) i j hij)
  rw [selfImage, offImage, self, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, he, smul_comm]

end CatLib.QuantumGroup.Lusztig.Edge
