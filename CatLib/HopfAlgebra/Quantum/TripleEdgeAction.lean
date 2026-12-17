/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:31:15 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DoubleEdgeGeneric
public import CatLib.HopfAlgebra.Quantum.TripleEdgeTerms

/-! # Toral identities and the reversed pair for a triple edge -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.Edge
open MulOpposite Finset
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] (D : Datum k ι) (s : Half) {i j : ι}

theorem action_of_torus {R : Type} [Ring R] [Algebra k R] (q : kˣ) (a : ℕ)
    (x y z h h' : R) (hi : h*h' = 1)
    (hx : h*x = weight q (-2) • (x*h)) (hy : h*y = weight q a • (y*h))
    (hc : x*z-z*x = ((q : k) - (q : k)⁻¹)⁻¹ • (h'-h)) (he : y*z=z*y) :
    DoubleEdge.Action q x y (-(h*z)) (h*h) a := by
  have hx' : x*h = weight q 2 • (h*x) := by
    rw [hx, smul_smul, ← weight_add, add_neg_cancel, weight_zero, one_smul]
  have hy' : y*h = weight q (-a) • (h*y) := by
    rw [hy, smul_smul, ← weight_add, neg_add_cancel, weight_zero, one_smul]
  constructor
  · rw [mul_neg, neg_mul, ← mul_assoc, hx', smul_mul_assoc, mul_assoc h,
      sub_eq_iff_eq_add'.mp hc, mul_add, mul_smul_comm, mul_sub, hi, smul_add, smul_smul,
      mul_assoc, smul_neg, neg_add, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  · rw [mul_neg, neg_mul, ← mul_assoc, hy', smul_mul_assoc, mul_assoc, he, mul_assoc, smul_neg]
  · rw [mul_assoc, hx, mul_smul_comm, ← mul_assoc, hx, smul_mul_assoc, smul_smul,
      ← weight_add, mul_assoc, show -2+(-2 : ℤ) = -4 by decide]
  · rw [mul_assoc, hy, mul_smul_comm, ← mul_assoc, hy, smul_mul_assoc, smul_smul,
      ← weight_add, mul_assoc, two_mul]

theorem torus_reverse {R : Type} [Ring R] [Algebra k R] {u v x : R} {c : k}
    (h : u*x = c • (x*u)) (hv : v*u = 1) (hu : u*v = 1) : x*v = c • (v*x) := by
  have e := congrArg (fun t => v*t*v) h
  simpa only [← mul_assoc, hv, one_mul, mul_smul_comm, smul_mul_assoc,
    mul_assoc (v*x), hu, mul_one] using e

local notation "G" => generic D
local notation "q" => (Datum.param (generic D) i)
local notation "p" => (Datum.param (generic D) j)
local notation "x" => root D s i
local notation "y" => root D s j
local notation "a" => D.mult i j
local notation "b" => D.mult j i
local notation "h" => toral D s i
local notation "u" => toral D (opposite s) i
local notation "z" => root D (opposite s) i

theorem toral_inv : h*u = 1 := by cases s <;> simp [opposite, toral]

theorem inv_toral : u*h = 1 := by cases s <;> simp [opposite, toral]

theorem op_action (hij : i ≠ j) :
    DoubleEdge.Action q (op x) (op y) (-(op u * op z)) (op u * op u) a := by
  apply action_of_torus q a _ _ _ _ (op h)
  · rw [← op_mul, toral_inv, op_one]
  · rw [← op_mul, ← op_mul, torus_reverse (toral_root D s i i) (inv_toral D s)
      (toral_inv D s), D.diag, op_smul]
  · rw [← op_mul, ← op_mul, torus_reverse (toral_root D s i j) (inv_toral D s)
      (toral_inv D s), ← D.neg_mult hij, neg_neg, op_smul]
  · apply unop_injective
    rw [unop_sub, unop_mul, unop_mul, unop_op, unop_op, unop_smul, unop_sub, unop_op, unop_op,
      ← neg_sub, comm, ← smul_neg ((generic D).coeff i) (u-h), neg_sub]
    rfl
  · rw [← op_mul, ← op_mul]
    cases s with
    | pos => exact congrArg op (E_mul_F G hij.symm).symm
    | neg => exact congrArg op (E_mul_F G hij)

theorem op_toral_opposite : op u * op z = weight q 2 • (op z * op u) := by
  rw [← op_mul, ← op_mul, torus_reverse (toral_opposite D s i) (inv_toral D s)
    (toral_inv D s), op_smul]

end CatLib.QuantumGroup.Lusztig.Edge
