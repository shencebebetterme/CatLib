/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:19:33 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DoubleEdgeBracket
import Mathlib.Tactic.Module

/-! # First-order rank-two reflection across a double edge

Let `B` be the negative inverse-torus multiple of the opposite generator
and `H` the square of the inverse torus. The rank-one commutator gives
the action of `B` on the first two brackets. The endpoint commutation
law then proves the transformed Serre bound.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.DoubleEdge
open MulOpposite
set_option backward.isDefEq.respectTransparency false
variable {k R : Type} [Field k] [Ring R] [Algebra k R] (q p : kˣ) (x y B H : R)

/-- Rank-one and torus commutation rules needed for the change of generators. -/
structure Action (a : ℕ) : Prop where
  self : x*B = weight q 2 • (B*x) -
    (weight q 2 * ((q : k) - (q : k)⁻¹)⁻¹) • (1-H)
  other : y*B = weight q (-a) • (B*y)
  self_torus : H*x = weight q (-4) • (x*H)
  other_torus : H*y = weight q (2*a) • (y*H)

local notation "W" => weight q
local notation "A" => bracket (weight q 2) x y
local notation "d" => (((q : k) - (q : k)⁻¹)⁻¹)

theorem first {a : ℕ} (h : Action q x y B H a) :
    bracket (W (2-a)) (bracket (W a) x y) B =
      (W 2 * quantumInteger k q a) • y := by
  have e : quantumInteger k q a = (W a - W (-a))*d := by
    rw [quantumInteger, ← weight_eq, ← weight_eq, div_eq_mul_inv]
  rw [bracket, bracket, sub_mul, mul_assoc x y, h.other, mul_smul_comm,
    ← mul_assoc x B, h.self, smul_mul_assoc, mul_assoc y x, h.self,
    mul_sub y, mul_smul_comm (W 2), ← mul_assoc y B, h.other]
  simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, smul_sub, mul_assoc,
    one_mul, mul_one, h.other_torus]
  rw [e, show (2 : ℤ)-a = -a+2 by omega, show (2 : ℤ)*a = a+a by omega,
    weight_add, weight_add]
  have hw : W (-a) * W a = 1 := by rw [← weight_add, neg_add_cancel, weight_zero]
  have h' : W (-a) * (W a * W a) = W a := by rw [← mul_assoc, hw, one_mul]
  rw [smul_comm (W (-a)) (W 2 * d) ((W a * W a) • (y*H)),
    smul_smul (W (-a)) (W a * W a), h']
  module

theorem second (h : Action q x y B H 2) :
    bracket (W 2) (x*A-A*x) B = (W 2 * quantumInteger k q 2) • A := by
  have e := first q x y B H h
  rw [Nat.cast_ofNat, sub_self, weight_zero, bracket, one_smul, sub_eq_iff_eq_add'] at e
  have eh : H*A = A*H := by
    rw [bracket, mul_sub, ← mul_assoc H x, h.self_torus, smul_mul_assoc,
      mul_assoc x H, h.other_torus, mul_smul_comm, smul_smul,
      mul_smul_comm, ← mul_assoc H y, h.other_torus, smul_mul_assoc, mul_assoc y H,
      h.self_torus, mul_smul_comm (W (-4)), smul_smul (W (2*((2 : ℕ) : ℤ))), Nat.cast_ofNat,
      show 2*(2 : ℤ) = 4 by decide, ← weight_add, ← weight_add, neg_add_cancel, add_neg_cancel,
      weight_zero, one_smul, one_smul, sub_mul, smul_mul_assoc, mul_assoc x, mul_assoc y]
  rw [bracket, sub_mul, mul_assoc x A, e, mul_add, ← mul_assoc x B, h.self,
    mul_assoc A x, h.self, mul_sub A, mul_smul_comm (W 2), ← mul_assoc A B, e]
  simp only [add_mul, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, smul_sub, mul_assoc,
    one_mul, mul_one, eh]
  simp only [bracket, mul_sub, smul_sub, mul_smul_comm]
  module

end CatLib.QuantumGroup.DoubleEdge
