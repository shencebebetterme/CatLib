/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:33:00 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TripleEdgePowers

/-! # Reversal at the middle root of a triple-edge word

After one rank-one commutator the middle root is a bracket of two
positive generators. Its image under the next reflection is exactly
its reverse. The two orientations use different middle brackets.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.Edge.Middle
open MulOpposite
set_option backward.isDefEq.respectTransparency false
variable {k R : Type} [Field k] [Ring R] [Algebra k R]
  (q p : kˣ) (x y B : R) (c d : k)

theorem root_one (h₁ : quantumInteger k q 1 = 1) :
    DoubleEdge.root q x y 1 = bracket (weight q 1) x y := by
  rw [DoubleEdge.root, quantumFactorial_succ, quantumFactorial_zero, one_mul, adString_succ,
    adString_zero, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, weight_inv, neg_neg,
    h₁, inv_one, one_smul]

private theorem three : adString q⁻¹ (-3) x y 2 =
    bracket (weight q 1) x (bracket (weight q 3) x y) := by
  rw [adString_succ, adString_succ, adString_zero, Nat.cast_one, Nat.cast_zero,
    mul_zero, add_zero, weight_inv, weight_inv, neg_neg, show -(-3+2*1 : ℤ) = 1 by decide]

private theorem one : adString q⁻¹ (-1) x y 2 =
    bracket (weight q (-1)) x (bracket (weight q 1) x y) := by
  rw [adString_succ, adString_succ, adString_zero, Nat.cast_one, Nat.cast_zero,
    mul_zero, add_zero, weight_inv, weight_inv, neg_neg, show -(-1+2*1 : ℤ) = -1 by decide]

theorem bracket_smul (c d r : k) (x y : R) :
    bracket r (c • x) (d • y) = (c*d) • bracket r x y := by
  rw [bracket, bracket, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_smul d, mul_comm d c, smul_comm r, smul_sub]

theorem bracket_unop (c : k) (x y : Rᵐᵒᵖ) :
    unop (bracket c x y) = bracket c (unop y) (unop x) := by
  rw [bracket, bracket, unop_sub, unop_smul, unop_mul, unop_mul]

private theorem cancel (q : kˣ) (x y : R) (c d : k) :
    weight q (-2) • bracket c x ((weight q 2 * d) • y) =
    bracket c (d • x) y := by
  rw [← one_smul k x, bracket_smul, one_mul, smul_smul, ← mul_assoc, ← weight_add,
    neg_add_cancel, weight_zero, one_mul, one_smul, bracket, bracket,
    smul_mul_assoc, mul_smul_comm, smul_comm c, smul_sub]

theorem short (hp : weight p 1 = weight q 3)
    (hc : c^2*d = weight p (-2))
    (h₁ : quantumInteger k p 1 = 1)
    (he : bracket (weight p 1) (DoubleEdge.root p y x 1) B = weight p 2 • x) :
    adString q⁻¹ (-3) ((c^1) • DoubleEdge.root p y x 1) (d • B) 2 =
    unop (adString q⁻¹ (-3) (op x) (op y) 2) := by
  rw [pow_one, adString_smul, hc, three, ← hp, he, three, bracket_unop, bracket_unop,
    unop_op, unop_op, ← mul_one (weight p 2), cancel, one_smul, root_one p y x h₁, hp]

local notation "Z" => ((quantumFactorial p 2)⁻¹ • adString p⁻¹ (-3) y x 2)
local notation "Y" => bracket (weight p 3) y x

theorem long (hp : weight q 1 = weight p 3)
    (hc : c^2*d = weight p (-2))
    (h₁ : quantumInteger k p 1 = 1) (hn : quantumFactorial p 2 ≠ 0)
    (he : bracket (weight q 1) (DoubleEdge.root p y x 3) B = weight p 2 • Z)
    (hf : bracket (weight p 1) Z B = (weight p 2 * quantumInteger k p 2) • Y) :
    adString p⁻¹ (-1) (bracket (weight q 1) ((c^3) • DoubleEdge.root p y x 3) (d • B))
      (d • B) 2 =
    unop (adString p⁻¹ (-1) (bracket (weight q 1) (op x) (op y)) (op y) 2) := by
  have e : c^3*d*weight p 2 = c := by
    rw [pow_succ', mul_assoc c, hc, mul_assoc c, ← weight_add,
      neg_add_cancel, weight_zero, mul_one]
  have eq : quantumFactorial p 2 = quantumInteger k p 2 := by
    rw [quantumFactorial_succ, quantumFactorial_succ, quantumFactorial_zero,
        show ((0+1 : ℕ) : ℤ) = 1 by rfl, h₁, one_mul, one_mul]
    rfl
  rw [bracket_smul, he, smul_smul, e, adString_smul, hc, one, hf, cancel,
    ← eq, smul_inv_smul₀ hn, three, one, bracket_unop, bracket_unop, bracket_unop,
    unop_op, unop_op, hp]

end CatLib.QuantumGroup.Lusztig.Edge.Middle
