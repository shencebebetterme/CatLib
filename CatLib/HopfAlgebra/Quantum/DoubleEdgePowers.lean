/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:26:25 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DoubleEdgeAction
public import CatLib.HopfAlgebra.Quantum.DividedPowerPlane

/-! # Powers of the two reflected generators

The comparison takes place over the generic coefficient field. Only the
resulting identities between integral expressions will be specialized.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.Edge
open Finset
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] (D : Datum k ι) (s : Half) (i j : ι)

theorem product_power {R : Type} [Ring R] [Algebra k R]
    (q : kˣ) (z h : R) (he : h*z = weight q 2 • (z*h)) (n : ℕ) :
    (z*h)^n = weight q ((n-1)*n : ℤ) • (z^n * h^n) := by
  have e : h*z = weight q⁻¹ (-2) • (z*h) := by rw [weight_inv, neg_neg, he]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, mul_smul_comm, mul_assoc z h, ← mul_assoc h,
      QuantumPlane.commute_pow q⁻¹ z h e, weight_inv, smul_mul_assoc, mul_smul_comm,
      ← mul_assoc z, ← mul_assoc z (z^n), ← pow_succ', mul_assoc (z^(n+1)), ← pow_succ',
      smul_smul, ← weight_add]
    push_cast
    rw [show ((n : ℤ)-1)*n + -(-2*n) = ((n : ℤ)+1-1)*(n+1) by ring]

local notation "G" => generic D
local notation "q" => (Datum.param (generic D) i)
local notation "p" => (Datum.param (generic D) j)
local notation "x" => root D s i
local notation "y" => root D s j
local notation "a" => D.mult i j
local notation "h" => toral D s i
local notation "z" => root D (opposite s) i

def offScale : Frac := match s with | .pos => -weight q (-1) | .neg => 1

def selfScale : Frac := match s with | .pos => 1 | .neg => weight q (-2)

def offImage : U G := offScale D s i ^ a • DoubleEdge.root q x y a

def selfImage : U G := selfScale D s i • self D s i

theorem offImage_pow (hij : i ≠ j) (n : ℕ) :
    offImage D s i j ^ n = quantumFactorial p n • reflectedOff D i s j n := by
  have hn (t : ℕ) : quantumFactorial q t ≠ 0 := factorial_ne_zero (D.pos i) t
  have he : adString q⁻¹ (-(a : ℤ)) x y a =
      quantumFactorial q a • DoubleEdge.root q x y a := by
    rw [DoubleEdge.root, smul_inv_smul₀ (hn a)]
  rw [offImage, smul_pow, ← pow_mul, Nat.mul_comm a n,
    ← Adjoint.divided_power q x p y _ _ _ (root_pow D s i) (root_pow D s j) _
      (relation D s i j hij) he n (hn _), smul_comm]
  rfl

theorem scalar (n : ℕ) :
    (-selfScale D s i * weight q 2)^n * weight q ((n-1)*n : ℤ) =
      (-weight q ((match s with | .pos => 1 | .neg => -1) + n))^n := by
  have hw : weight q ((n-1)*n : ℤ) = weight q ((n : ℤ)-1) ^ n := by
    rw [weight_eq, weight_eq, zpow_mul, zpow_natCast]
  rw [hw, ← mul_pow, neg_mul, neg_mul, mul_assoc, ← weight_add]
  cases s with
  | pos => rw [selfScale, one_mul, show 2+((n : ℤ)-1) = 1+n by ring]
  | neg => rw [selfScale, ← weight_add, show -2+(2+((n : ℤ)-1)) = -1+n by ring]

theorem selfImage_pow (n : ℕ) :
    selfImage D s i ^ n = quantumFactorial q n • reflectedSelf D i s n := by
  have he : selfImage D s i = (-selfScale D s i * weight q 2) • (z*h) := by
    rw [selfImage, self, toral_opposite, smul_neg _ (weight q 2 • (z*h)),
      smul_smul, neg_mul, neg_smul _ (z*h)]
  rw [he, smul_pow, product_power q z h (toral_opposite D s i), smul_smul, scalar,
    root_pow, smul_mul_assoc, smul_comm]
  cases s <;> rfl

end CatLib.QuantumGroup.Lusztig.Edge
