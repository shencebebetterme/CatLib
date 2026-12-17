/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:25:14 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DoubleEdgeTop
public import CatLib.HopfAlgebra.Quantum.DoubleEdgeTerms
public import CatLib.HopfAlgebra.Quantum.AdjointPower
public import CatLib.HopfAlgebra.Quantum.SerreAntipode
public import CatLib.HopfAlgebra.Quantum.RootGenerators

/-! # Generic torus and commutator identities for the rank-two reflection -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.Edge
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] (D : Datum k ι) (s : Half) (i j : ι)
local notation "G" => generic D
local notation "q" => (Datum.param (generic D) i)
local notation "x" => root D s i
local notation "y" => root D s j

def toral : U G := match s with | .pos => Kinv G i | .neg => K G i

def opposite : Half → Half
  | .pos => .neg
  | .neg => .pos

local notation "h" => toral D s i
local notation "z" => root D (opposite s) i

def self : U G := -(h*z)

theorem toral_root : h*y = weight q (-D.A i j) • (y*h) := by
  cases s with
  | pos => rw [toral, root, Kinv_mul_E, Datum.w_inv, weight_inv]; rfl
  | neg => rw [toral, root, K_mul_F, Datum.w_inv, weight_inv]; rfl

theorem root_toral : y*h = weight q (D.A i j) • (h*y) := by
  rw [toral_root, smul_smul, ← weight_add, add_neg_cancel, weight_zero, one_smul]

theorem toral_opposite : h*z = weight q 2 • (z*h) := by
  cases s with
  | pos => rw [toral, opposite, root, Kinv_mul_F, Datum.w, (generic D).diag]
  | neg => rw [toral, opposite, root, K_mul_E, Datum.w, (generic D).diag]

theorem toral_square_root : h*h*y = weight q (-2*D.A i j) • (y*(h*h)) := by
  rw [mul_assoc, toral_root, mul_smul_comm, ← mul_assoc, toral_root,
    smul_mul_assoc, smul_smul, ← weight_add, mul_assoc, show -D.A i j + -D.A i j =
    -2*D.A i j by ring]

theorem comm : x*z-z*x = (generic D).coeff i • (toral D (opposite s) i-h) := by
  cases s with
  | pos => exact commutator G i
  | neg =>
    change F G i * E G i - E G i * F G i = (generic D).coeff i • (Kinv G i - K G i)
    rw [← neg_sub, commutator, ← smul_neg ((generic D).coeff i) (K G i - Kinv G i), neg_sub]

theorem action (hij : i ≠ j) :
    DoubleEdge.Action q x y (self D s i) (h*h) (D.mult i j) := by
  have hi : h * toral D (opposite s) i = 1 := by cases s <;> simp [toral, opposite]
  have hc : y*z = z*y := by
    cases s with
    | pos => exact E_mul_F G hij.symm
    | neg => exact (E_mul_F G hij).symm
  constructor
  · rw [self, mul_neg x (h*z), neg_mul (h*z) x, ← mul_assoc, root_toral, D.diag, smul_mul_assoc,
      mul_assoc h, sub_eq_iff_eq_add'.mp (comm D s i), mul_add, mul_smul_comm,
      mul_sub, hi, smul_add, smul_smul, mul_assoc, smul_neg _ (h * (z*x)), neg_add, sub_eq_add_neg, sub_eq_add_neg]
    rfl
  · rw [self, mul_neg y (h*z), neg_mul (h*z) y, ← mul_assoc, root_toral, ← D.neg_mult hij, smul_mul_assoc,
      mul_assoc, hc, mul_assoc, smul_neg _ (h * (z*y))]
  · rw [toral_square_root, D.diag, show -2 * (2 : ℤ) = -4 by decide]
  · rw [toral_square_root, ← D.neg_mult hij, neg_mul_neg]

theorem relation (hij : i ≠ j) : serre q (D.mult i j) x y = 0 := by
  cases s with
  | pos => exact serre_E G hij
  | neg => exact serre_F G hij

theorem root_pow (n : ℕ) : x ^ n = quantumFactorial q n • divided D s i n := by
  erw [divided, smul_inv_smul₀ (factorial_ne_zero (D.pos i) n)]

end CatLib.QuantumGroup.Lusztig.Edge
