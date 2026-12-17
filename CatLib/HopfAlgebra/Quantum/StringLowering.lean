/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:37:12 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.StringCoefficient
public import CatLib.HopfAlgebra.Quantum.TripleEdgeTorus
public import CatLib.HopfAlgebra.Quantum.DividedPowerStraightening

/-! # Lowering a positive root string by a simple negative generator -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.RootString
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] (D : Datum k ι) {i j : ι}
local notation "q" => (Datum.param D i)
local notation "m" => D.mult i j
local notation "W" => weight q
local notation "Q" => quantumInteger k q
local notation "X" => E D i
local notation "Z" => F D i
local notation "T" => K D i
local notation "H" => Kinv D i
local notation "J" => K D j
local notation "L" => Kinv D j

theorem bracket_sub {R : Type} [Ring R] [Algebra k R] (u : k) (x y z : R) :
    bracket u x y * z - z * bracket u x y =
      bracket u x (y*z-z*y) + ((x*z-z*x)*y - u • (y*(x*z-z*x))) := by
  simp only [bracket, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc,
    smul_sub, mul_assoc]
  abel

def up (i j : ι) (r : ℕ) :=
  adString (D.param i)⁻¹ (-(D.mult i j : ℤ)) (E D i) (E D j) r
def down (i j : ι) (r : ℕ) :=
  adString (D.param i)⁻¹ (-(D.mult i j : ℤ)) (F D i) (F D j) r

theorem up_succ (r : ℕ) : up D i j (r+1) =
    bracket (W (m-2*r : ℤ)) X (up D i j r) := by
  rw [up, adString_succ, weight_inv, neg_add, neg_neg, ← sub_eq_add_neg]
  rfl

theorem down_succ (s : ℕ) : down D i j (s+1) =
    bracket (W (m-2*s : ℤ)) Z (down D i j s) := by
  rw [down, adString_succ, weight_inv, neg_add, neg_neg, ← sub_eq_add_neg]
  rfl

theorem torus_down (hij : i ≠ j) (s : ℕ) :
    T * down D i j s = W (m-2*s : ℤ) • (down D i j s * T) := by
  have h := K_mul_F D i i
  have h' := K_mul_F D i j
  rw [Datum.w_inv, weight_inv, D.diag] at h
  rw [Datum.w_inv, weight_inv, ← D.neg_mult hij, neg_neg] at h'
  rw [down, Edge.string_weight q h h', neg_mul, ← sub_eq_add_neg]

private theorem torus_term (hij : i ≠ j) (r : ℕ) :
    (X*Z-Z*X) * up D i j r - W (m-2*r : ℤ) • (up D i j r * (X*Z-Z*X)) =
      -Q (m-2*r : ℤ) • (up D i j r * T) := by
  have h := K_mul_E D i i
  have h' := K_mul_E D i j
  rw [Datum.w, D.diag] at h
  rw [Datum.w, ← D.neg_mult hij] at h'
  have g := Kinv_mul_E D i i
  have g' := Kinv_mul_E D i j
  rw [Datum.w_inv, weight_inv, D.diag] at g
  rw [Datum.w_inv, weight_inv, ← D.neg_mult hij, neg_neg] at g'
  rw [commutator, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, up,
    Edge.string_weight q h h', Edge.string_weight q g g',
    show -(m : ℤ)+2*r = -(m-2*r : ℤ) by ring, neg_mul, ← sub_eq_add_neg,
    smul_comm (W _) (D.coeff i), ← smul_sub (D.coeff i) (_ : U D) _, smul_sub (W _) (_ : U D) _, sub_sub_sub_cancel_right,
    ← sub_smul (W _) (W _) (_ : U D), smul_smul, quantumInteger, ← weight_eq, ← weight_eq,
    div_eq_inv_mul, Datum.coeff, ← mul_neg, neg_sub (W _) (W _)]

theorem up_lower (hij : i ≠ j) (r : ℕ) :
    up D i j (r+1) * Z - Z * up D i j (r+1) = lowering D i j r • (up D i j r * T) := by
  induction r with
  | zero =>
    rw [up_succ, bracket_sub, torus_term D hij, up, adString_zero, E_mul_F D hij.symm,
      sub_self, bracket, mul_zero, zero_mul, smul_zero, sub_self, zero_add, lowering,
      Nat.cast_zero, Nat.cast_one, quantumInteger_one, one_mul, mul_zero]
  | succ r ih =>
    have h := K_mul_E D i i
    rw [Datum.w, D.diag] at h
    rw [up_succ (r := r+1), bracket_sub, torus_term D hij, ih, lowering_step,
      sub_smul (lowering D i j r) _ (up D i j (r+1) * T), Nat.cast_succ,
      neg_smul (Q _) (up D i j (r+1) * T), ← sub_eq_add_neg (_ : U D)]
    congr 1
    rw [up_succ, bracket, bracket, mul_smul_comm, smul_mul_assoc, smul_comm (W _),
      ← smul_sub (lowering D i j r) (_ : U D) _, mul_assoc (up D i j r) T, h, mul_smul_comm, smul_smul, ← weight_add,
      show (m : ℤ)-2*(r+1)+2 = m-2*r by ring, sub_mul, smul_mul_assoc,
      mul_assoc, mul_assoc]

end CatLib.QuantumGroup.Lusztig.RootString
