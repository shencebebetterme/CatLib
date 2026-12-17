/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:39:06 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.StringLowering

/-! # Mixed commutators of opposite root strings -/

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

def mixed (i j : ι) (r s : ℕ) := up D i j r * down D i j s - down D i j s * up D i j r

private theorem swap_sub {R : Type} [Ring R] [Algebra k R] (u : k) (x y z : R) :
    z * bracket u x y - bracket u x y * z =
      bracket u x (z*y-y*z) + ((z*x-x*z)*y - u • (y*(z*x-x*z))) := by
  simp only [bracket, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc,
    smul_sub, mul_assoc]
  abel

theorem mixed_succ (hij : i ≠ j) (r s : ℕ) :
    mixed D i j (r+1) (s+1) =
      bracket (W (m-2*s : ℤ)) Z (mixed D i j (r+1) s) +
        (lowering D i j r * W (m-2*s : ℤ)) • (mixed D i j r s * T) := by
  unfold mixed
  rw [down_succ, swap_sub, up_lower D hij, smul_mul_assoc, mul_smul_comm,
    mul_assoc (up D i j r) T, torus_down D hij, mul_smul_comm, smul_smul,
    smul_smul, mul_comm (W _) (lowering D i j r),
    ← smul_sub (_ * W _) (_ : U D) _, sub_mul, mul_assoc, mul_assoc]

theorem torus_j (hij : i ≠ j) : J * X = W (-(m : ℤ)) • (X * J) := by
  rw [K_mul_E, D.w_symm, Datum.w, ← D.neg_mult hij]

theorem torusInv_j (hij : i ≠ j) : L * X = W m • (X * L) := by
  rw [Kinv_mul_E, D.w_symm, Datum.w_inv, weight_inv, ← D.neg_mult hij, neg_neg]

theorem mixed_zero : mixed D i j 0 0 = scalar D i j 0 0 • (L - J) := by
  change E D j * F D j - F D j * E D j = _
  rw [commutator, scalar_zero, neg_smul (D.coeff j) (L-J),
    ← smul_neg (D.coeff j) (L-J), neg_sub L J]

private theorem advance (hij : i ≠ j) (d : ℕ) :
    mixed D i j (d+1) 0 = bracket (W (m-2*d : ℤ)) X (mixed D i j d 0) := by
  rw [mixed, up_succ, bracket_sub, show down D i j 0 = F D j by rfl, E_mul_F D hij,
    sub_self, zero_mul, mul_zero, smul_zero, sub_self, add_zero]
  rfl

private theorem bracket_power (hij : i ≠ j) (d : ℕ) :
    bracket (W (m-2*d : ℤ)) X (X^d * L) =
      (1-W (2*((m : ℤ)-d))) • (X^(d+1) * L) := by
  rw [bracket, ← mul_assoc, ← pow_succ', mul_assoc (X^d) L, torusInv_j D hij,
    mul_smul_comm, ← mul_assoc, ← pow_succ, smul_smul, ← weight_add,
    show (m : ℤ)-2*d+m = 2*(m-d) by ring, sub_smul (1 : k) (W _) (X^_ * L), one_smul]

theorem mixed_initial (hij : i ≠ j) (d : ℕ) :
    mixed D i j (d+1) 0 = scalar D i j 0 (d+1) • (X^(d+1) * L) := by
  induction d with
  | zero =>
    have e := bracket_power D hij 0
    rw [pow_zero, one_mul] at e
    rw [advance D hij, mixed_zero, scalar_initial, mul_comm _ (scalar D i j 0 0), mul_smul, ← e,
      bracket, bracket, mul_smul_comm, smul_mul_assoc, smul_comm (W _) (scalar _ _ _ _ _),
      ← smul_sub (scalar D i j 0 0) (_ : U D) _, mul_sub, sub_mul, torus_j D hij, smul_sub (W _) (_ : U D) _,
      smul_smul, Nat.cast_zero, mul_zero, sub_zero, ← weight_add, add_neg_cancel,
      weight_zero, one_smul, sub_sub_sub_cancel_right]
  | succ d ih =>
    rw [advance D hij, ih, scalar_initial D i j (d+1), mul_comm _ (scalar D i j 0 (d+1)), mul_smul,
      ← bracket_power D hij, bracket, bracket, mul_smul_comm, smul_mul_assoc,
      smul_comm (W _) (scalar _ _ _ _ _), smul_sub (scalar _ _ _ _ _) (_ : U D) _]

theorem lower_power (d : ℕ) :
    Z * X^(d+1) - X^(d+1) * Z =
      Q (d+1 : ℕ) • (X^d * (D.coeff i • (W (-(d : ℤ)) • H - W d • T))) := by
  have h := congrArg (chevalley D) (E_mul_F_pow_succ D i d)
  simp only [cartanFactor, map_mul, map_pow, map_add, map_sub, map_smul, neg_neg,
    E, F, K, Kinv, chevalley_gen, reflect] at h
  exact sub_eq_iff_eq_add'.mpr h

theorem torus_down_tail (hij : i ≠ j) (s : ℕ) :
    (L * H^s) * Z = W (-(m-2*s : ℤ)) • (Z * (L * H^s)) := by
  have h := Kinv_mul_F D i i
  rw [Datum.w, D.diag] at h
  rw [mul_assoc, Edge.power_weight q h, mul_smul_comm, ← mul_assoc, Kinv_mul_F, D.w_symm,
    Datum.w, ← D.neg_mult hij, smul_mul_assoc, mul_assoc, smul_smul, ← weight_add,
    show 2*(s : ℤ)+ -(m : ℤ) = -(m-2*s) by ring]

end CatLib.QuantumGroup.Lusztig.RootString
