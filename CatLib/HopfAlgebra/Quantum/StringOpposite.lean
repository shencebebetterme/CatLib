/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:40:13 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.StringMixed

/-! # The commutator at the two top ends of opposite root strings

The two Cartan terms occur at equal string lengths. Away from the
diagonal there is just one term, determined by the unmatched power of E.
-/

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

private theorem bracket_tail (hij : i ≠ j) (s d : ℕ) :
    bracket (W (m-2*s : ℤ)) Z (X^(d+1) * (L * H^s)) =
    (Z * X^(d+1) - X^(d+1)*Z) * (L * H^s) := by
  rw [bracket, mul_assoc _ (L * H^s), torus_down_tail D hij, mul_smul_comm,
    smul_smul, ← weight_add, add_neg_cancel, weight_zero, one_smul, sub_mul, mul_assoc, mul_assoc]

private theorem cartan_tail (s d : ℕ) :
    (W d * W d) • (X^d * (T * (L * H^s))) =
      W (2*d) • (X^d * (L * H^s) * T) := by
  have ht : Commute T H := by simp [Commute, SemiconjBy]
  rw [← weight_add, two_mul, ← mul_assoc T, ← Kinv_mul_K_other, mul_assoc L,
    (ht.pow_right _).eq, mul_assoc, mul_assoc]

private theorem advance_tail (hij : i ≠ j) (s d : ℕ) :
    bracket (W (m-2*s : ℤ)) Z (scalar D i j s (d+1) • (X^(d+1) * (L * H^s))) =
      scalar D i j (s+1) d •
        (X^d * (L * H^(s+1)) - W (2*d) • (X^d * (L * H^s) * T)) := by
  have hb (u c : k) (x y : U D) : bracket u x (c • y) = c • bracket u x y := by
    rw [bracket, bracket, mul_smul_comm, smul_mul_assoc, smul_comm u c, smul_sub c (_ : U D) _]
  rw [hb, bracket_tail D hij, lower_power, mul_smul_comm (D.coeff i),
    smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul, scalar_slide, mul_smul,
    mul_sub, sub_mul, smul_sub (W _) (_ : U D) _, mul_smul_comm,
    mul_smul_comm (W _), smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul (W _),
    ← weight_add q d (-d), add_neg_cancel, weight_zero, one_smul,
    mul_assoc (X^d) H, mul_assoc (X^d) T, ← mul_assoc H, torus_inv D i j,
    mul_assoc L, ← pow_succ', cartan_tail]

private theorem advance_scalar (s d : ℕ) :
    lowering D i j (s+d) * W (m-2*s : ℤ) * scalar D i j s d =
      scalar D i j (s+1) d * W (2*d) := by
  rw [scalar_step, mul_right_comm _ (scalar D i j s d), mul_assoc (lowering _ _ _ _) (W _) (W _),
    ← weight_add, show (m : ℤ)-2*(s+d)+2*d = m-2*s by ring]

theorem mixed_above (hij : i ≠ j) (s d : ℕ) :
    mixed D i j (s+(d+1)) s = scalar D i j s (d+1) • (X^(d+1) * (L * H^s)) := by
  induction s generalizing d with
  | zero => rw [zero_add, pow_zero, mul_one, mixed_initial D hij]
  | succ s ih =>
    rw [show s+1+(d+1) = s+(d+1)+1 by omega, mixed_succ D hij, ← Nat.add_assoc s d 1,
      show s+d+1+1 = s+(d+1+1) by omega, ih (d+1), Nat.add_assoc s d 1, ih d,
      advance_tail D hij, smul_mul_assoc, smul_smul (_ * W _), advance_scalar,
      mul_smul, ← smul_add (scalar D i j (s+1) (d+1)) (_ : U D) _, sub_add_cancel]

theorem mixed_diagonal (hij : i ≠ j) (s : ℕ) :
    mixed D i j s s = scalar D i j s 0 • (L * H^s - J * T^s) := by
  induction s with
  | zero => rw [pow_zero, pow_zero, mul_one, mul_one, mixed_zero]
  | succ s ih =>
    have e := advance_scalar D (i := i) (j := j) s 0
    rw [add_zero, Nat.cast_zero, mul_zero, weight_zero, mul_one] at e
    have ha := mixed_above D hij s 0
    rw [Nat.zero_add] at ha
    rw [mixed_succ D hij, ha, advance_tail D hij, ih, smul_mul_assoc, smul_smul (_ * W _),
      e, Nat.cast_zero, mul_zero, weight_zero, one_smul, pow_zero, one_mul, one_mul,
      ← smul_add (scalar D i j (s+1) 0) (_ : U D) _, sub_mul, mul_assoc J, ← pow_succ,
      sub_add_sub_cancel]

end CatLib.QuantumGroup.Lusztig.RootString
