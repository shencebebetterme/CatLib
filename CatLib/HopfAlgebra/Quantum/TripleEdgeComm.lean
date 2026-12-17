/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:41:10 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.StringOpposite

/-! # Reflected positive and negative generators have the prescribed commutator

The calculation is uniform for all Cartan entries, including the triple
bond of G₂. Division by the quantum factorial takes place in the generic
field, before returning to the integral identities.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.Edge
open RootString
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] (D : Datum k ι) {i j : ι}
local notation "G" => generic D
local notation "q" => (Datum.param (generic D) i)
local notation "m" => D.mult i j
local notation "f" => quantumFactorial q m

private theorem sign_cancel (p : kˣ) (n : ℕ) :
    (-weight p (-1))^n * (-1)^n * weight p n = 1 := by
  rw [← mul_pow, neg_mul_neg, mul_one]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, weight_add, mul_mul_mul_comm, ih,
      ← weight_add, neg_add_cancel, weight_zero, mul_one]

private theorem normalize_comm (p : kˣ) (n : ℕ) (c b : k) (hb : b ≠ 0) :
    ((-weight p (-1))^n * b⁻¹ * b⁻¹) *
      (-c * (-1)^n * weight p n * b * b) = -c := by
  calc
    _ = -c * ((-weight p (-1))^n * (-1)^n * weight p n) * (b⁻¹*b) * (b⁻¹*b) := by ring
    _ = -c := by rw [sign_cancel, inv_mul_cancel₀ hb, mul_one, mul_one, mul_one]

theorem offImage_comm (hij : i ≠ j) :
    offImage D .pos i j * offImage D .neg i j - offImage D .neg i j * offImage D .pos i j =
      (generic D).coeff j • ((K G j * K G i ^ m) - (Kinv G j * Kinv G i ^ m)) := by
  have h := mixed_diagonal G hij ((generic D).mult i j)
  rw [scalar_top, show (generic D).mult i j = m by rfl] at h
  have e : offImage D .pos i j = ((-weight q (-1))^m * (f)⁻¹) • up G i j m := by
    rw [mul_smul]
    rfl
  have e' : offImage D .neg i j = (f)⁻¹ • down G i j m := by
    rw [offImage, offScale, one_pow, one_smul]
    rfl
  rw [e, e', smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_smul, mul_comm (f)⁻¹, ← smul_sub (_ : Frac) (_ : U G) _]
  unfold mixed at h
  rw [h, smul_smul, normalize_comm q m ((generic D).coeff j) (f) (factorial_ne_zero (D.pos i) m),
    neg_smul ((generic D).coeff j) (_ : U G), ← smul_neg ((generic D).coeff j) (_ : U G),
    neg_sub (_ : U G) _]

end CatLib.QuantumGroup.Lusztig.Edge
