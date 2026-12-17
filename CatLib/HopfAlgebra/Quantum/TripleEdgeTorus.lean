/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:34:02 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DoubleEdgeGeneric
public import CatLib.HopfAlgebra.Quantum.SerreSum

/-! # Torus relations for the reflected rank-two generators

The torus acts on a bracket by the sum of its input weights. This makes
the reflection calculation independent of the length of the root string.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.Edge
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k]

section
variable {R : Type} [Ring R] [Algebra k R] (p : kˣ) {w x y : R} {a b : ℤ}

theorem string_weight (hx : w*x = weight p a • (x*w))
    (hy : w*y = weight p b • (y*w)) (q : kˣ) (d : ℤ) (n : ℕ) :
    w * adString q d x y n = weight p (b + a*n) • (adString q d x y n * w) := by
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    rw [adString_succ, weight_bracket p hx ih]
    push_cast
    rw [show a+(b+a*n) = b+a*(n+1) by ring]

theorem power_weight (h : w*x = weight p a • (x*w)) (n : ℕ) :
    w^n*x = weight p (a*n) • (x*w^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc,
      mul_assoc, smul_smul, ← weight_add, Nat.cast_succ, mul_add, mul_one, add_comm]

theorem weight_neg_eq {q : kˣ} (e : weight p a = weight q b) :
    weight p (-a) = weight q (-b) := by
  simpa only [weight, zpow_neg, Units.val_inv_eq_inv_val] using congrArg Inv.inv e

end

variable (D : Datum k ι) (s : Half) {i j : ι}
local notation "G" => generic D
local notation "q" => (Datum.param (generic D) i)
local notation "p" => (Datum.param (generic D) j)
local notation "a" => D.mult i j
local notation "b" => D.mult j i

def offToral (i j : ι) : U G := toral D s j * toral D s i ^ D.mult i j

theorem offToral_inv (i j : ι) : offToral D s i j * offToral D (opposite s) i j = 1 := by
  have hc : Commute (toral D s i) (toral D (opposite s) j) := by
    cases s with
    | pos => exact Kinv_mul_K_other G i j
    | neg => exact (Kinv_mul_K_other G j i).symm
  have hi : Commute (toral D s i) (toral D (opposite s) i) := by
    cases s <;> simp [Commute, SemiconjBy, toral, opposite]
  have hu (r : ι) : toral D s r * toral D (opposite s) r = 1 := by
    cases s <;> simp [toral, opposite]
  rw [offToral, offToral, ← mul_assoc, mul_assoc _ _ (toral D (opposite s) j),
    (hc.pow_left _).eq, ← mul_assoc, hu, one_mul, ← hi.mul_pow, hu, one_pow]

theorem offToral_root (hij : i ≠ j) :
    offToral D s i j * offImage D s i j =
      weight p (-2) • (offImage D s i j * offToral D s i j) := by
  have hi := string_weight q (toral_root D s i i) (toral_root D s i j)
    q⁻¹ (-(a : ℤ)) a
  rw [D.diag, ← D.neg_mult hij, neg_neg, show (a : ℤ) + -2*a = -a by ring,
    weight_neg_eq q (parameters D hij)] at hi
  have hj := string_weight p (toral_root D s j i) (toral_root D s j j)
    q⁻¹ (-(a : ℤ)) a
  rw [D.diag, ← D.neg_mult hij.symm, neg_neg] at hj
  rw [offToral, offImage, DoubleEdge.root, mul_smul_comm, mul_smul_comm, mul_assoc,
    power_weight p hi, mul_smul_comm, ← mul_assoc, hj, smul_mul_assoc, mul_assoc,
    smul_smul (weight p _), ← weight_add, neg_mul,
    show -((b : ℤ)*a) + (-2+b*a) = -2 by ring,
    smul_mul_assoc, smul_mul_assoc, smul_comm (weight p (-2)), smul_comm (weight p (-2))]

theorem offToral_self (hij : i ≠ j) :
    offToral D s i j * selfImage D s i =
      weight p b • (selfImage D s i * offToral D s i j) := by
  have hc : Commute (toral D s j) (toral D s i) := by
    cases s with
    | pos => exact torus_inv G j i
    | neg => exact QuantumGroup.torus G j i
  have ht : Commute (offToral D s i j) (toral D s i) :=
    hc.mul_left ((Commute.refl _).pow_left _)
  have hj : toral D s j * root D (opposite s) i =
      weight p (-(b : ℤ)) • (root D (opposite s) i * toral D s j) := by
    rw [D.neg_mult hij.symm]
    cases s with
    | pos => exact Kinv_mul_F G j i
    | neg => exact K_mul_E G j i
  have hi := power_weight q (toral_opposite D s i) a
  rw [two_mul, weight_add, parameters D hij, ← weight_add] at hi
  have hz : offToral D s i j * root D (opposite s) i =
      weight p b • (root D (opposite s) i * offToral D s i j) := by
    rw [offToral, mul_assoc, hi, mul_smul_comm, ← mul_assoc, hj, smul_mul_assoc, mul_assoc,
      smul_smul, ← weight_add, add_neg_cancel_right]
  rw [selfImage, self, mul_smul_comm, mul_neg (offToral D s i j) (toral D s i * root D (opposite s) i), ← mul_assoc, ht.eq, mul_assoc, hz,
    mul_smul_comm, smul_mul_assoc, neg_mul (toral D s i * root D (opposite s) i) (offToral D s i j),
    mul_assoc, smul_comm (weight p _), smul_neg (weight p _) (toral D s i * _ )]

end CatLib.QuantumGroup.Lusztig.Edge
