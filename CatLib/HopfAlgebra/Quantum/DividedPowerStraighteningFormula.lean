/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:45:11 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerStraightening

/-! # Divided-power straightening over the rational function field

The coefficients are toral binomials. The induction moves one ordinary
raising operator through an ordered term. The two contributions to each
new order combine by the Cartan factor addition formula.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Finset
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type*} [Field k] (D : Datum k ι)

theorem cartanFactor_commute (i : ι) (a b : ℤ) :
    Commute (cartanFactor D i a) (cartanFactor D i b) := by
  have h : Commute (K D i) (Kinv D i) := by rw [Commute, SemiconjBy, K_mul_Kinv, Kinv_mul_K]
  unfold cartanFactor
  apply Commute.smul_left
  apply Commute.smul_right
  exact Commute.sub_left
    ((Commute.sub_right ((Commute.refl _).smul_right _) (h.smul_right _)).smul_left _)
    ((Commute.sub_right (h.symm.smul_right _) ((Commute.refl _).smul_right _)).smul_left _)

local notation "G" => generic D
local notation "V" => U (generic D)

/-- The standard generic toral binomial `[Kᵢ ; c choose t]`. -/
def genericBinomial (i : ι) (c : ℤ) : ℕ → V
  | 0 => 1
  | t+1 => (quantumInteger Frac ((generic D).param i) (t+1 : ℕ))⁻¹ •
      (cartanFactor (generic D) i (c-t) * genericBinomial i c t)

@[simp] theorem genericBinomial_zero (i : ι) (c : ℤ) : genericBinomial D i c 0 = 1 := rfl

variable (i : ι)
local notation "Q" => quantumInteger Frac (Datum.param (generic D) i)

theorem genericBinomial_last (c : ℤ) (t : ℕ) :
    Q (t+1 : ℕ) • genericBinomial D i c (t+1) =
      cartanFactor G i (c-t) * genericBinomial D i c t := by
  rw [genericBinomial, smul_inv_smul₀]
  exact integer_ne_zero (D.pos i) (Nat.succ_pos _)

theorem genericBinomial_first (c : ℤ) (t : ℕ) :
    Q (t+1 : ℕ) • genericBinomial D i c (t+1) =
      cartanFactor G i c * genericBinomial D i (c-1) t := by
  rw [genericBinomial_last]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [genericBinomial, genericBinomial, mul_smul_comm, mul_smul_comm, ih,
      ← mul_assoc, (cartanFactor_commute G i _ c).eq, mul_assoc,
      show c - ((t+1 : ℕ) : ℤ) = c - 1 - t by omega]

theorem E_mul_genericBinomial (c : ℤ) (t : ℕ) :
    E G i * genericBinomial D i c t = genericBinomial D i (c-2) t * E G i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [genericBinomial, genericBinomial, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
      E_mul_cartanFactor, mul_assoc, ih, mul_assoc, show c-t-2 = c-2-t by omega]

theorem genericBinomial_add (c : ℤ) (m : ℤ) (t : ℕ) :
    Q (m + (t+1 : ℕ)) • genericBinomial D i c (t+1) =
      Q m • genericBinomial D i (c-1) (t+1) +
      cartanFactor G i (c+m) * genericBinomial D i (c-1) t := by
  have h : Q (t+1 : ℕ) ≠ 0 := integer_ne_zero (D.pos i) (Nat.succ_pos _)
  apply smul_right_injective _ h
  dsimp only
  rw [smul_comm, genericBinomial_first, smul_add, smul_comm _ (Q m), genericBinomial_last,
    ← smul_mul_assoc, cartanFactor_add, add_mul, smul_mul_assoc, smul_mul_assoc,
    show c - ((t+1 : ℕ) : ℤ) = c - 1 - t by omega]

theorem E_mul_divided_pos (n : ℕ) :
    E G i * divided D .pos i n = Q (n+1 : ℕ) • divided D .pos i (n+1) := by
  have h : Q (n+1 : ℕ) ≠ 0 := integer_ne_zero (D.pos i) (Nat.succ_pos _)
  rw [divided, divided, root, mul_smul_comm, ← pow_succ', smul_smul,
    quantumFactorial_succ, mul_inv, mul_comm (_⁻¹), ← mul_assoc, mul_inv_cancel₀ h, one_mul]

private def term (a b j : ℕ) (c : ℤ) : V :=
  if j ≤ b then
    divided D .neg i (b-j) * genericBinomial D i c j * divided D .pos i (a-j)
  else 0

private def pass (a b j : ℕ) : V :=
  Q (a+1-j : ℕ) • term D i (a+1) b j (2*j-a-b-2)

private def lower (a b j : ℕ) : V :=
  if j < b then
    divided D .neg i (b-(j+1)) * cartanFactor G i (j+1-b) *
      genericBinomial D i (2*j-a-b) j * divided D .pos i (a-j)
  else 0

private theorem E_mul_term (a b j : ℕ) (hj : j ≤ a) :
    E G i * term D i a b j (2*j-a-b) = pass D i a b j + lower D i a b j := by
  unfold pass lower term
  rw [Nat.succ_sub hj]
  rcases lt_trichotomy j b with h | rfl | h
  · rw [ite_eq_left h.le, ite_eq_left h.le, ite_eq_left h,
      show b-j = b-(j+1)+1 by omega, ← mul_assoc, ← mul_assoc, E_mul_divided_neg, add_mul,
      add_mul, mul_assoc _ (E G i), E_mul_genericBinomial, ← mul_assoc,
      mul_assoc _ (E G i), E_mul_divided_pos, mul_smul_comm,
      show -((b-(j+1) : ℕ) : ℤ) = j+1-b by omega]
  · simp only [le_refl, ↓reduceIte, lt_self_iff_false, Nat.sub_self, divided_zero, one_mul,
      add_zero]
    rw [← mul_assoc, E_mul_genericBinomial, mul_assoc, E_mul_divided_pos, mul_smul_comm]
  · simp [h.not_ge, h.not_gt]

private theorem pass_add_lower (a b j : ℕ) (hj : j ≤ a) :
    pass D i a b (j+1) + lower D i a b j =
      Q (a+1 : ℕ) • term D i (a+1) b (j+1) (2*((j+1 : ℕ) : ℤ)-(a+1 : ℕ)-b) := by
  unfold pass lower term
  by_cases h : j < b
  · have e := genericBinomial_add D i (2*j-a-b+1) (a-j : ℕ) j
    rw [add_sub_cancel_right, show (2*(j : ℤ)-a-b+1) + (a-j : ℕ) = j+1-b by omega,
      show ((a-j : ℕ) : ℤ) + (j+1 : ℕ) = (a+1 : ℕ) by omega] at e
    rw [ite_eq_left h, ite_eq_left (show j+1 ≤ b from h), ite_eq_left (show j+1 ≤ b from h),
      Nat.succ_sub_succ_eq_sub, show 2*((j+1 : ℕ) : ℤ)-a-b-2 = 2*j-a-b by omega,
      show 2*((j+1 : ℕ) : ℤ)-(a+1 : ℕ)-b = 2*j-a-b+1 by omega,
      ← smul_mul_assoc (Q (a+1 : ℕ)), ← mul_smul_comm (Q (a+1 : ℕ)), e, mul_add, add_mul,
      mul_smul_comm, smul_mul_assoc, ← mul_assoc _ (cartanFactor _ _ _)]
  · simp [h, show ¬j+1 ≤ b from h]

private theorem straightening_aux (a b : ℕ) :
    divided D .pos i a * divided D .neg i b =
      ∑ j ∈ range (a+1), term D i a b j (2*j-a-b) := by
  induction a with
  | zero => simp [term]
  | succ a ih =>
    have ha : Q (a+1 : ℕ) ≠ 0 := integer_ne_zero (D.pos i) (Nat.succ_pos _)
    apply smul_right_injective _ ha
    dsimp only
    rw [← smul_mul_assoc, ← E_mul_divided_pos, mul_assoc, ih, Finset.mul_sum,
      sum_congr rfl (fun j hj => E_mul_term D i a b j (Nat.le_of_lt_succ (mem_range.mp hj))),
      sum_add_distrib]
    have hp : pass D i a b (a+1) = 0 := by simp [pass, quantumInteger]
    have head : pass D i a b 0 =
        Q (a+1 : ℕ) • term D i (a+1) b 0 (2*(0 : ℤ)-(a+1 : ℕ)-b) := by
      simp [term, pass]
    have shift : ∑ j ∈ range (a+1), pass D i a b j =
        (∑ j ∈ range (a+1), pass D i a b (j+1)) + pass D i a b 0 := by
      rw [← sum_range_succ' (pass D i a b), sum_range_succ _ (a+1), hp, add_zero]
    rw [shift, add_right_comm, ← sum_add_distrib, head, sum_range_succ' _ (a+1), smul_add,
      Finset.smul_sum, Nat.cast_zero]
    congr 1
    exact sum_congr rfl fun j hj => pass_add_lower D i a b j
      (Nat.le_of_lt_succ (mem_range.mp hj))

/-- Rank-one straightening in the generic quantum group. -/
theorem divided_straightening (a b : ℕ) :
    divided D .pos i a * divided D .neg i b =
      ∑ j ∈ range (min a b + 1), divided D .neg i (b-j) *
        genericBinomial D i (2*j-a-b) j * divided D .pos i (a-j) := by
  rw [straightening_aux]
  have h : range (min a b + 1) ⊆ range (a+1) := range_mono (by omega)
  rw [← sum_subset h (by
    intro j hj hne
    rw [mem_range] at hj hne
    exact ite_eq_right (by omega))]
  exact sum_congr rfl fun j hj => ite_eq_left (by rw [mem_range] at hj; omega)

end CatLib.QuantumGroup.Lusztig
