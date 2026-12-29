/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:47:11 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.WeylMatrix

/-! # Ordinary generator relations on the divided-power basis

On a weight vector the commutator of the raising and lowering
operators is the difference of two adjacent products of quantum
integers. At each end of the string the absent term has a zero factor.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Weyl
open Matrix QuantumGroup QuantumSL2Generator
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] (q : kˣ)
local notation "Q" => quantumInteger k q

private theorem adjacent (a b : ℤ) :
    Q a * Q (b+1) - Q b * Q (a+1) = Q (a-b) := by
  by_cases h : (q : k) = (q : k)⁻¹
  · simp [quantumInteger, sub_eq_zero.mpr h]
  rw [quantumInteger_add, quantumInteger_add, integer_one q h, sub_eq_add_neg a b,
    quantumInteger_add, quantumInteger_neg, neg_neg]
  ring

variable (n : ℕ)

private theorem raise_lower (i : Fin (n+1)) :
    (act q n E * act q n F) i i = Q (n - (i.val : ℤ)) * Q (i.val + 1) := by
  rw [Matrix.mul_apply]
  by_cases h : i.val < n
  · let j : Fin (n+1) := ⟨i.val + 1, by omega⟩
    have hj : i.val + 1 = j.val := rfl
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [E_apply, F_apply, j]
    · intro t _ ht
      rw [E_apply, ite_eq_right (by omega : i.val + 1 ≠ t.val), zero_mul]
  · rw [show (n : ℤ) - i.val = 0 by omega, integer_zero, zero_mul]
    exact Finset.sum_eq_zero fun t _ => by
      rw [E_apply, ite_eq_right (by omega : i.val + 1 ≠ t.val), zero_mul]

private theorem lower_raise (i : Fin (n+1)) :
    (act q n F * act q n E) i i = Q i.val * Q ((n : ℤ) - i.val + 1) := by
  rw [Matrix.mul_apply]
  by_cases h : 0 < i.val
  · let j : Fin (n+1) := ⟨i.val - 1, by omega⟩
    have hj : j.val + 1 = i.val := Nat.sub_add_cancel h
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp only [F_apply, E_apply, ite_eq_left hj,
        show (n : ℤ) - j.val = n - (i.val : ℤ) + 1 by omega]
    · intro t _ ht
      rw [F_apply, ite_eq_right (by omega : t.val + 1 ≠ i.val), zero_mul]
  · rw [show (i.val : ℤ) = 0 by omega, integer_zero, zero_mul]
    exact Finset.sum_eq_zero fun t _ => by
      rw [F_apply, ite_eq_right (by omega : t.val + 1 ≠ i.val), zero_mul]

theorem commutator :
    act q n E * act q n F - act q n F * act q n E =
      ((q : k) - (q : k)⁻¹)⁻¹ • (act q n K - act q n Kinv) := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  by_cases e : i = j
  · subst j
    rw [raise_lower, lower_raise, adjacent,
      show (n : ℤ) - i.val - i.val = wt n i by unfold wt; omega]
    simp [act, quantumInteger, weight_eq, div_eq_mul_inv, mul_comm]
  · have hz (a b : QuantumSL2Generator) (h : a = E ∧ b = F ∨ a = F ∧ b = E) :
        (act q n a * act q n b) i j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro t _
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [E_apply, F_apply] <;>
        split_ifs <;> first | omega | simp
    rw [hz E F (by simp), hz F E (by simp)]
    simp [act, e]

/-- The ordinary Weyl action satisfies all Drinfeld–Jimbo relations,
including in positive characteristic. -/
theorem relations : QuantumSL2.Relations q (act q n) := by
  have h : act q n K * act q n Kinv = 1 := by
    ext i j
    by_cases e : i = j <;> simp [act, ← weight_add, Matrix.one_apply, e]
  refine ⟨h, mul_eq_one_comm.mp h, ?_, ?_, commutator q n⟩
  · rw [conjugate_E, Matrix.smul_mul, Matrix.mul_assoc, h, Matrix.mul_one]
    norm_num [weight_eq]
  · rw [Matrix.mul_assoc, conjugate_F, Matrix.mul_smul, ← Matrix.mul_assoc, h, Matrix.one_mul]
    norm_num [weight_eq, zpow_neg, inv_pow]

end CatLib.QuantumSL2.Weyl
