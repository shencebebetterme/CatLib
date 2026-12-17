/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:59:09 +08:00
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Cancellation in a quantum alternating sum

Exchanging two adjacent values in a permutation changes its inversion
count by one. Thus a local two-letter relation suffices to show that
the quantum alternating sum vanishes.
-/

@[expose] public section
namespace CatLib.QuantumGroup.Wedge
open Equiv Finset
variable {n : ℕ}

def inversions (σ : Perm (Fin n)) : ℕ :=
  ∑ p, ∑ r, if p < r ∧ σ r < σ p then 1 else 0

@[simp] theorem inversions_one : inversions (1 : Perm (Fin n)) = 0 := by
  apply sum_eq_zero
  intro p _
  apply sum_eq_zero
  intro r _
  exact ite_eq_right (fun h => (not_lt_of_ge h.1.le) h.2)

theorem inversions_swap {a b : Fin n} (hab : a.val + 1 = b.val) (σ : Perm (Fin n))
    (h : σ.symm a < σ.symm b) : inversions (σ.trans (swap a b)) = inversions σ + 1 := by
  have point (p r : Fin n) :
      (if p < r ∧ (σ.trans (swap a b)) r < (σ.trans (swap a b)) p then 1 else 0) =
        (if p < r ∧ σ r < σ p then 1 else 0) +
          (if p = σ.symm a then if r = σ.symm b then 1 else 0 else 0) := by
    have ha : σ p = a ↔ p = σ.symm a := σ.eq_symm_apply.symm
    have hb : σ r = b ↔ r = σ.symm b := σ.eq_symm_apply.symm
    have hp : σ p = b ↔ p = σ.symm b := σ.eq_symm_apply.symm
    have hr : σ r = a ↔ r = σ.symm a := σ.eq_symm_apply.symm
    simp only [Equiv.trans_apply, swap_apply_def]
    split_ifs <;> omega
  simp only [inversions, point, sum_add_distrib]
  simp

variable {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]

/-- Pair terms by the adjacent transposition on values. -/
theorem alternating_zero (q : k) (f : Perm (Fin n) → V) {a b : Fin n}
    (hab : a.val + 1 = b.val)
    (h : ∀ σ : Perm (Fin n), σ.symm a < σ.symm b →
      f σ + q • f (σ.trans (swap a b)) = 0) :
    ∑ σ, q ^ inversions σ • f σ = 0 := by
  let g := fun σ : Perm (Fin n) => σ.trans (swap a b)
  have inv (σ) : g (g σ) = σ := by ext; simp [g]
  have step (σ : Perm (Fin n)) (hs : σ.symm a < σ.symm b) :
      q ^ inversions σ • f σ + q ^ inversions (g σ) • f (g σ) = 0 := by
    rw [show inversions (g σ) = _ from inversions_swap hab σ hs, pow_succ, mul_smul,
      ← smul_add, show f σ + q • f (g σ) = 0 from h σ hs, smul_zero]
  refine sum_ninvolution g ?_ ?_ (fun _ => mem_univ _) inv
  · intro σ
    rcases lt_or_gt_of_ne (σ.symm.injective.ne (show a ≠ b by omega)) with hs | hs
    · exact step σ hs
    · rw [add_comm]
      simpa only [inv] using step (g σ) (by simpa [g] using hs)
  · intro σ _ he
    have e := DFunLike.congr_fun he (σ.symm a)
    simp [g] at e
    omega

end CatLib.QuantumGroup.Wedge
