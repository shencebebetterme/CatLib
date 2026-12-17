/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:26:51 +08:00
-/
module

public import CatLib.GroupTheory.UnitarySingerCenter
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # Scalar description of the special unitary center

Commuting with determinant-one permutation matrices makes the diagonal
constant. Combined with the diagonal unitary test, this identifies the
center over the quadratic finite field, including characteristic two.
-/

public section
namespace CatLib.Unitary

open Matrix

variable {F : Type*} [Field F] [StarRing F] {n : ℕ}

/-- Three-cycles identify any two diagonal entries of a central element. -/
theorem central_diagonal_eq (hn : 3 ≤ n) {x : specialUnitaryGroup (Fin n) F}
    (central : x ∈ Subgroup.center (specialUnitaryGroup (Fin n) F))
    (i j : Fin n) : x.val i i = x.val j j := by
  by_cases ne : i = j
  · rw [ne]
  have lt : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    simp [ne]
    omega
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  let σ := Equiv.swap i j * Equiv.swap j l
  have ij : σ i = j := by
    rw [show σ = Equiv.swap i j * Equiv.swap j l from rfl, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne ne (Ne.symm hl.1), Equiv.swap_apply_left]
  have mem : σ.permMatrix F ∈ specialUnitaryGroup (Fin n) F := by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff', star_eq_conjTranspose,
      conjTranspose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one,
      det_permutation]
    simp [σ, Equiv.Perm.sign_swap ne, Equiv.Perm.sign_swap (Ne.symm hl.2)]
  have eq : (σ.permMatrix F * x.val) i j = (x.val * σ.permMatrix F) i j :=
    congrArg (fun a : specialUnitaryGroup (Fin n) F => a.val i j)
      (Subgroup.mem_center_iff.mp central ⟨σ.permMatrix F, mem⟩)
  have ji : σ.symm j = i := by rw [← ij, Equiv.symm_apply_apply]
  unfold Equiv.Perm.permMatrix at eq
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
    submatrix_apply, submatrix_apply, ij, ji] at eq
  exact eq.symm

variable [Finite F] {Q : ℕ} (hq : 2 ≤ Q) (card : Nat.card F = Q ^ 2)
    (star_pow : ∀ x : F, star x = x ^ Q) (hn : 3 ≤ n)

include hq card star_pow hn

/-- A central element is a scalar whose order divides the rank and the
order of the norm-one group. -/
theorem central_scalar {x : specialUnitaryGroup (Fin n) F}
    (central : x ∈ Subgroup.center (specialUnitaryGroup (Fin n) F)) :
    ∃ a : F, x.val = diagonal (fun _ => a) ∧ a ^ n = 1 ∧ a ^ (Q + 1) = 1 := by
  let i : Fin n := ⟨0, by omega⟩
  let a := x.val i i
  have diag : x.val = diagonal (fun _ => a) := by
    ext r s
    by_cases eq : r = s
    · subst s
      rw [diagonal_apply_eq]
      exact central_diagonal_eq hn central r i
    rw [central_off_diagonal hq card star_pow hn central r s eq, diagonal_apply_ne _ eq]
  obtain ⟨unit, det⟩ := mem_specialUnitaryGroup_iff.mp x.property
  refine ⟨a, diag, ?_, ?_⟩
  · simpa [diag, det_diagonal] using det
  · rw [diag, mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, diagonal_eq_one] at unit
    rw [pow_succ, ← star_pow]
    exact congrFun unit i

/-- In coprime rank the projective quotient has trivial kernel. -/
theorem center_eq_bot_of_coprime (cop : n.Coprime (Q + 1)) :
    Subgroup.center (specialUnitaryGroup (Fin n) F) = ⊥ := by
  apply bot_unique
  intro x central
  obtain ⟨a, diag, an, aq⟩ := central_scalar hq card star_pow hn central
  have one : a = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop
    (orderOf_dvd_of_pow_eq_one an) (orderOf_dvd_of_pow_eq_one aq))
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  change x.val = 1
  rw [diag, one, diagonal_eq_one]
  rfl

end CatLib.Unitary
