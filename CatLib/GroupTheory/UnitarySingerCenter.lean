/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:20:27 +08:00
-/
module

public import CatLib.GroupTheory.UnitaryBasisField
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.GroupTheory.Subgroup.Center

/-! # Coprime torsion in the center of the special unitary group

In dimension at least three the diagonal unitary matrices of determinant
one separate every pair of coordinates. A central element is diagonal,
so all its prime divisors divide the order of the field's unit group.
-/

public section
namespace CatLib.Unitary
open Matrix

variable {F : Type*} [Field F] [Finite F]

/-- In the field itself, an element with a power equal to one has order dividing |F|−1. -/
theorem scalar_eq_one_of_coprime {a : F} {m : ℕ} (hm : 0 < m)
    (cop : m.Coprime (Nat.card F - 1)) (h : a^m = 1) : a = 1 := by
  let := Fintype.ofFinite F
  have ne : a ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at h
    exact zero_ne_one h
  rw [Nat.card_eq_fintype_card] at cop
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop
    (orderOf_dvd_of_pow_eq_one h) (orderOf_dvd_of_pow_eq_one
      (FiniteField.pow_card_sub_one_eq_one a ne)))

variable [StarRing F] {Q n : ℕ} (hq : 2 ≤ Q) (card : Nat.card F = Q^2)
  (star_pow : ∀ x : F, star x = x^Q) (hn : 3 ≤ n)

include hq card star_pow hn

/-- Diagonal test for centrality, valid also in characteristic two. -/
theorem central_off_diagonal {x : specialUnitaryGroup (Fin n) F}
    (central : x ∈ Subgroup.center (specialUnitaryGroup (Fin n) F))
    (i j : Fin n) (ne : i ≠ j) : x.val i j = 0 := by
  obtain ⟨t, nt, norm⟩ := exists_nontrivial_norm_one hq card star_pow
  have lt : ({i,j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    simp [ne]
    omega
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  let u (k : Fin n) := (if k = i then t else 1) * (if k = l then star t else 1)
  have oth : t * star t = 1 := (mul_comm _ _).trans norm
  have mem : diagonal u ∈ specialUnitaryGroup (Fin n) F := by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff', star_eq_conjTranspose,
      diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_eq_one, det_diagonal]
    constructor
    · funext k
      by_cases a : k = i
      · subst k
        simp [u, Ne.symm hl.1, norm]
      by_cases b : k = l
      · subst k
        simp [u, hl.1, oth]
      simp [u, a, b]
    · simp only [u, Finset.prod_mul_distrib]
      simp [oth]
  have he : (diagonal u * x.val) i j = (x.val * diagonal u) i j :=
    congrArg (fun a : specialUnitaryGroup (Fin n) F => a.val i j)
      (Subgroup.mem_center_iff.mp central ⟨diagonal u, mem⟩)
  rw [diagonal_mul, mul_diagonal] at he
  have ui : u i = t := by simp [u, Ne.symm hl.1]
  have uj : u j = 1 := by simp [u, ne.symm, Ne.symm hl.2]
  rw [ui, uj, mul_one] at he
  by_contra h
  exact nt (mul_right_cancel₀ h (he.trans (one_mul _).symm))

/-- Central elements whose order is prime to |F|−1 vanish in SU. -/
theorem central_eq_one_of_coprime {x : specialUnitaryGroup (Fin n) F}
    (central : x ∈ Subgroup.center (specialUnitaryGroup (Fin n) F))
    {m : ℕ} (hm : 0 < m) (cop : m.Coprime (Nat.card F - 1)) (hx : x^m = 1) :
    x = 1 := by
  have diag : x.val = diagonal (fun i => x.val i i) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    rw [central_off_diagonal hq card star_pow hn central i j h, diagonal_apply_ne _ h]
  have pow : x.val^m = 1 := congrArg (specialUnitaryGroup (Fin n) F).subtype hx
  rw [diag, diagonal_pow, diagonal_eq_one] at pow
  apply Subtype.ext
  change x.val = 1
  rw [diag, diagonal_eq_one]
  funext i
  exact scalar_eq_one_of_coprime hm cop (congrFun pow i)

end CatLib.Unitary
