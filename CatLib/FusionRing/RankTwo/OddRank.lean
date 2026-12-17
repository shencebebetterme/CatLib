/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionRing.RankTwo.QuadraticAlgebra
public import CatLib.FusionRing.RankTwo.RationalDimension
public import CatLib.Models.RankTwo.Tables
public import CatLib.FusionRing.Table.BasedRing
public import CatLib.FusionRing.Table.Subrings
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! # Rank-two subrings of odd-rank fusion rings

If A is left multiplication by a generator with A² = 1 + nA, the matrix
2A − nI squares to (n² + 4)I. In odd rank, taking determinants produces a
rational square root of n² + 4. Consequently the coefficient n vanishes.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankTwo

open CatLib

/-- In odd dimension a matrix over the integers can satisfy A² = 1 + nA only at n = 0. -/
theorem coefficient_eq_zero_of_odd_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hr : Odd (Fintype.card ι)) (n : ℕ) (A : Matrix ι ι ℤ)
    (h : A * A = 1 + (n : ℤ) • A) : n = 0 := by
  let B := (2 : ℤ) • A - (n : ℤ) • (1 : Matrix ι ι ℤ)
  have hB : B * B = ((n : ℤ) ^ 2 + 4) • (1 : Matrix ι ι ℤ) := by
    dsimp [B]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h,
      smul_add, smul_sub, smul_smul]
    module
  obtain ⟨j, hj⟩ := hr
  have he := congrArg Matrix.det hB
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, hj] at he
  let D : ℚ := (n : ℚ) ^ 2 + 4
  have hD : D ≠ 0 := by dsimp [D]; positivity
  have hs : (B.det : ℚ) ^ 2 = D ^ (2 * j + 1) := by
    dsimp [D]
    exact_mod_cast (show B.det ^ 2 = ((n : ℤ) ^ 2 + 4) ^ (2 * j + 1) by simpa [sq] using he)
  let s : ℚ := B.det / D ^ j
  have hsq : s ^ 2 = D := by
    dsimp [s]
    rw [div_pow, hs, pow_succ, Nat.mul_comm 2 j, pow_mul]
    field_simp
  apply coefficient_eq_zero_of_rational_dimension n (((n : ℚ) + s) / 2)
  dsimp [D] at hsq
  nlinarith

/-- Even an arbitrary unital ring homomorphism into a finite free ring of odd rank
forces the source rank-two rule to be pointed. -/
theorem coefficient_eq_zero_of_odd_ringHom {ι R : Type*} [Fintype ι] [Ring R]
    (b : Module.Basis ι ℤ R) (hr : Odd (Fintype.card ι)) (n : ℕ) (f : K n →+* R) :
    n = 0 := by
  classical
  let F := (Algebra.leftMulMatrix b).toRingHom.comp f
  apply coefficient_eq_zero_of_odd_matrix hr n (F QuadraticAlgebra.omega)
  simpa only [map_mul, map_add, map_zsmul, map_one, one_smul] using
    congrArg F (@QuadraticAlgebra.omega_mul_omega_eq_add ℤ 1 (n : ℤ) _)

/-- A rank-two based subring of an odd-rank fusion table has the pointed rule X² = 1. -/
theorem contains_coefficient_eq_zero {r : ℕ} [NeZero r] {t : FusionTable r} {d}
    (h : t.Laws 0 d) (hr : Odd r) (n : ℕ) (hs : t.Contains (table n)) : n = 0 := by
  classical
  obtain ⟨f, hf, hinj, hcoeff, hout⟩ := hs
  have hx : f 1 ≠ 0 := hf ▸ (show Function.Injective f from hinj).ne (by decide : (1 : Fin 2) ≠ 0)
  have ht (a : Fin r) :
      t (f 1) (f 1) a = (if 0 = a then 1 else 0) + (if f 1 = a then n else 0) := by
    by_cases h0 : a = 0
    · rw [h0, ← hf, hcoeff]
      simp [table, hf, hx]
    by_cases h1 : a = f 1
    · rw [h1, hcoeff]
      simp [table, Ne.symm hx]
    · have hnone (i : Fin 2) : f i ≠ a := by
        fin_cases i
        · change f 0 ≠ a
          rw [hf]
          exact Ne.symm h0
        · exact Ne.symm h1
      simp [hout _ _ _ hnone, Ne.symm h0, Ne.symm h1]
  apply coefficient_eq_zero_of_odd_matrix (by simpa using hr : Odd (Fintype.card (Fin r))) n
    (t.regular (f 1))
  rw [h.regular_mul]
  simp [ht, add_smul, Finset.sum_add_distrib, ite_smul, h.regular_unit]

/-- Classification of all rank-two based subrings in odd rank, with arbitrary
rank-two structure constants in the numbering that places the unit first. -/
theorem odd_rank_subring_classification {r : ℕ} [NeZero r] {t : FusionTable r}
    {s : FusionTable 2} {d d'} (ht : t.Laws 0 d) (hs : s.Laws 0 d') (hr : Odd r)
    (h : t.Contains s) : s = table 0 := by
  have hnorm := table_normal_form hs
  have hn := contains_coefficient_eq_zero ht hr (s 1 1 1) (hnorm ▸ h)
  exact hnorm.trans (congrArg table hn)

end CatLib.RankTwo
