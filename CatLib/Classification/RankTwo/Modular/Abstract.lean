/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:03:01 +08:00
-/
module

public import CatLib.Modular.DatumOfBasis
public import CatLib.Models.RankTwo.Tables
public import CatLib.FusionRing.Table.BasedRing

/-! # Abstract modular data on all rank-two based rings

For each multiplication law X² = 1 + nX, solve a quadratic for the
dimension d, then another for the diagonal entry z. Both choices of
roots are allowed. This realizes the whole family as modular data
before imposing any categorical obstruction.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankTwo
open Matrix
set_option backward.isDefEq.respectTransparency false
variable {K : Type*} [Field K] [CharZero K]
  (n : ℕ) (d z : K) (hd : d ^ 2 = 1 + n * d) (hz : z ^ 2 + n * d * z + 1 = 0)

local notation "M" => !![(1 : K), d; d, -1]

namespace Abstract

include hd in
theorem global_ne : 1 + d ^ 2 ≠ 0 := by
  intro h
  have hm : (n : K) * d + 2 = 0 := by linear_combination h - hd
  have hbad : (n : K) ^ 2 + 4 = 0 := by
    linear_combination (n:K)^2 * h - (n * d - 2) * hm
  have eq : n ^ 2 + 4 = 0 := by exact_mod_cast hbad
  omega

include hz in
theorem diag_ne : z ≠ 0 := by
  intro h
  simp [h] at hz

include hd in
theorem diagonalizes (i j k : Fin 2) :
    (∑ a, (((table_laws n).basedRingData.coeff i j a : ℤ) : K) * M a k) * M 0 k =
      M i k * M j k := by
  simp only [FusionTable.Laws.basedRingData_coeff, Int.cast_natCast]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [Fin.sum_univ_two, table] <;> first | linear_combination -hd | linear_combination hd

omit [CharZero K] in
theorem square :
    M ^ 2 = (1 + d ^ 2) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext i j
  rw [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;> norm_num <;> ring

include hd hz in
theorem cubic :
    ∃ t : Kˣ, (M * diagonal ![(1 : K), z]) ^ 3 = (t : K) • M ^ 2 := by
  let A := diagonal ![(1 : K), z]
  have eq : z ^ 2 + (d ^ 2 - 1) * z + 1 = 0 := by linear_combination z * hd + hz
  have nz : z ≠ 1 := by
    intro h
    rw [h] at eq
    exact global_ne n d hd (by linear_combination eq)
  have ht : 1 + d ^ 2 * z ≠ 0 := by
    rw [show 1 + d ^ 2 * z = z * (1-z) by linear_combination eq]
    exact mul_ne_zero (diag_ne n d z hz) (sub_ne_zero.mpr (Ne.symm nz))
  have h : A * (M * A * M) * A = (1 + d ^ 2 * z) • M := by
    ext i j
    rw [mul_diagonal, diagonal_mul, Matrix.mul_apply]
    simp only [A, mul_diagonal, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.smul_apply]
    · ring
    · linear_combination -d * eq
    · linear_combination -d * eq
    · linear_combination (z + 1) * eq
  refine ⟨Units.mk0 _ ht, ?_⟩
  change (M * A) ^ 3 = (1 + d ^ 2 * z) • M ^ 2
  rw [pow_two M, ← mul_smul_comm, ← h]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

end Abstract

open Abstract

/-- An abstract datum with prescribed nonnegative multiplication
coefficient n and prescribed compatible dimension and diagonal. -/
def abstractDatum : ModularDatum K (Fin 2) := by
  let u := Units.mk0 z (diag_ne n d z hz)
  refine ModularDatum.ofBasis (table_laws n).basedRingData 0 M (table_laws n).basis_unit
    ?_ (diagonalizes n d hd) ?_ ![1, u] ?_ rfl (fun _ => rfl) rfl ?_ ?_
  · intro i
    have hn : d ≠ 0 := by intro h; simp [h] at hd
    fin_cases i <;> simp [hn]
  · rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two]
    change 1 * (-1) - d * d ≠ 0
    intro h
    exact global_ne n d hd (by linear_combination -h)
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · have e : (fun i => (![1,u] i : Kˣ).val) = ![(1:K),z] := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact cubic n d z hd hz
  · rw [square, Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

theorem abstractDatum_coeff (i j k : Fin 2) :
    (abstractDatum n d z hd hz).based.coeff i j k = (table n i j k : ℤ) := by
  unfold abstractDatum
  rw [ModularDatum.ofBasis_coeff, FusionTable.Laws.basedRingData_coeff]

theorem abstractDatum_S : (abstractDatum n d z hd hz).S = M := rfl

theorem abstractDatum_T :
    (fun i => ((abstractDatum n d z hd hz).T i : K)) = ![(1:K), z] := by
  funext i
  fin_cases i <;> rfl

/-- The dimension and diagonal equations always have solutions over
an algebraically closed field of characteristic zero. -/
theorem exists_parameters (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] (m : ℕ) :
    ∃ a b : K, a ^ 2 = 1 + m * a ∧ b ^ 2 + m * a * b + 1 = 0 := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq ((m:K) ^ 2 + 4) (by decide : 0 < 2)
  let a := ((m:K) + x) / 2
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (((m:K) * a) ^ 2 - 4) (by decide : 0 < 2)
  refine ⟨a, (y - m * a) / 2, ?_, ?_⟩
  · dsimp [a]
    linear_combination hx / 4
  · linear_combination hy / 4

end CatLib.RankTwo
