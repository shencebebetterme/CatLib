/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 11:26:43 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.RibbonColumn
public import CatLib.FusionCategory.Finiteness.JoinRank
public import CatLib.LinearAlgebra.SparseRows
public import CatLib.Modular.VerlindeOver

/-! # The rank of a Müger centralizer

For a fusion subcategory B of a modular category, multiplication by the
categorical regular element of B has rank equal to the rank of B'. Each row
meets at most FPdim(B) columns and every column is nonzero, by the vacuum row.
This proves the centralizer bound of quantum-topology R226 (4934c65)
over any algebraically closed field of characteristic zero, with no assumption
that categorical and Frobenius–Perron dimensions agree.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses

open CategoryTheory MonoidalCategory Matrix FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
  (B : ClosedSimpleClasses k C) (r : RibbonStructure C)

local notation "I" => SimpleClass C
local notation "d" => ribbonSimpleDimensionOver k r
local notation "S" => r.sMatrix k
local notation "M" => realFusionMatrix (C := C) k

/-- Left multiplication by the categorical regular element of B. -/
def ribbonRegularMatrix : Matrix I I k :=
  ∑ i ∈ Finset.univ.filter B.mem, d i • (Nat.castRingHom k).mapMatrix (fusionMatrix k i.rep)

local notation "P" => B.ribbonRegularMatrix r

/-- The Hopf-link transform identifies the categorical regular matrix with
a scalar multiple of the projection onto the centralizer. -/
theorem sMatrix_mul_ribbonRegularMatrix :
    S * P = diagonal (fun i => if B.centralizer.mem i then B.categoricalDim else 0) * S := by
  ext a b
  simp only [ribbonRegularMatrix, Matrix.mul_sum, Matrix.mul_smul,
    sMatrix_mul_fusionMatrix_over, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_mul, ← mul_assoc, ← mul_div_assoc, ← Finset.sum_mul, ← Finset.sum_div]
  have sum := ribbon_subcategory_sum r B a
  rw [← ribbon_subcategory_dimension r B, ← Finset.sum_filter] at sum
  rw [sum]
  split <;> simp [ribbonSimpleDimensionOver_ne_zero]

variable [CharZero k]

theorem rank_ribbonRegularMatrix (hm : r.IsModular k) :
    (P).rank = Fintype.card B.centralizer.Label := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sMatrix_over k r hm)
  rw [← Matrix.rank_mul_eq_right_of_isUnit_det S P h, B.sMatrix_mul_ribbonRegularMatrix,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ h, Matrix.rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
    simp [B.categoricalDim_ne_zero])

/-- Even if some of the categorical dimensions cancel, no column vanishes. -/
theorem ribbonRegularMatrix_column_ne_zero (j : I) : ∃ i : I, P i j ≠ 0 := by
  by_contra! hz
  let u := fusionUnitClass (C := C) k
  have h := congrArg (fun A : Matrix I I k => A u j) (B.sMatrix_mul_ribbonRegularMatrix r)
  rw [Matrix.diagonal_mul, ite_eq_left B.centralizer.unit, sMatrix_vacuum_over] at h
  exact (mul_ne_zero B.categoricalDim_ne_zero (ribbonSimpleDimensionOver_ne_zero k r j))
    (h.symm.trans (by simp [Matrix.mul_apply,hz]))

/-- The ambient rank is controlled by the rank of the centralizer and the FP
dimension of the subcategory. -/
theorem rank_le_centralizer_mul_fpDim (hm : r.IsModular k) :
    (Fintype.card I : ℝ) ≤ Fintype.card B.centralizer.Label * B.fpDim := by
  let w (i j : I) := ∑ a ∈ Finset.univ.filter B.mem, M a i j ^ 2
  rw [← B.rank_ribbonRegularMatrix r hm]
  refine card_le_rank_mul_of_sparse_rows P w (B.ribbonRegularMatrix_column_ne_zero r)
    (fun i j => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ ?_
  · intro i j hij
    have hit : ∃ a ∈ Finset.univ.filter B.mem, fusionMultiplicity k a.rep j.rep i.rep ≠ 0 := by
      by_contra! hz
      apply hij
      rw [ribbonRegularMatrix, Matrix.sum_apply]
      apply Finset.sum_eq_zero
      intro a ha
      change d a * (fusionMultiplicity k a.rep j.rep i.rep : k) = 0
      rw [hz a ha, Nat.cast_zero, mul_zero]
    obtain ⟨a,ha,h⟩ := hit
    have b : 1 ≤ M a i j := by
      change 1 ≤ (fusionMultiplicity k a.rep j.rep i.rep : ℝ)
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    exact (one_le_pow₀ b (n := 2)).trans (Finset.single_le_sum
      (f := fun a => M a i j ^ 2) (fun _ _ => sq_nonneg _) ha)
  · intro i
    unfold w
    rw [Finset.sum_comm, B.fpDim_eq_sum]
    exact Finset.sum_le_sum fun a _ => sum_sq_fusion_row_le k a i

end CatLib.ClosedSimpleClasses
