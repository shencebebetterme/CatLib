/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:19:12 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Action.Blocks

/-! # Contracting the two copy indices in a recoupling block -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Action
open Matrix FusionMultiplicity FusionMultiplicity.Rules
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (U : Matrix (Fin 2) (Fin 2) ℂ)

theorem block_pair_row (f : Fin 6 → Fin 6 → ℂ) (i j : Fin 6) :
    ∑ p, ∑ q, block U i p * block U j q * f p q =
    ∑ a, ∑ b, U (copy i) a * U (copy j) b * f (slot (residue i) a) (slot (residue j) b) := by
  simp_rw [mul_assoc,← Finset.mul_sum]
  rw [block_row]
  simp_rw [block_row]

theorem block_pair_col (f : Fin 6 → Fin 6 → ℂ) (k l : Fin 6) :
    ∑ p, ∑ q, f p q * (block U p k * block U q l) =
    ∑ a, ∑ b, f (slot (residue k) a) (slot (residue l) b) * (U a (copy k) * U b (copy l)) := by
  have q (a b c : ℂ) : a * (b*c) = a*c*b := by ring
  simp_rw [q,← Finset.sum_mul]
  rw [block_col]
  simp_rw [block_col]

theorem block_pair_row_slot (f : Fin 6 → Fin 6 → ℂ) (i j : Fin 3) (a b : Fin 2) :
    ∑ p, ∑ q, block U (slot i a) p * block U (slot j b) q * f p q =
    ∑ r, ∑ s, U a r * U b s * f (slot i r) (slot j s) := by
  simp only [block_pair_row,copy_slot,residue_slot]

theorem block_pair_col_slot (f : Fin 6 → Fin 6 → ℂ) (k l : Fin 3) (c d : Fin 2) :
    ∑ p, ∑ q, f p q * (block U p (slot k c) * block U q (slot l d)) =
    ∑ r, ∑ s, f (slot k r) (slot l s) * (U r c * U s d) := by
  simp only [block_pair_col,copy_slot,residue_slot]

theorem copies_row (orth : U * Uᵀ = 1) (a b : Fin 2) (t : ℂ) :
    ∑ i, ∑ j, U a i * U b j * (if i = j then t else 0) =
      if a = b then t else 0 := by
  have p := congrFun (congrFun orth a) b
  rw [Matrix.mul_apply,Matrix.one_apply] at p
  simp only [Matrix.transpose_apply] at p
  simp [← Finset.sum_mul,p]

theorem copies_col (orth : U * Uᵀ = 1) (a b : Fin 2) (t : ℂ) :
    ∑ i, ∑ j, (if i = j then t else 0) * (U i a * U j b) =
      if a = b then t else 0 := by
  have oth : Uᵀ * U = 1 := mul_eq_one_comm.mp orth
  have p := congrFun (congrFun oth a) b
  rw [Matrix.mul_apply,Matrix.one_apply] at p
  simp only [Matrix.transpose_apply] at p
  simp [← Finset.mul_sum,p]

end CatLib.IzumiXu.Action
