/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:40:47 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Action.Stabilizer
public import CatLib.Models.IzumiXu.Reflection

/-! # Conjugating a projective involution on the six exceptional channels

The residue inversion cancels after squaring. Restriction to the two
copies of the trivial character then gives the quadratic constraint
on the harmonic symmetry that occurs in an involutive lift.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Action
open Matrix FusionMultiplicity FusionMultiplicity.Rules
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Harmonic

/-- Inversion on the six heavy channels. -/
def reversal : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j => if Reflection.slot 3 3 3 i = j then 1 else 0

variable (A : Matrix (Fin 6) (Fin 6) ℂ) (i j : Fin 6)

@[simp] theorem reversal_mul_apply :
    (reversal * A) i j = A (Reflection.slot 3 3 3 i) j := by
  simp [Matrix.mul_apply,reversal]

@[simp] theorem mul_reversal_apply :
    (A * reversal) i j = A i (Reflection.slot 3 3 3 j) := by
  simp [Matrix.mul_apply,reversal,(Reflection.involutive_slot 3 3 3).eq_iff]

@[simp] theorem reversal_mul : reversal * reversal = 1 := by
  ext i j
  rw [reversal_mul_apply]
  simp [reversal,Reflection.involutive_slot 3 3 3 i,Matrix.one_apply]

variable (U V : Mat)

theorem reversal_block :
    reversal * block U * reversal = block (exchange * U * exchange) := by
  have r : ∀ i j, residue (Reflection.slot 3 3 3 i) = residue (Reflection.slot 3 3 3 j) ↔
      residue i = residue j := by decide
  have c : ∀ i, copy (Reflection.slot 3 3 3 i) = 1 - copy i := by decide
  ext i j
  rw [mul_reversal_apply,reversal_mul_apply]
  simp only [block,of_apply,r,c]
  congr 1
  generalize copy i = a
  generalize copy j = b
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp [exchange]

theorem reversal_square :
    (block U * reversal) ^ 2 = block ((U * exchange) ^ 2) := by
  rw [sq,sq,mul_assoc,← mul_assoc reversal,reversal_block,block_mul]
  simp only [mul_assoc]

variable (σ : ℂ ≃+* ℂ) {U}

@[simp] theorem map_exchange : exchange.map σ = exchange := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exchange]

theorem conjugate_block (h : Symmetry U)
    (s : ∃ c : ℂ, (block (U.map σ) * reversal) ^ 2 = c • 1) :
    ∃ V : Mat, Symmetry V ∧
      block (U.map σ) * reversal * block (V.map σ) = block (V.map σ) * reversal := by
  obtain ⟨c,hc⟩ := s
  rw [reversal_square] at hc
  have p : (U * exchange)^2 = σ.symm c • (1 : Mat) := by
    ext i j
    apply σ.injective
    change ((U * exchange)^2).map σ i j = _
    rw [sq,Matrix.map_mul,Matrix.map_mul,map_exchange,←sq]
    have q := congrArg (fun A => A (slot 0 i) (slot 0 j)) hc
    simp only [block_slot,ite_true] at q
    simpa [Matrix.smul_apply,Matrix.one_apply,slot,smul_eq_mul,
      finProdFinEquiv.injective.eq_iff,apply_ite σ] using q
  obtain ⟨V,ho,hp,hv⟩ := conjugate h.1 (h.2 1) ⟨_,p⟩
  refine ⟨V,⟨ho,hp⟩,?_⟩
  have b : exchange * exchange = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [exchange,Matrix.mul_apply,Fin.sum_univ_two]
  have g := congrArg (fun M => M.map σ) hv
  simp only [Matrix.map_mul,map_exchange] at g
  calc
    _ = block (U.map σ) * (reversal * block (V.map σ) * reversal) * reversal := by
      simp [mul_assoc]
    _ = _ := by
      rw [reversal_block,block_mul,← mul_assoc,← mul_assoc,g,mul_assoc,b,mul_one]

end CatLib.IzumiXu.Action
