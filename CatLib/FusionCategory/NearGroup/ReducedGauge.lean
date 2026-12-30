/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:34:56 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.MatrixBlocks
public import CatLib.FusionCategory.NearGroup.BasisChange

/-! # Repeated changes of basis across character blocks -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I M G : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] {N : Rules I M} (S : NearGroup N G) (R : N.Recoupling ℂ)
set_option quotPrecheck false
local notation "ℓ" => S.line
local notation "X" => S.star
local notation "u" => N.unitSlot

open Matrix
omit [AddCommGroup G]
variable {D : Type} [DecidableEq G] [Fintype G] [Fintype D] [DecidableEq D]
  (coord : G × D ≃ M)

/-- Apply one matrix on every block separately. -/
def expand (U : Matrix D D ℂ) : Matrix M M ℂ :=
  Matrix.of fun i j => if (coord.symm i).1 = (coord.symm j).1 then
    U (coord.symm i).2 (coord.symm j).2 else 0

omit [Fintype G] [Fintype D] [DecidableEq D] [Fintype M] [DecidableEq M] in
theorem block_expand (U : Matrix D D ℂ) (i j : G) :
    block coord (expand coord U) i j = if i = j then U else 0 := by
  ext a b
  by_cases e : i = j <;> simp [e,block,expand]

omit [DecidableEq D] [DecidableEq M] in
theorem block_expand_mul (U : Matrix D D ℂ) (H : Matrix M M ℂ) (i j : G) :
    block coord (expand coord U * H) i j = U * block coord H i j := by
  rw [block_mul]
  simp [block_expand]

omit [DecidableEq D] [DecidableEq M] in
theorem block_mul_expand (U : Matrix D D ℂ) (H : Matrix M M ℂ) (i j : G) :
    block coord (H * expand coord U) i j = block coord H i j * U := by
  rw [block_mul]
  simp [block_expand]

omit [DecidableEq D] [DecidableEq M] in
theorem block_mul_expand_transpose (U : Matrix D D ℂ) (H : Matrix M M ℂ) (i j : G) :
    block coord (H * (expand coord U)ᵀ) i j = block coord H i j * Uᵀ := by
  rw [block_mul]
  simp [block_transpose,block_expand,apply_ite Matrix.transpose]

theorem expand_mul_one {U V : Matrix D D ℂ} (h : U * V = 1) :
    expand coord U * expand coord V = 1 := by
  apply block_ext coord
  intro i j
  rw [block_expand_mul,block_expand,block_one]
  split <;> simp [h]

def expandUnit (U : (Matrix D D ℂ)ˣ) : (Matrix M M ℂ)ˣ :=
  ⟨expand coord U.val,expand coord U.inv,expand_mul_one coord U.val_inv,
    expand_mul_one coord U.inv_val⟩

def reducedGauge (U : (Matrix D D ℂ)ˣ) : N.VertexGauge ℂ :=
  S.basisChange (expandUnit coord U)

end CatLib.FusionMultiplicity.NearGroup
