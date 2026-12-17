/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:01:18 +08:00
-/
module

public import CatLib.GroupTheory.SymplecticTraceBlock
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! # Embedding SL₂ of an extension field into a symplectic group

Restriction of scalars preserves the alternating form
Tr(x₁y₂ − x₂y₁). In a basis for the first coordinate and its trace-dual
for the second this is the standard symplectic form. The remaining
hyperbolic planes are fixed pointwise.
-/

@[expose] public section
noncomputable section
namespace CatLib.SymplecticPrime

open Module Matrix
open scoped Matrix MatrixGroups

variable {ι κ ν F E : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (e : ι ⊕ κ ≃ ν) (b : Basis ι F E)

/-- Restriction of scalars on the chosen summand and identity elsewhere. -/
def transferMatrix (A : SL(2,E)) : Matrix (ν ⊕ ν) (ν ⊕ ν) F :=
  fromBlocks
    (extendBlock e (block b b (A.val 0 0)) 1)
    (extendBlock e (block b b.traceDual (A.val 0 1)) 0)
    (extendBlock e (block b.traceDual b (A.val 1 0)) 0)
    (extendBlock e (block b.traceDual b.traceDual (A.val 1 1)) 1)

theorem transferMatrix_mem (A : SL(2,E)) : transferMatrix e b A ∈ symplecticGroup ν F := by
  have det : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 :=
    (det_fin_two A.val).symm.trans A.property
  rw [transferMatrix, SymplecticGroup.fromBlocks_mem_iff]
  simp only [extendBlock_transpose, block_transpose, Basis.traceDual_traceDual,
    extendBlock_mul, block_mul, extendBlock_sub, block_sub, zero_mul, mul_zero, one_mul,
    sub_zero]
  exact ⟨by rw [mul_comm], by rw [mul_comm], by
    rw [mul_comm (A.val 1 0), det, block_one, extendBlock_one]⟩

theorem transferMatrix_one : transferMatrix e b 1 = 1 := by
  simp [transferMatrix, SpecialLinearGroup.coe_one]

theorem transferMatrix_mul (A B : SL(2,E)) :
    transferMatrix e b (A*B) = transferMatrix e b A * transferMatrix e b B := by
  simp only [transferMatrix, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    fromBlocks_multiply, extendBlock_mul, block_mul, extendBlock_add, block_add,
    zero_mul, mul_zero, one_mul, add_zero, zero_add]

/-- The field extension subgroup as a group homomorphism. -/
def embedSL2 : SL(2,E) →* symplecticGroup ν F where
  toFun A := ⟨transferMatrix e b A, transferMatrix_mem e b A⟩
  map_one' := Subtype.ext (transferMatrix_one e b)
  map_mul' A B := Subtype.ext (transferMatrix_mul e b A B)

theorem embedSL2_injective : Function.Injective (embedSL2 e b) := by
  intro A B h
  have he : transferMatrix e b A = transferMatrix e b B := congrArg Subtype.val h
  obtain ⟨a,c,d,f⟩ := fromBlocks_inj.mp he
  apply SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact block_injective b b (extendBlock_injective e 1 a)
  · exact block_injective b b.traceDual (extendBlock_injective e 0 c)
  · exact block_injective b.traceDual b (extendBlock_injective e 0 d)
  · exact block_injective b.traceDual b.traceDual (extendBlock_injective e 1 f)

end CatLib.SymplecticPrime
