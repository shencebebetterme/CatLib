/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:00:26 +08:00
-/
module

public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.RingTheory.Trace.Basic

/-! # Trace-dual coordinates in symplectic restriction of scalars

Multiplication by a field element is self-adjoint for the trace pairing.
Relative to two bases its matrix transposes to the matrix using the two
trace-dual bases in reverse order. We also allow a fixed complementary
space by adjoining a scalar block before reindexing.
-/

@[expose] public section
noncomputable section
namespace CatLib.SymplecticPrime

open Module Matrix
open scoped Matrix

variable {ι κ ν F E : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    [Field F] [Field E] [Algebra F E]

section Restriction

variable (b c d : Basis ι F E) (x y : E)

/-- Matrix of multiplication, with target basis written first. -/
def block : Matrix ι ι F :=
  LinearMap.toMatrix c b (Algebra.lmul F E x)

theorem block_mul : block b c x * block c d y = block b d (x*y) := by
  unfold block
  rw [← LinearMap.toMatrix_comp, map_mul]
  rfl

theorem block_add : block b c x + block b c y = block b c (x+y) := by
  simp [block]

theorem block_sub : block b c x - block b c y = block b c (x-y) := by
  simp [block]

@[simp] theorem block_one : block b b 1 = 1 := by
  rw [block, map_one, LinearMap.toMatrix_one]

@[simp] theorem block_zero : block b c 0 = 0 := by simp [block]

theorem block_injective : Function.Injective (block b c) := by
  intro x y h
  have e := (LinearMap.toMatrix c b).injective h
  have eq : x * 1 = y * 1 := LinearMap.congr_fun e 1
  simpa using eq

variable [FiniteDimensional F E] [Algebra.IsSeparable F E]

theorem block_transpose : (block b c x)ᵀ = block c.traceDual b.traceDual x := by
  ext i j
  rw [transpose_apply, block, block, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    Basis.traceDual_repr_apply, Algebra.traceForm_apply]
  have repr (a : E) : b.repr a j = Algebra.trace F E (a * b.traceDual j) := by
    simpa only [Basis.traceDual_traceDual, Algebra.traceForm_apply] using
      b.traceDual.traceDual_repr_apply a j
  rw [repr]
  change Algebra.trace F E (x * c i * b.traceDual j) =
    Algebra.trace F E (x * b.traceDual j * c i)
  rw [mul_right_comm]

end Restriction

section Complement

variable (e : ι ⊕ κ ≃ ν) (M N : Matrix ι ι F) (a b : F)

/-- Adjoin a scalar block on complementary coordinates. -/
def extendBlock : Matrix ν ν F :=
  reindexAlgEquiv F F e (fromBlocks M 0 0 (scalar κ a))

theorem extendBlock_mul :
    extendBlock e M a * extendBlock e N b = extendBlock e (M*N) (a*b) := by
  unfold extendBlock
  rw [← map_mul, fromBlocks_multiply]
  simp

theorem extendBlock_add :
    extendBlock e M a + extendBlock e N b = extendBlock e (M+N) (a+b) := by
  unfold extendBlock
  rw [← map_add, fromBlocks_add]
  simp

theorem extendBlock_sub :
    extendBlock e M a - extendBlock e N b = extendBlock e (M-N) (a-b) := by
  apply sub_eq_iff_eq_add.mpr
  rw [extendBlock_add, sub_add_cancel, sub_add_cancel]

@[simp] theorem extendBlock_zero : extendBlock e (0 : Matrix ι ι F) 0 = 0 := by
  simp [extendBlock]

@[simp] theorem extendBlock_one : extendBlock e (1 : Matrix ι ι F) 1 = 1 := by
  simp [extendBlock]

theorem extendBlock_transpose : (extendBlock e M a)ᵀ = extendBlock e Mᵀ a := by
  have h : (fromBlocks M 0 0 (scalar κ a))ᵀ = fromBlocks Mᵀ 0 0 (scalar κ a) := by
    simp [fromBlocks_transpose]
  change reindex e e (fromBlocks M 0 0 (scalar κ a))ᵀ = _
  rw [h]
  rfl

theorem extendBlock_injective : Function.Injective (fun M : Matrix ι ι F => extendBlock e M a) :=
  fun _ _ h => (fromBlocks_inj.mp ((reindexAlgEquiv F F e).injective h)).1

end Complement

end CatLib.SymplecticPrime
