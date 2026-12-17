/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:04:12 +08:00
-/
module

public import CatLib.LieTheory.SpecialLinear

/-! # The derived algebras of gl and sl over a field of characteristic zero -/

@[expose] public section
namespace CatLib.LieTheory
open LieAlgebra Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K n : Type*} [Field K] [CharZero K] [Fintype n] [DecidableEq n] [Nonempty n]

/-- The traceless Lie algebra is perfect, without assuming the field is
algebraically closed. Diagonal differences are brackets of opposite
matrix units, and the bracket with a diagonal difference gives twice
an off-diagonal unit (Kirillov 5.21). -/
theorem specialLinear_perfect : derivedSeries K (SpecialLinear.sl n K) 1 = ⊤ := by
  let p : n := Classical.arbitrary n
  let D := derivedSeries K (SpecialLinear.sl n K) 1
  have bracket (x y : SpecialLinear.sl n K) : ⁅x, y⁆ ∈ D :=
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  let P : Matrix n n K →ₗ[K] SpecialLinear.sl n K :=
    (LinearMap.id - (Matrix.singleLinearMap K p p).comp (Matrix.traceLinearMap n K K)).codRestrict
      (SpecialLinear.sl n K).toSubmodule (fun A => by
        change (A - Matrix.single p p A.trace).trace = 0
        rw [trace_sub, trace_single_eq_same, sub_self])
  have applyP (A : Matrix n n K) : (P A).val = A - Matrix.single p p A.trace := rfl
  have unit (i j : n) (c : K) : P (Matrix.single i j c) ∈ D := by
    by_cases hij : i = j
    · subst j
      by_cases hip : i = p
      · subst i
        rw [show P (Matrix.single p p c) = 0 by
          apply Subtype.ext
          rw [applyP, trace_single_eq_same, sub_self]
          rfl]
        exact D.zero_mem
      · have eq : P (Matrix.single i i c) =
            ⁅SpecialLinear.single i p hip c, SpecialLinear.single p i (Ne.symm hip) (1 : K)⁆ := by
          apply Subtype.ext
          rw [applyP, trace_single_eq_same, SpecialLinear.sl_bracket]
          simp
        rw [eq]
        apply bracket
    · have eq : P (Matrix.single i j c) =
          ⁅SpecialLinear.singleSubSingle i j (1 : K), SpecialLinear.single i j hij (c / 2)⁆ := by
        apply Subtype.ext
        rw [applyP, Matrix.trace_single_eq_of_ne _ _ _ hij, SpecialLinear.sl_bracket]
        simp [sub_mul, mul_sub, Ne.symm hij, ← Matrix.single_add]
      rw [eq]
      apply bracket
  apply top_unique
  intro A _
  have e : P A.val = A := by
    apply Subtype.ext
    rw [applyP, show A.val.trace = 0 from A.property, Matrix.single_zero, sub_zero]
  change A ∈ D
  rw [← e, Matrix.matrix_eq_sum_single A.val, map_sum]
  apply D.sum_mem
  intro i _
  rw [map_sum]
  exact D.sum_mem fun j _ => unit _ _ _

/-- A matrix lies in the commutator algebra precisely when it is
traceless, in particular over both ℝ and ℂ. -/
theorem mem_matrix_derived_iff_trace_zero_charZero (A : Matrix n n K) :
    A ∈ derivedSeries K (Matrix n n K) 1 ↔ A.trace = 0 :=
  mem_matrix_derived_iff_trace_zero_of_perfect specialLinear_perfect A

end CatLib.LieTheory
