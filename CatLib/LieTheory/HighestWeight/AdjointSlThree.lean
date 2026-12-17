/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:53:51 +08:00
-/
module

public import CatLib.LieTheory.HighestWeight.TypeAExamples
public import Mathlib.Tactic

/-! # Highest root of the adjoint representation of sl₃

Kirillov, Example 8.45. -/

@[expose] public section

namespace CatLib.LieTheory

open LieAlgebra

set_option maxHeartbeats 1600000 in
/-- Acting on the top-right matrix unit by the adjoint representation generates
all six off-diagonal units and the two-dimensional diagonal Cartan in `sl₃`. -/
theorem slThree_highestRoot_cyclic {K : Type*} [Field K] [CharZero K] :
    LieSubmodule.lieSpan K (SpecialLinear.sl (Fin 3) K)
      {SpecialLinear.single (0 : Fin 3) 2 (by decide) (1 : K)} = ⊤ := by
  let E (i j : Fin 3) (h : i ≠ j) := SpecialLinear.single i j h (1 : K)
  let H (i j : Fin 3) := SpecialLinear.singleSubSingle i j (1 : K)
  let N := LieSubmodule.lieSpan K (SpecialLinear.sl (Fin 3) K) {E 0 2 (by decide)}
  have e02 : E 0 2 (by decide) ∈ N := LieSubmodule.subset_lieSpan (Set.mem_singleton _)
  have e12 : E 1 2 (by decide) ∈ N := by
    have h := N.lie_mem (x := E 1 0 (by decide)) e02
    suffices E 1 2 (by decide) = ⁅E 1 0 (by decide), E 0 2 (by decide)⁆ by rwa [this]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [E, SpecialLinear.sl_bracket, LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single]
  have e01 : E 0 1 (by decide) ∈ N := by
    have h := N.neg_mem (N.lie_mem (x := E 2 1 (by decide)) e02)
    suffices E 0 1 (by decide) = -⁅E 2 1 (by decide), E 0 2 (by decide)⁆ by rwa [this]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [E, SpecialLinear.sl_bracket, LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single]
  have h02 : H 0 2 ∈ N := by
    have h := N.neg_mem (N.lie_mem (x := E 2 0 (by decide)) e02)
    suffices H 0 2 = -⁅E 2 0 (by decide), E 0 2 (by decide)⁆ by rwa [this]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [E, H, SpecialLinear.sl_bracket, LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single]
  have e10 : E 1 0 (by decide) ∈ N := by
    have h := N.lie_mem (x := E 1 0 (by decide)) h02
    suffices E 1 0 (by decide) = ⁅E 1 0 (by decide), H 0 2⁆ by rwa [this]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [E, H, SpecialLinear.sl_bracket, LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single]
  have e21 : E 2 1 (by decide) ∈ N := by
    have h := N.lie_mem (x := E 2 1 (by decide)) h02
    suffices E 2 1 (by decide) = ⁅E 2 1 (by decide), H 0 2⁆ by rwa [this]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [E, H, SpecialLinear.sl_bracket, LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single]
  have e20 : E 2 0 (by decide) ∈ N := by
    have h := N.lie_mem (x := E 2 1 (by decide)) e10
    suffices E 2 0 (by decide) = ⁅E 2 1 (by decide), E 1 0 (by decide)⁆ by rwa [this]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [E, SpecialLinear.sl_bracket, LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single]
  have h12 : H 1 2 ∈ N := by
    have h := N.neg_mem (N.lie_mem (x := E 2 1 (by decide)) e12)
    suffices H 1 2 = -⁅E 2 1 (by decide), E 1 2 (by decide)⁆ by rwa [this]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [E, H, SpecialLinear.sl_bracket, LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single]
  apply top_unique
  intro A _
  let a := A.val
  have traceZero : a.trace = 0 := A.property
  have tr : a 0 0 + a 1 1 + a 2 2 = 0 := by
    simpa [a, Matrix.trace, Fin.sum_univ_succ, add_assoc] using traceZero
  have mem := N.add_mem (N.add_mem (N.add_mem (N.smul_mem (a 0 0) h02) (N.smul_mem (a 1 1) h12))
    (N.add_mem (N.smul_mem (a 0 1) e01) (N.smul_mem (a 0 2) e02)))
    (N.add_mem (N.add_mem (N.smul_mem (a 1 0) e10) (N.smul_mem (a 1 2) e12))
    (N.add_mem (N.smul_mem (a 2 0) e20) (N.smul_mem (a 2 1) e21)))
  change A.val 0 0 + A.val 1 1 + A.val 2 2 = 0 at tr
  change A ∈ N
  refine (show A = _ from ?_).symm ▸ mem
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E, H, a, Matrix.single]
  linear_combination tr

end CatLib.LieTheory
