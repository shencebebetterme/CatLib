/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:06:51 +08:00
-/
module

public import CatLib.LieTheory.HighestWeight.IntegralSlTwoWeights
public import Mathlib.Algebra.Lie.Classical

/-! # The integral weight decomposition of a module for the traceless two-by-two matrices -/

@[expose] public section

namespace CatLib.LieTheory

open LieAlgebra Matrix
open scoped Classical
variable (K : Type*) [Field K]

/-- The diagonal Cartan generator `diag(1, -1)` of the standard matrix triple. -/
def slTwoCartan : SpecialLinear.sl (Fin 2) K :=
  ⟨!![1, 0; 0, -1], by change Matrix.trace (n := Fin 2) (R := K) _ = 0; simp [Matrix.trace, Fin.sum_univ_two]⟩

/-- The usual raising and lowering matrices form a spanning triple with `diag(1,-1)`. -/
theorem slTwoCartan_spanningTriple :
    ∃ e f : SpecialLinear.sl (Fin 2) K, IsSl2Triple (slTwoCartan K) e f ∧
      ∀ x, ∃ a b c : K, x = a • e + b • f + c • slTwoCartan K := by
  let e : SpecialLinear.sl (Fin 2) K :=
    ⟨!![0, 1; 0, 0], by change Matrix.trace (n := Fin 2) (R := K) _ = 0; simp [Matrix.trace, Fin.sum_univ_two]⟩
  let f : SpecialLinear.sl (Fin 2) K :=
    ⟨!![0, 0; 1, 0], by change Matrix.trace (n := Fin 2) (R := K) _ = 0; simp [Matrix.trace, Fin.sum_univ_two]⟩
  refine ⟨e, f, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro hz
    have h := congrArg (fun x : SpecialLinear.sl (Fin 2) K ↦ x.val 0 0) hz
    exact one_ne_zero h
  · apply Subtype.ext
    change e.val * f.val - f.val * e.val = (slTwoCartan K).val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e, f, slTwoCartan]
  · apply Subtype.ext
    change (slTwoCartan K).val * e.val - e.val * (slTwoCartan K).val = 2 • e.val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e, slTwoCartan, two_smul]
  · apply Subtype.ext
    change (slTwoCartan K).val * f.val - f.val * (slTwoCartan K).val = -(2 • f.val)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [f, slTwoCartan, two_smul, sub_eq_add_neg]
  · intro x
    refine ⟨x.val 0 1, x.val 1 0, x.val 0 0, ?_⟩
    apply Subtype.ext
    have hx : x.val 0 0 + x.val 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using (show x.val.trace = 0 from x.property)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e, f, slTwoCartan]
    linear_combination hx

/-- Every finite-dimensional complex module for the matrix Lie algebra `sl₂`
is the internal direct sum of the ordinary eigenspaces of its Cartan generator. -/
theorem slTwoCartan_isInternal [CharZero K] [IsAlgClosed K] (V : Type*) [AddCommGroup V]
    [Module K V] [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] [FiniteDimensional K V] :
    DirectSum.IsInternal ((LieModule.toEnd K _ V (slTwoCartan K)).eigenspace) := by
  obtain ⟨e,f,ht,hs⟩ := slTwoCartan_spanningTriple K
  apply (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
  refine ⟨?_, top_unique ?_⟩
  · exact Module.End.eigenspaces_iSupIndep _
  · rw [← slTwo_integral_eigenspaces_span (V := V) ht hs]
    exact iSup_le fun k ↦ le_iSup _ (k : K)

end CatLib.LieTheory
