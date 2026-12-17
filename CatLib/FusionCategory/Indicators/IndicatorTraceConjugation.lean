/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Conjugation reverses a finite-order complex trace

A finite-order complex endomorphism has an eigenbasis with roots of unity
as eigenvalues. Conjugating the trace of its inverse thus gives its trace.
-/

@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace CatLib

theorem conj_trace_reverse {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (n : ℕ) (period : T^(n+1) = 1) :
    conj (LinearMap.trace ℂ V (T^n)) = LinearMap.trace ℂ V T := by
  classical
  have simple : T.IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C (1 : ℂ) (show ((n+1:ℕ):ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
        one_ne_zero).squarefree
    simp [period]
  let S := ⋃ z : ℂ, (T.eigenspace z : Set V)
  have span : Submodule.span ℂ S = ⊤ := by
    simpa [S, Submodule.span_iUnion] using simple.iSup_eigenspace_eq_top
  obtain ⟨v, hv, total, independent⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  let b := Module.Basis.mk independent (le_of_eq (total.trans span).symm)
  have eig (i) : ∃ z, T.HasEigenvector z (b i) := by
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (hv i)
    exact ⟨z, by simpa [b] using hz, b.ne_zero i⟩
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b,
    Matrix.trace, Matrix.trace, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨z,hz⟩ := eig i
  have root : z^(n+1) = 1 := by
    apply smul_left_injective ℂ hz.2
    simpa only [period, Module.End.one_apply, one_smul] using (hz.pow_apply (n+1)).symm
  have inv : z^n = z⁻¹ := by
    have nz : z ≠ 0 := by rintro rfl; simp at root
    simpa using ((eq_div_iff nz).mpr (by simpa only [pow_succ] using root) : z^n = 1 / z)
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, hz.pow_apply, hz.apply_eq_smul, map_smul,
    Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same]
  rw [inv, Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one root (Nat.succ_ne_zero n))]
  simp

end CatLib
