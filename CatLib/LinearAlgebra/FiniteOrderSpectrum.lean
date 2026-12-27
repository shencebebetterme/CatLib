/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Extracted and generalized from CatLib.FusionCategory.Indicators.GaloisTrace.
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.GroupTheory.OrderOfElement

/-! # Simultaneous spectra of powers of a periodic operator
-/

@[expose] public section
noncomputable section
namespace CatLib
open Polynomial Module Module.End
open scoped Classical

/-- If a positive power is scalar, finite order of the determinant
already implies finite order of the endomorphism. -/
theorem _root_.LinearMap.isOfFinOrder_of_scalar_power_det {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {U : Module.End K V}
    (hd : IsOfFinOrder (LinearMap.det U)) {m : ℕ} (hm : 0 < m)
    {c : K} (he : U ^ m = c • 1) : IsOfFinOrder U := by
  obtain ⟨t,ht,hd⟩ := hd.exists_pow_eq_one
  rcases Nat.eq_zero_or_pos (finrank K V) with hz|hz
  · have : Subsingleton V := Module.finrank_zero_iff.mp hz
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1,one_pos,LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  have hc := congrArg LinearMap.det he
  rw [map_pow,LinearMap.det_smul,map_one,mul_one] at hc
  refine isOfFinOrder_iff_pow_eq_one.mpr
    ⟨m * finrank K V * t,by positivity,?_⟩
  rw [pow_mul,pow_mul,he,smul_pow,one_pow,← hc,smul_pow,one_pow,← pow_mul,Nat.mul_comm m t,
    pow_mul,hd,one_pow,one_smul]

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]

/-- An eigenbasis and a list of `N`-th roots of unity computes `tr(T^m)` for all `m`.
Its length is the dimension, including when the space is zero. -/
theorem finite_order_trace_basis {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {N : ℕ} [NeZero N] (T : Module.End F V) (period : T^N=1) :
    ∃ (b : Basis (Fin (finrank F V)) F V) (z : Fin (finrank F V) → F),
      (∀ i, T.HasEigenvector (z i) (b i)) ∧ (∀ i, z i ^ N = 1) ∧
      ∀ m : ℕ, LinearMap.trace F V (T^m) = ∑ i, z i ^ m := by
  classical
  have semi : T.IsSemisimple := isSemisimple_of_squarefree_aeval_eq_zero
    (X_pow_sub_one_separable_iff.mpr (NeZero.natCast_ne N F)).squarefree
    (by simp [period])
  let U := T.eigenspace
  have split : DirectSum.IsInternal U := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    T.eigenspaces_iSupIndep semi.iSup_eigenspace_eq_top
  let b (z : F) := Module.Free.chooseBasis F (U z)
  let B := split.collectedBasis b
  let J := (z : F) × Module.Free.ChooseBasisIndex F (U z)
  let : Fintype J := B.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 F V)
  have eigen (j : J) : T.HasEigenvector j.1 (B j) :=
    ⟨split.collectedBasis_mem b j,B.ne_zero j⟩
  have trace (m : ℕ) : LinearMap.trace F V (T^m)=∑ j : J,j.1^m := by
    rw [LinearMap.trace_eq_matrix_trace F B]
    apply Finset.sum_congr rfl
    intro j _
    simp [LinearMap.toMatrix_apply,(eigen j).pow_apply]
  let e : Fin (finrank F V) ≃ J := (Fintype.equivFinOfCardEq (finrank_eq_card_basis B).symm).symm
  refine ⟨B.reindex e.symm,fun i => (e i).1,?_,fun i => ?_, fun m => (trace m).trans
    (Equiv.sum_comp e (fun j : J => j.1^m)).symm⟩
  · intro i
    simpa using eigen (e i)
  apply smul_left_injective F (B.ne_zero (e i))
  simpa only [period,Module.End.one_apply,one_smul] using ((eigen (e i)).pow_apply N).symm

/-- A single list of `N`-th roots of unity computes `tr(T^m)` for all `m`.
Its length is the dimension, including when the space is zero. -/
theorem finite_order_trace_spectrum {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {N : ℕ} [NeZero N] (T : Module.End F V) (period : T^N=1) :
    ∃ z : Fin (finrank F V) → F, (∀ i, z i ^ N = 1) ∧
      ∀ m : ℕ, LinearMap.trace F V (T^m) = ∑ i, z i ^ m := by
  obtain ⟨_,z,_,hz,ht⟩ := finite_order_trace_basis T period
  exact ⟨z,hz,ht⟩

end CatLib
