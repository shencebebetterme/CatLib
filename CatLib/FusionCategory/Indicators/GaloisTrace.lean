/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:19:43 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.HigherRotationIndicator
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! # Galois action on traces of finite-order rotations

The power automorphism of a cyclotomic field acts on such a trace by raising
the rotation to the same power. This gives the trace calculation in (5.6)–(5.7)
of Dong–Lin–Ng.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Polynomial Module Module.End
open scoped Classical

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]

/-- A single list of `N`-th roots of unity computes `tr(T^m)` for all `m`.
Its length is the dimension, including when the space is zero. -/
theorem finite_order_trace_spectrum {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {N : ℕ} [NeZero N] (T : Module.End F V) (period : T^N=1) :
    ∃ z : Fin (finrank F V) → F, (∀ i, z i ^ N = 1) ∧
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
  refine ⟨fun i => (e i).1, fun i => ?_, fun m => (trace m).trans
    (Equiv.sum_comp e (fun j : J => j.1^m)).symm⟩
  apply smul_left_injective F (B.ne_zero (e i))
  simpa only [period,Module.End.one_apply,one_smul] using ((eigen (e i)).pow_apply N).symm

/-- In residue characteristic `q`, a trace of period `q` reduces to the
dimension, since every eigenvalue reduces to one. -/
theorem prime_order_trace_reduction {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {q : ℕ} (hq : q.Prime) (T : Module.End F V) (period : T^q=1)
    {K : Type*} [CommRing K] [IsDomain K] [CharP K q] (f : integralClosure ℤ F →+* K) :
    ∃ x : integralClosure ℤ F, (x : F) = LinearMap.trace F V T ∧ f x = finrank F V := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨z, root, tr⟩ := finite_order_trace_spectrum T period
  let a (i) : integralClosure ℤ F := ⟨z i, IsIntegral.of_pow hq.pos (by rw [root]; exact isIntegral_one)⟩
  have red (i) : f (a i) = 1 := by
    apply frobenius_inj K q
    have h : a i ^ q = 1 := Subtype.ext (root i)
    rw [map_one, frobenius_def, ← map_pow, h, map_one]
  refine ⟨∑ i, a i, ?_, by simp [red]⟩
  simpa [a] using (tr 1).symm

/-- A Galois power on roots of unity acts by that power on each eigenvalue,
with its full multiplicity. The zero-dimensional space is included. -/
theorem galois_finite_order_trace_pow {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {N : ℕ} [NeZero N] (T : Module.End F V) (period : T^N=1)
    {ζ : F} (prim : IsPrimitiveRoot ζ N) (σ : F ≃ₐ[ℚ] F) (a k : ℕ)
    (power : σ ζ=ζ^a) : σ (LinearMap.trace F V (T^k))=LinearMap.trace F V (T^(k*a)) := by
  obtain ⟨z, root, trace⟩ := finite_order_trace_spectrum T period
  have value (j) : σ (z j) = z j ^ a := by
    obtain ⟨l,_,eq⟩ := prim.eq_pow_of_pow_eq_one (root j)
    rw [←eq,map_pow,power,←pow_mul,←pow_mul,Nat.mul_comm]
  rw [trace,trace,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_pow,value,←pow_mul,Nat.mul_comm]

end CatLib
