module

public import CatLib.FusionCategory.Indicators.HigherRotationIndicator
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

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

/-- A Galois power on roots of unity acts by that power on each eigenvalue,
with its full multiplicity. The zero-dimensional space is included. -/
theorem galois_finite_order_trace_pow {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {N : ℕ} [NeZero N] (T : Module.End ℂ V) (period : T^N=1)
    {ζ : ℂ} (prim : IsPrimitiveRoot ζ N) (σ : ℂ ≃ₐ[ℚ] ℂ) (a k : ℕ)
    (power : σ ζ=ζ^a) : σ (LinearMap.trace ℂ V (T^k))=LinearMap.trace ℂ V (T^(k*a)) := by
  classical
  have semi : T.IsSemisimple := isSemisimple_of_squarefree_aeval_eq_zero
    (X_pow_sub_one_separable_iff.mpr (NeZero.natCast_ne N ℂ)).squarefree
    (by simp [period])
  let U := T.eigenspace
  have split : DirectSum.IsInternal U := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    T.eigenspaces_iSupIndep semi.iSup_eigenspace_eq_top
  let b (z : ℂ) := Module.Free.chooseBasis ℂ (U z)
  let B := split.collectedBasis b
  let J := (z : ℂ) × Module.Free.ChooseBasisIndex ℂ (U z)
  let : Fintype J := B.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ V)
  have eigen (j : J) : T.HasEigenvector j.1 (B j) :=
    ⟨split.collectedBasis_mem b j,B.ne_zero j⟩
  have value (j : J) : σ j.1=j.1^a := by
    have nth : j.1^N=1 := by
      apply smul_left_injective ℂ (B.ne_zero j)
      simpa only [period,Module.End.one_apply,one_smul] using ((eigen j).pow_apply N).symm
    obtain ⟨l,_,eq⟩ := prim.eq_pow_of_pow_eq_one nth
    rw [←eq,map_pow,power,←pow_mul,←pow_mul,Nat.mul_comm]
  have trace (m : ℕ) : LinearMap.trace ℂ V (T^m)=∑ j : J,j.1^m := by
    rw [LinearMap.trace_eq_matrix_trace ℂ B]
    apply Finset.sum_congr rfl
    intro j _
    simp [LinearMap.toMatrix_apply,(eigen j).pow_apply]
  rw [trace,trace,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_pow,value,←pow_mul,Nat.mul_comm]

end CatLib
