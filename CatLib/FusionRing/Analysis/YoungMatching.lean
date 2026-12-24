/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:47:35 +08:00
-/
module

public import CatLib.FusionRing.Analysis.YoungExtremal
public import CatLib.LinearAlgebra.TraceUnitNorm

/-! # Young extremizers and the orientation of Fourier ranges

Two Hilbert–Schmidt equalities force the initial projection of
`F x` to equal the range projection of `F y`. At trace norm one
the two Fourier transforms themselves are partial isometries.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open WeightedLp
open scoped Classical
attribute [local irreducible] IsPositiveTrace.schatten IsPositiveTrace.rangeProj
set_option maxHeartbeats 550000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [FiniteDimensional ℂ A] {P : FusionBialgebra I A} {x y : I → ℂ}
local notation "p" => P.lpNorm
local notation "q" => P.trace_positive.schatten
local notation "F" => P.fourier
local notation "z" => P.convolution x y

omit [FiniteDimensional ℂ A] in
theorem nonzero_of_normalized (u : p 1 x = 1) : x ≠ 0 := by
  intro e
  rw [e,P.lpNorm_one] at u
  simp at u

theorem unit_op_le (h : P.transform.Bound 1) (u : p 1 x = 1) : q 0 (F x) ≤ 1 :=
  ((P.bound_iff _).mp h x).trans_eq (by rw [u,one_mul])

theorem unit_minimizer (h : P.transform.Bound 1) (u : p 1 x = 1)
    (k : p 0 x = p (1/2) x ^ 2) (e : F x * star (F x) * F x = F x) : P.Minimizer x := by
  have n := nonzero_of_normalized u
  have a := P.trace_positive.partial_norms (x := F x) (P.transform.nonzero n) e
  rw [P.fourier_two] at a
  rw [← P.function_norm (by simp)] at u
  rw [← P.function_norm (by simp),← P.function_norm (by norm_num)] at k
  apply (minimizer_iff_extremal h n).mpr
  refine ⟨P.integral_positive.unit_partial u k,⟨1,_,e,(one_smul _ _).symm⟩,a.1.trans u.symm,?_⟩
  change P.integral_positive.schatten 0 x = q 1 (F x)
  rw [k,P.function_norm (by norm_num),a.2]

theorem YoungEquality.matched_unit (e : P.YoungEquality x y) (h : P.transform.Bound 1)
    (u : p 1 x = 1) (v : p 1 y = 1) : P.Matched x y := by
  have t : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have a := e _ t 1 (by simp) _ t (add_comm _ _)
  have b := e 1 (by simp) _ t _ t rfl
  rw [u,one_mul] at b
  rw [v,mul_one] at a
  have g := a.symm.trans b
  have c := e _ t _ t 0 (by simp) (by norm_num)
  have l := e 0 (by simp) 1 (by simp) 0 (by simp) (by norm_num)
  have r := e 1 (by simp) 0 (by simp) 0 (by simp) rfl
  rw [v,mul_one] at l
  rw [u,one_mul] at r
  rw [← P.fourier_two,← P.fourier_two,P.fourier_convolution] at a b
  obtain ⟨i,j,k⟩ := (P.trace_positive.hilbert_equality_iff (unit_op_le h u)
    (unit_op_le h v)).mp ⟨a,b⟩
  exact ⟨unit_minimizer h u (by rw [← l,c,← g,sq]) i,
    unit_minimizer h v (by rw [← r,c,g,sq]) j,k⟩

theorem YoungEquality.matched (e : P.YoungEquality x y) (h : P.transform.Bound 1)
    (nx : x ≠ 0) (ny : y ≠ 0) : P.Matched x y := by
  obtain ⟨c,hc,u⟩ := P.normalize_one nx
  obtain ⟨d,hd,v⟩ := P.normalize_one ny
  exact (matched_smul hc hd).mp (((youngEquality_smul hc hd).mpr e).matched_unit h u v)

theorem Minimizer.partial_unit (e : P.Minimizer x) (h : P.transform.Bound 1) (u : p 1 x = 1) :
    F x * star (F x) * F x = F x :=
  P.trace_positive.partial_of_unit_norm ((minimizer_iff_extremal h e.nonzero).mp e).partial_target
    ((e.forward h).trans u)

theorem Matched.hilbert (e : P.Matched x y) (h : P.transform.Bound 1)
    (u : p 1 x = 1) (v : p 1 y = 1) :
    p (1/2) z = p (1/2) x ∧ p (1/2) z = p (1/2) y := by
  rw [← P.fourier_two,← P.fourier_two,← P.fourier_two,P.fourier_convolution]
  exact (P.trace_positive.hilbert_equality_iff (unit_op_le h u) (unit_op_le h v)).mpr
    ⟨e.1.partial_unit h u,e.2.1.partial_unit h v,e.2.2⟩

end CatLib.FusionBialgebra
