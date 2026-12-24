/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:48:29 +08:00
-/
module

public import CatLib.FusionRing.Analysis.YoungMatching

/-! # From matching Fourier ranges to Young equality

Only the one-norm bound on the product of the particular inputs
is needed, in addition to the endpoint Fourier contraction.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open WeightedLp Real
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
theorem unit_norms (u : p 1 x = 1) (k : p 0 x = p (1/2) x ^ 2)
    {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    p a x = (p (1/2) x ^ 2) ^ (1-a) := by
  rw [← P.function_norm (by simp)] at u
  rw [← P.function_norm (by simp),← P.function_norm (by norm_num)] at k
  rw [← P.function_norm ha,← P.function_norm (by norm_num)]
  exact P.integral_positive.unit_norms u k ha

theorem Minimizer.unit_compare (e : P.Minimizer x) (h : P.transform.Bound 1)
    (u : p 1 x = 1) : p 0 x = p (1/2) x ^ 2 := by
  have k := (P.integral_positive.schatten_partial_iff x).mpr
    ((minimizer_iff_extremal h e.nonzero).mp e).partial_source
  rw [P.function_norm (by norm_num),P.function_norm (by simp),P.function_norm (by simp),
    u,mul_one] at k
  exact k.symm

theorem convolution_two_bound (h : P.transform.Bound 1) :
    p 0 z ≤ p (1/2) x * p (1/2) y := by
  have k : P.integral_positive.schatten 0 ((F).symm (F x * F y)) ≤
      1 * q 1 (F x * F y) := h.inverse zero_le_one _
  rw [P.function_norm (by simp),one_mul] at k
  exact k.trans ((P.trace_positive.schatten_one_mul _ _).trans_eq (by rw [P.fourier_two,
    P.fourier_two]))

theorem Matched.equality_unit (e : P.Matched x y) (h : P.transform.Bound 1)
    (u : p 1 x = 1) (v : p 1 y = 1) (w : p 1 z ≤ 1) : P.YoungEquality x y := by
  obtain ⟨a,b⟩ := e.hilbert h u v
  have t : 0 < p (1/2) x ^ 2 := sq_pos_of_pos (lp_pos P.measure_pos (1/2) e.1.nonzero)
  have c : p 0 z ≤ p (1/2) x ^ 2 :=
    (convolution_two_bound h).trans_eq (by rw [← a,← b,sq])
  have d : p (1/2) z ^ 2 = p (1/2) x ^ 2 := by rw [a]
  rw [← P.function_norm (by simp)] at w
  rw [← P.function_norm (by simp)] at c
  conv_lhs at d => rw [← P.function_norm (by norm_num)]
  obtain ⟨l,r⟩ := P.integral_positive.squeeze_norms t w c d
  rw [P.function_norm (by simp)] at l r
  intro i hi j hj k hk g
  rw [unit_norms l (by rw [a]; exact r) hk,unit_norms u (e.1.unit_compare h u) hi,
    unit_norms v (e.2.1.unit_compare h v) hj,a,← b,a,← rpow_add t]
  congr 1
  linarith

theorem Matched.equality (e : P.Matched x y) (h : P.transform.Bound 1)
    (w : p 1 z ≤ p 1 x * p 1 y) : P.YoungEquality x y := by
  obtain ⟨c,hc,u⟩ := P.normalize_one e.1.nonzero
  obtain ⟨d,hd,v⟩ := P.normalize_one e.2.1.nonzero
  apply (youngEquality_smul hc hd).mp
  apply ((matched_smul hc hd).mpr e).equality_unit h u v
  rw [P.smul_convolution,P.convolution_smul,P.lpNorm_smul (by simp),P.lpNorm_smul (by simp)]
  rw [P.lpNorm_smul (by simp)] at u v
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w (norm_nonneg _))
    (norm_nonneg _)).trans_eq ?_
  rw [mul_left_comm ‖d‖,← mul_assoc,u,v,one_mul]

theorem young_extremizers (h : P.Young 1) (nx : x ≠ 0) (ny : y ≠ 0) :
    List.TFAE [P.YoungInterior x y,P.YoungEquality x y,P.Matched x y] := by
  have k := P.bound_of_young zero_le_one h
  tfae_have 1 → 2 := fun e => e.all h nx ny
  tfae_have 2 → 1 := YoungEquality.interior
  tfae_have 2 ↔ 3 := ⟨fun e => e.matched k nx ny,fun e => e.equality k
    ((h 1 1 1 (by simp) (by simp) (by simp) rfl x y).trans_eq (one_mul _))⟩
  tfae_finish

end CatLib.FusionBialgebra
