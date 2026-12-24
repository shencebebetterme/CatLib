/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:35:23 +08:00
-/
module

public import CatLib.LinearAlgebra.TraceExtremal
public import CatLib.LinearAlgebra.CurveIdentity

/-! # Hirschman–Beckner in finite tracial algebras

Liu–Palcoux–Wu, Theorems 4.9 and 6.12. The Fourier isometry
only needs to contract the trace norm into the operator norm.
The inequality includes zero. The equality characterization by
minimal support requires a nonzero input.
-/

@[expose] public section
noncomputable section
namespace CatLib.TraceFourier
open Real
open scoped Classical
attribute [local irreducible] IsPositiveTrace.schatten
set_option maxHeartbeats 600000
variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    {t : A →ₗ[ℂ] ℂ} {u : B →ₗ[ℂ] ℂ} {T : TraceFourier t u} {x : A}
local notation "p" => T.source.schatten
local notation "q" => T.target.schatten
local notation "Y" => T.transform x
local notation "N" => T.source.schatten (1/2) x

theorem hirschman_beckner (h : T.Bound 1) (v : A) :
    -4 * p (1/2) v ^ 2 * log (p (1/2) v) ≤
      T.source.entropy v + T.target.entropy (T.transform v) := by
  by_cases n : v = 0
  · rw [n,map_zero,T.source.entropy_zero,T.target.entropy_zero,
      T.source.schatten_zero (by norm_num)]
    norm_num
  have k := StripRegular.deriv_nonpos
    (curve_bound _ _ (T.source.squareDistribution n)
      (T.target.squareDistribution (T.nonzero n)) h)
    (T.entropyCurve_deriv n) (T.entropyCurve_zero n)
  by_contra! a
  exact k.not_gt (div_pos (sub_pos.mpr a) (mul_pos (by norm_num)
    (sq_pos_of_pos (T.source.schatten_pos _ n))))

theorem support_of_entropy (h : T.Bound 1) (n : x ≠ 0)
    (e : T.source.entropy x + T.target.entropy Y = -4*N^2*log N) :
    T.source.size x * T.target.size Y = 1 := by
  have k := T.entropyCurve_deriv n
  rw [e,sub_self,zero_div,Complex.ofReal_zero] at k
  exact support_of_flat h n (T.entropyCurve_zero n) k

theorem Extremal.entropy (v : T.Extremal x) (n : x ≠ 0) :
    T.source.entropy x + T.target.entropy Y = -4*N^2*log N := by
  have a := T.source.schatten_pos 0 n
  have b := T.target.schatten_pos 0 (T.nonzero n)
  have k := (T.source.schatten_partial_iff x).mpr v.partial_source
  rw [← v.forward] at k
  have r := congrArg log k
  rw [log_mul a.ne' b.ne',log_pow,Nat.cast_ofNat] at r
  rw [T.source.entropy_partial v.partial_source,T.target.entropy_partial v.partial_target,
    T.isometry,log_pow,log_pow,Nat.cast_ofNat]
  linear_combination -2*N^2 * r.symm

theorem entropy_iff (h : T.Bound 1) (n : x ≠ 0) :
    T.source.entropy x + T.target.entropy Y = -4*N^2*log N ↔
      T.source.size x * T.target.size Y = 1 :=
  ⟨support_of_entropy h n,fun k => ((T.extremal_iff h n).mpr k).entropy n⟩

end CatLib.TraceFourier
