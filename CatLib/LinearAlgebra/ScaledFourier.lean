/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:08:31 +08:00
-/
module

public import CatLib.LinearAlgebra.TraceScale
public import CatLib.LinearAlgebra.HirschmanBeckner
public import CatLib.LinearAlgebra.HausdorffEquality

/-! # Uncertainty with an arbitrary positive endpoint constant

Simultaneously rescale the two traces. The transform is unchanged,
the new endpoint constant is one, and the two support measures each
gain one factor of the old constant.
-/

@[expose] public section
noncomputable section
namespace CatLib.TraceFourier
open Real
open scoped Classical
attribute [local irreducible] IsPositiveTrace.schatten IsPositiveTrace.size IsPositiveTrace.entropy
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {t : A →ₗ[ℂ] ℂ} {u : B →ₗ[ℂ] ℂ}

variable (T : TraceFourier t u) {K : ℝ} (p : 0 < K)

def scale : TraceFourier ((K : ℂ) • t) ((K : ℂ) • u) where
  source := T.source.scale p
  target := T.target.scale p
  transform := T.transform
  plancherel x y := by rw [LinearMap.smul_apply,LinearMap.smul_apply,T.plancherel]

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] {T} {x : A}
local notation "N" => T.source.schatten (1/2) x
local notation "Y" => T.transform x

theorem Bound.scale (h : T.Bound K) : (T.scale p).Bound 1 := by
  intro x
  change (T.target.scale p).schatten 0 (T.transform x) ≤ 1 * (T.source.scale p).schatten 1 x
  rw [T.target.scale_schatten p,T.source.scale_schatten p,rpow_zero,rpow_one,
    one_mul,one_mul]
  exact h x

omit [FiniteDimensional ℂ B] in
theorem scale_log (h : x ≠ 0) :
    -4 * (T.source.scale p).schatten (1/2) x ^ 2 *
      log ((T.source.scale p).schatten (1/2) x) =
    K * (-4 * N ^ 2 * log N - 2 * N ^ 2 * log K) := by
  rw [T.source.scale_schatten p,log_mul (rpow_pos_of_pos p _).ne'
    (T.source.schatten_pos _ h).ne',log_rpow p,← sqrt_eq_rpow,mul_pow,sq_sqrt p.le]
  ring

include p

theorem Bound.hirschman_beckner (h : T.Bound K) (x : A) :
    -4 * T.source.schatten (1/2) x ^ 2 * log (T.source.schatten (1/2) x) -
      2 * T.source.schatten (1/2) x ^ 2 * log K ≤
      T.source.entropy x + T.target.entropy (T.transform x) := by
  by_cases n : x = 0
  · rw [n,map_zero,T.source.entropy_zero,T.target.entropy_zero,
      T.source.schatten_zero (by norm_num)]
    norm_num
  have a := TraceFourier.hirschman_beckner (h.scale p) x
  dsimp only [TraceFourier.scale] at a
  rwa [scale_log (T := T) p n,T.source.scale_entropy p,T.target.scale_entropy p,
    ← mul_add,mul_le_mul_iff_right₀ p] at a

theorem Bound.entropy_iff (h : T.Bound K) (n : x ≠ 0) :
    T.source.entropy x + T.target.entropy Y =
      -4 * N ^ 2 * log N - 2 * N ^ 2 * log K ↔
      K ^ 2 * T.source.size x * T.target.size Y = 1 := by
  have e := TraceFourier.entropy_iff (h.scale p) n
  dsimp only [TraceFourier.scale] at e
  rw [scale_log (T := T) p n,T.source.scale_entropy p,T.target.scale_entropy p,
    ← mul_add,mul_right_inj' p.ne',T.source.scale_size p,T.target.scale_size p,
    mul_mul_mul_comm K _ K,← sq K] at e
  simpa only [mul_assoc] using e

theorem Bound.extremal_iff (h : T.Bound K) (n : x ≠ 0) :
    (MultipleOfPartial x ∧ MultipleOfPartial Y ∧
      T.target.schatten 0 Y = K * T.source.schatten 1 x ∧
      T.source.schatten 0 x = K * T.target.schatten 1 Y) ↔
      K ^ 2 * T.source.size x * T.target.size Y = 1 := by
  have e := TraceFourier.extremal_iff (T.scale p) (h.scale p) n
  have ex (U : TraceFourier ((K : ℂ) • t) ((K : ℂ) • u)) :
      U.Extremal x ↔ (MultipleOfPartial x ∧ MultipleOfPartial (U.transform x) ∧
        U.target.schatten 0 (U.transform x) = U.source.schatten 1 x ∧
        U.source.schatten 0 x = U.target.schatten 1 (U.transform x)) :=
    ⟨fun b => ⟨b.1,b.2,b.3,b.4⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩
  rw [ex] at e
  dsimp only [TraceFourier.scale] at e
  rw [T.target.scale_schatten p,T.source.scale_schatten p,T.source.scale_schatten p,
    T.target.scale_schatten p,rpow_zero,rpow_one,one_mul,one_mul,
    T.source.scale_size p,T.target.scale_size p,mul_mul_mul_comm K _ K,← sq K] at e
  simpa only [mul_assoc] using e

theorem Bound.hausdorff_young_iff (h : T.Bound K) (n : x ≠ 0) {a : ℝ}
    (ha : a ∈ Set.Ioo (1/2 : ℝ) 1) :
    T.target.schatten (1-a) Y = K ^ (2*a-1) * T.source.schatten a x ↔
      K ^ 2 * T.source.size x * T.target.size Y = 1 := by
  have e := TraceFourier.hausdorff_young_iff (h.scale p) n ha
  dsimp only [TraceFourier.scale] at e
  rw [T.target.scale_schatten p,T.source.scale_schatten p,T.source.scale_size p,
    T.target.scale_size p,mul_mul_mul_comm K _ K,← sq K] at e
  rw [← mul_right_inj' (rpow_pos_of_pos p (1-a)).ne',
    ← mul_assoc,← rpow_add p,show 1-a + (2*a-1) = a by ring]
  simpa only [mul_assoc] using e

end CatLib.TraceFourier
