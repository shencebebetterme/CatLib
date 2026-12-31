/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:20:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.ThreePunctures
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.AdicCompletion.Completeness

/-! # Power series parameters on equal-characteristic curves
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open IsLocalRing PowerSeries
variable {k R : Type} [Field k] [CommRing R] [IsLocalRing R] {x : R}

section
variable {f : Polynomial k →+* R}

theorem eval_trunc (h : f Polynomial.X ∈ maximalIdeal R) (n : ℕ) (p : Polynomial k) :
    level R n (f (trunc n (p : PowerSeries k))) = level R n (f p) := by
  have v : Polynomial.X ^ n ∣ (trunc n (p : PowerSeries k)) - p := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i l
    rw [Polynomial.coeff_sub,coeff_trunc,ite_eq_left l,Polynomial.coeff_coe,sub_self]
  obtain ⟨q,e⟩ := v
  apply Ideal.Quotient.eq.mpr
  rw [← map_sub,e,map_mul,map_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow h _)

def truncated (h : f Polynomial.X ∈ maximalIdeal R) (n : ℕ) :
    PowerSeries k →+* R ⧸ maximalIdeal R ^ n where
  toFun x := level R n (f (trunc n x))
  map_zero' := by simp only [map_zero]
  map_add' _ _ := by simp only [map_add]
  map_one' := by
    have e := eval_trunc h n 1
    rw [Polynomial.coe_one,map_one f,map_one (level R n)] at e
    exact e
  map_mul' x y := by
    have e := eval_trunc h n (trunc n x * trunc n y)
    rw [Polynomial.coe_mul,trunc_trunc_mul_trunc,map_mul f,map_mul (level R n)] at e
    exact e

theorem compatible_trunc (h : f Polynomial.X ∈ maximalIdeal R) {m n : ℕ} (l : m ≤ n) :
    (Ideal.Quotient.factorPow (maximalIdeal R) l).comp (truncated h n) = truncated h m := by
  apply RingHom.ext
  intro a
  have e := eval_trunc h m (trunc n a)
  rw [trunc_trunc_of_le _ l] at e
  exact e.symm

theorem series_extension [IsAdicComplete (maximalIdeal R) R] (h : f Polynomial.X ∈ maximalIdeal R) :
    ∃ F : PowerSeries k →+* R, ∀ p : Polynomial k, F p = f p := by
  refine ⟨IsAdicComplete.liftRingHom (maximalIdeal R) (truncated h) (compatible_trunc h),fun p =>
    all_levels fun n => ?_⟩
  unfold level
  rw [IsAdicComplete.mk_liftRingHom]
  exact eval_trunc h n p

end

theorem parameter [IsAdicComplete (maximalIdeal R) R] [Algebra k R] (h : x ∈ maximalIdeal R) :
    ∃ F : PowerSeries k →+* R, F X = x := by
  have e : Polynomial.eval₂RingHom (algebraMap k R) x Polynomial.X = x := by simp
  obtain ⟨F,t⟩ := series_extension (show Polynomial.eval₂RingHom (algebraMap k R) x Polynomial.X ∈
    maximalIdeal R from e.symm ▸ h)
  exact ⟨F,by rw [← Polynomial.coe_X,t,e]⟩

omit [IsLocalRing R] in
theorem parameter_injective [IsDomain R] (F : PowerSeries k →+* R) (a : F X ≠ 0) :
    Injective F := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f e
  by_contra z
  apply mul_ne_zero (pow_ne_zero f.order.toNat a)
    (((isUnit_divided_by_X_pow_order z).map F).ne_zero)
  rw [← map_pow,← map_mul,X_pow_order_mul_divXPowOrder,e]

end CatLib.Frobenius.Deformation
