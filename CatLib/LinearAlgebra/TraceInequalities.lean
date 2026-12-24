/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:21:38 +08:00
-/
module

public import CatLib.LinearAlgebra.SingularExpansion

/-! # Elementary trace inequalities

Use the trace inner product and compression by projections.
A sharp bound for the real part of the pairing also records when
the two vectors coincide.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical ComplexOrder
open Finset
set_option backward.isDefEq.respectTransparency false

/-- The unit phase, choosing one at zero. -/
def unitPhase (z : ℂ) : ℂ := if z = 0 then 1 else z / ‖z‖

theorem norm_unitPhase (z : ℂ) : ‖unitPhase z‖ = 1 := by
  unfold unitPhase
  split
  · exact norm_one
  · rename_i n
    rw [norm_div,Complex.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr n)]

theorem phase_mul (z : ℂ) : unitPhase z * ‖z‖ = z := by
  unfold unitPhase
  split
  · rename_i e; simp [e]
  exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ‹z ≠ 0›))

theorem star_phase_mul (z : ℂ) : star (unitPhase z) * z = ‖z‖ := by
  conv_lhs => rhs; rw [← phase_mul z]
  rw [← mul_assoc,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq,norm_unitPhase,one_pow,Complex.ofReal_one,one_mul]

namespace IsPositiveTrace
variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t)

theorem square_re (ht : IsPositiveTrace t) (x : A) : 0 ≤ (t (star x * x)).re :=
  (Complex.nonneg_iff.mp (ht.square_nonneg x)).1

theorem zero_of_square_re (ht : IsPositiveTrace t) {x : A}
    (h : (t (star x * x)).re = 0) : x = 0 := by
  by_contra n
  obtain ⟨r,p,e⟩ := ht.2.2 x n
  rw [ht.1,e,Complex.ofReal_re] at h
  exact p.ne' h

theorem pair_star (ht : IsPositiveTrace t) (x y : A) :
    t (star y * x) = star (t (star x * y)) := by
  rw [← ht.2.1,star_mul,star_star]

theorem diff_re (ht : IsPositiveTrace t) (x y : A) :
    (t (star (x-y) * (x-y))).re =
      (t (star x*x)).re + (t (star y*y)).re - 2 * (t (star x*y)).re := by
  rw [star_sub,sub_mul,mul_sub,mul_sub,map_sub,map_sub,map_sub,ht.pair_star x y]
  simp only [Complex.sub_re,Complex.star_def,Complex.conj_re]
  ring

theorem re_pair_le (ht : IsPositiveTrace t) (x y : A) :
    2 * (t (star x*y)).re ≤ (t (star x*x)).re + (t (star y*y)).re :=
  sub_nonneg.mp ((ht.diff_re x y) ▸ ht.square_re (x-y))

theorem eq_of_re_pair (ht : IsPositiveTrace t) {x y : A}
    (h : (t (star x*x)).re + (t (star y*y)).re ≤ 2 * (t (star x*y)).re) : x = y := by
  apply sub_eq_zero.mp
  exact ht.zero_of_square_re ((ht.diff_re _ _).trans (sub_eq_zero.mpr
    (le_antisymm h (ht.re_pair_le _ _))))

theorem norm_pair_le (ht : IsPositiveTrace t) (x y : A) :
    2 * ‖t (star x*y)‖ ≤ (t (star x*x)).re + (t (star y*y)).re := by
  let z := unitPhase (t (star x*y))
  have e : star z * z = 1 := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
      show ‖z‖ = 1 from norm_unitPhase _,one_pow,Complex.ofReal_one]
  have h := ht.re_pair_le (z • x) y
  rw [star_smul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,e,one_smul,
    map_smul,smul_eq_mul,show star z * t _ = _ from star_phase_mul _,Complex.ofReal_re] at h
  exact h

theorem compression_le (ht : IsPositiveTrace t) {p : A} (hp : IsStarProjection p) (x : A) :
    (t (star x * p * x)).re ≤ (t (star x * x)).re := by
  have h := ht.square_re ((1-p)*x)
  rw [star_mul,star_sub,star_one,show star p = _ from hp.isSelfAdjoint,
    mul_assoc,← mul_assoc (1-p),show (1-p)*(1-p) = 1-p by
      rw [sub_mul,one_mul,mul_sub,mul_one,hp.isIdempotentElem.eq,sub_self,sub_zero],
    sub_mul,one_mul,mul_sub,← mul_assoc (star x) p,map_sub,Complex.sub_re] at h
  exact sub_nonneg.mp h

theorem projected_pair (ht : IsPositiveTrace t) {x y : A}
    (hx : x * star x * x = x) (hy : IsStarProjection (star y * y)) :
    ‖t (star x * y)‖ ≤ (t (star x * x)).re := by
  let p := star x * x
  have sp : star p = p := by simp [p]
  have pp : p*p = p := by unfold p; rw [← mul_assoc,mul_assoc (star x),mul_assoc,hx]
  have e : t (star x * (y*p)) = t (star x * y) := by
    rw [← mul_assoc,ht.1,← mul_assoc p,show p * star x = star x by
      simpa only [star_mul,star_star,mul_assoc,p] using congrArg star hx]
  have h := ht.norm_pair_le x (y*p)
  rw [e,star_mul,sp,← mul_assoc,mul_assoc p (star y)] at h
  have q := ht.compression_le hy p
  rw [sp,pp] at q
  change 2 * _ ≤ (t p).re + _ at h
  change _ ≤ (t p).re
  linarith

end IsPositiveTrace
end CatLib
