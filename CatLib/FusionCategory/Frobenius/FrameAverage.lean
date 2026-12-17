/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:01:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExchangePeriods
public import CatLib.FusionCategory.Frobenius.FourFrames

/-! # Averaging a linear and an affine action over a full turn -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere.Four
open Representation Boundary groupCohomology TwistQuotient
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G : Type} [Group G] {r : ℕ} (D : Rep.{0} ℂ G)
    (b : cocycles₁ D) {u v : G}

def mean (r : ℕ) (u : G) : Module.End ℂ D :=
  (r : ℂ)⁻¹ • ∑ i ∈ Finset.range r, D.ρ (u^i)

theorem mean_apply (x : D) : mean D r u x =
    (r : ℂ)⁻¹ • ∑ i ∈ Finset.range r, D.ρ (u^i) x := by
  simp only [mean,LinearMap.smul_apply,LinearMap.sum_apply]

theorem mean_shift (hu : u^r = 1) (x : D) : mean D r u (D.ρ u x) = mean D r u x := by
  have h := Finset.sum_range_sub (fun i => D.ρ (u^i) x) r
  rw [Finset.sum_sub_distrib,hu,pow_zero,sub_self,sub_eq_zero] at h
  rw [mean_apply,mean_apply]
  simp only [← Module.End.mul_apply,← map_mul,← pow_succ,h]

theorem mean_fixes (hr : 0 < r) {x : D} (h : D.ρ u x = x) : mean D r u x = x := by
  have e (i : ℕ) : D.ρ (u^i) x = x := by
    induction i with
    | zero => rw [pow_zero,map_one,Module.End.one_apply]
    | succ i ih => rw [pow_succ,map_mul,Module.End.mul_apply,h,ih]
  have ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  simp only [mean_apply,e,Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ ne]

theorem mean_comm (r : ℕ) (h : Commute v u) (x : D) :
    mean D r u (D.ρ v x) = D.ρ v (mean D r u x) := by
  rw [mean_apply,mean_apply]
  simp only [map_smul,map_sum,← Module.End.mul_apply,← map_mul,
    fun i => (h.pow_right i).eq]

theorem mean_turn (hr : 0 < r) (hu : u^r = 1) : mean D r u (b u) = 0 := by
  rw [← primitive_eq b hr hu,map_sub,mean_shift _ hu,sub_self]

theorem mean_cocycle (hr : 0 < r) (h : Commute v u) :
    mean D r u (b v) - b v = D.ρ v (-primitive b r u) - (-primitive b r u) := by
  have e (i : ℕ) : D.ρ (u^i) (b v) = D.ρ v (b (u^i)) + b v - b (u^i) := by
    have eq := congrArg (fun g => b g) (h.pow_right i).eq.symm
    rw [(mem_cocycles₁_iff b).mp b.2,(mem_cocycles₁_iff b).mp b.2] at eq
    exact eq_sub_iff_add_eq.mpr eq
  have ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  simp only [mean_apply,e,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_range,← Nat.cast_smul_eq_nsmul ℂ,smul_sub,smul_add,inv_smul_smul₀ ne,
    primitive,smul_neg,neg_neg,map_smul,map_sum]
  abel

end CatLib.Frobenius.Sphere.Four
