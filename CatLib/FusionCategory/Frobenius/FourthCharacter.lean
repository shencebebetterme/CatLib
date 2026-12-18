/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:58:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalTwistField

/-! # Integral real parts from a local fourth-power condition

Only the central simples restricting to the chosen label enter the trace.
The order of the twist on the rest of the center is immaterial.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "J" => SimpleClass (Center C)
local notation "B" => restrictionCoeff ℂ (Center.forget C)
local notation "R" => ribbonCenterOfSpherical ℂ p hs
local notation "t" => twistScalar ℂ (R)

private theorem fourth_real {z : ℂ} (h : z^4 = 1) : ∃ n : ℤ, z.re = n := by
  rw [show 4 = 2 * 2 by rfl,pow_mul,sq_eq_one_iff] at h
  rcases h with e|e
  · rcases sq_eq_one_iff.mp e with rfl|rfl
    · exact ⟨1,by simp⟩
    exact ⟨-1,by simp⟩
  rw [← Complex.I_sq] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with rfl|rfl <;> exact ⟨0,by simp⟩

theorem fourth_character_re (x : I) (roots : ∀ z ∈ spectrum p hs x, z^4 = 1)
    (χ : GrothendieckRing C →+* ℂ) :
    ∃ n : ℤ, (χ (GrothendieckRing.of x.rep)).re = n := by
  obtain ⟨b,_,period,eq⟩ := character_moment p hs x χ 3
  obtain ⟨z,hz,tr⟩ := finite_order_trace_spectrum _ period
  have trace := tr 1
  simp only [pow_one] at trace
  rw [eq] at trace
  have mass : conj (χ (GrothendieckRing.of x.rep)) = ∑ i, z i := by
    rw [← character_mass x χ, map_sum, ← trace]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : B x j = 0
    · simp [h]
    have pw : t j ^ (3+1) = 1 := roots _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
    rw [pw,mul_one]
  choose n hn using fun i => fourth_real (hz i)
  refine ⟨∑ i, n i,?_⟩
  simpa only [Complex.conj_re,Complex.re_sum,hn,Int.cast_sum] using congrArg Complex.re mass

end CatLib.Frobenius.Tower
