/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:20:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TriangleMap

/-! # The three power relations characterize four-point homomorphisms -/

@[expose] public section
namespace CatLib.Frobenius.Sphere
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false

theorem projection_period {n : ℕ} (r : ℕ) (L : Subgroup (GroupOn n)) (g : L)
    (h : DiskTwist g.val) : projection r L g ^ r = 1 := by
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  by_cases ho : OuterTwist g.val
  · exact (relations r L).pow_mem (kill_outer r L g ho) _
  · apply Subgroup.subset_normalClosure
    exact ⟨g,h,show g ^ exponent r L g = g ^ r by rw [exponent,ite_eq_right ho]⟩

namespace Four
variable (r : ℕ)

theorem third_period : (zero r * one r)^r = 1 := by
  let P := (endpointPerm 4).ker
  let u : P := ⟨b^2,(disk ⟨1,by decide⟩).pure⟩
  let v : P := ⟨a^2,(disk ⟨0,by decide⟩).pure⟩
  have h : DiskTwist (a⁻¹*b^2*a) := by
    simpa only [inv_inv] using (disk ⟨1,by decide⟩).conjugate a⁻¹
  let w : P := ⟨_,h.pure⟩
  have ho : OuterTwist (u*v*w).val := by
    change OuterTwist (b^2*a^2*(a⁻¹*b^2*a))
    rw [show b^2*a^2*(a⁻¹*b^2*a) = b^2*(a*b^2*a) by group]
    exact other_end
  have eq : projection r P (u*v*w) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (kill_outer r P _ ho)
  rw [map_mul,map_mul] at eq
  change (projection r P u * projection r P v)^r = 1
  rw [eq_inv_of_mul_eq_one_left eq,inv_pow,projection_period r P w h,inv_one]

theorem triangle_iff {G : Type*} [Group G] (x y : G) :
    (∃ f : Ordered r 4 →* G, f (zero r) = x ∧ f (one r) = y) ↔
    x^r = 1 ∧ y^r = 1 ∧ (x*y)^r = 1 := by
  constructor
  · rintro ⟨f,rfl,rfl⟩
    refine ⟨?_,?_,?_⟩
    · rw [← map_pow,zero,pair_period,map_one]
    · rw [← map_pow,one,pair_period,map_one]
    · rw [← map_mul,← map_pow,third_period,map_one]
  · rintro ⟨hx,hy,hxy⟩
    exact (hom_of_triangle _ _ hx hy hxy).exists

end Four
end CatLib.Frobenius.Sphere
