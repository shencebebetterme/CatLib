/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:08:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteRestriction

/-! # Canonical primitives for finite inertia -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open groupCohomology

variable {G : Type} [Group G] {A : Rep.{0} ℂ G}
    (b : cocycles₁ A) {r : ℕ}

/-- The negative of the barycenter of the orbit of zero for the affine action. -/
def primitive (r : ℕ) (g : G) : A :=
  (r : ℂ)⁻¹ • -(∑ i ∈ Finset.range r, b (g^i))

theorem primitive_eq (hr : 0 < r) {g : G} (hg : g^r = 1) :
    A.ρ g (primitive b r g) - primitive b r g = b g := by
  let t := ∑ i ∈ Finset.range r, b (g^i)
  have hs : (∑ i ∈ Finset.range r, b (g^(i+1))) = t := by
    have h := Finset.sum_range_sub (fun i => b (g^i)) r
    rw [Finset.sum_sub_distrib,hg,pow_zero,sub_self,sub_eq_zero] at h
    exact h
  have e : A.ρ g t = t - (r : ℂ) • b g := by
    have step (i : ℕ) : A.ρ g (b (g^i)) = b (g^(i+1)) - b g := by
      rw [pow_succ',(mem_cocycles₁_iff b).mp b.2,add_sub_cancel_right]
    change A.ρ g (∑ i ∈ Finset.range r, b (g^i)) = _
    simp only [map_sum,step,Finset.sum_sub_distrib,hs,Finset.sum_const,Finset.card_range,
      Nat.cast_smul_eq_nsmul]
  change A.ρ g ((r : ℂ)⁻¹ • -t) - (r : ℂ)⁻¹ • -t = _
  rw [map_smul,map_neg,e,neg_sub,← smul_sub,sub_neg_eq_add,sub_add_cancel,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr hr.ne')]

theorem primitive_natural {H : Type} [Group H] {B : Rep.{0} ℂ H} (c : cocycles₁ B)
    (u : A →ₗ[ℂ] B) (f : G →* H) (h : ∀ g, u (b g) = c (f g)) (r : ℕ) (g : G) :
    u (primitive b r g) = primitive c r (f g) := by
  simp only [primitive,map_smul,map_neg,map_sum,h,map_pow]

/-- The averaged primitive pairs to zero against every invariant vector
of the dual representation. -/
theorem primitive_annihilates (hr : 0 < r) {g : G} (hg : g^r = 1)
    (ℓ : A →ₗ[ℂ] ℂ) (fixed : ∀ v, ℓ (A.ρ g v) = ℓ v) : ℓ (primitive b r g) = 0 := by
  have hz : ℓ (b g) = 0 := by
    rw [← primitive_eq b hr hg,map_sub,fixed,sub_self]
  have hi (i : ℕ) : ℓ (b (g^i)) = 0 := by
    induction i with
    | zero => rw [pow_zero,cocycles₁_map_one,map_zero]
    | succ i ih =>
      rw [pow_succ',(mem_cocycles₁_iff b).mp b.2,map_add,fixed,ih,hz,zero_add]
  simp [primitive,map_sum,hi]

end CatLib.Frobenius.Boundary
