/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:41:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TwistQuotient
import Mathlib.Tactic.Abel

/-! # The two inertia loops of the four-point interval

If the endpoint values are fixed by the corresponding inertia loops
and the period is their difference, the affine action has a common
fixed point. Additional frame rotations are allowed among the generators.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.TwistQuotient
open groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] {A : Rep.{u} k G}

/-- Stabilizer of the negative of a candidate primitive. -/
def fixesNegative (b : cocycles₁ A) (x : A) : Subgroup G where
  carrier := {g | A.ρ g x - x = b g}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change A.ρ g x - x = b g at hg
    change A.ρ h x - x = b h at hh
    change A.ρ (g*h) x - x = b (g*h)
    rw [(mem_cocycles₁_iff b).mp b.2, ← hh, ← hg, map_sub, map_mul, Module.End.mul_apply]
    abel
  inv_mem' := by
    intro g hg
    change A.ρ g x - x = b g at hg
    change A.ρ g⁻¹ x - x = b g⁻¹
    have h := cocycles₁_map_inv b g⁻¹
    rw [inv_inv, ← hg, map_sub, ← Module.End.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, Module.End.one_apply] at h
    exact neg_injective (by rw [neg_sub, h])

theorem coboundary_on_generators (b : cocycles₁ A) (x : A) (S : Set G)
    (gen : Subgroup.closure S = ⊤) (hx : ∀ g ∈ S, A.ρ g x - x = b g) :
    H1π A b = 0 := by
  have top : ⊤ ≤ fixesNegative b x := by
    rw [← gen, Subgroup.closure_le]
    exact fun g hg => hx g hg
  exact (H1π_eq_zero_iff b).mpr ⟨x, funext fun g => top (Subgroup.mem_top g)⟩

theorem interval_class_zero (b : cocycles₁ A) (g₀ g₁ : G) (frames : Set G)
    (gen : Subgroup.closure (insert g₀ (insert g₁ frames)) = ⊤)
    (triv : frames ⊆ kernel b)
    (P₀ P₁ ξ : A) (e : ξ = P₁ - P₀)
    (h₀ : A.ρ g₀ P₀ = P₀) (h₁ : A.ρ g₁ P₁ = P₁)
    (b₀ : b g₀ = 0) (b₁ : b g₁ = ξ - A.ρ g₁ ξ) :
    H1π A b = 0 := by
  apply coboundary_on_generators b P₀ _ gen
  rintro g (rfl | rfl | hg)
  · rw [b₀, h₀, sub_self]
  · rw [b₁, e, map_sub, h₁]
    abel
  · obtain ⟨r,t⟩ := triv hg
    rw [r, t, Module.End.one_apply, sub_self]

end CatLib.Frobenius.TwistQuotient
