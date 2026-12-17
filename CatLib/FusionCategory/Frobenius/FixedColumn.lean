/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:42:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskPeriod

/-! # Constant columns in a quotient of the four-point fiber

A fixed quotient column need not have a specified invariant lift.
Split off the covectors which are constant along the orbit of any
lift and test the period on this summand.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere.Four
open groupCohomology Boundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {r : ℕ} {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ G V) (f : Ordered r 4 →* G)
local notation "A" => pull (Rep.of σ.dual) f

/-- Covectors constant on the full orbit of v. -/
def constantOrbit (v : V) : Subrepresentation (A).ρ where
  toSubmodule := {
    carrier := {ξ | ∀ g, ξ (σ (f g) v) = ξ v}
    zero_mem' := fun _ => rfl
    add_mem' := by
      intro x y hx hy g
      change x _ + y _ = x _ + y _
      rw [hx g,hy g]
    smul_mem' := by
      intro c x hx g
      change c • x _ = c • x _
      rw [hx g] }
  apply_mem_toSubmodule := by
    intro a x hx g
    change x (σ (f a)⁻¹ (σ (f g) v)) = x (σ (f a)⁻¹ v)
    rw [← Module.End.mul_apply,← map_mul,← map_inv,← map_mul]
    exact (hx _).trans (hx _).symm

theorem period_zero_of_orbit
    (N : Normalization A) (ss : (A).ρ.IsSemisimpleRepresentation)
    (b : cocycles₁ (Rep.of σ.dual)) (v : V)
    (h : ∀ g, N.period (restrict b f) (σ (f g) v) = N.period (restrict b f) v) :
    N.period (restrict b f) v = 0 := by
  let K := constantOrbit σ f v
  obtain ⟨p,hp,he⟩ := Constituent.split ss K
  let ℓ : A →ₗ[ℂ] ℂ := (Module.Dual.eval ℂ V v).comp (K.toSubmodule.subtype.comp p)
  have fixed (g : Ordered r 4) (x : A) : ℓ ((A).ρ g x) = ℓ x := by
    change (p ((A).ρ g x)).val v = (p x).val v
    rw [he]
    change (p x).val (σ (f g)⁻¹ v) = (p x).val v
    rw [← map_inv]
    exact (p x).property _
  have hz := N.constant ss ℓ fixed (restrict b f)
  change (p (N.period (restrict b f))).val v = 0 at hz
  rw [hp ⟨_,h⟩] at hz
  exact hz

variable (q : V → W) (w : W)

/-- Setwise stabilizer of the fiber of a map. -/
def atColumn : Subgroup (Ordered r 4) where
  carrier := {g | ∀ x, q (σ (f g) x) = w ↔ q x = w}
  one_mem' := by intro x; rw [map_one,map_one,Module.End.one_apply]
  mul_mem' := by
    intro a b ha hb x
    rw [map_mul,map_mul,Module.End.mul_apply]
    exact (ha _).trans (hb _)
  inv_mem' := by
    intro a ha x
    have h := (ha (σ (f a⁻¹) x)).symm
    rwa [← Module.End.mul_apply,← map_mul,← map_mul,mul_inv_cancel,map_one,map_one,
      Module.End.one_apply] at h

/-- It is enough that the fiber is preserved by both endpoint loops. -/
theorem quotient_zero
    (N : Normalization A) (ss : (A).ρ.IsSemisimpleRepresentation)
    (b : cocycles₁ (Rep.of σ.dual)) (v : V) (hv : q v = w)
    (h₀ : ∀ x, q (σ (f (zero r)) x) = w ↔ q x = w)
    (h₁ : ∀ x, q (σ (f (one r)) x) = w ↔ q x = w)
    (η : W → ℂ) (desc : ∀ x, η (q x) = N.period (restrict b f) x) : η w = 0 := by
  have le : ⊤ ≤ atColumn σ f q w := by
    rw [← generate r,Subgroup.closure_le]
    rintro _ (rfl|rfl|h)
    · exact h₀
    · exact h₁
    · exact h.elim
  rw [← hv,desc]
  apply period_zero_of_orbit σ f N ss b v
  intro g
  have hg : g ∈ atColumn σ f q w := le (Subgroup.mem_top g)
  rw [← desc,← desc,(hg v).mpr hv,hv]

end CatLib.Frobenius.Sphere.Four
