/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:40:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InertiaPrimitive

/-! # Adding commuting finite-order motions to an affine fixed point -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open groupCohomology TwistQuotient
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [Group G] {A : Rep.{0} ℂ G} (b : cocycles₁ A)
    {r : ℕ} (hr : 0 < r)

include hr in
theorem add_frame {g : G} (hg : g ^ r = 1) (x : A) :
    ∃ y : A, g ∈ fixesNegative b y ∧
      ∀ a ∈ fixesNegative b x, Commute a g → a ∈ fixesNegative b y := by
  let c : cocycles₁ A := ⟨fun a => b a - (A.ρ a x - x),
    (mem_cocycles₁_iff _).mpr fun a d => by
      rw [(mem_cocycles₁_iff b).mp b.2,map_mul,Module.End.mul_apply,map_sub,map_sub]
      abel⟩
  let z := primitive c r g
  have eq (a) : a ∈ fixesNegative c z → a ∈ fixesNegative b (z+x) := by
    intro h
    change A.ρ a z - z = b a - (A.ρ a x - x) at h
    change A.ρ a (z+x) - (z+x) = b a
    rw [map_add,add_sub_add_comm,h,sub_add_cancel]
  refine ⟨z+x,eq g (primitive_eq c hr hg),fun a ha h => eq a ?_⟩
  have hz : c a = 0 := sub_eq_zero.mpr (Eq.symm ha)
  have he (i : ℕ) : A.ρ a (c (g ^ i)) = c (g ^ i) := by
    have H := congrArg (fun t => c t) (h.pow_right i).eq
    rwa [(mem_cocycles₁_iff c).mp c.2,(mem_cocycles₁_iff c).mp c.2,hz,map_zero,zero_add,add_zero] at H
  change A.ρ a (primitive c r g) - primitive c r g = c a
  simp only [primitive,map_smul,map_neg,map_sum,he,sub_self,hz]

include hr in
/-- The criterion compares two lifts of the same pair of generators.
No order or commutation condition is imposed on the original pair. -/
theorem adjust_pair {g h : G} (u v : G) (hu : u ^ r = 1) (hv : v ^ r = 1)
    (uv : Commute u v) (gu : Commute g u) (gv : Commute g v)
    (hu' : Commute h u) (hv' : Commute h v)
    (e : ∃ x, g ∈ fixesNegative b x ∧ h ∈ fixesNegative b x) :
    ∃ x, g * u ∈ fixesNegative b x ∧ h * v ∈ fixesNegative b x := by
  obtain ⟨x,hx,kx⟩ := e
  obtain ⟨y,uy,fy⟩ := add_frame b hr hu x
  obtain ⟨z,vz,fz⟩ := add_frame b hr hv y
  exact ⟨z,(fixesNegative b z).mul_mem (fz g (fy g hx gu) gv) (fz u uy uv),
    (fixesNegative b z).mul_mem (fz h (fy h kx hu') hv') vz⟩
include hr in
theorem adjust_pair_iff {g h : G} (u v : G) (hu : u ^ r = 1) (hv : v ^ r = 1)
    (uv : Commute u v) (gu : Commute g u) (gv : Commute g v)
    (hu' : Commute h u) (hv' : Commute h v) :
    (∃ x, g * u ∈ fixesNegative b x ∧ h * v ∈ fixesNegative b x) ↔
      ∃ x, g ∈ fixesNegative b x ∧ h ∈ fixesNegative b x := by
  refine ⟨?_,adjust_pair b hr u v hu hv uv gu gv hu' hv'⟩
  intro hxy
  have h := adjust_pair b hr u⁻¹ v⁻¹ (by rw [inv_pow,hu,inv_one])
    (by rw [inv_pow,hv,inv_one]) uv.inv_left.inv_right
    (gu.mul_left (Commute.refl u)).inv_right (gv.mul_left uv).inv_right
    (hu'.mul_left uv.symm).inv_right (hv'.mul_left (Commute.refl v)).inv_right hxy
  simpa only [mul_inv_cancel_right] using h
end CatLib.Frobenius.Boundary
