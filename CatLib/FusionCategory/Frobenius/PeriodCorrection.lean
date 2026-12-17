/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:32:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FivePeriods

/-! # Endpoint corrections in the original fiber -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open ArtinBraid ColoredBraid groupCohomology Boundary Sphere
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I : Type} [Fintype I] {J : Type*} [Fintype J] (τ : I ≃ J)
    {n r : ℕ} {w : Fin n → J} {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Colored r w) V)
    (N : Normalizations τ σ) (b : cocycles₁ (Rep.of σ.dual))

local notation "A" => Rep.of σ.dual
local notation "G" => Colored r w

section
variable {H : Type} [Group H] {D : Rep.{0} ℂ H} (c : cocycles₁ D)
    {g X Y : H}

theorem change_primitive (e : g * X = Y * g) (v : D) (hv : D.ρ Y v - v = c Y) :
    D.ρ X (D.ρ g⁻¹ v - c (g⁻¹)) - (D.ρ g⁻¹ v - c (g⁻¹)) = c X := by
  have h : X * g⁻¹ = g⁻¹ * Y := by
    rw [mul_inv_eq_iff_eq_mul,mul_assoc,← e,inv_mul_cancel_left]
  have he := congrArg (fun t => c t) h
  rw [(mem_cocycles₁_iff c).mp c.2,(mem_cocycles₁_iff c).mp c.2,← hv,map_sub] at he
  rw [map_sub,← Module.End.mul_apply,← map_mul,h,map_mul,Module.End.mul_apply]
  exact sub_eq_iff_eq_add.mpr (by rw [← add_left_cancel_iff (a := D.ρ X (c g⁻¹)),← add_assoc,he]; abel)

end

variable {τ σ N b} {z : V} {X Y : Colored r w} {t : ℂ}

/-- The discrepancy from the averaged primitives is supported on the two
fixed spaces. This holds independently of how the projections were chosen. -/
theorem Reads.correction (h : Reads τ σ N b z X Y t) (hr : 0 < r)
    (hx : X^r = 1) (hy : Y^r = 1) :
    ∃ U B : Module.Dual ℂ V, σ.dual X U = U ∧ σ.dual Y B = B ∧
      t = (primitive b r X - primitive b r Y + (U - B) : Module.Dual ℂ V) z := by
  obtain ⟨p,g,eg,eg',ht⟩ := h
  obtain ⟨x,y,h₀,h₁,eq⟩ := (N _ _ _ _ p.active).endpoints hr (restrict b (p.loop τ))
  have hX := change_primitive b eg x h₀
  have hY := change_primitive b eg' y h₁
  let U := σ.dual g⁻¹ x - b (g⁻¹) - primitive b r X
  let B := σ.dual g⁻¹ y - b (g⁻¹) - primitive b r Y
  refine ⟨U,B,?_,?_,?_⟩
  · exact sub_eq_zero.mp (show (A).ρ X U - U = 0 by
      unfold U
      rw [map_sub,sub_sub_sub_comm,hX,primitive_eq b hr hx,sub_self])
  · exact sub_eq_zero.mp (show (A).ρ Y B - B = 0 by
      unfold B
      rw [map_sub,sub_sub_sub_comm,hY,primitive_eq b hr hy,sub_self])
  · have e : (primitive b r X - primitive b r Y + (U - B) : Module.Dual ℂ V) =
        σ.dual g⁻¹ (x-y) := by
      rw [map_sub]
      unfold U B
      abel
    rw [e,← eq,ht]
    rw [Representation.dual_apply,inv_inv]
    rfl

end CatLib.Frobenius.Disk
