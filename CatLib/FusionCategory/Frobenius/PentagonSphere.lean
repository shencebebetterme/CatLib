/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 23:15:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PentagonAction

/-! # The spherical relation and the three-strand twist on a pentagon -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Pentagon
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {G : Type} [Group G]

namespace Diagram
variable (p : Diagram G)


def pair := p.turn.stepB

theorem pair_b : p.pair.b = p.d*p.b⁻¹*p.a⁻¹ := rfl
theorem pair_e : p.pair.e = p.c*p.e⁻¹*p.a⁻¹ := rfl
theorem pair_a : p.pair.a = p.b := p.two_a
theorem pair_c : p.pair.c = p.e⁻¹*p.b*p.d⁻¹ := p.two_c
theorem pair_d : p.pair.d = p.d := rfl

theorem twice_b : p.pair.pair.b = p.a := by
  rw [pair_b,pair_d,pair_b,pair_a,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv,
    ← mul_assoc,p.da.eq,mul_assoc p.a,← mul_assoc p.d,p.bd.symm.eq]
  group

theorem twice_e : p.pair.pair.e = p.c⁻¹*p.a*p.d⁻¹ := by
  have h := p.rel.inv_inv.eq
  simp only [mul_inv_rev,inv_inv,← mul_assoc] at h
  rw [pair_e,pair_c,pair_e,pair_a]
  calc
    _ = p.e⁻¹*p.a⁻¹*(p.a*p.b*p.d⁻¹*p.a*p.e*p.c⁻¹)*p.b⁻¹ := by group
    _ = _ := by rw [h, mul_assoc _ p.b p.d⁻¹,p.bd.inv_right.eq]; group

theorem triple : p.pair.pair.pair = p.conj p.d := by
  apply Diagram.ext
  · change _ = p.d*p.a*p.d⁻¹
    rw [pair_a,twice_b,p.da.eq,mul_inv_cancel_right]
  · change _ = p.d*p.b*p.d⁻¹
    rw [twice_b,pair_a,p.bd.symm.eq,mul_inv_cancel_right]
  · change _ = p.d*p.c*p.d⁻¹
    rw [pair_c,twice_e,twice_b,pair_d,pair_d,mul_inv_rev,mul_inv_rev,
      inv_inv,inv_inv,mul_assoc p.d _ p.a,mul_assoc p.a⁻¹,p.ac.symm.eq,inv_mul_cancel_left]
  · change p.d = p.d*p.d*p.d⁻¹
    rw [mul_inv_cancel_right]
  · change _ = p.d*p.e*p.d⁻¹
    rw [twice_e,pair_c,pair_a,pair_d,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv,
      mul_assoc p.d _ p.b,mul_assoc p.b⁻¹,p.eb.eq,inv_mul_cancel_left]

def back := p.rot.stepD.stepC

theorem back_b : p.back.b = p.a⁻¹*p.d*p.b⁻¹ := by
  change p.c*p.a⁻¹*p.e⁻¹*p.c⁻¹*(p.b*p.d⁻¹*p.e⁻¹)⁻¹ = _
  rw [p.ac.symm.inv_right.eq,mul_assoc p.a⁻¹ p.c,p.ce.inv_right.eq]
  group

theorem back_d : p.back.d = p.d := by
  change p.b*p.e⁻¹*(p.b*p.d⁻¹*p.e⁻¹)⁻¹ = _
  simp only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]
  rw [← mul_assoc,p.bd.eq,mul_inv_cancel_right]

theorem back_a : p.back.stepB.a = p.a := by
  change p.back.d*p.b⁻¹*p.back.b⁻¹ = _
  rw [back_b,back_d]
  group

theorem sphere : p.rot.stepD.stepC.stepB.turn = p := by
  change p.back.stepB.turn = p
  apply Diagram.ext
  · exact p.back_a
  · change p.back.d*p.back.b⁻¹*p.back.stepB.a⁻¹ = _
    rw [back_b,back_d,back_a,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv,
      ← mul_assoc,p.bd.symm.eq]
    group
  · change p.c*p.a⁻¹*p.e⁻¹*(p.b*p.d⁻¹*p.e⁻¹)⁻¹*p.back.b⁻¹ = _
    rw [back_b]
    group
  · exact p.back_d
  · change p.back.stepB.c*(p.c*p.a⁻¹*p.e⁻¹)⁻¹*p.back.stepB.a⁻¹ = _
    have hc : p.back.stepB.c = p.c := by
      change p.c*p.a⁻¹*p.e⁻¹*(p.b*p.d⁻¹*p.e⁻¹)⁻¹*p.back.b⁻¹ = _
      rw [back_b]
      group
    rw [hc,back_a,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv,← mul_assoc,p.ce.eq,
      mul_assoc p.e p.c,← mul_assoc p.c,p.ac.symm.eq]
    group

end Diagram

end CatLib.Frobenius.Pentagon
