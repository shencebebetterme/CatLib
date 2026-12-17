/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 23:08:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PentagonDiagram

/-! # Rotation of the five diagonal entries by adjacent half twists -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Pentagon
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {G : Type} [Group G]

namespace Diagram
variable (p : Diagram G)

def stepB := p.rot.turn.rot.rot.rot.rot
def stepC := p.rot.rot.turn.rot.rot.rot
def stepD := p.rot.rot.rot.turn.rot.rot
def stepE := p.rot.rot.rot.rot.turn.rot

theorem swap_far : p.turn.stepC = p.stepC.turn := by
  have t := mul_right_cancel (show (p.d*p.b⁻¹*p.a⁻¹*(p.c*p.e⁻¹))*p.a⁻¹ =
    (p.c*p.e⁻¹*p.a⁻¹*(p.d*p.b⁻¹))*p.a⁻¹ from by
      simpa only [mul_assoc] using p.rel.eq)
  have h : p.c*p.e⁻¹ * (p.b*p.d⁻¹*p.a) = p.a*p.d⁻¹*p.b * (p.c*p.e⁻¹) := by
    calc
      _ = p.c*p.e⁻¹ * (p.a⁻¹*p.d*p.b⁻¹)⁻¹ := by group
      _ = (p.d*p.b⁻¹*p.a⁻¹)⁻¹ * (p.c*p.e⁻¹) := by
        apply mul_left_cancel (a := p.d*p.b⁻¹*p.a⁻¹)
        rw [mul_inv_cancel_left,← mul_assoc,t]
        group
      _ = _ := by rw [mul_inv_rev,mul_inv_rev,inv_inv,inv_inv,p.bd.inv_right.eq,← mul_assoc p.a p.d⁻¹]
  apply Diagram.ext <;> try rfl
  change p.c*p.e⁻¹*p.a⁻¹*(p.d*p.b⁻¹*p.a⁻¹)⁻¹*(p.c)⁻¹ =
    p.a*p.d⁻¹*p.c⁻¹*(p.e*p.b⁻¹*p.c⁻¹)⁻¹*p.a⁻¹
  calc
    _ = (p.c*p.e⁻¹ * (p.b*p.d⁻¹*p.a))*p.a⁻¹*p.c⁻¹ := by group
    _ = _ := by
      rw [h,← p.ce.inv_right.symm.eq]
      rw [mul_assoc _ p.a⁻¹ p.c⁻¹,show p.a⁻¹*p.c⁻¹ = p.c⁻¹*p.a⁻¹ from p.ac.inv_inv.eq]
      group

theorem two_a : p.turn.stepB.a = p.b := by
  change p.d*p.a⁻¹*(p.d*p.b⁻¹*p.a⁻¹)⁻¹ = _
  simp only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]
  rw [← mul_assoc,p.bd.symm.eq,mul_inv_cancel_right]

theorem two_c : p.turn.stepB.c = p.e⁻¹*p.b*p.d⁻¹ := by
  change p.c*p.e⁻¹*p.a⁻¹*p.c⁻¹*(p.d*p.b⁻¹*p.a⁻¹)⁻¹ = _
  rw [p.ce.inv_right.eq,mul_assoc p.e⁻¹ p.c,p.ac.symm.inv_right.eq]
  group

theorem three_b : p.turn.stepB.stepC.b = p.c := by
  change p.c*p.e⁻¹*p.a⁻¹*(p.d*p.b⁻¹*p.a⁻¹)⁻¹*p.turn.stepB.c⁻¹ = _
  rw [two_c]
  group

theorem three_d : p.turn.stepB.stepC.d = p.e := by
  change p.turn.stepB.a*p.d⁻¹*p.turn.stepB.c⁻¹ = _
  rw [two_a,two_c]
  group

theorem cycle : p.turn.stepB.stepC.stepD = p.rot := by
  apply Diagram.ext
  · exact p.two_a
  · exact p.three_b
  · change p.turn.stepB.a*p.turn.stepB.c⁻¹*p.turn.stepB.stepC.d⁻¹ = p.d
    rw [two_a,two_c,three_d]
    simp only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel,mul_one]
    rw [← mul_assoc,p.bd.eq,mul_inv_cancel_right]
  · exact p.three_d
  · change p.turn.stepB.stepC.b*(p.c*p.e⁻¹*p.a⁻¹)⁻¹*p.turn.stepB.stepC.d⁻¹ = p.a
    rw [three_b,three_d,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv,← mul_assoc,
      p.ac.symm.eq,mul_assoc p.a,← mul_assoc p.c,p.ce.eq]
    group

end Diagram

end CatLib.Frobenius.Pentagon
