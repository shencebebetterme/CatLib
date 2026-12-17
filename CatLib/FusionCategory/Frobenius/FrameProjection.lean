/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:02:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrameAverage

/-! # A common change of affine origin for two commuting framing corrections -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere.Four
open Representation Boundary groupCohomology TwistQuotient
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G : Type} [Group G] {r : ℕ} (D : Rep.{0} ℂ G)
    (b : cocycles₁ D) {u v : G}

variable {f : Ordered r 4 →* G}

structure FrameProjection (f : Ordered r 4 →* G) (u v : G) where
  p : Module.End ℂ D
  z : D
  comm : ∀ g x, p (D.ρ (f g) x) = D.ρ (f g) (p x)
  shift : ∀ a, a = u ∨ a = v → ∀ x, p (D.ρ a x) = p x
  fixes : ∀ x, D.ρ u x = x → D.ρ v x = x → p x = x
  kill : ∀ a, a = u ∨ a = v → p (b a) = 0
  offset : ∀ g, p (b (f g)) - b (f g) = D.ρ (f g) z - z

def projectionOfFrames (hr : 0 < r) (h : Frames f u v) : FrameProjection D b f u v where
  p := (mean D r v).comp (mean D r u)
  z := mean D r v (-primitive b r u) + -primitive b r v
  comm g x := by
    simp only [LinearMap.comp_apply,mean_comm D r (h.fst g),mean_comm D r (h.snd g)]
  shift a ha x := by
    rcases ha with rfl|rfl
    · simp only [LinearMap.comp_apply,mean_shift D h.left]
    · simp only [LinearMap.comp_apply,mean_comm D r h.commute.symm,mean_shift D h.right]
  fixes x hx hy := by
    rw [LinearMap.comp_apply,mean_fixes D hr hx,mean_fixes D hr hy]
  kill a ha := by
    rcases ha with rfl|rfl
    · rw [LinearMap.comp_apply,mean_turn D b hr h.left,map_zero]
    · have e := mean_cocycle D b hr h.commute.symm
      rw [LinearMap.comp_apply,sub_eq_iff_eq_add.mp e,map_add,
        map_sub,mean_shift D h.right,sub_self,mean_turn D b hr h.right,add_zero]
  offset g := by
    have e := congrArg (mean D r v) (mean_cocycle D b hr (h.fst g))
    rw [map_sub,map_sub,mean_comm D r (h.snd g)] at e
    rw [LinearMap.comp_apply,map_add,add_sub_add_comm,← e,← mean_cocycle D b hr (h.snd g),
      sub_add_sub_cancel]

namespace FrameProjection
variable {D b} (P : FrameProjection D b f u v) {m a k : G} (g : Ordered r 4)
    (hk : k = u ∨ k = v) (he : a * m = f g * k * a)

include hk he in
theorem linear (x : D) : (P.p.comp (D.ρ a)) (D.ρ m x) = D.ρ (f g) (P.p.comp (D.ρ a) x) := by
  rw [LinearMap.comp_apply,← Module.End.mul_apply (D.ρ a),← map_mul,he,mul_assoc,map_mul,
    Module.End.mul_apply,P.comm,map_mul,Module.End.mul_apply,P.shift _ hk,LinearMap.comp_apply]

include hk he in
theorem affine : (P.p.comp (D.ρ a)) (b m) - b (f g) =
    D.ρ (f g) (P.z + P.p (b a)) - (P.z + P.p (b a)) := by
  rw [mul_assoc] at he
  have h := congrArg (fun t => P.p (b t)) he
  rw [(mem_cocycles₁_iff b).mp b.2,(mem_cocycles₁_iff b).mp b.2,
    (mem_cocycles₁_iff b).mp b.2,map_add,map_add,P.comm,map_add,P.shift _ hk,P.kill _ hk,
    add_zero] at h
  rw [LinearMap.comp_apply,← add_sub_cancel_right (P.p (D.ρ a (b m))) (P.p (b a)),h,
    map_add,add_sub_add_comm,← P.offset]
  abel

end FrameProjection

end CatLib.Frobenius.Sphere.Four
