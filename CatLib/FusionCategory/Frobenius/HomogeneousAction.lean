/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 23:43:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineImage

/-! # Homogeneous coordinates for the affine cocycle action -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.AffineImage
open Boundary groupCohomology TwistQuotient Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {G H : Type} [Group G] [Group H] {B : Rep.{0} ℂ G} (b : cocycles₁ B)

/-- The slice of last coordinate one carries the affine action. -/
def homogeneous : Representation ℂ G (B × ℂ) where
  toFun g := {
    toFun v := (B.ρ g v.1 - v.2 • b g,v.2)
    map_add' := by
      intro v w
      simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul,Prod.mk_add_mk,add_sub_add_comm]
    map_smul' := by
      intro a v
      simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,map_smul,smul_sub,
        smul_smul,smul_eq_mul,Prod.smul_mk] }
  map_one' := LinearMap.ext fun v => by
    change (B.ρ 1 v.1 - v.2 • b 1,v.2) = v
    rw [map_one,End.one_apply,cocycles₁_map_one,smul_zero,sub_zero]
  map_mul' g h := LinearMap.ext fun v => by
    change (B.ρ (g*h) v.1 - v.2 • b (g*h),v.2) =
      (B.ρ g (B.ρ h v.1 - v.2 • b h) - v.2 • b g,v.2)
    rw [map_mul,End.mul_apply,(mem_cocycles₁_iff b).mp b.2,smul_add,map_sub,map_smul]
    congr 1
    abel

theorem zero_iff (g : G) (x : B) :
    (homogeneous b g - 1 : End ℂ (B × ℂ)) (x,1) = 0 ↔ B.ρ g x - x = b g := by
  rw [LinearMap.sub_apply,End.one_apply,sub_eq_zero]
  change (B.ρ g x - (1 : ℂ) • b g,(1 : ℂ)) = (x,1) ↔ _
  rw [one_smul,Prod.mk.injEq,eq_self,and_true,sub_eq_iff_eq_add,sub_eq_iff_eq_add,add_comm]

theorem same {g h : G} : homogeneous b g = homogeneous b h ↔ send b g = send b h := by
  have e (x : G) (v : B) :
      (homogeneous b x (v,1)).1 = motion b (send b x) v := by
    change B.ρ x v - (1 : ℂ) • b x = B.ρ x v - b x
    rw [one_smul]
  constructor
  · intro eq
    apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      apply LinearMap.ext
      intro v
      have t := congrArg (fun f : End ℂ (B × ℂ) => (f (v,0)).1) eq
      change B.ρ g v - (0 : ℂ) • b g = B.ρ h v - (0 : ℂ) • b h at t
      rw [zero_smul,zero_smul,sub_zero,sub_zero] at t
      exact t
    · apply Equiv.ext
      intro v
      change motion b (send b g) v = motion b (send b h) v
      rw [← e,← e,eq]
  intro eq
  have l : B.ρ g = B.ρ h := congrArg (linear b) eq
  have a : b g = b h := by
    have q := congrArg (fun t => motion b t 0) eq
    simpa only [send_apply,map_zero,zero_sub,neg_inj] using q
  apply LinearMap.ext
  intro v
  change (B.ρ g v.1 - v.2 • b g,v.2) = (B.ρ h v.1 - v.2 • b h,v.2)
  rw [l,a]

end CatLib.Frobenius.External.AffineImage
