/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:52:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketDistributivity
public import CatLib.FusionCategory.Frobenius.FrameAverage

/-! # Averaging a local primitive over two incident twists -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000


open Sphere.Four (mean mean_comm mean_fixes mean_shift mean_apply)

section
variable {G : Type} [Group G] {B : Rep.{0} ℂ G} {b : cocycles₁ B} {r : ℕ} {g h : G}

theorem invariant_average (per : g ^ r = 1) (v : B) :
    B.ρ g (mean B r g v) = mean B r g v := by
  rw [← mean_comm B r (Commute.refl g),mean_shift B per]

theorem averages_commute (r : ℕ) (comm : Commute g h) (v : B) :
    mean B r g (mean B r h v) = mean B r h (mean B r g v) := by
  rw [mean_apply B (u := h),map_smul,map_sum,mean_apply B (u := h)]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => mean_comm B r (comm.symm.pow_left i) v)

def around (B : Rep.{0} ℂ G) (r : ℕ) (g : G) (z x : B) :=
  z + mean B r g (x-z)

theorem around_fixes (per : g ^ r = 1) {z : B} (gz : transform b g z = z) (x : B) :
    transform b g (around B r g z x) = around B r g z x := by
  have e := difference b g (around B r g z x) z
  rw [gz,around,add_sub_cancel_left,invariant_average per] at e
  exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)

theorem average_intertwines (r : ℕ) (comm : Commute (B.ρ g) (B.ρ h)) (x : B) :
    mean B r g (B.ρ h x) = B.ρ h (mean B r g x) := by
  rw [mean_apply,mean_apply,map_smul,map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by
    rw [map_pow,← End.mul_apply,← End.mul_apply,(comm.pow_left i).eq])

theorem around_matrix (hr : 0 < r) (comm : Commute (B.ρ g) (B.ρ h)) {z x a : B}
    (ga : transform b g a = a) (ha : transform b h a = a)
    (gz : transform b g z = z) (hx : transform b h x = x) :
    transform b h (around B r g z x) = around B r g z x := by
  have fix : B.ρ g (z-a) = z-a := by rw [← difference b,gz,ga]
  have t : transform b h z - a = B.ρ h (z-a) := by rw [← difference b,ha]
  have keep : B.ρ g (z - transform b h z) = z - transform b h z := by
    rw [show z - transform b h z = (z-a) - (transform b h z-a) by abel,t,map_sub,fix,
      ← End.mul_apply,comm.eq,End.mul_apply,fix]
  have e := difference b h (around B r g z x) z
  rw [around,add_sub_cancel_left,← average_intertwines r comm,← difference b,hx,
    show x - transform b h z = x-z+(z-transform b h z) by abel,
    map_add (mean B r g),mean_fixes B hr keep] at e
  unfold around
  rw [sub_eq_iff_eq_add.mp e]
  abel

theorem around_commuting (hr : 0 < r) (comm : Commute g h) {z x : B}
    (gz : transform b g z = z) (hx : transform b h x = x) :
    transform b h (around B r g z x) = around B r g z x := by
  have gh : transform b g (transform b h z) = transform b h z := by
    rw [← Equiv.Perm.mul_apply,(comm.map (transform b)).eq,Equiv.Perm.mul_apply,gz]
  have fix : B.ρ g (z - transform b h z) = z - transform b h z := by
    rw [← difference b,gz,gh]
  have e := difference b h (around B r g z x) z
  rw [around,add_sub_cancel_left,← mean_comm B r comm.symm,← difference b,hx,
    show x - transform b h z = x-z+(z-transform b h z) by abel,
    map_add (mean B r g),mean_fixes B hr fix] at e
  unfold around
  rw [sub_eq_iff_eq_add.mp e]
  abel

/-- The first operator fixes this part of the vector and the average
over the second operator annihilates it. -/
def exclusive (B : Rep.{0} ℂ G) (r : ℕ) (g h : G) : Submodule ℂ B :=
  LinearMap.ker (B.ρ g - 1) ⊓ LinearMap.ker (mean B r h)

theorem exclusive_part (hr : 0 < r) (per : g ^ r = 1) (per' : h ^ r = 1)
    (comm : Commute g h) (z x : B) :
    around B r g z x - around B r h z (around B r g z x) ∈ exclusive B r g h := by
  rw [around,around,add_sub_cancel_left,add_sub_add_left_eq_sub]
  constructor
  · change B.ρ g _ - _ = 0
    rw [map_sub,invariant_average per,← mean_comm B r comm,invariant_average per,End.one_apply,sub_self]
  · change mean B r h _ = 0
    rw [map_sub,mean_fixes B hr (invariant_average per' _),sub_self]

theorem around_swap (r : ℕ) (comm : Commute g h) (z x : B) :
    around B r g z (around B r h z x) = around B r h z (around B r g z x) := by
  simp only [around,add_sub_cancel_left,averages_commute r comm]

end

end CatLib.Frobenius.External.Chord.PacketTest
