/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:01:04 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.Bicharacter

/-! # The cross block on two invertible intermediate lines -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I M G k : Type} [Field k] [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] {N : Rules I M} (S : NearGroup N G) (R : N.Recoupling k)
set_option quotPrecheck false
local notation "ℓ" => S.line
local notation "X" => S.star
local notation "u" => N.unitSlot

variable {S R} (h : S.Normal R)
include h

theorem Normal.cross_zero (a : G) : S.cross R 0 a = S.cross R 0 0 := by
  have eq := R.pentagon_at X X X (ℓ a) X (ℓ 0) X X (ℓ a) u u u u u u (ℓ 0)
    (fun y w q v _ _ f => by simpa using (S.right_line a a y v f).1)
  simp only [S.sum_xxg,S.sum_xg,S.sum_gx] at eq
  rw [N.slotSum_single (i := u) (fun i => by simp [S.gg])] at eq
  have e : S.cross R 0 0 * S.Xgg R 0 a * S.XXg R a a =
      S.gXg R 0 a * S.cross R 0 a := by
    simpa only [cross,NearGroup.Xgg,NearGroup.XXg,gXg,sub_self,zero_add] using eq
  simpa only [h.XXg,h.Xgg,S.gXg_zero,mul_one,one_mul] using e.symm

theorem Normal.cross_mul (a b : G) :
    S.cross R a b * S.gXg R a b = S.cross R 0 0 := by
  have eq := R.pentagon_at (ℓ a) X X X X X (ℓ a) (ℓ b) X u u u u u u (ℓ 0)
    (fun y w q v _ f _ => by simpa using (S.left_line a a y q f).1)
  simp only [S.sum_xxg,S.sum_xg,S.sum_gx] at eq
  rw [N.slotSum_single (i := u) (fun i => by simp [S.gg])] at eq
  have e : S.gXX R a a * S.ggX R a 0 * S.cross R 0 b =
      S.cross R a b * S.gXg R a b := by
    simpa only [cross,NearGroup.ggX,NearGroup.gXX,gXg,sub_self,add_zero] using eq
  simpa only [h.gXX,h.ggX,h.cross_zero,one_mul] using e.symm

theorem Normal.cross_right_zero (a : G) : S.cross R a 0 = S.cross R 0 0 := by
  simpa only [S.gXg_zero',mul_one] using h.cross_mul a 0

/-- Nonvanishing of the vacuum forces the other mixed scalar to be
the same bicharacter. -/
theorem Normal.mixed (vac : S.cross R 0 0 ≠ 0) (a b : G) : S.XgX R a b = S.gXg R b a := by
  have eq := R.pentagon_at X (ℓ a) X X X X (ℓ 0) (ℓ 0) (ℓ a) u u u u u u X
    (fun _ _ _ _ w _ _ => ((S.gx ..).mp w).1)
  simp only [S.sum_xxg,S.sum_xg,S.sum_gx] at eq
  have e : S.XgX R a 0 * S.cross R 0 a * S.gXX R a a =
      S.cross R 0 0 * S.Xgg R a 0 := by
    simpa only [cross,NearGroup.Xgg,NearGroup.gXX,XgX,sub_self,add_zero] using eq
  rw [h.gXX,h.Xgg,h.cross_zero,mul_one,mul_one] at e
  have w := mul_right_cancel₀ vac (e.trans (one_mul _).symm)
  rw [h.XgX_slide b a,w,mul_one]

end CatLib.FusionMultiplicity.NearGroup
