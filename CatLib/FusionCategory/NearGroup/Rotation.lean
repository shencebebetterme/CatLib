/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:01:33 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.Cross
public import CatLib.FusionCategory.NearGroup.Actions

/-! # Rotation intertwines the three actions -/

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

theorem Normal.left_rotation (a : G) :
    S.left R a * S.rotation R 0 = S.rotation R a := by
  ext i j
  have eq := R.pentagon_at (ℓ a) X X X (ℓ a) X X X (ℓ 0) u i u j u u X
    (fun y w q _ _ v _ => (S.left_star a y q v).1)
  simp only [S.sum_xxx,S.sum_gx,S.sum_xxg] at eq
  have z : (∑ v, S.left R a i v * S.gXX R a a * S.rotation R 0 v j) =
      S.rotation R a i j * S.gXX R a a := by
    simpa only [NearGroup.gXX,left,rotation,Matrix.of_apply,sub_self] using eq
  simpa only [Matrix.mul_apply,h.gXX,mul_one] using z

theorem Normal.rotation_right (a : G) :
    S.rotation R 0 * S.right R a = S.rotation R a := by
  ext i j
  have eq := R.pentagon_at X X X (ℓ a) (ℓ a) X (ℓ 0) X X i u u u j u X
    (fun y w q v _ _ f => (S.right_star a y v f).1)
  simp only [S.sum_xxx,S.sum_xg,S.sum_xxg] at eq
  have z : (∑ v, S.rotation R 0 i v * S.XXg R a a * S.right R a v j) =
      S.XXg R a a * S.rotation R a i j := by
    simpa only [NearGroup.XXg,right,rotation,Matrix.of_apply,sub_self] using eq
  simpa only [Matrix.mul_apply,h.XXg,mul_one,one_mul] using z

theorem Normal.middle_rotation (vac : S.cross R 0 0 ≠ 0) (a : G) :
    S.middle R a * S.rotation R 0 * S.left R a = S.rotation R 0 := by
  ext i j
  have eq := R.pentagon_at X (ℓ a) X X (ℓ 0) X X X X u i u j u u X
    (fun _ _ _ _ w _ _ => ((S.gx ..).mp w).1)
  simp only [S.sum_xxx,S.sum_gx,S.sum_xxg] at eq
  change (∑ q, ∑ v, S.middle R a i q * S.rotation R 0 q v * S.left R a v j) =
    S.rotation R 0 i j * S.XgX R a 0 at eq
  rw [h.mixed vac,S.gXg_zero,mul_one,Finset.sum_comm] at eq
  simpa only [Matrix.mul_apply,Finset.sum_mul] using eq

theorem Normal.right_rotation (vac : S.cross R 0 0 ≠ 0) (a : G) :
    S.right R a * S.rotation R 0 * S.middle R a = S.rotation R 0 := by
  ext i j
  have eq := R.pentagon_at X X (ℓ a) X (ℓ 0) X X X X i u u u j u X
    (fun _ _ _ _ w _ _ => ((S.xg ..).mp w).1)
  simp only [S.sum_xxx,S.sum_xg,S.sum_xxg] at eq
  change (∑ q, ∑ v, S.right R a i q * S.rotation R 0 q v * S.middle R a v j) =
    S.XgX R a 0 * S.rotation R 0 i j at eq
  rw [h.mixed vac,S.gXg_zero,one_mul,Finset.sum_comm] at eq
  simpa only [Matrix.mul_apply,Finset.sum_mul] using eq

end CatLib.FusionMultiplicity.NearGroup
