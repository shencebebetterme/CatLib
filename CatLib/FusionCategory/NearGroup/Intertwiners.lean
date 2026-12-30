/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:02:07 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.Cross
public import CatLib.FusionCategory.NearGroup.Actions

/-! # Cup and cap blocks under translation -/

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

open Matrix

variable {S R} (h : S.Normal R)
include h

theorem Normal.cup_left (a : G) :
    S.cup R a * S.left R a = S.cup R 0 := by
  ext i j
  have eq := R.pentagon_at (ℓ a) X X X X X (ℓ a) X X u u u i j u (ℓ 0)
    (fun y w q _ _ f _ => by simpa using (S.left_line a a y q f).1)
  simp only [S.sum_xxg,S.sum_xxx,S.sum_gx] at eq
  rw [N.slotSum_single (i := u) (fun i => by simp [S.gg])] at eq
  have e : S.gXX R a a * S.ggX R a 0 * S.cup R 0 i j =
      ∑ v, S.cup R a i v * S.left R a v j := by
    simpa only [NearGroup.ggX,NearGroup.gXX,cup,left,Matrix.of_apply,sub_self,add_zero] using eq
  simpa only [h.gXX,h.ggX,one_mul,Matrix.mul_apply] using e.symm

theorem Normal.middle_cap (a : G) :
    S.middle R a * S.cap R a = S.cap R 0 := by
  ext i j
  have eq := R.pentagon_at X (ℓ a) X X X X X (ℓ 0) (ℓ a) u i j u u u X
    (fun _ _ _ _ w _ _ => ((S.gx ..).mp w).1)
  simp only [S.sum_gx,S.sum_xxx,S.sum_xxg,S.sum_xg] at eq
  have e : (∑ q, S.middle R a i q * S.cap R a q j * S.gXX R a a) =
      S.cap R 0 i j * S.Xgg R a 0 := by
    simpa only [NearGroup.Xgg,NearGroup.gXX,cap,middle,Matrix.of_apply,sub_self,add_zero] using eq
  simpa only [h.gXX,h.Xgg,mul_one,Matrix.mul_apply] using e

omit h in
theorem left_cap (a : G) :
    S.left R a * S.cap R 0 * (S.left R a)ᵀ = S.cap R 0 := by
  ext i j
  have eq := R.pentagon_at (ℓ a) X X X X X X (ℓ 0) X u i j u u u X
    (fun y w q _ _ v _ => (S.left_star a y q v).1)
  simp only [S.sum_xxx,S.sum_gx,S.sum_xg] at eq
  change (∑ w, ∑ v, S.left R a i w * S.left R a j v * S.cap R 0 w v) =
    S.cap R 0 i j * S.gXg R a 0 at eq
  rw [S.gXg_zero',mul_one,Finset.sum_comm] at eq
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,mul_assoc,
    mul_comm (S.left R a j _)] using eq

theorem Normal.right_cap (vac : S.cross R 0 0 ≠ 0) (a : G) :
    S.right R a * S.cap R 0 = S.cap R 0 * (S.middle R a)ᵀ := by
  ext i j
  have eq := R.pentagon_at X X (ℓ a) X X X X X (ℓ 0) i u j u u u X
    (fun _ _ _ _ f _ _ => ((S.xg ..).mp f).1)
  simp only [S.sum_xg,S.sum_xxx,S.sum_xxg] at eq
  change (∑ q, S.right R a i q * S.cap R 0 q j * S.XgX R a 0) =
    ∑ v, S.middle R a j v * S.cap R 0 i v at eq
  simpa only [h.mixed vac,S.gXg_zero,mul_one,Matrix.mul_apply,Matrix.transpose_apply,
    mul_comm (S.middle R a j _)] using eq

theorem Normal.middle_cup (a : G) :
    (S.middle R a)ᵀ * S.cup R a = S.cup R 0 := by
  ext i j
  have eq := R.pentagon_at X X (ℓ a) X X (ℓ 0) (ℓ a) X X u u u u i j X
    (fun _ _ _ _ f _ _ => ((S.xg ..).mp f).1)
  simp only [S.sum_xg,S.sum_xxx,S.sum_xxg,S.sum_gx] at eq
  have e : (∑ v, S.XXg R a a * S.cup R a v j * S.middle R a v i) =
      S.ggX R 0 a * S.cup R 0 i j := by
    simpa only [NearGroup.ggX,NearGroup.XXg,cup,middle,Matrix.of_apply,sub_self,zero_add] using eq
  simpa only [h.XXg,h.ggX,one_mul,Matrix.mul_apply,Matrix.transpose_apply,
    mul_comm _ (S.middle R a _ i)] using e

end CatLib.FusionMultiplicity.NearGroup
