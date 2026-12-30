/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:56:49 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.Blocks

/-! # Low-order pentagons fix all exterior scalar blocks -/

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

/-- The three families of entries set to one by the scalar gauge. -/
structure Frame : Prop where
  ggX (g h : G) : S.ggX R g h = 1
  gXX (g : G) : S.gXX R g g = 1
  XXg (g : G) : S.XXg R g g = 1

/-- The five one-dimensional families normalized by the exterior data. -/
theorem Frame.normal (h : S.Frame R) : S.Normal R := by
  have first (a b c : G) : S.ggg R a b c = 1 := by
    have eq := R.pentagon_at (ℓ a) (ℓ b) (ℓ c) X X (ℓ (a+b)) (ℓ (a+b+c))
      X X u u u u u u (ℓ (b+c)) (fun _ _ _ _ w _ _ => ((S.gg ..).mp w).1)
    rw [S.sum_gg,add_assoc,S.sum_gg,S.sum_gx,S.sum_gx,← add_assoc] at eq
    have p : S.ggg R a b c * S.ggX R a (b+c) * S.ggX R b c =
      S.ggX R (a+b) c * S.ggX R a b := by
      simpa only [ggg,NearGroup.ggX,add_assoc] using eq
    simpa only [h.ggX,one_mul,mul_one] using p
  have second (a b : G) : S.gXX R a (a+b) = 1 := by
    have eq := R.pentagon_at (ℓ a) (ℓ b) X X (ℓ (a+b)) (ℓ (a+b)) X
      (ℓ 0) (ℓ b) u u u u u u X (fun _ _ _ _ w _ _ => ((S.gx ..).mp w).1)
    rw [S.sum_gx,S.sum_gx,S.sum_xxg,
      N.slotSum_single (i := u) (fun i => by simp [S.gg])] at eq
    have p : S.ggX R a b * S.gXX R a (a+b) * S.gXX R b b =
        S.gXX R (a+b) (a+b) * S.ggg R a b 0 := by
      simpa only [NearGroup.ggX,NearGroup.gXX,ggg,sub_self,add_sub_cancel_left,add_zero] using eq
    simpa only [h.ggX,h.gXX,first,one_mul,mul_one] using p
  have left (a b : G) : S.gXX R a b = 1 := by simpa using second a (b-a)
  have third (a b : G) : S.XXg R b (a+b) = 1 := by
    have eq := R.pentagon_at (ℓ a) X X (ℓ b) (ℓ (a+b)) X (ℓ a) X (ℓ b)
      u u u u u u (ℓ 0) (fun y i j v _ w _ => by simpa using (S.left_line a a y j w).1)
    rw [S.sum_xxg,N.slotSum_single (i := u) (fun i => by simp [S.gg]),
      N.slotSum_single (i := u) (fun i => by simp [S.gg]),S.sum_xxg] at eq
    have p : S.gXX R a a * S.ggg R a 0 b * S.XXg R b b =
        S.XXg R b (a+b) * S.gXX R a (a+b) := by
      simpa only [NearGroup.gXX,ggg,NearGroup.XXg,add_zero,zero_add,sub_self,add_sub_cancel_left,
        add_sub_cancel_right] using eq
    simpa only [left,first,h.XXg,mul_one] using p.symm
  have right (a b : G) : S.XXg R a b = 1 := by simpa using third (b-a) a
  refine ⟨first,h.ggX,?_,left,right⟩
  intro a b
  have eq := R.pentagon_at X X (ℓ a) (ℓ b) (ℓ (a+b)) (ℓ 0) (ℓ a) (ℓ (a+b)) X
    u u u u u u X (fun _ _ _ _ w _ _ => ((S.xg ..).mp w).1)
  rw [S.sum_xg,S.sum_xxg,S.sum_xg,N.slotSum_single (i := u) (fun i => by simp [S.gg])] at eq
  have p : S.XXg R a a * S.XXg R b (a+b) * S.Xgg R a b =
      S.ggg R 0 a b * S.XXg R (a+b) (a+b) := by
    simpa only [NearGroup.XXg,ggg,Xgg,zero_add,sub_self,add_sub_cancel_right] using eq
  simpa only [right,first,one_mul] using p

end CatLib.FusionMultiplicity.NearGroup
