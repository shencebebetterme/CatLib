/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:00:22 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.Normalization

/-! # The mixed scalar is a symmetric bicharacter -/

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

theorem gXg_zero (g : G) : S.gXg R 0 g = 1 := by
  unfold gXg
  rw [S.zero,(PentagonCoordinates.normalized R).first _ _ _ _ ((S.xg ..).mpr ⟨rfl,rfl⟩),
    ite_eq_left rfl]

theorem gXg_zero' (g : G) : S.gXg R g 0 = 1 := by
  unfold gXg
  rw [S.zero,R.last_unit _ _ _ _ ((S.gx ..).mpr ⟨rfl,rfl⟩),ite_eq_left rfl]

variable {S R} (h : S.Normal R)
include h

theorem Normal.gXg_add (a b c : G) :
    S.gXg R (a+b) c = S.gXg R a c * S.gXg R b c := by
  have eq := R.pentagon_at (ℓ a) (ℓ b) X (ℓ c) X (ℓ (a+b)) X X X u u u u u u X
    (fun _ _ _ _ w _ _ => ((S.gx ..).mp w).1)
  simp only [S.sum_gx,S.sum_xg] at eq
  change S.ggX R a b * S.gXg R a c * S.gXg R b c =
    S.gXg R (a+b) c * S.ggX R a b at eq
  simpa only [h.ggX,one_mul,mul_one] using eq.symm

theorem Normal.gXg_add' (a b c : G) :
    S.gXg R a (b+c) = S.gXg R a b * S.gXg R a c := by
  have eq := R.pentagon_at (ℓ a) X (ℓ b) (ℓ c) X X X (ℓ (b+c)) X u u u u u u X
    (fun _ _ _ _ w _ _ => ((S.xg ..).mp w).1)
  simp only [S.sum_gx,S.sum_xg] at eq
  change S.gXg R a b * S.gXg R a c * S.Xgg R b c =
    S.Xgg R b c * S.gXg R a (b+c) at eq
  simpa only [h.Xgg,one_mul,mul_one] using eq.symm

theorem Normal.XgX_slide (a b : G) :
    S.XgX R b a = S.gXg R a b * S.XgX R b 0 := by
  have eq := R.pentagon_at (ℓ a) X (ℓ b) X (ℓ a) X X X (ℓ 0) u u u u u u X
    (fun _ _ _ _ w _ _ => ((S.xg ..).mp w).1)
  simp only [S.sum_gx,S.sum_xg,S.sum_xxg] at eq
  have e : S.gXg R a b * S.gXX R a a * S.XgX R b 0 =
      S.XgX R b a * S.gXX R a a := by simpa only [gXg,NearGroup.gXX,XgX,sub_self] using eq
  simpa only [h.gXX,mul_one] using e.symm

theorem Normal.symmetric (a b : G) : S.gXg R a b = S.gXg R b a := by
  have eq := R.pentagon_at X (ℓ b) X (ℓ a) (ℓ a) X (ℓ 0) X X u u u u u u X
    (fun _ _ _ _ w _ _ => ((S.gx ..).mp w).1)
  simp only [S.sum_gx,S.sum_xg,S.sum_xxg] at eq
  have e : S.XgX R b 0 * S.XXg R a a * S.gXg R b a =
      S.XXg R a a * S.XgX R b a := by simpa only [XgX,NearGroup.XXg,gXg,sub_self] using eq
  rw [h.XXg,mul_one,one_mul,h.XgX_slide a b,mul_comm (S.XgX R b 0)] at e
  exact mul_right_cancel₀ (S.XgX_ne R b 0) e.symm

end CatLib.FusionMultiplicity.NearGroup
