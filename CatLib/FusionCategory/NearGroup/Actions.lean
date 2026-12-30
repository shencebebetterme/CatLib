/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:59:20 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.Normalization

/-! # The three group actions on the repeated vertex -/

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

theorem left_zero : S.left R 0 = 1 := by
  ext i j
  change R.F (ℓ 0) X X X (X,u,i) (X,j,u) = _
  rw [S.zero,(PentagonCoordinates.normalized R).first _ _ _ _ (S.xxx i)]
  simp [Matrix.one_apply,eq_comm]

theorem middle_zero : S.middle R 0 = 1 := by
  ext i j
  change R.F X (ℓ 0) X X (X,u,i) (X,u,j) = _
  rw [S.zero,R.triangle _ _ _ _ (S.xxx i)]
  simp [Matrix.one_apply,eq_comm]

theorem right_zero : S.right R 0 = 1 := by
  ext i j
  change R.F X X (ℓ 0) X (X,i,u) (X,u,j) = _
  rw [S.zero,R.last_unit _ _ _ _ (S.xxx i)]
  simp [Matrix.one_apply,eq_comm]

variable {S R} (h : S.Normal R)
include h

theorem Normal.left_add (a b : G) : S.left R (a+b) = S.left R a * S.left R b := by
  ext i j
  have eq := R.pentagon_at (ℓ a) (ℓ b) X X X (ℓ (a+b)) X X X u u i j u u X
    (fun _ _ _ _ w _ _ => ((S.gx ..).mp w).1)
  simp only [S.sum_gx,S.sum_xxx] at eq
  change (∑ v, S.ggX R a b * S.left R a i v * S.left R b v j) =
    S.left R (a+b) i j * S.ggX R a b at eq
  simpa only [h.ggX,one_mul,mul_one,Matrix.mul_apply] using eq.symm

theorem Normal.middle_add (a b : G) : S.middle R (a+b) = S.middle R b * S.middle R a := by
  ext i j
  have eq := R.pentagon_at X (ℓ a) (ℓ b) X X X X X X u u i u u j (ℓ (a+b))
    (fun _ _ _ _ w _ _ => ((S.gg ..).mp w).1)
  simp only [S.sum_gg,S.sum_xg,S.sum_gx,S.sum_xxx] at eq
  change S.Xgg R a b * S.middle R (a+b) i j * S.ggX R a b =
    ∑ v, S.middle R b i v * S.middle R a v j at eq
  simpa only [h.ggX,h.Xgg,one_mul,mul_one,Matrix.mul_apply] using eq

theorem Normal.right_add (a b : G) : S.right R (a+b) = S.right R a * S.right R b := by
  ext i j
  have eq := R.pentagon_at X X (ℓ a) (ℓ b) X X X (ℓ (a+b)) X i u u u u j X
    (fun _ _ _ _ w _ _ => ((S.xg ..).mp w).1)
  simp only [S.sum_xg,S.sum_xxx] at eq
  change (∑ v, S.right R a i v * S.right R b v j * S.Xgg R a b) =
    S.Xgg R a b * S.right R (a+b) i j at eq
  simpa only [h.Xgg,one_mul,mul_one,Matrix.mul_apply] using eq.symm

end CatLib.FusionMultiplicity.NearGroup
