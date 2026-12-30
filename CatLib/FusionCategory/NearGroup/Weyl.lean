/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:59:39 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.Blocks

/-! # Commutation relations of the three translations -/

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

/-- The left and middle translations form a Weyl pair. -/
theorem left_middle (a b : G) :
    S.gXg R a b • (S.left R a * S.middle R b) = S.middle R b * S.left R a := by
  ext i j
  have eq := R.pentagon_at (ℓ a) X (ℓ b) X X X X X X u u i u j u X
    (fun _ _ _ _ w _ _ => ((S.xg ..).mp w).1)
  simp only [S.sum_xg,S.sum_gx,S.sum_xxx] at eq
  change (∑ v, S.gXg R a b * S.left R a i v * S.middle R b v j) =
    ∑ v, S.middle R b i v * S.left R a v j at eq
  simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Finset.mul_sum,mul_assoc] using eq

theorem left_right (a b : G) :
    S.gXg R a b • (S.left R a * S.right R b) = S.right R b * S.left R a := by
  ext i j
  have eq := R.pentagon_at (ℓ a) X X (ℓ b) X X X X X u i u u j u X
    (fun y w q _ _ v _ => (S.left_star a y q v).1)
  simp only [S.sum_xxx,S.sum_gx,S.sum_xg] at eq
  change (∑ v, S.left R a i v * S.gXg R a b * S.right R b v j) =
    ∑ v, S.right R b i v * S.left R a v j at eq
  simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Finset.mul_sum,mul_comm _ (S.gXg R a b),
    mul_assoc] using eq

theorem middle_right (a b : G) :
    S.gXg R a b • (S.middle R a * S.right R b) = S.right R b * S.middle R a := by
  ext i j
  have eq := R.pentagon_at X (ℓ a) X (ℓ b) X X X X X u i u u u j X
    (fun _ _ _ _ w _ _ => ((S.gx ..).mp w).1)
  simp only [S.sum_gx,S.sum_xxx,S.sum_xg] at eq
  change (∑ v, S.middle R a i v * S.right R b v j * S.gXg R a b) =
    ∑ v, S.right R b i v * S.middle R a v j at eq
  simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Finset.mul_sum,
    mul_comm _ (S.gXg R a b)] using eq

end CatLib.FusionMultiplicity.NearGroup
