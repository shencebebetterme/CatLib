/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:57:44 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.ScalarPentagon
public import CatLib.FusionCategory.NearGroup.ScalarGauge

/-! # Normalizing near-group recouplings -/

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

/-- A normalized representative of the monoidal gauge orbit. -/
def normalized : N.Recoupling k := N.scalarGauge (S.scale R) • R

theorem normalized_normal : S.Normal (S.normalized R) := by
  apply Frame.normal
  constructor
  · intro a b
    have t := R.scalarGauge_entry (S.scale R) (ℓ a) (ℓ b) X X (ℓ (a+b),u,u) (X,u,u)
    change S.ggX (S.normalized R) a b * _ = _ * S.ggX R a b at t
    simpa only [S.scale_gx,S.scale_gg,mul_one,inv_mul_cancel₀ (S.ggX_ne R a b)] using t
  · intro a
    have t := R.scalarGauge_entry (S.scale R) (ℓ a) X X (ℓ a) (X,u,u) (ℓ (a-a),u,u)
    change S.gXX (S.normalized R) a a * _ = _ * S.gXX R a a at t
    simp only [sub_self,S.scale_gx,S.scale_xxg,S.gXX_zero,inv_one,one_mul,
      inv_mul_cancel₀ (S.gXX_ne R a a)] at t
    have h := S.scale_gg R a 0
    rw [add_zero,S.ggX_zero',inv_one] at h
    simpa only [h,mul_one] using t
  · intro a
    have t := R.scalarGauge_entry (S.scale R) X X (ℓ a) (ℓ a) (ℓ (a-a),u,u) (X,u,u)
    change S.XXg (S.normalized R) a a * _ = _ * S.XXg R a a at t
    simp only [sub_self,S.scale_xg,S.scale_xxg,S.gXX_zero,inv_one,one_mul,
      mul_assoc,mul_inv_cancel₀ (S.gXX_ne R a a),mul_one] at t
    have h := S.scale_gg R 0 a
    rw [zero_add,S.ggX_zero,inv_one] at h
    rw [h,one_mul] at t
    exact mul_right_cancel₀ (S.XXg_ne R a a) (t.trans (one_mul _).symm)

end CatLib.FusionMultiplicity.NearGroup
