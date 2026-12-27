/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:42:50 +08:00
-/
module

public import CatLib.Modular.LinearLift
public import CatLib.FusionCategory.Finiteness.RankArithmetic

/-! # Denominators of the linear modular action

Cauchy's theorem controls the inverse dimension. The fourth-power
relation controls the scalar normalizing the Hopf link, and the
translation already has integral entries. Thus all denominators are
supported on the twist level, even for lifts of larger order.
-/

public section
open CategoryTheory Matrix ModularGroup
open scoped Classical MatrixGroups

namespace ModularGroup

/-- A coefficient subring containing the two generators suffices when
the action has finite image. -/
theorem linearLift_mem_subring {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k]
    (ρ : SL(2, ℤ) →* GL ι k) [Finite ρ.range] (R : Subring k)
    (hs : ∀ i j, ρ S i j ∈ R) (ht : ∀ i j, ρ T i j ∈ R) (g : SL(2, ℤ)) :
    ∀ i j, ρ g i j ∈ R := by
  let H : Subgroup ρ.range := {
    carrier := {x | x.val.val ∈ R.matrix}
    one_mem' := R.matrix.one_mem
    mul_mem' := fun h h' => R.matrix.mul_mem h h'
    inv_mem' := by
      intro x hx
      change x.val.val ∈ R.matrix at hx
      change (x⁻¹).val.val ∈ R.matrix
      have he : x⁻¹ = x ^ (orderOf x - 1) := by
        rw [pow_sub x (orderOf_pos x), pow_orderOf_eq_one, pow_one, one_mul]
      rw [he]
      change x.val.val ^ (orderOf x - 1) ∈ R.matrix
      exact (R.matrix (n := ι)).pow_mem hx _
  }
  exact mem_of_generators (H.comap ρ.rangeRestrict) hs ht g

end ModularGroup

namespace CatLib

theorem mem_integralAway_of_pow {x : ℂ} {n m : ℕ} (hm : 0 < m)
    (h : x ^ m ∈ integralAway n) : x ∈ integralAway n := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a, IsIntegral.of_pow hm ?_⟩
  rw [mul_pow, ← pow_mul, show a * m = a * (m - 1) + a by
    rw [← Nat.mul_succ]; congr 1; omega, pow_add, mul_assoc]
  exact ((isIntegral_natCast (R := ℤ) (B := ℂ) n).pow _).mul ha

namespace FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
    (ρ : SL(2, ℤ) →* GL (SimpleClass C) ℂ)
    (hρ : ProjGenLinGroup.mk.comp ρ = ribbonProjectiveRepresentationOver ℂ r hm)

include hρ

theorem ribbon_linearLift_mem_integralAway {m : ℕ} (h : ribbonTwistLevel r ∣ m)
    (g : SL(2, ℤ)) (i j : SimpleClass C) : ρ g i j ∈ integralAway m := by
  have := (ribbon_linearLift_range ℂ r hm ρ hρ).1
  have : Nonempty (SimpleClass C) := ⟨fusionUnitClass ℂ⟩
  obtain ⟨x,y,hx,hy,-⟩ := ribbon_linearLift_scalars ℂ r hm ρ hρ
  refine linearLift_mem_subring ρ (integralAway m).toSubring ?_ ?_ g i j
  · have rel := (ModularData.scalar_relations_of_lift
      (sMatrix_mul_inverseTwist_cube_over ℂ r hm) (sMatrix_pow_four_over ℂ r hm)
      (ribbonGlobalDimension_ne_zero_over ℂ r hm) ρ hx hy).1
    have hxi : x ∈ integralAway m := by
      apply mem_integralAway_of_pow (show 0 < 4 by decide)
      rw [eq_inv_of_mul_eq_one_left rel, ← inv_pow]
      exact (integralAway m).pow_mem (modular_arithmetic_of_twistLevel_dvd r hm h).2 _
    intro a b
    rw [hx, Matrix.smul_apply, smul_eq_mul]
    exact (integralAway m).mul_mem hxi (mem_integralAway m (sMatrix_isIntegral r a b))
  · intro a b
    rw [hy, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    split
    · apply mem_integralAway
      apply IsIntegral.of_pow (ribbon_linearLift_order_pos ℂ r hm ρ hρ)
      rw [mul_pow, inv_pow,
        (ribbonTwistLevel_dvd_iff r _).mp (ribbon_linearLift_level_dvd ℂ r hm ρ hρ) a,
        inv_one, mul_one]
      have hd := ribbon_linearLift_order_eq_lcm ℂ r hm ρ hρ hy
      rw [orderOf_dvd_iff_pow_eq_one.mp (show orderOf y ∣ orderOf (ρ T) by
        rw [hd]; exact Nat.dvd_lcm_right _ _)]
      exact isIntegral_one
    · rw [mul_zero]
      exact (integralAway m).zero_mem

end FusionCenter
end CatLib
