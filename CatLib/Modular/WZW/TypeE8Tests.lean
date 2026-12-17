/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:11:47 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Balancing
public import CatLib.Modular.WZW.TypeE8Difference
public import CatLib.Modular.WZW.TypeE8TwistShift
public import CatLib.Modular.WZW.TypeE8Arc
public import CatLib.Modular.WZW.PhaseGroups

/-! # The normalized E₈ twist and character tests -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType
open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig FusionCenter
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 2 ≤ k)
local notation "V" => adjoint hk
local notation "L" => Weight E₈ k
local notation "W" => Weight E₈ (k+1)
local notation "K" => le_trans (by decide : 1 ≤ 2) hk
local notation "C" => E₈.TypeOneModules k

open Finset
local notation "N" => E₈.shiftedLevel k

def ratio (a : L) (x : W) : ℂ := a.twist * (v k * letter k a.val 0) / closedTwist k x

def gap (a : L) (i : Fin 120) : ℤ := position a.val 0 - position a.val i

def Outside (a : L) (j : Fin 120) (x : W) : Prop :=
  OutsideArc (v k) (N) 0 (gap a j).toNat (ratio a x)

theorem ratio_step (a : L) (x : W) (i : Fin 120) (h : x.degree = a.degree + eps i) :
    ratio a x = letter k a.val 0 / letter k a.val i := by
  rw [ratio,twist_shift k a x i h,zpow_add₀ (v_ne_zero k),zpow_one,← letter_eq,mul_comm (letter k a.val i),mul_div_mul_left _ _ a.twist_ne_zero,
    mul_div_mul_left _ _ (v_ne_zero k)]

theorem ratio_pow (a : L) (x : W) (i : Fin 120) (h : x.degree = a.degree + eps i) :
    ratio a x = v k ^ gap a i := by
  rw [ratio_step a x i h,letter_eq,letter_eq,gap,zpow_sub₀ (v_ne_zero k)]

theorem ratio_up (a : L) (x : W) (i : Fin 120) (h : x.degree = a.degree + eps i)
    (hl : 0 ≤ gap a i) : ratio a x = v k ^ (gap a i).toNat := by
  rw [ratio_pow a x i h, ← zpow_natCast, Int.toNat_of_nonneg hl]

theorem ratio_top (a : L) (x : W) (h : x.degree = a.degree + eps 0) : ratio a x = 1 := by
  rw [ratio_step a x 0 h,div_self (letter_ne_zero _ _ _)]

theorem outside_up (a : L) (j : Fin 120) (x : W) (i : Fin 120)
    (h : x.degree = a.degree + eps i)
    (lo : (gap a j).toNat < gap a i) (hi : gap a i < (N : ℕ)) : Outside a j x :=
  ⟨(gap a i).toNat,by omega, Or.inr (by omega),ratio_up a x i h (by omega)⟩

theorem ratio_self (a : L) :
    ratio a (closedLabel a) = v k ^ (E₈.level a.val + 30) := by
  rw [ratio,closedTwist_closedLabel,mul_div_cancel_left₀ _ a.twist_ne_zero,letter_eq,
    position_zero,← zpow_natCast,Nat.cast_add,Nat.cast_ofNat,show (30 : ℤ) = 1 + 29 from rfl,
    ← add_assoc,add_right_comm,zpow_add₀ (v_ne_zero k) (_ + 29) 1,zpow_one,mul_comm]

theorem ratio_fold (a : L) (h : E₈.level a.val = k) : ratio a (closedLabel a) = 1 := by
  rw [ratio_self,h]
  exact (v_primitive k).pow_eq_one

namespace Row
variable {hk} {a : Weight E₈ k} (r : Row hk a)

theorem twist_tests :
    (fun x => closedTwist k x / a.twist) ∈ tests r.diff ∧
    (fun x => (closedTwist k x / a.twist)⁻¹) ∈ tests r.diff := by
  have h : ∑ x, r.diff x * closedTwist k x = 0 := by
    simp only [diff, sub_mul, sum_sub_distrib, mul_assoc, sum_mul,
      ite_mul, zero_mul, ← mul_sum]
    rw [sum_comm, sum_comm (s := univ (α := W))]
    simp only [sum_ite_eq, mem_univ, ite_true,closedTwist_closedLabel]
    simp only [← mul_assoc, r.balancing, formal_twist_sum, E₈.probeValue_integrable k (V),
      (V).actualCharacter_eq a (adjoint_character hk)]
    ring
  have ht : ∑ x, r.diff x * (closedTwist k x / a.twist) = 0 := by
    simp_rw [← mul_div_assoc, ← sum_div,h,zero_div]
  refine ⟨ht,?_⟩
  change ∑ x, r.diff x * (closedTwist k x / a.twist)⁻¹ = 0
  simpa only [star_sum,star_mul',r.star_diff,star_div₀,star_closedTwist,star_twist,
    inv_div_inv,inv_div,star_zero] using congrArg star ht

theorem row_tests :
    (1 : W → ℂ) ∈ tests r.diff ∧ ratio a ∈ tests r.diff ∧
    (fun x => (ratio a x)⁻¹) ∈ tests r.diff ∧
    (fun x : W => 8 + ∑ j, y k x.val j) ∈ tests r.diff := by
  obtain ⟨hr,hi⟩ := r.twist_tests
  refine ⟨r.test_one,?_,?_,?_⟩
  · convert (tests _).smul_mem (v k * letter k a.val 0) hi using 1
    ext x
    simp only [ratio,Pi.smul_apply,smul_eq_mul,inv_div]
    ring
  · convert (tests _).smul_mem (v k * letter k a.val 0)⁻¹ hr using 1
    ext x
    simp only [ratio,Pi.smul_apply,smul_eq_mul,inv_inv,div_eq_mul_inv,mul_inv_rev]
    ring
  have hp := r.test_adjoint
  simp_rw [adjoint_probe] at hp
  exact hp

end Row

end CatLib.WZW.TypeE8
