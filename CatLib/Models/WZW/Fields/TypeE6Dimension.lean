/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:23:33 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeE6Probes
public import CatLib.Models.WZW.Fields.Summand

/-! # The type E₆ dimension formula and a single generator for the simple field -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE6
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "κ" => E₆.shiftedLevel k
local notation "X" => vector hk true
local notation "Q" => zeta (E₆.shiftedLevel k)

theorem vacuum_eq (s : Bool) : ((vector hk s).qdim : ℂ) =
    ∑ j, if s then letter k 0 j else (letter k 0 j)⁻¹ := by
  rw [← vector_probe hk s]
  exact (((E₆.probeValue_integrable k (vector hk s) (Weight.vacuum E₆ k)).trans
    (((vector hk s).actualCharacter_eq _ (E₆.characters _)).trans
      (E₆.character_qdim k (vector hk s))))).symm

theorem vector_same (s : Bool) : (vector hk s).qdim = (X).qdim := by
  cases s
  · apply Complex.ofReal_injective
    rw [← Complex.conj_ofReal (X).qdim,vacuum_eq,vacuum_eq,map_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [Bool.false_eq_true,ite_false,ite_true,letter_eq,map_zpow₀]
    have c : conj (v k) = (v k)⁻¹ := by
      rw [v,← Complex.exp_neg,← Complex.exp_conj]
      simp [map_ofNat,neg_div]
    rw [c,inv_zpow]
  rfl

theorem vector_poly : ((X).qdim : ℂ) * (Q)^8 = vacuumPoly (Q) := by
  have h : probe hk 0 = ((X).qdim : ℂ) := (vector_probe hk true 0).trans (vacuum_eq hk true).symm
  conv_lhs => rw [← h,← cube,← pow_mul]
  exact vacuum_probe hk

theorem vector_qdim : (X).qdim = qint κ 9 + (qint κ 17 + 1) := by
  have p : 1 < κ := by change 1 < k+12; omega
  have nz : (Q)-1 ≠ 0 :=
    sub_ne_zero.mpr ((Complex.isPrimitiveRoot_exp _ (by omega : κ ≠ 0)).ne_one p)
  apply Complex.ofReal_injective
  apply mul_left_inj' (mul_ne_zero (pow_ne_zero 8 (show (Q) ≠ 0 from Complex.exp_ne_zero _)) nz) |>.mp
  rw [Complex.ofReal_add,Complex.ofReal_add,Complex.ofReal_one]
  have g := vector_poly hk
  unfold vacuumPoly at g
  linear_combination ((Q)-1)*g - (Q)^4 * qint_odd p 4 - qint_odd p 8

variable [Fintype (SimpleClass (W .E₆ k))]
local notation "F" => fusionBasedRingData (C := W E₆ k) ℂ

include hk in
theorem simple_generator : (F).simpleFPField = ℚ⟮((X).qdim : ℂ)⟯ := by
  let K := ℚ⟮((X).qdim : ℂ)⟯
  refine le_antisymm ?_ (adjoin_simple_le_iff.mpr ((simple_le_iff _).mp le_rfl _))
  suffices ∀ a : Weight E₆ k, Bounds K K a from (Bounds.fields K K this).2
  refine vector_induction ?_ (by simp [Bounds])
  rintro a b ⟨s,j⟩ e ha
  have mem : ((vector hk s).qdim : ℂ) ∈ K := by
    rw [vector_same]
    exact mem_adjoin_simple_self ℚ _
  apply Bounds.summand K K _ (x := vector hk s) ⟨pow_mem mem 2,mem⟩ ha
  rw [vector_verlinde hk s,ite_eq_left ⟨j,e⟩]

include hk in
theorem simple_upper : (F).simpleFPField ≤ SlTwo.realField κ := by
  rw [simple_generator hk]
  apply adjoin_simple_le_iff.mpr
  apply real_mem (E₆.shiftedLevel_pos k) _ (by simp)
  have m : (Q) ∈ cyclotomic κ := mem_adjoin_simple_self ℚ _
  have nz : (Q)^8 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  rw [← mul_div_cancel_right₀ ((X).qdim : ℂ) nz,vector_poly]
  refine IntermediateField.div_mem _ ?_ (pow_mem m 8)
  unfold vacuumPoly
  repeat' first | exact m | exact pow_mem m _ | exact one_mem _ | apply add_mem | apply mul_mem
  all_goals norm_num

end CatLib.WZW.TypeE6
