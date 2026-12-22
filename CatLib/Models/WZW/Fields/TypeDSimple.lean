/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:46:57 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeDVacuum

/-! # Simple dimension fields in type D above level two -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open Finset Real
variable {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
local notation "T" => D n hn
local notation "κ" => shiftedLevel (T) k
local notation "J" => Bool × Fin n
local notation "X" => vector hn hk
local notation "U" => spinNode hn true
local notation "V" => spinNode hn false
local notation "P" => spin hn hk true

open SlTwo (realField)
local notation "H" => halfStep hn k

include hk in
theorem combined_flip (h : 2 ≤ n % 4) (σ : ℂ ≃+* ℂ)
    (g : σ (H) = -(H) ∨ σ (H) = -(H)⁻¹) :
    σ (∑ s : Bool, ((spin hn hk s).qdim : ℂ)) ≠ ∑ s : Bool, ((spin hn hk s).qdim : ℂ) := by
  have pos : 0 < ∑ s : Bool, (spin hn hk s).qdim :=
    Finset.sum_pos (fun s _ => Weight.qdim_pos _) univ_nonempty
  have nz := Complex.ofReal_ne_zero.mpr pos.ne'
  rw [Complex.ofReal_sum,combined_qdim] at nz
  rw [combined_qdim,map_prod]
  have neg (i : Fin n) :
      σ ((H)^i.val + ((H)^i.val)⁻¹) = (-1 : ℂ)^i.val * ((H)^i.val + ((H)^i.val)⁻¹) := by
    rw [map_add,map_inv₀,map_pow]
    rcases g with e|e
    · rw [e,neg_eq_neg_one_mul,mul_pow,mul_inv,← inv_pow,inv_neg,inv_one,mul_add]
    rw [e,neg_eq_neg_one_mul,mul_pow,mul_inv,← inv_pow,inv_neg,inv_one,inv_pow,inv_inv,mul_add,add_comm]
  have odd : Odd (∑ i : Fin n, i.val) :=
    Nat.not_even_iff_odd.mp (mt triangular_even.mp (not_lt.mpr h))
  simp only [neg,prod_mul_distrib,prod_pow_eq_pow_sum,odd.neg_one_pow,neg_one_mul]
  exact fun e => nz (neg_eq_self.mp e)

variable [Fintype (SimpleClass (W (.D n hn) k))]
local notation "B" => fusionBasedRingData (C := W (T) k) ℂ


theorem large_simple (h : 2 ≤ n % 4) (hk' : 3 ≤ k) :
    (B).simpleFPField = realField (2*κ) := by
  have up := (field_bounds (t := T) (k := k)).2.1
  rw [show (T).lacing = 1 from rfl,one_mul] at up
  refine le_antisymm up (real_le_of_fixed (Nat.mul_pos (by decide) ((T).shiftedLevel_pos k)) _ up ?_)
  intro σ fix
  have le : realField κ ≤ (B).simpleFPField := (global_field hn hk').symm.le.trans (B).globalFPField_le
  have g := zeta_alternatives σ (fun x hx => fix x (le hx))
  change σ (v hn k) = v hn k ∨ σ (v hn k) = (v hn k)⁻¹ at g
  rw [← halfStep_sq,map_pow,← inv_pow,sq_eq_sq_iff_eq_or_eq_neg,sq_eq_sq_iff_eq_or_eq_neg] at g
  change σ (H) = (H) ∨ σ (H) = (H)⁻¹
  by_contra bad
  exact combined_flip hn (by omega : 1 ≤ k) h σ (by tauto)
    (fix _ (IntermediateField.sum_mem _ fun _ _ => (simple_le_iff _).mp le_rfl _))

theorem simple_field (hk' : 3 ≤ k) : (B).simpleFPField =
    if 2 ≤ n % 4 ∧ Even κ then realField (2*κ) else realField κ := by
  by_cases h : 2 ≤ n % 4
  · rw [large_simple hn h hk']
    split
    · rfl
    next e =>
      have hl : κ = k+(2*n-2) := by rw [shiftedLevel,dualCoxeter_D]
      have ho := Nat.not_even_iff_odd.mp (fun he => e ⟨h,he⟩)
      have t := SlTwo.SU2.odd_level (κ-2) (by rw [Nat.odd_iff] at ho ⊢; omega)
      rwa [Nat.sub_add_cancel (by omega)] at t
  rw [ite_eq_right (fun e => h e.1)]
  exact le_antisymm (small_simple hn (lt_of_not_ge h)) ((global_field hn hk').symm.le.trans
    (B).globalFPField_le)

end CatLib.WZW.TypeD
