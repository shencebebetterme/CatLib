/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:27:50 +08:00
-/
module

public import CatLib.Models.WZW.Fields.Traces
public import CatLib.Models.WZW.Fields.Dimension

/-! # Type D vector characters at the vacuum and half-spin columns -/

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
open Real
open SlTwo (realField)

theorem shift_spin (r : ℕ) (j : Fin n) :
    position hn (Pi.single (U) r) j = ((2*(n-1-j.val)+r : ℕ) : ℤ) := by
  refine doubled_ext hn (fun i => ((Pi.single (U) r : Fin n → ℕ) i : ℤ)+1)
    (fun i => ((2*(n-1-i.val)+r : ℕ) : ℤ)) ?_ ?_ j
  · intro i l he
    have := spinNode_true hn
    simp only [Pi.single_eq_of_ne (by omega : i ≠ (U))]
    omega
  have := spinNode_true hn
  have := spinNode_false hn
  simp only [Pi.single_eq_same,Pi.single_eq_of_ne (by omega : (V) ≠ (U))]
  omega

theorem trace_sum (r : ℕ) :
    (T).probeValue k (X).integrableModule (Pi.single (U) r) * (sin (π/κ) : ℂ) =
      ((sin ((2*(n : ℝ)+r-1)*(π/κ)) - sin (((r : ℝ)-1)*(π/κ)) : ℝ) : ℂ) := by
  rw [vector_probe,← sum_traces]
  congr 1
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
  rw [y,letter_eq,shift_spin,zpow_natCast,Fin.revPerm_apply,Fin.val_rev,
    show n-(j.val+1) = n-1-j.val by omega]
  rfl

theorem sin_pos : 0 < sin (π/κ) := by
  have p : 1 < ((κ) : ℝ) := by
    exact_mod_cast (show 1 < κ from (T).one_lt_dualCoxeter.trans_le (Nat.le_add_left _ k))
  exact sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ (by linarith)).mpr
    (lt_mul_of_one_lt_right pi_pos p))

theorem vector_qdim : (X).qdim = sin ((2*n-1 : ℕ)*π/κ) / sin (π/κ) + 1 := by
  have p : (T).probeValue k (X).integrableModule 0 = ((X).qdim : ℂ) :=
    ((T).probeValue_integrable k (X) (Weight.vacuum (T) k)).trans
      (((X).actualCharacter_eq _ ((T).characters (X))).trans ((T).character_qdim k (X)))
  have h := trace_sum hn hk 0
  rw [Pi.single_zero,p,← Complex.ofReal_mul] at h
  have e := Complex.ofReal_injective h
  rw [Nat.cast_zero,add_zero,zero_sub,neg_one_mul,sin_neg,sub_neg_eq_add] at e
  rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  apply mul_left_inj' (sin_pos hn (k := k)).ne' |>.mp
  rw [e,add_mul,div_mul_cancel₀ _ (sin_pos hn (k := k)).ne',one_mul,mul_div_assoc]

include hk in
theorem spin_entry :
    ((sin ((2*n : ℕ)*π/κ) / sin (π/κ) : ℝ) : ℂ) ∈ eigenvalueField (T) k := by
  have h := trace_sum hn hk 1
  rw [Nat.cast_one,add_sub_cancel_right,sub_self,zero_mul,sin_zero,sub_zero] at h
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc,Complex.ofReal_div,
    ← h,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (sin_pos hn (k := k)).ne')]
  exact probe_mem (X) (P)

variable [Fintype (SimpleClass (W (.D n hn) k))]
local notation "B" => fusionBasedRingData (C := W (T) k) ℂ

theorem global_field (hk' : 3 ≤ k) : (B).globalFPField = realField κ := by
  have h : 1 ≤ k := by omega
  have e : κ = k+(2*n-2) := by rw [shiftedLevel,dualCoxeter_D]
  have up := (field_bounds (t := T) (k := k)).1
  rw [show (T).lacing = 1 from rfl,one_mul] at up
  refine le_antisymm up ?_
  have u := (global_le_iff _).mp le_rfl (vector hn h)
  rw [vector_qdim,Complex.ofReal_add,Complex.ofReal_one] at u
  have lo : 0 < 2*n-1 := by omega
  have hi : 2*n-1 < κ := by omega
  have v := SlTwo.sine_ratio_field lo hi
  rw [ite_eq_right (by omega : ¬ (2*n-1=1 ∨ 2*n-1=κ-1)),
    ite_eq_right (by rw [Nat.even_iff]; omega : ¬ Even (2*n-1)),SlTwo.sine_ratio_label lo hi] at v
  rw [← v]
  rw [SlTwo.sine_ratio_label lo hi] at u
  exact adjoin_simple_le_iff.mpr (shifted_square _ _ u)

omit [Fintype (SimpleClass (W (.D n hn) k))] in
theorem real_lower (hk' : 3 ≤ k) : realField (2*κ) ≤ eigenvalueField (T) k := by
  have e : κ = k+(2*n-2) := by rw [shiftedLevel,dualCoxeter_D]
  by_cases he : k = 3
  · let := SimpleClass.fintype ℂ (W (T) k)
    have t := SlTwo.SU2.odd_level (κ-2) (by rw [Nat.odd_iff]; omega)
    rw [Nat.sub_add_cancel (by omega)] at t
    rw [t,← global_field hn hk']
    exact (B).globalFPField_le.trans (field_bounds (t := T) (k := k)).2.2
  have v := SlTwo.sine_ratio_field (by omega : 0 < 2*n) (by omega : 2*n < κ)
  rw [ite_eq_right (by omega : ¬ (2*n=1 ∨ 2*n=κ-1)),ite_eq_left (even_two_mul _)] at v
  rw [← v]
  exact adjoin_simple_le_iff.mpr (spin_entry hn (by omega))

end CatLib.WZW.TypeD
