/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:56:59 +08:00
-/
module

public import CatLib.Models.WZW.Fields.Traces
public import CatLib.Models.WZW.Fields.Dimension
public import CatLib.Modular.WZW.TypeBVector
public import CatLib.Modular.WZW.TypeBSpinProbe

/-! # Vector and spinor probes of the type B vacuum -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open Finset Real
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => B n hn
local notation "κ" => shiftedLevel (T) k
local notation "J" => Bool × Fin n
local notation "X" => vector hn hk
local notation "U" => spinNode hn
local notation "P" => spin hn hk

open SlTwo (realField)

theorem shift_zero (j : Fin n) :
    position hn 0 j = ((2*(n-1-j.val)+1 : ℕ) : ℤ) := by
  refine doubled_ext hn (fun i => ((0 : Fin n → ℕ) i : ℤ)+1)
    (fun i => ((2*(n-1-i.val)+1 : ℕ) : ℤ)) ?_ ?_ j
  · intro i l he
    simp only [Pi.zero_apply,Nat.cast_zero]
    omega
  have := spinNode_last hn
  simp only [Pi.zero_apply,Nat.cast_zero]
  omega

theorem sin_pos : 0 < sin (π/κ) := by
  have p : 1 < ((κ) : ℝ) := by
    exact_mod_cast (show 1 < κ from (T).one_lt_dualCoxeter.trans_le (Nat.le_add_left _ k))
  exact sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ (by linarith)).mpr
    (lt_mul_of_one_lt_right pi_pos p))

theorem vector_qdim : (X).qdim = sin ((2*n : ℕ)*π/κ) / sin (π/κ) + 1 := by
  have p : (T).probeValue k (X).integrableModule 0 = ((X).qdim : ℂ) :=
    ((T).probeValue_integrable k (X) (Weight.vacuum (T) k)).trans
      (((X).actualCharacter_eq _ ((T).characters (X))).trans ((T).character_qdim k (X)))
  rw [vector_probe] at p
  have h := sum_traces κ n 1
  have g : ∑ j, y hn k 0 j = ∑ i : Fin n,
      (zeta (2*κ)^(2*i.val+1)+(zeta (2*κ)^(2*i.val+1))⁻¹) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
    rw [y,letter_eq,shift_zero hn,zpow_natCast,Fin.revPerm_apply,Fin.val_rev,
      show n-(j.val+1) = n-1-j.val by omega]
    rfl
  rw [← g,eq_sub_of_add_eq' p,Nat.cast_one,add_sub_cancel_right,sub_self,zero_mul,
    sin_zero,sub_zero,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_mul] at h
  have e := Complex.ofReal_injective h
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc,← e,mul_div_cancel_right₀ _ (sin_pos hn).ne',
    sub_add_cancel]

local notation "R" => zeta (4*κ)

theorem spin_qdim : ((P).qdim : ℂ) =
    ∏ i : Fin n, ((R)^(2*i.val+1)+((R)^(2*i.val+1))⁻¹) := by
  have p : (T).probeValue k (P).integrableModule 0 = ((P).qdim : ℂ) :=
    ((T).probeValue_integrable k (P) (Weight.vacuum (T) k)).trans
      (((P).actualCharacter_eq _ ((T).characters (P))).trans ((T).character_qdim k (P)))
  rw [← p,spin_probe]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun j => ?_
  rw [halfLetter,shift_zero hn,Fin.revPerm_apply,Fin.val_rev,
    show n-(j.val+1) = n-1-j.val by omega,zeta,← Complex.exp_nat_mul,← mul_div_assoc,Int.cast_natCast]

variable [Fintype (SimpleClass (W (.B n hn) k))]
local notation "F" => fusionBasedRingData (C := W (T) k) ℂ


theorem global_field (hk' : 3 ≤ k) : (F).globalFPField = realField (2*κ) := by
  have h : 1 ≤ k := by omega
  have e : κ = k+(2*n-1) := by rw [shiftedLevel,dualCoxeter_B]
  have up := (field_bounds (t := T) (k := k)).1
  refine le_antisymm up ?_
  have u := (global_le_iff _).mp le_rfl (vector hn h)
  rw [vector_qdim,Complex.ofReal_add,Complex.ofReal_one] at u
  have lo : 0 < 2*n := by omega
  have hi : 2*n < κ := by omega
  have v := SlTwo.sine_ratio_field lo hi
  rw [ite_eq_right (by omega : ¬ (2*n=1 ∨ 2*n=κ-1)),
    ite_eq_left (even_two_mul _),SlTwo.sine_ratio_label lo hi] at v
  rw [← v]
  rw [SlTwo.sine_ratio_label lo hi] at u
  exact adjoin_simple_le_iff.mpr (shifted_square _ _ u)

end CatLib.WZW.TypeB
