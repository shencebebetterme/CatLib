/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:58:36 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeBCoordinates
public import CatLib.Models.WZW.Fields.TypeCFields

/-! # Verlinde and simple dimension fields in type B -/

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


local notation "R" => zeta (4*κ)
local notation "L" => Fin n → ℤ

theorem quarter_primitive : IsPrimitiveRoot (R) (4*κ) :=
  Complex.isPrimitiveRoot_exp _ (Nat.mul_pos (by decide) ((T).shiftedLevel_pos k)).ne'

theorem quarter_ne_zero : (R) ≠ 0 := Complex.exp_ne_zero _

theorem quarter_sq : (R)^2 = halfStep hn k := by
  rw [zeta,halfStep,← Complex.exp_nat_mul]
  congr 1
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem phase_eq (b : Weight (T) k) (x : L) :
    (T).phase k b ((T).dynkinCoordinates.symm x) =
      (R) ^ (∑ i, position hn b.val i * doubled i x) := by
  let d := fun i => (b.val i : ℤ)+1
  have e := congrArg Complex.ofReal (four_pair hn d x)
  change Complex.exp ((pair hn d x / κ : ℝ) * (2 * (Real.pi : ℂ) * Complex.I)) =
    (R) ^ dot d x
  rw [zeta,← Complex.exp_int_mul]
  congr 1
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_intCast] at e
  rw [← e,Complex.ofReal_div,Complex.ofReal_natCast,Nat.cast_mul,Nat.cast_ofNat]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem upper : eigenvalueField (T) k ≤ cyclotomic (4*κ) := by
  refine (eigenvalueField_le_iff _).mpr fun a b => ?_
  rw [← a.actualCharacter_eq b ((T).characters a),Weight.actualCharacter]
  exact IntermediateField.sum_mem _ fun i _ => by
    rw [phase_eq hn]
    exact IntermediateField.pow_mem _ (mem_adjoin_simple_self ℚ _) _


open SlTwo (realField)
theorem even_upper (he : Even n) : eigenvalueField (T) k ≤ realField (2*κ) := by
  apply real_upper (Nat.mul_pos (by decide : 0 < 2) ((T).shiftedLevel_pos k)) _ (charge_eq hn)
  refine (eigenvalueField_le_iff _).mpr fun a b => ?_
  rw [← a.actualCharacter_eq b ((T).characters a),Weight.actualCharacter]
  exact IntermediateField.sum_mem _ fun i _ => by
    rw [phase_eq hn]
    obtain ⟨l,hl⟩ := dot_even hn he (fun j => (b.val j : ℤ)+1) (a.alcoveModule.p.degree i)
    unfold dot at hl
    unfold position
    rw [hl,zpow_mul, zpow_ofNat,quarter_sq]
    exact IntermediateField.pow_mem _ (mem_adjoin_simple_self ℚ _) _


include hk in
theorem spin_flip (odd : Odd n) (σ : ℂ ≃+* ℂ)
    (e : σ (R) = -(R) ∨ σ (R) = -(R)⁻¹) :
    σ ((P).qdim : ℂ) ≠ ((P).qdim : ℂ) := by
  have nz := Complex.ofReal_ne_zero.mpr (P).qdim_pos.ne'
  rw [spin_qdim] at nz
  rw [spin_qdim,map_prod]
  have neg (i : Fin n) :
      σ ((R)^(2*i.val+1)+((R)^(2*i.val+1))⁻¹) =
        -((R)^(2*i.val+1)+((R)^(2*i.val+1))⁻¹) := by
    have d : Odd (2*i.val+1) := ⟨i.val,by omega⟩
    rw [map_add,map_inv₀,map_pow]
    rcases e with g|g
    · rw [g,d.neg_pow,inv_neg,neg_add]
    rw [g,d.neg_pow,inv_pow,inv_neg,inv_inv,neg_add,add_comm]
  simp only [neg,prod_neg,card_univ,Fintype.card_fin,odd.neg_one_pow,neg_one_mul]
  exact fun h => nz (neg_eq_self.mp h)

variable [Fintype (SimpleClass (W (.B n hn) k))]
local notation "F" => fusionBasedRingData (C := W (T) k) ℂ


theorem odd_simple (odd : Odd n) (hk' : 3 ≤ k) :
    (F).simpleFPField = realField (4*κ) := by
  have up := (field_bounds (t := T) (k := k)).2.1
  rw [show (T).lacing = 2 from rfl,← mul_assoc,show 2*2 = 4 by rfl] at up
  refine le_antisymm up (real_le_of_fixed (Nat.mul_pos (by decide) ((T).shiftedLevel_pos k)) _ up ?_)
  intro σ fix
  have le : realField (2*κ) ≤ (F).simpleFPField :=
    (global_field hn hk').symm.le.trans (F).globalFPField_le
  have g := zeta_alternatives σ (fun x hx => fix x (le hx))
  change σ (halfStep hn k) = halfStep hn k ∨ σ (halfStep hn k) = (halfStep hn k)⁻¹ at g
  rw [← quarter_sq,map_pow,← inv_pow,sq_eq_sq_iff_eq_or_eq_neg,sq_eq_sq_iff_eq_or_eq_neg] at g
  by_contra bad
  exact spin_flip hn (by omega : 1 ≤ k) odd σ (by tauto)
    (fix _ ((simple_le_iff _).mp le_rfl _))

theorem fields (hk' : 3 ≤ k) :
    (F).simpleFPField = (if Even n then realField (2*κ) else realField (4*κ)) ∧
    eigenvalueField (T) k = (F).simpleFPField := by
  have le := (field_bounds (t := T) (k := k)).2.2
  split
  next he =>
    have lo := ((global_field hn hk').symm.le.trans (F).globalFPField_le)
    have up := even_upper hn (k := k) he
    exact ⟨le_antisymm (le.trans up) lo,le_antisymm (up.trans lo) le⟩
  next ho =>
    have s := odd_simple hn (Nat.not_even_iff_odd.mp ho) hk'
    have up := real_upper (Nat.mul_pos (by decide : 0 < 4) ((T).shiftedLevel_pos k))
      (upper hn) (charge_eq hn)
    exact ⟨s,le_antisymm (up.trans s.symm.le) le⟩

end CatLib.WZW.TypeB
