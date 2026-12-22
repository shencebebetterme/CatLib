/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:45:19 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeDEven
public import CatLib.Models.WZW.Fields.TypeCFields

/-! # The parity of the vacuum exponents in type D -/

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

theorem triangular_even : Even (∑ i : Fin n, i.val) ↔ n % 4 < 2 := by
  rw [Nat.even_iff,← Finset.sum_range (fun i => i)]
  have e := sum_range_id_mul_two n
  by_cases h : n = 0
  · subst n
    decide +revert
  have h4 := congrArg (· % 4) e
  rw [Nat.mul_mod n (n-1)] at h4
  have : (n-1)%4 = (n%4+3)%4 := by omega
  rw [this] at h4
  have hl := Nat.mod_lt n (by decide : 0 < 4)
  interval_cases n%4 <;> omega

local notation "O" => Weight.vacuum (T) k
local notation "L" => Fin n → ℤ

theorem phase_vacuum (x : L) :
    (T).phase k (O) ((T).dynkinCoordinates.symm x) =
      halfStep hn k ^ (∑ i : Fin n, (i.val : ℤ) * doubled i.rev x) := by
  rw [phase_eq hn,← quarter_sq,← zpow_natCast,← zpow_mul,Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  have e : (O).val = Pi.single (U) 0 := by rw [Pi.single_zero]; rfl
  rw [e,shift_spin hn,Fin.revPerm_apply,Fin.val_rev,
    show n-(i.val+1) = n-1-i.val by omega,Fin.rev_rev]
  push_cast
  ring

include hn in
theorem vacuum_parity (h : n % 4 < 2) (x : L) :
    2 ∣ (∑ i : Fin n, (i.val : ℤ) * doubled i.rev x) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  have e : ((∑ i : Fin n, i.val : ℕ) : ZMod 2) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (even_iff_two_dvd.mp (triangular_even.mpr h))
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    fun i => doubled_mod_two x i (U),← Finset.sum_mul,← Nat.cast_sum,e,zero_mul]

variable [Fintype (SimpleClass (W (.D n hn) k))]
local notation "B" => fusionBasedRingData (C := W (T) k) ℂ


theorem small_simple (h : n % 4 < 2) : (B).simpleFPField ≤ realField κ := by
  refine (simple_le_iff _).mpr fun a => real_mem ((T).shiftedLevel_pos k) ?_ (by simp)
  rw [← (T).character_qdim k a,← a.actualCharacter_eq _ ((T).characters a),Weight.actualCharacter]
  exact IntermediateField.sum_mem _ fun i _ => by
    rw [phase_vacuum hn]
    obtain ⟨d,e⟩ := vacuum_parity hn h (a.alcoveModule.p.degree i)
    rw [e,zpow_mul,zpow_ofNat,halfStep_sq]
    exact IntermediateField.pow_mem _ (mem_adjoin_simple_self ℚ _) _

omit [Fintype (SimpleClass (W (.D n hn) k))] in
include hk in
theorem combined_qdim :
    ∑ s : Bool, ((spin hn hk s).qdim : ℂ) =
      ∏ i : Fin n, (halfStep hn k ^ i.val + (halfStep hn k ^ i.val)⁻¹) := by
  simp only [← (T).character_qdim k]
  rw [spin_product]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
  have e : (O).val = Pi.single (U) 0 := by rw [Pi.single_zero]; rfl
  rw [e,shift_spin hn,Fin.revPerm_apply,Fin.val_rev,
    show n-(i.val+1) = n-1-i.val by omega,add_zero,zpow_natCast,pow_mul,quarter_sq]

end CatLib.WZW.TypeD
