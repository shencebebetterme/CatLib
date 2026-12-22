/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:34:32 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeDSpinOrbit
public import CatLib.Models.WZW.Fields.TypeDVector

/-! # The half-spin character product and the cyclotomic upper bound -/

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

theorem spin_product (b : Weight (T) k) :
    ∑ s : Bool, (T).character k (spin hn hk s).val b =
      ∏ j, ((R)^position hn b.val j + ((R)^position hn b.val j)⁻¹) := by
  rw [spin_sum]
  conv_rhs => arg 2; ext i; rw [add_comm]
  rw [Finset.prod_add,powerset_univ]
  refine sum_congr rfl fun s _ => ?_
  rw [phase_eq hn]
  have pow (t : Finset (Fin n)) (f : Fin n → ℤ) :
      (R) ^ (∑ i ∈ t, f i) = ∏ i ∈ t, (R) ^ f i := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih => rw [sum_insert hi,prod_insert hi,zpow_add₀ (quarter_ne_zero hn),ih]
  rw [pow]
  simp only [cube_coord,mul_ite,mul_neg_one,mul_one,apply_ite (fun i : ℤ => (R)^i),zpow_neg]
  rw [prod_ite, filter_mem_eq_inter,univ_inter,← sdiff_eq_filter]

end CatLib.WZW.TypeD
