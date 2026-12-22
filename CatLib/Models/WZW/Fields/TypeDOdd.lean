/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:35:59 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeDSpinProduct

/-! # The corrected full cyclotomic field in odd type D -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

theorem zeta_conjugate (m : ℕ) : conj (zeta m) = (zeta m)⁻¹ := by
  rw [zeta, ← Complex.exp_neg, ← Complex.exp_conj]
  simp [map_ofNat,neg_div]

theorem inverse_obstruction {t : DynkinType} {k m : ℕ}
    (le : eigenvalueField t k ≤ cyclotomic m)
    (ne : ∃ a : Weight t k, t.charge k a ≠ a)
    (σ : ℂ ≃+* ℂ) (fix : ∀ x ∈ eigenvalueField t k, σ x = x) :
    σ (zeta m) ≠ (zeta m)⁻¹ := by
  intro g
  obtain ⟨a,ha⟩ := ne
  apply ha
  apply (quantumModel t k).labels.injective
  rw [quantumModel_labels_charge]
  apply (verlindeField_real_iff _ (quantumModel t k).modular.modular).mp
  intro x hx
  exact (cyclotomic_agree (starRingAut : ℂ ≃+* ℂ) σ
    ((zeta_conjugate m).trans g.symm) (le hx)).trans (fix x hx)

end CatLib.WZW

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

def factor (hn : 4 ≤ n) (k : ℕ) (i : Fin n) : ℂ :=
  let a := zeta (4*(D n hn).shiftedLevel k) ^ (2*(n-1-i.val)+1)
  a+a⁻¹

theorem factor_ne (hk' : 2 ≤ k) (i : Fin n) : factor hn k i ≠ 0 := by
  let d := 2*(n-1-i.val)+1
  have e : κ = k+(2*n-2) := by rw [shiftedLevel,dualCoxeter_D]
  have nz : (R)^d ≠ 0 := pow_ne_zero _ (quarter_ne_zero hn)
  intro h
  change (R)^d + ((R)^d)⁻¹ = 0 at h
  have p : ((R)^d)^2 = -1 := by
    have g := congrArg (· * (R)^d) h
    rw [add_mul,inv_mul_cancel₀ nz,zero_mul] at g
    linear_combination g
  apply (quarter_primitive hn (k := k)).pow_ne_one_of_pos_of_lt
    (by unfold d; omega : d*2*2 ≠ 0) (by unfold d; omega)
  rw [pow_mul,pow_mul,p]
  norm_num

include hk in
theorem product_mem : ∏ i, factor hn k i ∈ eigenvalueField (T) k := by
  have mem := (eigenvalueField_le_iff _).mp (le_rfl : eigenvalueField (T) k ≤ _)
  have e := spin_product hn hk (P)
  have v : (P).val = Pi.single (U) 1 := rfl
  conv_rhs at e => arg 2; ext j; rw [v,shift_spin hn,zpow_natCast]
  change (∏ i : Fin n, ((R)^(2*(n-1-i.val)+1)+((R)^(2*(n-1-i.val)+1))⁻¹)) ∈ _
  rw [← e]
  exact IntermediateField.sum_mem _ fun s _ => mem (spin hn hk s) (P)

theorem flip_factor (σ : ℂ ≃+* ℂ)
    (e : σ (R) = -(R) ∨ σ (R) = -(R)⁻¹) (i : Fin n) :
    σ (factor hn k i) = -(factor hn k i) := by
  have d : Odd (2*(n-1-i.val)+1) := ⟨n-1-i.val,by omega⟩
  unfold factor
  dsimp only
  rw [map_add,map_inv₀,map_pow]
  rcases e with g|g
  · rw [g,d.neg_pow,inv_neg,neg_add]
  rw [g,d.neg_pow,inv_pow,inv_neg,inv_inv,neg_add,add_comm]

theorem odd_verlinde (odd : Odd n) (hk' : 3 ≤ k) :
    eigenvalueField (T) k = cyclotomic (4*κ) := by
  have pos : 0 < 4*κ := Nat.mul_pos (by decide) ((T).shiftedLevel_pos k)
  apply cyclotomic_eq_of_fixed pos _ (upper hn)
  intro σ fix
  have g := zeta_alternatives σ (fun x hx => fix x (real_lower hn hk' hx))
  change σ (halfStep hn k) = halfStep hn k ∨ σ (halfStep hn k) = (halfStep hn k)⁻¹ at g
  rw [← quarter_sq,map_pow,← inv_pow,sq_eq_sq_iff_eq_or_eq_neg,sq_eq_sq_iff_eq_or_eq_neg] at g
  have ne := inverse_obstruction (upper hn) (nonselfdual_D n hn odd (by omega : 1 ≤ k)) σ fix
  by_contra bad
  have e : σ (R) = -(R) ∨ σ (R) = -(R)⁻¹ := by tauto
  have h := fix _ (product_mem hn (by omega : 1 ≤ k))
  rw [map_prod] at h
  simp only [flip_factor hn σ e,prod_neg,card_univ,Fintype.card_fin,odd.neg_one_pow,neg_one_mul] at h
  have nz : ∏ i, factor hn k i ≠ 0 := prod_ne_zero_iff.mpr
    (fun i _ => factor_ne hn (by omega) i)
  exact nz (neg_eq_self.mp h)

end CatLib.WZW.TypeD
