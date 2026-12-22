/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:17:48 +08:00
-/
module

public import CatLib.Models.WZW.Fields.IntervalRigidity

/-! # Dimension and Verlinde fields of the symplectic categories -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

theorem real_le_of_fixed {m : ℕ} (hm : 0 < m)
    (K : IntermediateField ℚ ℂ) (le : K ≤ SlTwo.realField m)
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ x ∈ K, σ x = x) → σ (zeta m) = zeta m ∨ σ (zeta m) = (zeta m)⁻¹) :
    SlTwo.realField m ≤ K := by
  have ha : SlTwo.realField m ≤ algebraicClosure ℚ ℂ :=
    (real_le_cyclotomic m).trans (adjoin_simple_le_iff.mpr (zeta_algebraic hm))
  apply adjoin_simple_le_iff.mpr
  refine mem_of_fixed_complex K (le.trans ha) (ha (mem_adjoin_simple_self ℚ _)) ?_
  intro σ fix
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  have e := congrArg σ (zeta_add_inv m)
  rw [map_add,map_inv₀,map_mul,map_ofNat] at e
  rw [← e,← zeta_add_inv]
  rcases h σ fix with g|g
  · rw [g]
  rw [g,inv_inv,add_comm]

end CatLib.WZW

namespace CatLib.WZW.TypeC
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open Finset Real
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => C n hn
local notation "κ" => shiftedLevel (T) k
local notation "J" => Bool × Fin n
local notation "V" => exterior hn hk 1

open SlTwo (realField)
variable [Fintype (SimpleClass (W (.C n hn) k))]
local notation "B" => fusionBasedRingData (C := W (T) k) ℂ

omit [Fintype (SimpleClass (W (.C n hn) k))] in
include hk in
theorem restriction (σ : ℂ ≃+* ℂ) {s : ℂ} (hs : s*s=1)
    (ha : ∀ a : Weight (T) k, σ a.qdim = signAt s (parity n a.degree) * (a.qdim : ℂ))
    (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ min n k) :
    Near (v hn k) (min n k) (s * σ (v hn k)^i) :=
  Near.shrink (v_primitive hn k) (by rw [shiftedLevel,dualCoxeter_C]) σ hs
    (fun _ hx => kernel_action hn hk σ hs ha hx) lo hi

include hk in
theorem simple_field : (B).simpleFPField = realField (2*κ) := by
  have le := (field_bounds (t := T) (k := k)).2.2.trans (eigenvalueField_le hn)
  refine le_antisymm le (real_le_of_fixed (Nat.mul_pos (by decide) ((T).shiftedLevel_pos k)) _ le ?_)
  intro σ fix
  have perm := restriction hn hk σ (s := 1) (by simp)
    (fun a => by rw [fix _ ((simple_le_iff _).mp le_rfl a)]; simp [signAt])
  simp only [one_mul] at perm
  have m := perm 1 le_rfl (by omega)
  rw [pow_one] at m
  obtain ⟨b,lo,hi,e⟩ := m
  have step : σ (v hn k) = v hn k ^ b ∨ (σ (v hn k))⁻¹ = v hn k ^ b :=
    e.imp_right inv_eq_iff_eq_inv.mpr
  have bound : 2 * min n k < κ := by rw [shiftedLevel,dualCoxeter_C]; omega
  have t := Near.unsigned (v_primitive hn k) bound lo hi (by
    intro i hlo hhi
    rcases step with g|g
    · rw [← g]; exact perm i hlo hhi
    · rw [← g,inv_pow]; exact (perm i hlo hhi).inverse)
  rw [t,pow_one] at e
  exact e

omit [Fintype (SimpleClass (W (.C n hn) k))] in
include hk in
theorem verlinde : eigenvalueField (T) k = realField (2*κ) := by
  let := SimpleClass.fintype ℂ (W (T) k)
  refine le_antisymm (eigenvalueField_le hn) ?_
  rw [← simple_field hn hk]
  exact (field_bounds (t := T) (k := k)).2.2

theorem global_field (hk' : 2 ≤ k) (except : n ≠ 2 ∨ k ≠ 2) :
    (B).globalFPField = realField (2*κ) := by
  have up := (B).globalFPField_le.trans_eq (simple_field hn (by omega : 1 ≤ k))
  refine le_antisymm up (real_le_of_fixed (Nat.mul_pos (by decide) ((T).shiftedLevel_pos k)) _ up ?_)
  intro σ fix
  obtain ⟨s,hs,ha⟩ := conjugate_dimensions hn (by omega : 1 ≤ k) σ fix
  have e : κ = k+(n+1) := by rw [shiftedLevel,dualCoxeter_C]
  have t := Near.signed (v_primitive hn k) (r := min n k) (by omega) (by omega) σ hs
    (restriction hn (by omega) σ hs ha)
  exact (t.resolve_right (by rintro ⟨_,_,h⟩; omega)).2

end CatLib.WZW.TypeC
