/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:21:17 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeCVector

/-! # The two low-level cases of the symplectic dimension table -/

@[expose] public section
noncomputable section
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
open Real

theorem level_one_vector : ((exterior hn (k := 1) le_rfl 1).qdim : ℂ) =
    v hn 1 + (v hn 1)⁻¹ := by
  let w := v hn 1
  have e : w^(n+2) = -1 := by
    have h := half_period hn (k := 1)
    rw [shiftedLevel,dualCoxeter_C,show 1+(n+1) = n+2 by omega] at h
    exact h
  have pair {i j : ℕ} (h : i+j=n+2) : w^i = -(w^j)⁻¹ := by
    have p := pow_ne_zero j (show w ≠ 0 from v_ne_zero hn 1)
    apply mul_left_inj' p |>.mp
    rw [← pow_add,h,e,neg_mul,inv_mul_cancel₀ p]
  have sum : ∑ i : Fin (n+1), w^(i.val+1) =
      ∑ j : Fin (n+1), -(w^(j.val+1))⁻¹ := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => pair ?_
    simp [Fin.val_rev]; omega
  rw [sum_neg_distrib, Fin.sum_univ_castSucc,Fin.sum_univ_castSucc (f := fun j => (w^(j.val+1))⁻¹)]
    at sum
  have last : w^(n+1) = -w⁻¹ := by simpa using pair (i := n+1) (j := 1) rfl
  simp only [Fin.val_last,Fin.val_castSucc,last,inv_neg,inv_inv] at sum
  rw [vector_sum,sum_add_distrib]
  unfold w at sum
  linear_combination sum

theorem level_one [Fintype (SimpleClass (W (.C n hn) 1))] :
    (fusionBasedRingData (C := W (T) 1) ℂ).globalFPField = realField (n+2) := by
  have eq : v hn 1 ^ 2 = zeta (n+2) := by
    rw [v,← Complex.exp_nat_mul,shiftedLevel,dualCoxeter_C,zeta]
    congr 1
    rw [show 1+(n+1) = n+2 by omega]
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [square_field hn (k := 1) le_rfl, level_one_vector]
  have e : (v hn 1 + (v hn 1)⁻¹)^2 = 2 * (cos (2*π/(n+2 : ℕ)) : ℂ) + 2 := by
    rw [← zeta_add_inv,← eq]
    have nz := v_ne_zero hn 1
    field_simp
    ring
  rw [e,realField]
  apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
  · exact IntermediateField.add_mem _ (IntermediateField.mul_mem _ (by norm_num)
      (mem_adjoin_simple_self ℚ _)) (by norm_num)
  · let z := (cos (2*π/(n+2 : ℕ)) : ℂ)
    let K := ℚ⟮2*z+2⟯
    have two : (2 : ℂ) ∈ K := by norm_num
    convert K.div_mem (K.sub_mem (mem_adjoin_simple_self ℚ (2*z+2)) two) two using 1
    dsimp [z]; ring

local notation "F" => DynkinType.C 2 le_rfl
local notation "X" => exterior (n := 2) le_rfl (k := 2) (by decide) 1

theorem two_two_square : ((X).qdim : ℂ)^2 = 5 := by
  let w := v (n := 2) le_rfl 2
  have pow : w^5 = -1 := half_period (n := 2) le_rfl (k := 2)
  have nz : w+1 ≠ 0 := by
    intro h
    have g : w = -1 := by linear_combination h
    have p : IsPrimitiveRoot w 10 := v_primitive (n := 2) le_rfl 2
    exact p.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by decide) (by rw [g]; norm_num)
  have p : w^4-w^3+w^2-w+1=0 := by
    apply mul_left_cancel₀ nz
    linear_combination pow
  have inv1 : w⁻¹ = -w^4 :=
    inv_eq_of_mul_eq_one_right (by linear_combination -pow)
  have inv2 : (w^2)⁻¹ = -w^3 :=
    inv_eq_of_mul_eq_one_right (by linear_combination -pow)
  have d : ((X).qdim : ℂ) = 1+2*w^2-2*w^3 := by
    rw [vector_sum,Fin.sum_univ_two]
    change w^(0+1)+(w^(0+1))⁻¹+(w^(1+1)+(w^(1+1))⁻¹) = _
    norm_num only [pow_one, Nat.reduceAdd,inv1,inv2]
    linear_combination -p
  rw [d]
  linear_combination 4*(w^2-w-1)*p

theorem two_two [Fintype (SimpleClass (W (.C 2 (by decide)) 2))] :
    (fusionBasedRingData (C := W (F) 2) ℂ).globalFPField = ⊥ ∧
    (fusionBasedRingData (C := W (F) 2) ℂ).simpleFPField = realField 10 ∧
    realField 10 ≠ ⊥ := by
  have eq : (fusionBasedRingData (C := W (F) 2) ℂ).simpleFPField = realField 10 :=
    simple_field (n := 2) le_rfl (k := 2) (by decide)
  refine ⟨?_,eq,?_⟩
  · rw [square_field (n := 2) le_rfl (k := 2) (by decide),two_two_square]
    exact bot_unique (adjoin_simple_le_iff.mpr (by norm_num))
  · intro h
    have m := (simple_le_iff _).mp (eq.trans h).le (X)
    obtain ⟨q,hq⟩ := mem_bot.mp m
    have t : (X).qdim ^ 2 = 5 := by exact_mod_cast two_two_square
    have e : (q : ℝ) = (X).qdim := by exact_mod_cast (show (q : ℂ) = _ from hq)
    have irr : Irrational (Real.sqrt 5) := by
      simpa using (irrational_sqrt_natCast_iff.mpr (by norm_num : ¬ IsSquare 5))
    exact irr ⟨q,by rw [← t,Real.sqrt_sq (X).qdim_pos.le]; exact e⟩

end CatLib.WZW.TypeC
