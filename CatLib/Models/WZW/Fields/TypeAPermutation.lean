/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:01:34 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeAUpper

/-! # Automorphisms fixing the Verlinde field permute the vector letters -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeA
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open Finset Real
variable {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
local notation "T" => A n hn
local notation "κ" => shiftedLevel (T) k
local notation "J" => Fin (n+1)
local notation "V" => exterior hn hk 1
variable (σ : ℂ ≃+* ℂ) (fix : ∀ x ∈ eigenvalueField (A n hn) k, σ x = x)

include hk fix in
theorem permute_letters (a : Weight (T) k) :
    ∃ p : Equiv.Perm J, ∀ j, σ (letter hn k a.val j) = letter hn k a.val (p j) := by
  let f := letter hn k a.val
  have h (j : J) : ∃ i, σ (f j) = f i := by
    let z := -(f j)⁻¹
    have hz : (∑ r : Fin (n+2), z ^ r.val *
        (T).probeValue k (exterior hn hk r.val).integrableModule a.val) = 0 := by
      rw [exterior_generating]
      exact prod_eq_zero (mem_univ j) (by
        rw [show z = -(f j)⁻¹ from rfl,neg_mul,inv_mul_cancel₀ (letter_ne_zero hn k _ j),
          add_neg_cancel])
    have e := congrArg σ hz
    rw [map_sum,map_zero] at e
    have pe : (∏ i : J, (1 + σ z * letter hn k a.val i)) = 0 := by
      rw [← exterior_generating hn hk,← e]
      exact sum_congr rfl fun r _ => by
        rw [map_mul,map_pow,fix _ (probe_mem (exterior hn hk r.val) a)]
    obtain ⟨i,_,hi⟩ := prod_eq_zero_iff.mp pe
    refine ⟨i,?_⟩
    have nz := (map_ne_zero_iff σ σ.injective).mpr (letter_ne_zero hn k a.val j)
    change 1 + σ (-(f j)⁻¹) * f i = 0 at hi
    rw [map_neg,map_inv₀,neg_mul,← sub_eq_add_neg,sub_eq_zero] at hi
    simpa only [mul_one] using ((inv_mul_eq_iff_eq_mul₀ nz).mp hi.symm).symm
  choose p hp using h
  have inj : Function.Injective p := fun i j e => letter_injective hn k a
    (σ.injective ((hp i).trans ((congrArg f e).trans (hp j).symm)))
  exact ⟨Equiv.ofBijective p ((Finite.injective_iff_bijective).mp inj),hp⟩

theorem vector_prefix (j : J) :
    prefixSum (V).val j = if j.val = 0 then 0 else j.val+1 := by
  induction j using Fin.induction with
  | zero => simp [prefixSum]
  | succ i ih =>
    rw [prefix_succ,ih]
    simp only [exterior,exteriorLabel,Fin.val_castSucc,Fin.val_succ]
    split_ifs <;> omega

theorem letter_distance (a : Weight (T) k) (i j : J) (d : ℕ)
    (lt : prefixSum a.val i + d < κ) :
    letter hn k a.val i = v hn k ^ d * letter hn k a.val j ↔
    prefixSum a.val j = prefixSum a.val i + d := by
  have hp : IsPrimitiveRoot (v hn k) κ := Complex.isPrimitiveRoot_exp κ (shiftedLevel_pos _ _).ne'
  have nz : v hn k ≠ 0 := Complex.exp_ne_zero _
  rw [← mul_right_inj' (pow_ne_zero (prefixSum a.val i) nz),
    letter_prefix,← mul_assoc,← pow_add,← letter_prefix hn k a.val j]
  exact ⟨fun e => hp.pow_inj (prefix_bound hn k a j) lt
    (mul_right_cancel₀ (letter_ne_zero hn k _ _) e),fun e => by rw [e]⟩

end CatLib.WZW.TypeA
