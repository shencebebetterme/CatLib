/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:31:54 +08:00
-/
module

public import CatLib.Models.WZW.Fields.CyclotomicDegree

/-! # The complete list of real cyclotomic fields of degree at most nine -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

open SlTwo (realField)
set_option maxRecDepth 4000

/-- The Euler product is bounded using any superset of the prime factors. -/
theorem totient_bound {m : ℕ} {s : Finset ℕ} (h : m.primeFactors ⊆ s) :
    m * (∏ p ∈ s, (p-1)) ≤ m.totient * ∏ p ∈ s, p := by
  rw [← prod_sdiff h,← prod_sdiff h (f := fun p => p)]
  calc
    _ = (m * ∏ p ∈ m.primeFactors, (p-1)) * ∏ p ∈ s \ m.primeFactors, (p-1) := by ring
    _ ≤ _ := by
      rw [← Nat.totient_mul_prod_primeFactors,mul_assoc]
      conv_rhs => rw [mul_comm (∏ p ∈ s \ m.primeFactors, p)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Finset.prod_le_prod
        (fun _ _ => Nat.sub_le _ _)))

theorem bound_of_small_totient {m : ℕ} (hm : 0 < m) (h : m.totient ≤ 18) : m ≤ 110 := by
  let S : Finset ℕ := {2,3,5,7,11,13,17,19}
  have sub : m.primeFactors ⊆ S := by
    intro p hp
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    have l := (Nat.le_of_dvd (Nat.totient_pos.mpr hm) (Nat.totient_dvd_of_dvd d)).trans h
    rw [Nat.totient_prime pr] at l
    have check : ∀ p : Fin 20, p.val.Prime → p.val ∈ S := by unfold S; decide +kernel
    exact check ⟨p,by omega⟩ pr
  have t := totient_bound sub
  rw [show (∏ p ∈ S, (p-1)) = 1658880 by unfold S; decide +kernel,
      show (∏ p ∈ S, p) = 9699690 by unfold S; decide +kernel] at t
  omega

/-- A missing entry means degree greater than nine. The input is the actual
root order, so both odd conductors and their doubles are listed. -/
def smallDegree (m : ℕ) : Option ℕ :=
  if m ∈ [3,4,6] then some 1 else
  if m ∈ [5,8,10,12] then some 2 else
  if m ∈ [7,9,14,18] then some 3 else
  if m ∈ [15,16,20,24,30] then some 4 else
  if m ∈ [11,22] then some 5 else
  if m ∈ [13,21,26,28,36,42] then some 6 else
  if m ∈ [17,32,34,40,48,60] then some 8 else
  if m ∈ [19,27,38,54] then some 9 else
  none

theorem smallDegree_eq {m : ℕ} (hm : 2 < m) :
    smallDegree m = if Module.finrank ℚ (realField m) ≤ 9 then
      some (Module.finrank ℚ (realField m)) else none := by
  have t := real_degree hm
  by_cases b : m ≤ 110
  · have check : ∀ i : Fin 111, 2 < i.val →
        smallDegree i.val = if i.val.totient ≤ 18 then some (i.val.totient/2) else none := by
      decide +kernel
    have e := check ⟨m,by omega⟩ hm
    simp only at e
    rw [e,show m.totient / 2 = Module.finrank ℚ (realField m) by omega]
    split_ifs <;> first | rfl | omega
  have l : 18 < m.totient := by
    by_contra! h
    exact b (bound_of_small_totient (by omega) h)
  rw [ite_eq_right (by omega)]
  simp only [smallDegree,List.mem_cons,List.not_mem_nil,or_false]
  split_ifs <;> first | rfl | omega

theorem degree_sixty : Module.finrank ℚ (realField 60) = 8 := by
  have e := real_degree (by decide : 2 < 60)
  rw [show Nat.totient 60 = 16 by decide +kernel] at e
  omega

end CatLib.WZW
