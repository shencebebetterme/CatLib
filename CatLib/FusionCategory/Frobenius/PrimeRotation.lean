/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:42:53 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.GaloisTrace
public import CatLib.NumberTheory.CyclotomicProjection

/-! # Traces of signed multiplicities at prime order

Nonidentity powers all have the same trace if it is an integer.
Counting fixed eigenvalues determines the dimension modulo the prime.
A negative trace of magnitude m costs at least (p-1)m dimensions.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open Finset
open scoped Classical

theorem prime_rotation {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : Module.End ℂ V) {n m : ℕ} (prime : n.Prime) (power : A^n = 1)
    {s : ℂ} (sign : s = 1 ∨ s = -1)
    (trace : LinearMap.trace ℂ V A = s * (m : ℂ)) :
    ∃ k : ℕ, Module.finrank ℂ V = (if s = 1 then m else (n-1)*m) + n * k := by
  have pos := prime.pos
  let : NeZero n := ⟨pos.ne'⟩
  obtain ⟨z,roots,tr⟩ := finite_order_trace_spectrum A power
  have at_one : ∑ i, z i = s * (m : ℂ) := by simpa only [pow_one,trace] using (tr 1).symm
  have powers (j : ℕ) (hj : j < n) (ne : j ≠ 0) : ∑ i, z i ^ j = s * (m : ℂ) := by
    have cop : n.Coprime j := prime.coprime_iff_not_dvd.mpr
      (fun h => hj.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) h))
    obtain ⟨σ,act⟩ := CyclotomicProjection.power_automorphism pos cop
    rw [← sum_congr rfl (fun i _ => act _ (roots i)),← map_sum,at_one,map_mul,map_natCast]
    rcases sign with h|h <;> simp [h]
  let F := univ.filter (fun i => z i = 1)
  have val : ∑ j ∈ range n, ∑ i, z i ^ j = (n : ℂ) * F.card := by
    rw [sum_comm]
    have eval (i) : ∑ j ∈ range n, z i ^ j = if z i = 1 then (1 : ℂ) * n else 0 := by
      split
      · next h => simp [h]
      · next h =>
        apply mul_right_cancel₀ (sub_ne_zero.mpr h)
        rw [geom_sum_mul,roots,sub_self,zero_mul]
    simp_rw [eval]
    rw [← sum_filter]
    simp only [F,sum_const,nsmul_eq_mul,mul_one,mul_comm]
  rw [← add_sum_erase _ _ (mem_range.mpr pos)] at val
  have count : ((range n).erase 0).card = n - 1 := by
    rw [card_erase_of_mem (mem_range.mpr pos),card_range]
  rw [sum_congr (s₂ := (range n).erase 0) rfl (fun j hj =>
    powers j (mem_range.mp (mem_erase.mp hj).2) (mem_erase.mp hj).1),sum_const,nsmul_eq_mul,count] at val
  simp only [pow_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at val
  rcases sign with rfl|rfl
  · simp only [ite_true,one_mul] at *
    have eq : Module.finrank ℂ V + (n-1)*m = n * F.card := by exact_mod_cast val
    have le : F.card ≤ Module.finrank ℂ V := by
      simpa using (card_le_univ F)
    have bound : m ≤ F.card := by
      by_contra! lt
      have e := Nat.mul_lt_mul_of_pos_left lt (show 0 < n-1 by have := prime.two_le; omega)
      nlinarith [Nat.sub_add_cancel pos]
    refine ⟨F.card - m,?_⟩
    rw [Nat.mul_sub]
    rw [Nat.sub_mul,one_mul] at eq
    have e := Nat.mul_le_mul_left n bound
    have h : m ≤ n*m := Nat.le_mul_of_pos_left _ pos
    omega
  · rw [ite_eq_right (by norm_num : (-1 : ℂ) ≠ 1)]
    refine ⟨F.card,?_⟩
    have eq : (Module.finrank ℂ V : ℂ) = ((n-1 : ℕ) : ℂ)*m + n*F.card := by
      linear_combination val
    exact_mod_cast eq

end CatLib.Frobenius.Tower
