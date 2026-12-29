/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:02:23 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicIntegerNorm
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The integral basis of the real eleventh cyclotomic field

For the quintic case of Palcoux, *Grothendieck rings of complex fusion
categories, rank 5*, §14.2 (pp. 28–29), we need the real integral
basis formed by the sums of pairs of conjugate roots. The trace map
from the full cyclotomic ring is surjective because a sum of five
powers already has relative trace one.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicEleven
open Finset
open scoped ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {ζ : ℂ} (h : IsPrimitiveRoot ζ 11)

/-- The five nontrivial pairs of conjugate eleventh roots. -/
def basisValue (ζ : ℂ) (j : Fin 5) : ℂ := ζ ^ (j.val + 1) + conj (ζ ^ (j.val + 1))

include h

theorem primitive (j : Fin 5) : IsPrimitiveRoot (ζ ^ (j.val + 1)) 11 :=
  h.pow_of_coprime _ (by fin_cases j <;> decide)

theorem conj_mul : conj ζ * ζ = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    h.norm'_eq_one (by decide)]
  simp

theorem conjugate_power {n : ℕ} (hn : n ≤ 11) : conj (ζ ^ n) = ζ ^ (11 - n) := by
  apply mul_right_cancel₀ (pow_ne_zero n (h.ne_zero (by decide)))
  rw [map_pow, ← mul_pow, conj_mul h, one_pow, ← pow_add, Nat.sub_add_cancel hn, h.pow_eq_one]

theorem sum_basisValue : ∑ j, basisValue ζ j = -1 := by
  have eq := h.geom_sum_eq_zero (by decide)
  rw [← Fin.sum_univ_eq_sum_range] at eq
  simp only [basisValue]
  have cc (i : Fin 5) : conj (ζ ^ (i.val + 1)) = ζ ^ (11 - (i.val + 1)) :=
    conjugate_power h (by omega)
  simp_rw [cc]
  norm_num [Fin.sum_univ_succ] at eq ⊢
  linear_combination eq

theorem norm_basisValue_le (j : Fin 5) : ‖basisValue ζ j‖ ≤ 2 := by
  apply le_trans (norm_add_le ..)
  rw [RCLike.norm_conj, (primitive h j).norm'_eq_one (by decide)]
  norm_num

theorem sq_basisValue_ne_one (j : Fin 5) : basisValue ζ j ^ 2 ≠ 1 := by
  let z := ζ ^ (j.val + 1)
  have hz : IsPrimitiveRoot z 11 := primitive h j
  change (z + conj z) ^ 2 ≠ 1
  intro eq
  have a : z ^ 4 + z ^ 2 + 1 = 0 := by
    have e : (z ^ 2 + 1) ^ 2 = z ^ 2 := by
      rw [← conj_mul hz, pow_two z, ← add_mul, mul_pow, eq, one_mul, pow_two]
    linear_combination e
  have b : z ^ 6 = 1 := by linear_combination (z ^ 2 - 1) * a
  have := hz.dvd_of_pow_eq_one 6 b
  exact (by decide : ¬ 11 ∣ 6) this

private theorem pair_mem (n : ℕ) :
    ζ ^ n + conj (ζ ^ n) ∈ Submodule.span ℤ (Set.range (basisValue ζ)) := by
  let L := Submodule.span ℤ (Set.range (basisValue ζ))
  have gen (i : Fin 5) : basisValue ζ i ∈ L := Submodule.subset_span ⟨i, rfl⟩
  have small (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 5) : ζ ^ m + conj (ζ ^ m) ∈ L := by
    simpa [basisValue, Nat.sub_add_cancel hm] using gen ⟨m - 1, by omega⟩
  have cap (m : ℕ) (hm : m ≤ 10) : ζ ^ m + conj (ζ ^ m) ∈ L := by
    by_cases z : m = 0
    · have one : (1 : ℂ) ∈ L := by
        have a : ∑ i, basisValue ζ i ∈ L := L.sum_mem (fun i _ => gen i)
        rwa [sum_basisValue h, L.neg_mem_iff] at a
      simpa [z] using L.add_mem one one
    by_cases e : m ≤ 5
    · exact small m (by omega) e
    have a := small (11 - m) (by omega) (by omega)
    simpa only [← conjugate_power h (by omega : m ≤ 11), starRingEnd_self_apply, add_comm]
      using a
  have a := cap (n % 11) (by omega)
  rwa [h.eq_orderOf, pow_mod_orderOf] at a

private theorem trace_mem {x : ℂ} (hx : x ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ)) :
    x + conj x ∈ Submodule.span ℤ (Set.range (basisValue ζ)) := by
  let L := Submodule.span ℤ (Set.range (basisValue ζ))
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨n, rfl⟩ := Submonoid.mem_closure_singleton.mp hz
    exact pair_mem h n
  | zero => simp
  | add x y _ _ a b =>
    rw [map_add, add_add_add_comm]
    exact L.add_mem a b
  | smul a x _ b =>
    rw [map_zsmul, ← smul_add]
    exact L.smul_mem a b

/-- Every real algebraic integer in the field is an integral linear
combination of the five pairs. -/
theorem integral_coordinates {x : ℂ} (real : conj x = x) (mem : x ∈ ℚ⟮ζ⟯)
    (int : IsIntegral ℤ x) :
    ∃ c : Fin 5 → ℤ, ∑ i, (c i : ℂ) * basisValue ζ i = x := by
  let a := -∑ i : Fin 5, ζ ^ (i.val + 1)
  have eq : a + conj a = 1 := by
    dsimp only [a]
    rw [map_neg, map_sum, ← neg_add, ← sum_add_distrib]
    change -(∑ i, basisValue ζ i) = 1
    rw [sum_basisValue h, neg_neg]
  have ha : a ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ) := by
    exact neg_mem (sum_mem (fun i _ =>
      pow_mem (Algebra.subset_adjoin (Set.mem_singleton ζ)) (i.val + 1)))
  have ht := trace_mem h (mul_mem ha ((mem_cyclotomicRing_iff_isIntegral h mem).mpr int))
  rw [map_mul, real, ← add_mul, eq, one_mul] at ht
  simpa only [zsmul_eq_mul] using (Submodule.mem_span_range_iff_exists_fun ℤ).mp ht

end CatLib.CyclotomicEleven
