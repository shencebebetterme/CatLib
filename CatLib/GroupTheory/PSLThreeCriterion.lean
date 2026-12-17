/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:50:43 +08:00
-/
module

public import CatLib.GroupTheory.PSLThreeArithmetic
public import CatLib.GroupTheory.PSLThreeDegree
public import CatLib.GroupTheory.PSLPrimeSinger
public import CatLib.GroupTheory.PSLPrimeThree
public import CatLib.GroupTheory.SemidihedralMultiplier

/-! # The remaining prime tests in dimension three

When q+1 is a power of two, the field is prime. For q ≠ 3 a prime of
order three comes from the Singer group. Its entire contribution to the
group order is smaller than the lower bound on the index of a solvable
subgroup. At q = 3 a semidihedral subgroup supplies the multiplier test.
-/

public section
namespace CatLib.PSLPrime

open scoped MatrixGroups

universe w
variable {F : Type*} [Field F] [Finite F] {n p : ℕ}

/-- A Singer prime passes both tests if its full contribution to the
group order is smaller than the Heisenberg lower bound. -/
theorem singer_criterion (hn : 3 ≤ n) (hq : (Nat.card F).Prime)
    (hp : p.Prime) (cop : ¬ p ∣ Nat.card F)
    (ord : ∀ i : ℕ, p ∣ Nat.card F ^ i - 1 ↔ n ∣ i)
    (small : ∀ i : ℕ, p^i ∣ Nat.card F ^ n - 1 → p^i < Nat.card F ^ 2) :
    p ∣ Nat.card PSL(n,F) ∧ SatisfiesMp.{w} PSL(n,F) p ∧ SatisfiesCp PSL(n,F) p := by
  obtain ⟨div,mp⟩ := singer_prime.{w} (by omega) hp cop ord
  refine ⟨div,mp,?_⟩
  intro J sol i eq
  obtain ⟨m,hm,bound⟩ := order_bound_of_le (by omega) le_rfl (by omega) hp cop ord
  have d := J.index_dvd_card.trans bound
  rw [eq] at d
  have lt := small i (((hp.coprime_iff_not_dvd.mpr hm).pow_left i).dvd_of_dvd_mul_left d)
  rw [← eq] at lt
  exact lt.not_ge (prime_field_degree hn hq J sol)

/-- In PSL₃ over the field of three elements a semidihedral subgroup
of odd index supplies the prime 2 and excludes 2-torsion in the multiplier. -/
theorem psl33_multiplier (hq : Nat.card F = 3) :
    2 ∣ Nat.card PSL(3,F) ∧ SatisfiesCentralMp.{w} PSL(3,F) 2 := by
  obtain ⟨a,b,ha,hb,rel,cop⟩ := psl33_sylow hq
  refine ⟨?_, SatisfiesCentralMp.of_semidihedral ha hb rel cop⟩
  have d := orderOf_dvd_natCard a
  rw [ha] at d
  exact (by decide : 2 ∣ 8).trans d

end CatLib.PSLPrime
