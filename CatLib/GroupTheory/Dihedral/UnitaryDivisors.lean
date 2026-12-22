/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:14:53 +08:00
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Unitary divisors by subsets of prime factors -/

@[expose] public section
noncomputable section
namespace CatLib.Dihedral
open Finset
variable {n : ℕ} [NeZero n]

abbrev Unitary (n : ℕ) := {m : ℕ // m ∣ n ∧ Nat.Coprime m (n / m)}

namespace Unitary

def block (n : ℕ) (s : Finset ℕ) : ℕ := ∏ p ∈ s, p ^ n.factorization p

theorem reconstruct (m : Unitary n) : block n m.val.primeFactors = m.val := by
  have nz : m.val ≠ 0 := (Nat.pos_of_dvd_of_pos m.property.1 (NeZero.pos n)).ne'
  apply Eq.trans _ (Nat.prod_primeFactors_pow_factorization nz).symm
  apply prod_congr rfl
  intro p hp
  have h := Nat.factorization_eq_of_coprime_left (p := p) m.property.2
    (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)
  rw [Nat.mul_div_cancel' m.property.1] at h
  rw [h]

omit [NeZero n] in
theorem support {s : Finset ℕ} (h : s ⊆ n.primeFactors) :
    (block n s).primeFactors = s ∧ block n s ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => simp [block]
  | @insert p s hp ih =>
    obtain ⟨e,d⟩ := ih ((subset_insert _ _).trans h)
    obtain ⟨q,v,t⟩ := Nat.mem_primeFactors.mp (h (mem_insert_self p s))
    have nz := pow_ne_zero (n.factorization p) q.ne_zero
    rw [show block n (insert p s) = p ^ n.factorization p * block n s from prod_insert hp]
    refine ⟨?_,mul_ne_zero nz d⟩
    rw [Nat.primeFactors_mul nz d,Nat.primeFactors_pow _ (q.factorization_pos_of_dvd t v).ne',
      q.primeFactors,e,singleton_union]

def primes (m : Unitary n) : ↥n.primeFactors.powerset :=
  ⟨_,mem_powerset.mpr (Nat.primeFactors_mono m.property.1 (NeZero.ne n))⟩

theorem bijective : Function.Bijective (primes (n := n)) := by
  constructor
  · intro m l h
    exact Subtype.ext ((reconstruct m).symm.trans
      ((congrArg (block n) (congrArg Subtype.val h)).trans (reconstruct l)))
  rintro ⟨s,hs⟩
  have h := mem_powerset.mp hs
  obtain ⟨a,u⟩ := support h
  obtain ⟨b,v⟩ := support (show n.primeFactors \ s ⊆ n.primeFactors from sdiff_subset)
  have e : block n s * block n (n.primeFactors \ s) = n := by
    rw [mul_comm,block,block,prod_sdiff h,← Nat.prod_primeFactors_pow_factorization (NeZero.ne n)]
  have d : n / block n s = block n (n.primeFactors \ s) :=
    (congrArg (· / block n s) e.symm).trans (Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero u))
  refine ⟨⟨block n s,⟨_,e.symm⟩,?_⟩,Subtype.ext a⟩
  rw [d,← Nat.disjoint_primeFactors u v,a,b]
  exact sdiff_disjoint.symm

theorem card : Nat.card (Unitary n) = 2 ^ n.primeFactors.card := by
  rw [Nat.card_congr (Equiv.ofBijective _ bijective),Nat.card_eq_fintype_card,
    Fintype.card_coe,card_powerset]

end Unitary
end CatLib.Dihedral