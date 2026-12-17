/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:13:52 +08:00
-/
import CatLib.GroupTheory.ThreePrimes

open CatLib

example {S : Type*} [Group S] [Finite S] [IsSimpleGroup S] (nonab : ¬ IsMulCommutative S) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      p * q * r ∣ Nat.card S := by
  obtain ⟨p,q,r,hp,hq,hr,dp,dq,dr,pq,pr,qr⟩ := exists_three_prime_divisors_of_simple nonab
  have cpq := (Nat.coprime_primes hp hq).mpr pq
  have cpr := (Nat.coprime_primes hp hr).mpr pr
  have cqr := (Nat.coprime_primes hq hr).mpr qr
  exact ⟨p,q,r,hp,hq,hr,pq,pr,qr,
    (cpr.mul_left cqr).mul_dvd_of_dvd_of_dvd (cpq.mul_dvd_of_dvd_of_dvd dp dq) dr⟩

#print axioms exists_prime_divisor_outside_pair
#print axioms exists_three_prime_divisors_of_simple
