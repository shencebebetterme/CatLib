/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:11:46 +08:00
-/
module

public import CatLib.FusionCategory.PrimeDegrees.SmallOrders

/-! # Additional orders in the proofs of Theorems 8.1 and 8.2 -/

@[expose] public section
namespace NataleWeakWitt

def TwoPrimeForm (n : ℕ) : Prop :=
  ∃ p q a b c : ℕ, p.Prime ∧ q.Prime ∧ Squarefree c ∧ n = p^a*q^b*c

theorem outside {r s t n : ℕ} (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t) (e : n = (r*s*t)^2) :
    ¬ TwoPrimeForm n := by
  rintro ⟨p,q,a,b,c,hp,hq,sq,d⟩
  have dv : r*s*t ∣ p^a*q^b :=
    sq.dvd_of_squarefree_of_mul_dvd_mul_left (by rw [← pow_two,← e,d])
  have two {x : ℕ} (h : x.Prime) (v : x ∣ r*s*t) : x = p ∨ x = q :=
    (h.dvd_mul.mp (v.trans dv)).imp (Nat.prime_eq_prime_of_dvd_pow h hp)
      (Nat.prime_eq_prime_of_dvd_pow h hq)
  have r' := two hr (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  have s' := two hs (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  have t' := two ht (dvd_mul_left ..)
  omega

theorem missed_even : 1764 < 1800 ∧ 1764 ≠ 900 ∧ ¬ TwoPrimeForm 1764 :=
  ⟨by decide,by decide,outside (r := 2) (s := 3) (t := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl⟩

theorem missed_odd : Odd 27225 ∧ 27225 < 33075 ∧ 27225 ≠ 11025 ∧ ¬ TwoPrimeForm 27225 :=
  ⟨⟨13612,rfl⟩,by decide,by decide,outside (r := 3) (s := 5) (t := 11)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl⟩

end NataleWeakWitt
