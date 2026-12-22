/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:47:32 +08:00
-/
module

public import CatLib.Models.WZW.Fields.RealExponent
public import CatLib.Models.WZW.Fields.GlobalTable

/-! # The prime-power exclusion for Galois exponents -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

open SlTwo (realField)
variable {m : ℕ}
variable {p b : ℕ}

/-- Small primes already have 2p + 1 prime. -/
theorem seven_le (hp : p.Prime) (hb : 1 ≤ b)
    (h : ∀ a, 1 ≤ a → a ≤ b → ¬ (2*p^a+1).Prime) : 7 ≤ p := by
  by_contra! lt
  apply h 1 le_rfl hb
  have check : ∀ i : Fin 7, i.val.Prime → (2*i.val^1+1).Prime := by decide +kernel
  exact check ⟨p,lt⟩ hp

theorem exponent_arithmetic (hp : p.Prime) (hb : 1 ≤ b)
    (h : ∀ a, 1 ≤ a → a ≤ b → ¬ (2*p^a+1).Prime)
    (forced : ∀ q, Nat.Prime q → q ∣ m → 2 < q → q-1 ∣ p^b*2) :
    ¬ p ∣ m.totient := by
  intro t
  have small (q : ℕ) (pr : q.Prime) (d : q ∣ m) : q ≤ 3 := by
    by_contra! big
    have div := forced q pr d (by omega)
    rw [mul_comm (p^b)] at div
    have odd := pr.odd_of_ne_two (by omega)
    obtain ⟨t,ht⟩ := odd
    have sub : q-1 = 2*t := by omega
    rw [sub,Nat.mul_dvd_mul_iff_left (by decide : 0 < (2:ℕ))] at div
    obtain ⟨a,ab,ea⟩ := (Nat.dvd_prime_pow hp).mp div
    have ha : 1 ≤ a := by
      by_contra! ng
      rw [show a = 0 by omega,pow_zero] at ea
      omega
    exact h a ha ab (by rwa [← ea,← ht])
  have pc := seven_le hp hb h
  have f := dvd_mul_of_dvd_left t (∏ q ∈ m.primeFactors, q)
  rw [Nat.totient_mul_prod_primeFactors] at f
  rcases hp.dvd_mul.mp f with u|u
  · have := small _ hp u
    omega
  obtain ⟨q,mem,d⟩ := (hp.prime.dvd_finsetProd_iff _).mp u
  obtain ⟨pr,l,_⟩ := Nat.mem_primeFactors.mp mem
  have := small _ pr l
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt pr.one_lt) d
  omega

theorem real_exponent_ne (hm : 2 < m) (hp : p.Prime) (hb : 1 ≤ b)
    (h : ∀ a, 1 ≤ a → a ≤ b → ¬ (2*p^a+1).Prime) :
    galExponent (realField m) ≠ p^b := by
  intro eq
  apply exponent_arithmetic hp hb h
  · intro q pr d big
    rw [← eq]
    exact real_exponent_divisor (by omega) d pr big
  rw [← real_card hm]
  apply dvd_mul_of_dvd_left
  have g : galExponent (realField m) ∣ Nat.card Gal(realField m/ℚ) :=
    Group.exponent_dvd_nat_card
  rw [eq] at g
  exact (dvd_pow_self p (by omega : b ≠ 0)).trans g


theorem GlobalEntry.exponent_ne (e : GlobalEntry) (hp : p.Prime) (hb : 1 ≤ b)
    (h : ∀ a, 1 ≤ a → a ≤ b → ¬ (2*p^a+1).Prime) : galExponent e.field ≠ p^b := by
  have l : 7 ≤ p^b := (seven_le hp hb h).trans (Nat.le_self_pow (by omega : b ≠ 0) p)
  have aux (n : ℕ) (lo : 0 < n) (hi : n ≤ 6) (he : e.small = some n) :
      galExponent e.field ≠ p^b := by
    rw [GlobalEntry.small_eq] at he
    split at he
    · have t := Option.some.inj he
      have y := exponent_le (show 0 < Module.finrank ℚ e.field by omega)
      omega
    contradiction
  cases e with
  | rational => exact aux 1 (by decide) (by decide) rfl
  | real m hm => exact real_exponent_ne hm hp hb h
  | sqrtSix | sqrtTwentyOne => exact aux 2 (by decide) (by decide) rfl
  | fFour => exact aux 3 (by decide) (by decide) rfl
  | eFive => exact aux 6 (by decide) (by decide) rfl

/-- Proposition 5.7 including the exceptional entries of Figure 1. -/
theorem exponent_ne (t : DynkinType) {k : ℕ} [Fintype (SimpleClass (W t k))]
    (hk : 1 ≤ k) (hp : p.Prime) (hb : 1 ≤ b)
    (h : ∀ a, 1 ≤ a → a ≤ b → ¬ (2*p^a+1).Prime) :
    galExponent (fusionBasedRingData (C := W t k) ℂ).globalFPField ≠ p^b := by
  rw [global_table t hk]
  exact GlobalEntry.exponent_ne _ hp hb h

end CatLib.WZW
